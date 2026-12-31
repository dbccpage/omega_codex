import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.RowDeterminant
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.LieAlgebraAction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.KirillovConstruction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.NearIdentityTestVectors
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.DeterminantOperators (sS uS)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

namespace Row
open DerivativeWords GeneralLinearForms.Main.Top CayleyChainRule RealCapelliEigenvalues InfinitePlace

theorem us (σ : k →+* ℂ) : IsRealLinearSection σ := .of embedding_ring_map_section σ
theorem uS_conjugate_embedding (σ : k →+* ℂ) (c : ℂ) : uS (ComplexEmbedding.conjugate σ) c = uS σ (conj c) := by
  simp only [uS, mk_conjugate_eq, conj_re]
  split
  · rfl
  · rename_i h
    have d : ComplexEmbedding.conjugate σ ≠ σ := fun e => h (isReal_mk_iff.2 e)
    rcases embedding_mk_eq σ with e | e <;> simp [e, d, d.symm]
theorem archAlgebra_induction {P : EE k → Prop} (h0 : P 0) (ha : ∀ x y, P x → P y → P (x + y)) (h : ∀ σ c, P (uS σ c)) (x) : P x := by
  rw [← Prod.fst_add_snd x]
  refine ha _ _ (Pi.single_induction (fun y => P (y, 0)) _ h0 (fun f g a b => by simpa using ha _ _ a b) fun ⟨w, hw⟩ r => ?_)
    (Pi.single_induction (fun y => P (0, y)) _ h0 (fun f g a b => by simpa using ha _ _ a b) fun ⟨w, hw⟩ r => ?_)
  · simpa [uS, hw] using h w.embedding r
  · simpa [uS, not_isReal_iff_isComplex.2 hw] using h w.embedding r
theorem tr_ne (σ : k →+* ℂ) : Algebra.trace ℝ (EE k) (uS σ 1) ≠ 0 := fun h => by
  have S := embedding_ring_map_section k σ
  have s1 : sS σ (uS σ 1) = 1 := by rw [S.2.2.2.2.2.1]; simp
  have : IsIdempotentElem (Algebra.lmul ℝ (EE k) (uS σ 1)) := .map (show _ * _ = _ by rw [mul_placeInclusion, s1, one_mul]) _
  have e : uS σ 1 * 1 = 0 := DFunLike.congr_fun (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero this h) 1
  rw [← mul_one (uS σ 1), e, ← zero_smul ℝ (0 : EE k), S.2.2.2.2.1] at s1
  simp at s1

variable (k n) in
def V0 : Submodule ℂ (AdelicBoundedContinuous k n) := ⟨⟨⟨{φ | IsInvariantRationalUnipotentFromRow n φ}, fun a b γ g h => by simp [a γ g h, b γ g h]⟩, fun _ _ _ => rfl⟩, fun c _ a γ g h => by simp [a γ g h]⟩
theorem spc : Spc (V0 k n) := ⟨by
    show IsClosed {φ : AdelicBoundedContinuous k n | ∀ γ g, IsUnipotentFromRow n γ → φ (rat γ * g) = φ g}
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (continuous_eval_const _) (continuous_eval_const _),
  fun w h => ⟨h, fun y γ g q => (congrArg w (mul_assoc _ _ _)).trans (h γ _ q)⟩⟩
variable [AdeleTopologyProperties k]
variable (k n) in
def WW : Submodule ℂ (AdelicBoundedContinuous k n) := ⟨⟨⟨{φ | φ ∈ V0 k n ∧ IsSmoothVector₃ φ}, fun a b => ⟨add_mem a.1 b.1, smoothVector_add₂ (s_lie k) a.2 b.2⟩⟩, zero_mem _, smooth_zero_vector⟩,
  fun c _ a => ⟨Submodule.smul_mem _ c a.1, smoothVector_smul₃ (s_lie k) a.2 c⟩⟩
def DD (X : ArchimedeanMatrix₂ k n) : Module.End ℂ (WW k n) where
  toFun φ := ⟨der X φ, (s_lie k).mem n _ _ X spc φ.2.1 φ.2.2, ((s_lie k).sm n _ φ.2.2).1 X⟩
  map_add' φ ψ := Subtype.ext (wd_add (s_lie k) φ.2.2 ψ.2.2 [X])
  map_smul' c φ := Subtype.ext (wd_smul (s_lie k) φ.2.2 c [X])
theorem DD_add_matrix (X Y : ArchimedeanMatrix₂ k n) : DD (X + Y) = DD X + DD Y := LinearMap.ext fun _ => Subtype.ext (map_add (fderiv ℝ _ 1) X Y)
theorem DD_real_smul (r : ℝ) (X : ArchimedeanMatrix₂ k n) : DD (r • X) = (r : ℂ) • DD X := LinearMap.ext fun _ => Subtype.ext (der_smul r X _)
def ElementaryMatrixOperator₂ (σ : k →+* ℂ) (d : ℂ) (a b : Fin n) : Module.End ℂ (WW k n) := d⁻¹ • (DD (single a b (uS σ 1)) - I • DD (single a b (uS σ I)))
theorem comm_D {a b a' b' : Fin n} (h : b ≠ a') (h' : b' ≠ a) (x y : EE k) : Commute (DD (single a b x)) (DD (single a' b' y)) :=
  LinearMap.ext fun φ => Subtype.ext (sub_eq_zero.1 (((s_lie k).br n φ _ _ φ.2.2).trans (by
    rw [single_mul_single_of_ne _ _ _ _ h, single_mul_single_of_ne _ _ _ _ h', sub_zero, der, map_zero])))
theorem comm_E (σ : k →+* ℂ) (d) (a b a' b' : Fin n) (h : b ≠ a') (h' : b' ≠ a) : Commute (ElementaryMatrixOperator₂ σ d a b) (ElementaryMatrixOperator₂ σ d a' b') :=
  ((((comm_D h h' _ _).sub_right ((comm_D h h' _ _).smul_right _)).sub_left
    (((comm_D h h' _ _).sub_right ((comm_D h h' _ _).smul_right _)).smul_left _)).smul_left _).smul_right _

theorem lam_D {Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ} (h : ∀ u φ, IsInvariantRationalUnipotentFromRow n (φ : AdelicBoundedContinuous k n) → Uni u → Λ (pE k n u φ) = psi (infiniteInclusion (sup 0 u)) * Λ φ) {a b : Fin n} (ab : a < b)
    (x : EE k) (φ : WW k n) : Λ (DD (single a b x) φ) = (if b.val = a.val + 1 then 2 * Real.pi * I * Algebra.trace ℝ (EE k) x else 0) * Λ φ := by
  have z : ∀ s : ℝ, s • single a b x * s • single a b x = 0 := fun s => by rw [smul_mul_smul_comm, single_mul_single_of_ne _ _ _ _ ab.ne', smul_zero]
  have d1 := (Λ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (((Fam.at_unit φ.2.2 isUnit_one 1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const (single a b x)).const_add 1) (by simp))
  have d2 := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (if b.val = a.val + 1 then 2 * Real.pi * I * Algebra.trace ℝ (EE k) x else 0)).cexp).mul_const (Λ φ)
  refine Eq.trans (by rw [one_smul]; rfl) ((d1.unique (d2.congr_of_eventuallyEq (.of_forall fun s => ?_))).trans (by simp))
  let u : GL (Fin n) (EE k) := ⟨1 + s • single a b x, 1 - s • single a b x, by rw [mul_sub, add_mul _ _ (s • _), z]; simp, by rw [mul_add, sub_mul _ _ (s • _), z]; simp⟩
  refine (congrArg Λ (orb_unit φ.1 u)).trans ((h u φ φ.2.1 fun i j ij => ?_).trans ?_)
  · have : ¬(a = i ∧ b = j) := fun e => by omega
    simp [u, one_apply, single, this]
  have : sup 0 u = s • if b.val = a.val + 1 then x else 0 := by
    rw [sup, Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp [u, ab.ne, eq_comm]
    · exact fun j _ e => ite_eq_right_iff.2 fun c => by simp [u, e.symm, show a ≠ j by omega]
    · simp
    · exact fun i _ e => Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun c => by simp [u, e.symm, show i ≠ j by omega]
    · simp
  rw [this, psi_archimedean_inclusion (adelic_analysis_basis_statement k) adelic_analysis_additive_character, ee]
  split_ifs <;> simp
  ring_nf; simp

theorem cap0 {𝕜 : Type} [RCLike 𝕜] {j : GL (Fin (m + 1)) 𝕜 →* G k (m + 1)} {E : Fin (m + 1) → Fin (m + 1) → Module.End ℂ (WW k (m + 1))}
    (h : ∀ a b (φ : WW k (m + 1)), elementaryLieDerivative j a b φ.1 = (E a b φ).1) {φ : WW k (m + 1)} {l} (i : InfAt j φ.1 l) (u : ℂ) :
    ArchimedeanModels.rdt (A0 E (fun a => a.val - m / 2) u) φ = (l.map (u + ·)).prod • φ := Subtype.ext (BoundedContinuousFunction.ext fun g => by
  have e := cap_loc j u φ.1 g 1
  rw [i.2.2, s_ArchimedeanModels_St_capR 𝕜 _ _ u 1 fun x => by simpa only [MonoidHom.id_apply, map_mul, mul_assoc] using i.2.1 (g * j x)] at e
  conv_lhs => rw [← mul_one g, ← map_one j]
  refine Eq.trans ?_ (e.symm.trans (by simp))
  simp only [ArchimedeanModels.rdt, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.coe_zsmul, Pi.smul_apply]
  refine Finset.sum_congr rfl fun σ _ => (zsmul_eq_mul _ _).trans (congrArg (_ * ·) (congrFun
    (f := fun y => (((List.finRange (m + 1)).map fun a => A0 E (fun a => a.val - m / 2) u a (σ a)).prod φ).1 (g * j y)) ?_ 1))
  induction List.finRange (m + 1) with
  | nil => rfl
  | cons a L ih =>
    funext y
    rw [List.foldr_cons, ← ih, ← dE_mul_eq_dE_id, h, List.map_cons, List.prod_cons, Module.End.mul_apply, A0]
    split_ifs <;> simp
    ring_nf; simp)
theorem cap (σ : k →+* ℂ) : ∃ d ≠ (0 : ℂ), ∀ (φ : WW k (m + 1)) (l : Multiset ℂ), RamanujanSelberg.HasInfinitesimalCharacter σ φ.1 l → l.card = m + 1 ∧
    ∀ u : ℂ, ArchimedeanModels.rdt (R := Module.End ℂ (WW k (m + 1))) (A0 (ElementaryMatrixOperator₂ σ d) (fun a => a.val - m / 2) u) φ = (l.map (u + ·)).prod • φ := by
  have m0 : ∀ (𝕜 : Type) [RCLike 𝕜] (a b : Fin (m + 1)) (x : 𝕜), ((single a b x).map fun x => uS σ (ArchimedeanWhittaker.cc x)) =
      single a b (uS σ (ArchimedeanWhittaker.cc x)) := fun 𝕜 _ a b x => Matrix.ext fun i j => by
    simp only [single, map_apply, of_apply]; split_ifs; exacts [rfl, by rw [cc_zero, (us σ).zero]]
  rcases (s_CayleyRelation_St_exE k σ).2.2 with ⟨⟨e⟩⟩ | ⟨e, e1, e2⟩
  · refine ⟨1, one_ne_zero, fun φ l i => ⟨(i.1 e).1, cap0 (fun a b φ => funext fun g => ?_) (i.1 e)⟩⟩
    simp only [elementaryLieDerivative, (((s_lie k).place _ _ σ φ.2.2).1 e).2, m0]
    simp [ElementaryMatrixOperator₂, DD, ArchimedeanWhittaker.cc, uS_I_eq_zero_of_isReal σ ((s_CayleyRelation_St_exE k σ).1 ⟨e⟩), (us σ).zero]
  · refine ⟨2, two_ne_zero, fun φ l i => ⟨(i.2 e e1 e2).1, cap0 (fun a b φ => funext fun g => ?_) (i.2 e e1 e2)⟩⟩
    simp only [elementaryLieDerivative, (((s_lie k).place _ _ σ φ.2.2).2 e e1 e2).2, m0]
    simp [ElementaryMatrixOperator₂, DD, ArchimedeanWhittaker.cc, div_eq_inv_mul]
end Row

end GeneralLinearForms.Growth
