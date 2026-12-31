import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Converse
import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.ModerateGrowth
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.CuspFormTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.ClassicalMaassForms
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
open AdelicSymplecticBasics (Pl Fv)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
section
variable {K : Type} [Field K] [NumberField K]
structure IsAdelicModerateCuspForm (φ : AdelicGLTwo₄ K → ℂ) : Prop where
  cont : Continuous φ
  inv : ∀ γ g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g
  cen : ∀ z : IdeleGroup₃ K, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ g, φ (scA z * g) = c * φ g
  lev : ∃ U : Subgroup (GF K 2), IsOpen (U : Set (GF K 2)) ∧ RankinSelbergTheory.Fix U φ
  mod : ∀ g, ∃ (C : ℝ) (N : ℕ), ∀ h : ArchimedeanGL₃ K 2, ‖φ (g * (h, 1))‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N
  cusp : SymplecticTransfer.Cuspidal (Γ1 K (Fin 2)) (𝒩 K (Fin 2)) (res1 φ)
  ne : φ ≠ 0
def cv (ν : Measure (ArchimedeanGL₃ K 2)) (a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ) (φ : AdelicGLTwo₄ K → ℂ) (g : AdelicGLTwo₄ K) : ℂ := ∫ x, a (rI x) * φ (g * (x, 1)) ∂ν
def HasUniformModerateGrowth₃ (φ : AdelicGLTwo₄ K → ℂ) : Prop := ∃ N : ℕ, ∀ (i : ℕ) (Ω : Set (GF K 2)), IsCompact Ω → ∃ C : ℝ, ∀ h, ∀ k ∈ Ω,
  ‖iteratedFDeriv ℝ i (RankinSelbergTheory.lc φ (h, k)) 1‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N
structure SmoothingInvariance (φ φ' : AdelicGLTwo₄ K → ℂ) : Prop where
  fin : ∀ (v : Pl K) (ι : Type) [Fintype ι] (c : ι → ℂ) (g : ι → AutomorphicComparison.GLv (Fin 2) v),
    ∑ i, c i • rt (finitePlaceEmbeddingGL v (g i)) φ = 0 → ∑ i, c i • rt (finitePlaceEmbeddingGL v (g i)) φ' = 0
  kR : ∀ w, ∀ k ∈ UnitaryMaximalCompact ℝ (Fin 2), ∀ c : ℂ, (∀ g, φ (g * jR w k) = c * φ g) → ∀ g, φ' (g * jR w k) = c * φ' g
  kC : ∀ w, ∀ k ∈ UnitaryMaximalCompact ℂ (Fin 2), ∀ c : ℂ, (∀ g, φ (g * jC w k) = c * φ g) → ∀ g, φ' (g * jC w k) = c * φ' g
def InheritsInvariantEigenvalues {𝕜 : Type} [RCLike 𝕜] (j : G2 𝕜 →* AdelicGLTwo₄ K) (φ φ' : AdelicGLTwo₄ K → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (c : ι → ℂ) (X Y : ι → M2 𝕜) (lam : ℂ), AdInv c X Y → ContDiffTwoAlong j φ →
    (∀ g, DD j c X Y φ g = lam * φ g) → ContDiffTwoAlong j φ' ∧ ∀ g, DD j c X Y φ' g = lam * φ' g
end
def DecM : Prop := ∀ (K : Type) [Field K] [NumberField K] (φ : AdelicGLTwo₄ K → ℂ), IsAdelicModerateCuspForm φ → RankinSelbergTheory.Sm φ → HasUniformModerateGrowth₃ φ → ∃ C, ∀ g, ‖φ g‖ ≤ C
def ConvM : Prop := ∀ (K : Type) [Field K] [NumberField K] (φ : AdelicGLTwo₄ K → ℂ) (ν : Measure (ArchimedeanGL₃ K 2)) a, IsAdelicModerateCuspForm φ → ν.IsHaarMeasure →
  (glL (RP K) (CP K) 2).Test a → cv ν a φ ≠ 0 → IsAdelicModerateCuspForm (cv ν a φ) ∧ RankinSelbergTheory.Sm (cv ν a φ) ∧ HasUniformModerateGrowth₃ (cv ν a φ)
def Bump : Prop := ∀ (K : Type) [Field K] [NumberField K] (φ : AdelicGLTwo₄ K → ℂ), Continuous φ → φ ≠ 0 →
  ∃ (ν : Measure (ArchimedeanGL₃ K 2)) (a : _), ν.IsHaarMeasure ∧ (glL (RP K) (CP K) 2).Test a ∧ cv ν a φ ≠ 0 ∧ SmoothingInvariance φ (cv ν a φ)
def SmoothingInheritsProperties : Prop := ∀ (K : Type) [Field K] [NumberField K] (φ : AdelicGLTwo₄ K → ℂ) (ν : Measure (ArchimedeanGL₃ K 2)) a, Continuous φ → ν.IsHaarMeasure →
  (glL (RP K) (CP K) 2).Test a → RankinSelbergTheory.Sm (cv ν a φ) → (∀ w, InheritsInvariantEigenvalues (jR w) φ (cv ν a φ)) ∧ ∀ w, InheritsInvariantEigenvalues (jC w) φ (cv ν a φ)
def ModerateCuspFormTransport : Prop := ∀ (K : Type) [Field K] [NumberField K] (e : G K ≃ₜ* AdelicGLTwo₄ K) (φ : G K → ℂ), IsE e → IsCuspMod φ →
  IsAdelicModerateCuspForm fun g => φ (e.symm g)
def ModerateGrowthRamanujanOfAdelic : Prop := DecM → ConvM → Bump → SmoothingInheritsProperties → ModerateCuspFormTransport → ∀ (K : Type) [Field K] [NumberField K],
  (RamA K → RamanujanMod K ∧ RamanujanAllMod K) ∧ (SelbergRealAdelic K → SelbergRealMod K) ∧ (SelbergComplexAdelic K → SelbergComplexMod K)
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open RankinSelbergTheory (ArchimedeanGL₃ GF rI)
namespace ModerateCuspFormSmoothing
variable {K : Type} [Field K] [NumberField K] {e : G K ≃ₜ* AdelicGLTwo₄ K}
theorem ent_le {𝕜 : Type} [SeminormedAddCommGroup 𝕜] (A : Matrix (Fin 2) (Fin 2) 𝕜) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A i j‖₊ ≤ ∑ j, ‖A i j‖₊ :=
    Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
  have h2 := Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2
theorem e_jAf (hE : IsE e) (k : GF K 2) : e (jAf k) = (1, k) :=
  Iso.e_ext hE _ _ (fun w => Iso.map_emb_one _ _ (fun x => map_zero (ringEquivRealOfIsReal w.2)) k)
    (fun w => Iso.map_emb_one _ _ (fun x => map_zero (ringEquivComplexOfIsComplex w.2)) k)
    (Iso.map_emb_self _ _ (fun x => rfl) k)
abbrev ar (x : G K) : GL (Fin 2) (InfiniteAdeleRing K) :=
  GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeles₄ K)) x
theorem arch_eq (hE : IsE e) {x : G K} {h : ArchimedeanGL₃ K 2} (hx : e x = (h, 1)) : jArch (ar x) = x := by
  have h2 : GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles₄ K)) x = 1 := by
    rw [← (hE x).2.2, hx]
  refine Units.ext (Matrix.ext fun a b => ?_)
  have h3 : (x.val a b).2 = (1 : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ K)) a b :=
    congrArg (fun y : GL (Fin 2) (FiniteAdeles₄ K) => y.val a b) h2
  have o1 : ((1 : Matrix (Fin 2) (Fin 2) (Ad K)) a b).1 = (1 : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)) a b :=
    Cus.one_ent (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeles₄ K)) a b
  have o2 : ((1 : Matrix (Fin 2) (Fin 2) (Ad K)) a b).2 = (1 : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ K)) a b :=
    Cus.one_ent (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles₄ K)) a b
  refine Prod.ext ?_ ?_
  · show ((1 : Matrix (Fin 2) (Fin 2) (Ad K)) a b).1 + ((ar x).val a b - (1 : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)) a b) = (x.val a b).1
    rw [o1]
    exact add_sub_cancel _ _
  · show ((1 : Matrix (Fin 2) (Fin 2) (Ad K)) a b).2 + 0 = (x.val a b).2
    rw [add_zero, h3, o2]
theorem ent_bd (hE : IsE e) {x : G K} {h : ArchimedeanGL₃ K 2} (hx : e x = (h, 1)) (w : InfinitePlace K) (a b : Fin 2) :
    ‖(ar x).val a b w‖ ≤ ‖rI h‖ := by
  rcases w.isReal_or_isComplex with hw | hw
  · have h1 := (hE x).1 ⟨w, hw⟩
    rw [hx] at h1
    have h2 : (h.1 ⟨w, hw⟩).val a b = ringEquivRealOfIsReal hw ((ar x).val a b w) :=
      congrArg (fun y : GL (Fin 2) ℝ => y.val a b) h1
    have h3 : ‖(ar x).val a b w‖ = ‖(h.1 ⟨w, hw⟩).val a b‖ := by
      rw [h2]
      exact ((isometryEquivRealOfIsReal hw).isometry.norm_map_of_map_zero (map_zero (ringEquivRealOfIsReal hw)) _).symm
    rw [h3]
    exact (ent_le _ a b).trans ((norm_le_pi_norm (rI h).1 ⟨w, hw⟩).trans (norm_fst_le (rI h)))
  · have h1 := (hE x).2.1 ⟨w, hw⟩
    rw [hx] at h1
    have h2 : (h.2 ⟨w, hw⟩).val a b = ringEquivComplexOfIsComplex hw ((ar x).val a b w) :=
      congrArg (fun y : GL (Fin 2) ℂ => y.val a b) h1
    have h3 : ‖(ar x).val a b w‖ = ‖(h.2 ⟨w, hw⟩).val a b‖ := by
      rw [h2]
      exact ((isometryEquivComplexOfIsComplex hw).isometry.norm_map_of_map_zero (map_zero (ringEquivComplexOfIsComplex hw)) _).symm
    rw [h3]
    exact (ent_le _ a b).trans ((norm_le_pi_norm (rI h).2 ⟨w, hw⟩).trans (norm_snd_le (rI h)))
theorem height_le (hE : IsE e) {x : G K} {h : ArchimedeanGL₃ K 2} (hx : e x = (h, 1)) :
    GT.height (ar x) ≤ (Fintype.card (InfinitePlace K) * 4) * ArchimedeanWhittakerTheory.ht h := by
  have hx' : e x⁻¹ = (h⁻¹, 1) := by rw [map_inv, hx]; simp
  have hi : (ar x)⁻¹ = ar x⁻¹ := (map_inv _ _).symm
  have key : ∀ w a b, ‖(ar x).val a b w‖ + ‖(ar x)⁻¹.val a b w‖ ≤ ArchimedeanWhittakerTheory.ht h := fun w a b => by
    have h1 := ent_bd hE hx w a b
    have h2 := ent_bd hE hx' w a b
    rw [← hi] at h2
    have : ArchimedeanWhittakerTheory.ht h = 1 + ‖rI h‖ + ‖rI h⁻¹‖ := rfl
    linarith
  calc GT.height (ar x) ≤ ∑ w : InfinitePlace K, ∑ a : Fin 2, ∑ b : Fin 2, ArchimedeanWhittakerTheory.ht h :=
        Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => key w a b
    _ = _ := by simp; ring
theorem height_nonneg (h : GL (Fin 2) (InfiniteAdeleRing K)) : 0 ≤ GT.height h := by
  unfold GT.height; positivity
def lv (φ : G K → ℂ) : Subgroup (GF K 2) where
  carrier := {k | ∀ g, φ (g * jAf k) = φ g}
  one_mem' := fun g => by simp
  mul_mem' := fun {a b} ha hb g => by rw [map_mul, ← mul_assoc, hb, ha]
  inv_mem' := fun {a} ha g => by
    have := ha (g * jAf a⁻¹)
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
    exact this.symm
end ModerateCuspFormSmoothing
open ModerateCuspFormSmoothing Cus in
theorem isoM : ModerateCuspFormTransport := fun K _ _ e φ hE hφ => by
  obtain ⟨h1, -, -, -, h5⟩ := isoB K e hE
  refine ⟨hφ.cont.comp e.symm.continuous, fun γ g => ?_, fun z => ?_, ⟨lv φ, hφ.lev, fun u hu g => ?_⟩, fun g => ?_, ?_, ?_⟩
  · show φ (e.symm (rationalToAdelicGL₄ K _ γ * g)) = φ (e.symm g)
    rw [← h1, map_mul, e.symm_apply_apply]
    exact hφ.inv γ _
  · obtain ⟨z', hz⟩ := h5 z
    obtain ⟨c, hn, hc⟩ := hφ.cen z'
    exact ⟨c, hn, fun g => by
      show φ (e.symm (scA z * g)) = c * φ (e.symm g)
      rw [← hz, map_mul, e.symm_apply_apply, hc]⟩
  · show φ (e.symm (g * (1, u))) = φ (e.symm g)
    rw [← e_jAf hE, map_mul, e.symm_apply_apply]
    exact hu _
  · obtain ⟨C, N, hC⟩ := hφ.mod (e.symm g)
    refine ⟨|C| * ((Fintype.card (InfinitePlace K) * 4 : ℝ)) ^ N, N, fun h => ?_⟩
    have hx : e (e.symm (h, 1)) = (h, 1) := e.apply_symm_apply _
    have h2 := hC (ar (e.symm (h, 1)))
    rw [arch_eq hE hx] at h2
    show ‖φ (e.symm (g * (h, 1)))‖ ≤ _
    rw [map_mul]
    refine h2.trans ?_
    have h3 := pow_le_pow_left₀ (height_nonneg _) (height_le hE hx) N
    rw [mul_pow] at h3
    calc C * GT.height (ar (e.symm (h, 1))) ^ N ≤ |C| * GT.height (ar (e.symm (h, 1))) ^ N :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (height_nonneg _) N)
      _ ≤ |C| * (((Fintype.card (InfinitePlace K) * 4 : ℝ)) ^ N * ArchimedeanWhittakerTheory.ht h ^ N) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg C)
      _ = _ := by ring
  · rintro U ⟨c, ⟨b, hb⟩, rfl⟩ ν E ⟨hν, hF, -, -⟩ g
    obtain rfl : c = 0 := by omega
    have : BorelSpace (Ad K) := ⟨rfl⟩
    obtain ⟨μ, a1, a2, a3⟩ := transfer (Phi hE) (Phi_add hE) (AdeleRing.principalSubgroup (𝓞 K) K)
      ((Γ1 K (Fin 2)).subgroupOf _) (Phi_mem hE h1) ν E hν hF
    refine (a3.setIntegral_preimage_emb (Phi hE).measurableEmbedding _ E).symm.trans ?_
    refine Eq.trans ?_ (hφ.cusp μ _ a2 (e.symm g.1))
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show φ (e.symm (e (n x) * g.1)) = _
    rw [map_mul, e.symm_apply_apply]
  · intro h
    refine hφ.ne (funext fun g => ?_)
    simpa using congrFun h (e g)
end GT
end
end
