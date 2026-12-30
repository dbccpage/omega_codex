import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.TwistedInducedPoint
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.SplitPointsStatement

open Filter Topology Matrix Fintype NumberField
open MvPolynomial hiding funext
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.De
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx Tri)
open JetTheory (NameSampleSpace Ren coord iv nm)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {v : Win c.F} {e e' : BoxSides c.b c.V} {ι κ ν μ : ExponentialSizeIndexSets c.b} {y : Lt} {𝔞 : ℕ → Type} [∀ j, CommRing (𝔞 j)] {w : c.S.X (P v)} {x : c.S.X (c.SideAuxiliaryType (P v) e)}
theorem bS_eq {X Y : Type*} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y] {f f' : X → Y} (h : Iso f) (h' : Iso f') {u : ℕ → X} {N}
    (a : ∀ i < N, f (u i) = f' (u i)) : f (boxSum u N) = f' (boxSum u N) := (boxSum_map_auxiliary h N a).trans (boxSum_map_auxiliary h' N fun _ _ => rfl).symm
theorem via_unit {V T α β : Type} [CommRing T] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {ψ : MvPolynomial V ℤ →+* Matrix β β T} (h : ∀ i, ∃ n, ψ (X i ^ n) = 0)
    {t : Matrix α α (MvPolynomial V ℤ)} (a : t.map constantCoeff = 1) : IsUnit (via ψ t) := (Lg.unit_nil (π := Ideal.Quotient.mk (RingHom.ker ψ))
  (fun i => (h i).imp fun _ h => (map_pow _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 h)) a).map (blockMatrixHom (RingHom.kerLift ψ) α)
theorem o1_mul (t' : Mat 𝔞 μ κ) (t : Mat 𝔞 κ ν) : o1 ι (ml t' t) = ml (o1 ι t') (o1 ι t) := funext fun j => by rw [ml, ← mul_kronecker_mul, Matrix.one_mul]
theorem viaRepresentation_mul {R : ℕ → Type} [∀ j, CommRing (R j)] (r : MatrixRingHomFamily 𝔞 R ν) (t' : Mat 𝔞 μ κ) (t : Mat 𝔞 κ ι) : vi r (ml t' t) = ml (vi r t') (vi r t) := funext fun _ => via_mul _ _ _
theorem quasiIsometry_factors_of_mul {r : MatrixRingHomFamily 𝔞 (ConstantFieldFamily K) ν} {t' t : Mat 𝔞 ι ι} (q : c.S.AsymptoticMatrixCondition (vi r (ml t' t))) : c.S.AsymptoticMatrixCondition (vi r t') ∧ c.S.AsymptoticMatrixCondition (vi r t) := (viaRepresentation_mul r t' t ▸ q).of_mul (.refl _)
theorem viaRepresentation_one {R : ℕ → Type} [∀ j, CommRing (R j)] (r : MatrixRingHomFamily 𝔞 R ν) : vi r (o1 (κ := κ) (μ := κ) ι fun _ => 1) = fun _ => 1 :=
  funext fun j => (congrArg _ one_kronecker_one).trans (blockMatrixHom (r j) _).map_one
abbrev GroupElementFamily₂ (c : Cx A Φ K l k δ Ax) (𝔞 : ℕ → Type) := ∀ j, ℕ → c.LevelAffineMap j (𝔞 j)
abbrev ModuleLawAuxObject (c : Cx A Φ K l k δ Ax) := ∀ j, (c.LevelEntryIndex j → ℤ) → ℤˣ
variable (v)
abbrev aM (u : GroupElementFamily₂ c 𝔞) : Mat 𝔞 (P v) (P v) := fun j => affM v j (u j)
abbrev jg : IntegerMatrixFamily (P v) (P v) := fun j => jet v j ℤ * gamM v j ℤ
abbrev sj (s : ModuleLawAuxObject c) : IntegerMatrixFamily (P v) (P v) := ml (sgn v s ℤ) (jg v)
abbrev ta (t : IntegerMatrixFamily (P v) (P v)) (u : GroupElementFamily₂ c 𝔞) : Mat 𝔞 (P v) (P v) := ml (ci 𝔞 t) (aM v u)
abbrev uθ (t : IntegerMatrixFamily (P v) (P v)) : Mat (IntegralRingInVariables (GeneralAffineVariables c.toRc)) (P v) (P v) := ta v t fun _ => ga X
variable {v}
theorem intCast_mul_matrixFamily (t' : IntegerMatrixFamily μ κ) (t : IntegerMatrixFamily κ ι) : ci 𝔞 (ml t' t) = ml (ci 𝔞 t') (ci 𝔞 t) := funext fun _ => Matrix.map_mul
theorem intCast_jet_mul_gamma : ci 𝔞 (jg v) = fun j => jet v j _ * gamM v j _ := funext fun j => by rw [ci, Matrix.map_mul, jet_map, gamM_map]
theorem ci_sgn (s) : ci 𝔞 (sgn v s ℤ) = fun j => sgn v s _ j := funext fun _ => diagonal_map (map_zero _)
theorem signed_jet_eq_sign_mul (s) (u : GroupElementFamily₂ c 𝔞) : ta v (sj v s) u = ml (ci 𝔞 (sgn v s ℤ)) (ta v (jg v) u) := funext fun j => by rw [ta, intCast_mul_matrixFamily]; exact Matrix.mul_assoc _ _ _
theorem q_sgn₀ (s) : c.S.AsymptoticMatrixCondition (ci (ConstantFieldFamily K) (sgn v s ℤ)) := by rw [ci_sgn]; exact qU (.of_forall fun j => isUnit_diagonal_signs fun y => s j (node v j y))
theorem q_sgn (r : MatrixRingHomFamily 𝔞 (ConstantFieldFamily K) ν) (s) : c.S.AsymptoticMatrixCondition (vi r (ci 𝔞 (sgn v s ℤ))) := by rw [viaRepresentation_int_matrix]; exact qk (q_sgn₀ s)
theorem quasiIsometry_signed_jet {r : MatrixRingHomFamily 𝔞 (ConstantFieldFamily K) ν} {u} (q : c.S.AsymptoticMatrixCondition (vi r (ta v (jg v) u))) (s) : c.S.AsymptoticMatrixCondition (vi r (ta v (sj v s) u)) := signed_jet_eq_sign_mul s u ▸ (quasiInvertible_via_mul (q_sgn r s) q).1
variable (y) in
def Nil {B : ℕ → Type} [∀ j, Ring (B j)] (r : ∀ j, 𝔞 j →+* B j) (u : GroupElementFamily₂ c 𝔞) (i : ℕ) : Prop :=
  ∀ᶠ j in c.UU, ∀ a < 2 * k, ∀ z : Lg.Zz _ _, yR c y j z.1 → r j (dl (u j a) z ^ (c.Q j ^ (2 * k - 1 - a) * c.τ j ^ i)) = 0
def AllO (p : ∀ {ν : ExponentialSizeIndexSets c.b} {𝔞 : ℕ → Type} [∀ j, CommRing (𝔞 j)], MatrixRingHomFamily 𝔞 (ConstantFieldFamily K) ν → GroupElementFamily₂ c 𝔞 → Prop) : Prop :=
  ∀ (ν : ExponentialSizeIndexSets c.b) (𝔞 : ℕ → Type) [∀ j, CommRing (𝔞 j)] (r : MatrixRingHomFamily 𝔞 (ConstantFieldFamily K) ν) u, p r u
variable (y w x)
def HS : Prop := AllO fun r u => c.S.AsymptoticMatrixCondition (vi r (ta v (jg v) u)) → ∀ s, c.S.op (vi r (ta v (sj v s) u)) (c.S.cp 1 w) = c.S.op (vi r (ta v (jg v) u)) (c.S.cp 1 w)
def BoxSumStableRelation : Prop := AllO fun r u => c.S.AsymptoticMatrixCondition (vi r (aM v u)) → Nil y r u c.C → c.S.op (vi r (aM v u)) (c.S.cp 1 w) = c.S.cp 1 w
def ModuleActionCondition (r : MatrixRingHomFamily 𝔞 (ConstantFieldFamily K) ν) (z : c.S.X ((FrameProductIndex v).mul ν)) : Prop := ∃ Ψ, c.bk.Val Ψ x z ∧ ∀ j a f, Commute (r j a) (Ψ.ψ j f)
def FirstCarrierLaw : Prop := AllO fun r u => ∀ z, ModuleActionCondition x r z → c.S.AsymptoticMatrixCondition (vi r (o1 c.Fx (ta v (jg v) u))) → ∀ s, c.S.op (vi r (o1 c.Fx (ta v (sj v s) u))) z = c.S.op (vi r (o1 c.Fx (ta v (jg v) u))) z
def SecondCarrierLaw : Prop := AllO fun r u => ∀ z, ModuleActionCondition x r z → c.S.AsymptoticMatrixCondition (vi r (o1 c.Fx (aM v u))) → Nil y r u 2 → c.S.op (vi r (o1 c.Fx (aM v u))) z = z
variable {y w x}
theorem iso_op_copies_of_quasiIso {t : Mat (ConstantFieldFamily K) κ (ι.mul ν)} (q : c.S.AsymptoticMatrixCondition t) : Iso fun w => c.S.op t (c.S.cp 1 w) := (lw.op_iso _ q).1.comp (lw.cp_iso _)
theorem hs_sum {u : ℕ → c.S.X (P v)} {N} (h : ∀ i < N, HS (u i)) : HS (boxSum u N) := fun _ _ _ r u q s => bS_eq (iso_op_copies_of_quasiIso (quasiIsometry_signed_jet q s)) (iso_op_copies_of_quasiIso q) fun i l => h i l _ _ r u q s
theorem module_law_of_affine_sheet {σ : Type} [Fintype σ] {a e f} (h : AffS v (σ := σ) a e f) : HS (hon v a e f) := fun ν 𝔞 _ r u q s => by
  have := h.spl { ν := ν, 𝔞 := 𝔞, r := r } u (fun j x => if s j x = 1 then 0 else 1) _ (quasiIsometry_factors_of_mul q).2 rfl
  rw [signed_jet_eq_sign_mul, (quasiInvertible_via_mul (q_sgn r s) q).2, ta, intCast_jet_mul_gamma]
  refine fix_of ((il.split _ _).1 this) (q_sgn r s) (.of_forall fun j => ⟨rfl, fun i => if i = 0 then 1 else -1, ?_⟩)
  rw [viaRepresentation_int_matrix, ci_sgn, k1, ← diagonal_one, sgn, diagonal_kronecker_diagonal]
  exact congrArg _ (funext fun y => by rcases Int.units_eq_one_or (s j (node v j y.1)) with h | h <;> simp [h])
theorem affine_component_row {σ R : Type} [Fintype σ] [CommRing R] {ρ : ∀ j, σ → c.LevelRowIndex j} {j} (G : c.LevelAffineMap j R) (α s) :
    ((fun y => (c.sg ρ j α y : R)) ᵥ* fromCols G.a G.b) s - (Sum.elim (c.sg ρ j α) (0 : c.toRc.Co j → ℤ) s : ℤ) = dl G (ρ j α, s) := by
  rw [single_vecMul_eq_row₂]
  cases s <;> simp [dl, Rc.sg, one_apply, Pi.single_apply, eq_comm]
theorem aff_nil {σ : Type} [Fintype σ] {ρ : ∀ j, σ → c.LevelRowIndex j} {f a} (m : c.Sm' (c.sg ρ) f) (h : AffS v a (c.sg ρ) f) (r : MatrixRingHomFamily 𝔞 (ConstantFieldFamily K) ν) (u : GroupElementFamily₂ c 𝔞) (q : c.S.AsymptoticMatrixCondition (vi r (aM v u)))
    (z : ∀ᶠ j in c.UU, ∀ α s, dl (u j a) (ρ j α, s) ^ (c.Q j ^ (2 * k - 1 - a) * c.τ j ^ c.C) = 0) : c.S.op (vi r (aM v u)) (c.S.cp 1 (hon v a (c.sg ρ) f)) = c.S.cp 1 (hon v a (c.sg ρ) f) :=
  h.aff { ν := ν, 𝔞 := 𝔞, r := r } u 0 _ f m q (z.mono fun j z α => ⟨funext fun _ => by simp [lin], fun s => (congrArg (· ^ _) (affine_component_row (u j a) α s)).trans (z α s)⟩)
theorem aM_ker (r : MatrixRingHomFamily 𝔞 (ConstantFieldFamily K) ν) (u : GroupElementFamily₂ c 𝔞) : vi r (aM v u) = vi (𝔞 := fun j => 𝔞 j ⧸ RingHom.ker (r j)) (fun j => RingHom.kerLift (r j))
    (aM v fun j a => Aff.map (Ideal.Quotient.mk (RingHom.ker (r j))) (u j a)) := funext fun j => by
  rw [vi, vi, aM, aM, ← affM_map]; ext; simp [via]
theorem module_law_of_small_of_lt {f a} (l : a < 2 * k) (m : c.Sm' (c.sg fun _ => y.at _) f) (h : AffS v a (c.sg fun _ => y.at _) f) : BoxSumStableRelation y (hon v a (c.sg fun _ => y.at _) f) := fun ν 𝔞 _ r u q z => by
  rw [aM_ker] at q ⊢
  refine aff_nil m h _ _ q (z.mono fun j z α s => ?_)
  rw [affineCoordinate_map, ← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (z a l (_, s) (blockRelation_at α))
theorem boxSumStableRelation_boxSum {u : ℕ → c.S.X (P v)} {N} (h : ∀ i < N, BoxSumStableRelation y (u i)) : BoxSumStableRelation y (boxSum u N) := fun _ _ _ r u q z => bS_eq (iso_op_copies_of_quasiIso q) (lw.cp_iso _) fun i l => h i l _ _ r u q z
theorem module_law_for_run {f} (m : c.Sm' (c.sg fun _ => y.at _) f) (h : ∀ a < 2 * k, AffS v a (c.sg fun _ => y.at _) f) : BoxSumStableRelation y (run v 0 (2 * k) (c.sg fun _ => y.at _) f) :=
  boxSumStableRelation_boxSum fun _ _ => module_law_of_small_of_lt (by omega) m (h _ (by omega))
theorem cover_point_law_of_module_law (G : c.cov.Good e) (h : HS w) : FirstCarrierLaw (cn c.S e w) := fun _ _ _ r u _ ⟨Ψ, V, _⟩ q s => val_uniq (c.bk.const Ψ _ G) V ▸
  op_induced_eq_of_op_eq (viaRepresentation_induced_iff_and_op (.inr (quasiIsometry_signed_jet (viaRepresentation_induced_iff_and_op (.inl q)).1.2 s))).1.1 q fun _ q => h _ _ r u q s
theorem ModuleActionCondition.up {x' : c.S.X (c.SideAuxiliaryType (P v) e')} (u : Up x x') (G : c.cov.Good e') {r : MatrixRingHomFamily 𝔞 (ConstantFieldFamily K) ν} {z} (h : ModuleActionCondition x' r z) : ModuleActionCondition x r z :=
  let ⟨f, _, q, a⟩ := u; h.imp fun Ψ h => ⟨(c.bk.up Ψ x z f.1 G q).2 (a ▸ h.1), h.2⟩
section
variable {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] {d : ∀ j, V j → ℕ} (t : HighOrderJetData c.b d) {θ θ' : Mat (IntegralRingInVariables V) (P v) (P v)}
abbrev integralJetRepresentation : MatrixRingHomFamily (IntegralRingInVariables V) (fun _ => ℤ) t.ix := fun j => (Vl.J ℤ (t.n j)).toRingHom
abbrev jR (R : ℕ → Type) [∀ j, CommRing (R j)] : MatrixRingHomFamily (IntegralRingInVariables V) R t.ix := fun j => (Int.castRingHom _).mapMatrix.comp (integralJetRepresentation t j)
theorem isUnit_jet_of_constantCoeff_eq_one {R : ℕ → Type} [∀ j, CommRing (R j)] {θ : Mat (IntegralRingInVariables V) ι ι} (h : ∀ j, (θ j).map constantCoeff = 1) (j) : IsUnit (vi (jR t R) θ j) :=
  via_unit (fun i => ⟨t.n j i, (congrArg (Int.castRingHom (R j)).mapMatrix (J_nil (k := ℤ) (n := t.n j) i)).trans (map_zero _)⟩) (h j)
theorem lq_j (h : Lw (c := c.toRc) (PolynomialSizeFamily V) (De.WindowHeight v) θ) (q : c.S.AsymptoticMatrixCondition (vi (jR t _) θ)) : IsLowQuasiInvertible v (vi (integralJetRepresentation t) (o1 c.Fx θ)) := ⟨h.of fun j y x => by
  by_cases a : y.1.1 = x.1.1
  · by_cases b : mon x.2 ≤ mon y.2
    · exact .inr ⟨y.1.2, x.1.2, le_of_eq_of_le (congrArg _ (by simp [via, one_apply, a, b, Vl.J_apply, coeff_mul_monomial'])) (le_n1 (IntegerSizeFamily j) (θ j y.1.2 x.1.2) (mon y.2 - mon x.2))⟩
    · exact .inl (by simp [via, b, Vl.J_apply, coeff_mul_monomial'])
  · exact .inl (by simp [via, one_apply, a]), (viaRepresentation_induced_iff_and_op (.inr q)).1.1⟩
variable {t}
theorem extend_affine_matrix_eq_mul (θ : Mat (IntegralRingInVariables V) (P v) (P v)) (u : ∀ j, Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) (TwistAuxType c K j)) : ext (o1 c.Fx θ) (tA v u) = ml (k1 (ι := c.Fx) (κ := c.Fx) (P v) fun j => (pA K j).map C)
    (o1 c.Fx (ext θ fun j => tq v j (.lin (u j)))) := funext fun j => by
  rw [ext, ml, o1, o1, tA, k1, kron_hom, kron_hom, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
theorem TwistedInducedPointData.rv (J : c.Jets) (τ : TwistedInducedPointData v y w x) (p : IsLowQuasiInvertible v (vi (integralJetRepresentation t) (o1 c.Fx θ))) (p' : IsLowQuasiInvertible v (vi (integralJetRepresentation t) (o1 c.Fx θ'))) (h : ∀ T, T = (fun j => tq v j (.lin (τ.u j).1)) →
    c.S.AsymptoticMatrixCondition (vi (t.ρ (rS K τ.o)) (ext θ T)) → c.S.AsymptoticMatrixCondition (vi (t.ρ (rS K τ.o)) (ext θ' T)) → c.S.op (vi (t.ρ (rS K τ.o)) (ext θ T)) (c.S.cp 1 w) = c.S.op (vi (t.ρ (rS K τ.o)) (ext θ' T)) (c.S.cp 1 w))
    {Ψ : c.cov.CoverModuleFamily ν} {z} (V : c.bk.Val Ψ x z) : t.JetsToModulesProperty z (o1 c.Fx θ) (o1 c.Fx θ') := by
  refine ⟨⟨p.2, p'.2⟩, (val_iff J (val_w V) p.2 p'.2).1 (τ.wide _ _ _ p p' (τ.z_eq ▸ (jets_related_of_op_eq τ.q p.2 p'.2 ?_).2))⟩
  rw [extend_affine_matrix_eq_mul, extend_affine_matrix_eq_mul, moduleMap_copy]
  exact fun q q' => by rw [(quasiInvertible_via_mul (quasiIsometry_factors_of_mul q).1 (quasiIsometry_factors_of_mul q).2).2, (quasiInvertible_via_mul (quasiIsometry_factors_of_mul q).1 (quasiIsometry_factors_of_mul q').2).2, op_induced_eq_of_op_eq (quasiIsometry_factors_of_mul q).2 (quasiIsometry_factors_of_mul q').2 (h _ rfl)]
end
theorem o1_map {𝔟 R : ℕ → Type} [∀ j, CommRing (𝔟 j)] [∀ j, CommRing (R j)] (r : MatrixRingHomFamily 𝔞 R ν) (f : ∀ j, 𝔟 j →+* 𝔞 j) (t : Mat 𝔟 κ μ) :
    vi (fun j => (r j).comp (f j)) (o1 ι t) = vi r (o1 ι fun j => (t j).map (f j)) :=
  funext fun j => congrArg (via (r j)) ((kron_hom _ _ _).trans (by rw [Matrix.map_one _ (map_zero _) (map_one _)]))
theorem IsModuleOverImage.comp {𝔟 R : ℕ → Type} [∀ j, CommRing (𝔟 j)] [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} {r : MatrixRingHomFamily 𝔞 R ν} {z : S.X (ι.mul ν)} (h : IsModuleOverImage r z) (f : ∀ j, 𝔟 j →+* 𝔞 j) :
    IsModuleOverImage (fun j => (r j).comp (f j)) z := il.mono _ _ _ _ h (.of_forall fun _ _ ⟨a, _, b⟩ => Submodule.subset_span ⟨a, _, b⟩)
theorem degreeOf_one_kronecker_le {V α β : Type} [DecidableEq α] {t : Matrix β β (MvPolynomial V ℤ)} {i d} (h : ∀ y x, (t y x).degreeOf i ≤ d) (y x) : (((1 : Matrix α α _) ⊗ₖ t) y x).degreeOf i ≤ d := by
  rw [kronecker_apply, one_apply]; split_ifs; exacts [by simpa using h _ _, by simp]
theorem uθ_pt (t) (u : GroupElementFamily₂ c 𝔞) : (fun j => (uθ v t j).map (pt (u j))) = ta v t u := funext fun j => Matrix.map_mul.trans (congrArg₂ _ (ci_map _ _) (universalAffine_map_point _))
theorem uθ_ext (t) (u : ∀ j, Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) (𝔞 j)) : ext (uθ v t) (fun j => tq v j (.lin (u j))) = ta v t fun j => (fun _ => .lin ((u j).map C)) * ga X := funext fun j => by
  have : ⇑(MvPolynomial.map (Int.castRingHom (𝔞 j))) ∘ (X : GeneralAffineVariables c.toRc j → _) = X := funext fun _ => map_X _ _
  dsimp only [ext, uθ, ta, ml, aM, ci]
  rw [affM_mul, Matrix.map_mul, ci_map, generalAffineMatrix_map, affineActionMatrix_map, lin_map, Matrix.mul_assoc, this]; rfl
theorem affineProduct_one (u : GroupElementFamily₂ c 𝔞) : ta v (fun _ => 1) u = aM v u := funext fun j => by rw [ta, ml, ci, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem mapC_inv {L V R : Type} [Fintype L] [DecidableEq L] [CommRing R] (u : (Matrix L L R)ˣ) : u.1.map (C (σ := V)) * u⁻¹.1.map C = 1 := by
  rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
theorem lin_cancel {L N R : Type} [Fintype L] [DecidableEq L] [CommRing R] {G G' : Matrix L L R} (h : G * G' = 1) (a : Aff L N R) : a = a * .lin G' * .lin G := by
  rw [mul_assoc, ← map_mul, mul_eq_one_comm.1 h, map_one, mul_one]
abbrev cg (u : ∀ j, (Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) (𝔞 j))ˣ) : GroupElementFamily₂ c fun j => MvPolynomial (GeneralAffineVariables c.toRc j) (𝔞 j) := fun j a => .lin ((u j).1.map C) * ga X a * .lin ((u j)⁻¹.1.map C)
theorem ext_conj (u : ∀ j, (Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) (𝔞 j))ˣ) : ext (uθ v fun _ => 1) (fun j => tq v j (.lin (u j).1)) =
    ml (ext (fun _ => 1) fun j => tq v j (.lin (u j).1)) (aM v (cg u)) := by
  rw [uθ_ext, affineProduct_one]
  funext j
  rw [ml, ext, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, affineActionMatrix_map, lin_map, tq, aM, aM, ← affM_mul]
  exact congrArg _ (funext fun a => lin_cancel (mapC_inv (u j)) _)
variable (J : c.Jets) (I : c.WindowInRange v) (τ : TwistedInducedPointData v y w x)
include I
theorem wt_lt : ∀ᶠ j in c.UU, c.wt (pw v 1) j < c.Q j ^ (2 * k + 2) ∧ pw v (2 * k - 1) j ≤ c.Q j ^ (2 * k) ∧ 1 < c.Q j := by
  filter_upwards [I.wt, I.eventually_windowPower_bounds₂ (2 * k - 1), c.Q_top.eventually_gt_atTop 1, c.Q₀_le] with j w z q q₀
  have z : pw v (2 * k - 1) j ≤ c.Q j ^ (2 * k) := z.2.2.trans_eq (by have := c.pos; congr; omega)
  exact ⟨(w.1.trans_le (Nat.mul_le_mul z ((Nat.div_le_self _ _).trans q₀))).trans_lt (Nat.pow_lt_pow_right (m := 2 * k + 1) q (by omega)), z, q⟩
theorem lq_u {d} (t : HighOrderJetData c.b d) {s} (h : IsLowQuasiInvertible v s) : IsLowQuasiInvertible v (vi (integralJetRepresentation t) (o1 c.Fx (uθ v s))) := lq_j t (Lw.mul (κ := P v) (c.heightBound_admissible _) (h.1.of fun _ y x => .inr ⟨y, x,
  ((congrArg _ (eq_intCast C _).symm).trans (MumfordTateTateForms.AW.coeffL1Seminorm_C _ _)).le⟩) (low_height_of_input I).2) (quasiInvertible_via_mul (by rw [viaRepresentation_int_matrix]; exact qk h.2) (qU (.of_forall (isUnit_jet_of_constantCoeff_eq_one t fun _ => generalElement_map_constantCoeff)))).1
omit I in
theorem lq_one : IsLowQuasiInvertible (ι := ι) (κ := ι) v fun _ => 1 := by simpa only [Equiv.coe_refl, MumfordTateTateForms.N.functionMatrix_id] using reindex_matrix_property (v := v) (ι := ι) fun _ => .refl _
theorem nil_cg (L : 5 ≤ c.C) {u : ∀ j, (Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) (𝔞 j))ˣ} (bl : ∀ j, AffineBlockCondition (yR c y j) (u j).1) {r : MatrixRingHomFamily (fun j => MvPolynomial (GeneralAffineVariables c.toRc j) (𝔞 j)) (ConstantFieldFamily K) ν}
    (ht : ∀ j (i : GeneralAffineVariables c.toRc j), r j (X i ^ ((c.τ j + 1) * ((if yR c y j i.2.1 then c.Q j ^ (2 * k - 1 - i.1) * c.τ j ^ 2 else c.wt (pw v 1) j) + 1))) = 0) : Nil y r (cg u) c.C := by
  filter_upwards [(general_affine_map_asymptotic_bound (c := c.toRc)).lt, c.τ_top.eventually_gt_atTop 4, wt_lt I] with j b p d a l z f
  refine nil_ker _ (y := fun s : {s : Lg.Zz _ _ // yR c y j s.1} => X (⟨a, l⟩, s.1)) (t := (c.τ j + 1) * (c.Q j ^ (2 * k - 1 - a) * c.τ j ^ 2 + 1))
    (fun s => by simpa only [if_pos s.2] using ht j (⟨a, l⟩, s.1)) (((bl j).map _).conj (mapC_inv (u j)) (fun s f => ?_) z f) ?_
  · rw [ga, affine_component_mk, dif_pos l]; exact Ideal.subset_span ⟨⟨s, f⟩, rfl⟩
  · have b := (card_le_of_injective (fun s : {s : Lg.Zz _ _ // yR c y j s.1} => ((⟨a, l⟩, s.1) : GeneralAffineVariables c.toRc j)) fun _ _ e => Subtype.ext (congrArg Prod.snd e)).trans b.le
    have d : 0 < c.Q j ^ (2 * k - 1 - a) * c.τ j ^ 2 := by have := d.2.2; positivity
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) L))
    calc _ ≤ c.τ j * ((2 * c.τ j) * (2 * (c.Q j ^ (2 * k - 1 - a) * c.τ j ^ 2))) := by gcongr <;> omega
      _ = 4 * (c.Q j ^ (2 * k - 1 - a) * c.τ j ^ 2 * c.τ j ^ 2) := by ring
      _ < c.τ j * (c.Q j ^ (2 * k - 1 - a) * c.τ j ^ 2 * c.τ j ^ 2) := by gcongr
      _ = _ := by ring
include J τ
theorem TwistedInducedPointData.fs (al : Alg v) (h : HS w) : FirstCarrierLaw x := fun ν 𝔞 _ r u z ⟨Ψ, V, m⟩ q s => by
  obtain ⟨t, -⟩ := exists_highOrderJetData (c := c) (fun j (_ : GeneralAffineVariables c.toRc j) => c.wt (pw v 1) j) _ general_affine_map_asymptotic_bound ((wt_lt I).mono fun _ a _ => a.1)
  have p : IsLowQuasiInvertible v (jg v) := ⟨(low_height_of_input I).1, by rw [intCast_jet_mul_gamma]; exact al.jetK.mul (.unit al.gam)⟩
  have p' : IsLowQuasiInvertible v (sj v s) := ⟨Lw.mul (c.heightBound_admissible _) (low_of_abs_le_one fun j y x => by rw [sgn, diagonal_apply]; split_ifs <;> simp [Int.isUnit_iff_abs_eq.1 (Units.isUnit _)]) p.1,
    by rw [intCast_mul_matrixFamily]; exact (q_sgn₀ s).mul p.2⟩
  have := spec (τ.rv J (lq_u I t p') (lq_u I t p) (fun T E => by rw [E, uθ_ext, uθ_ext]; exact fun _ q => h _ _ _ _ q s) V) ((module_property_of_commute V m).comp fun j => pt (u j))
  simp only [o1_map, uθ_pt] at this
  exact this (viaRepresentation_induced_iff_and_op (.inr (quasiIsometry_signed_jet (viaRepresentation_induced_iff_and_op (.inl q)).1.2 s))).1.1 q (.of_forall fun j i => .inl fun y x => ⟨degreeOf_one_kronecker_le (degreeOf_mul_universalAffine_le _ · · i) y x, degreeOf_one_kronecker_le (degreeOf_mul_universalAffine_le _ · · i) y x⟩)
theorem TwistedInducedPointData.fn (L : 5 ≤ c.C) (h : BoxSumStableRelation y w) : SecondCarrierLaw y x := fun ν 𝔞 _ r u z ⟨Ψ, V, m⟩ q N => by
  obtain ⟨t, ht⟩ := exists_highOrderJetData (c := c) (fun j (i : GeneralAffineVariables c.toRc j) => if yR c y j i.2.1 then c.Q j ^ (2 * k - 1 - i.1) * c.τ j ^ 2 else c.wt (pw v 1) j) (2 * k + 2) general_affine_map_asymptotic_bound
    (((wt_lt I).and (c.τ_Q 2).lt).mono fun j a i => by
      split_ifs; exacts [(Nat.mul_le_mul_left _ a.2.le).trans_lt (Nat.pow_lt_pow_right (m := _ + 1) a.1.2.2 (by omega)), a.1.1])
  have := spec (τ.rv (θ' := fun _ => 1) J (lq_u I t lq_one) (by rw [viaRepresentation_one]; exact lq_one) (fun T E => ?_) V) ((module_property_of_commute V m).comp fun j => pt (u j))
  · rw [o1_map, uθ_pt, affineProduct_one, viaRepresentation_one, lw.op_one] at this
    refine this q q1 (N.mono fun j N i => ?_)
    by_cases a : yR c y j i.2.1
    · exact .inr (by rw [if_pos a, RingHom.comp_apply, map_pow, eval₂Hom_X']; exact N _ i.1.2 _ a)
    · exact .inl fun y x => if_neg a ▸ ⟨degreeOf_one_kronecker_le (degreeOf_mul_universalAffine_le _ · · i) y x, degreeOf_one_kronecker_le (fun y x => by dsimp only; rw [one_apply]; split_ifs <;> simp) y x⟩
  rw [E, ext_conj τ.u]
  exact fun q q' => ((quasiInvertible_via_mul q' (quasiIsometry_factors_of_mul q).2).2 _).trans (congrArg _ (h _ _ _ _ (quasiIsometry_factors_of_mul q).2 (nil_cg I L τ.bl fun j i => ht j i ▸ t.ρ_nil j i)))

end TranscendenceDegreeOne.E.De
