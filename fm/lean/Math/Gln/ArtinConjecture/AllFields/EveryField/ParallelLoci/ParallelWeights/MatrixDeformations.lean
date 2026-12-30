import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.AlgebraUnits
noncomputable section
namespace ArtinAllFields.EF.ParallelLoci.ParallelWeights
open ArtinSoluble Gal LocalAtP Matrix
open scoped Classical
variable {n : ℕ} {κ R : Type} [Field κ] [CommRing R]

theorem exists_cyclic [IsAlgClosed κ] {M : Mat n κ} (s : M.charpoly.Separable) : ∃ v, LinearIndependent κ fun i : Fin (n + 1) => (M - 1) ^ i.1 *ᵥ v := by
  have E : Fin (n + 1) ≃ M.charpoly.rootSet κ := Fintype.equivOfCardEq (by rw [Polynomial.card_rootSet_eq_natDegree s (IsAlgClosed.splits _)]; simp)
  choose e h using fun a => ((Module.End.hasEigenvalue_iff_isRoot_charpoly M.toLin' (E a).1).2 (by simpa using (Polynomial.mem_rootSet.1 (E a).2).2)).exists_hasEigenvector
  have inj := Subtype.val_injective.comp E.injective
  have k (a) (i : ℕ) : (M - 1) ^ i *ᵥ e a = ((E a).1 - 1) ^ i • e a := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, show M *ᵥ e a = _ from (h a).apply_eq_smul, one_mulVec]; module
  refine ⟨∑ a, e a, Fintype.linearIndependent_iff.2 fun c z => congrFun (eq_zero_of_forall_index_sum_mul_pow_eq_zero ((sub_left_injective (b := 1)).comp inj)
    (Fintype.linearIndependent_iff.1 (Module.End.eigenvectors_linearIndependent' _ _ inj e h) _ ?_))⟩
  simp only [mulVec_sum, k, Finset.smul_sum, smul_smul, Finset.sum_smul] at z ⊢
  exact Finset.sum_comm.trans z

theorem pow_indep [IsAlgClosed κ] {M : Mat n κ} (s : M.charpoly.Separable) : LinearIndependent κ fun i : Fin (n + 1) => (M - 1) ^ i.1 :=
  have ⟨v, h⟩ := exists_cyclic s; .of_comp (LinearMap.applyₗ v ∘ₗ toLin'.toLinearMap) h

theorem exists_chart [IsAlgClosed κ] (f : R →+* κ) [IsLocalHom f] (onto : Function.Surjective f) {M X : Mat n R} (s : (f.mapMatrix M).charpoly.Separable) (c : Commute X M) :
    ∃ η : Fin (n + 1) → R, X = ∑ i, η i • (M - 1) ^ i.1 := by
  obtain ⟨v, h⟩ := exists_cyclic s
  obtain ⟨v, rfl⟩ := onto.comp_left v
  have u : IsUnit (of fun i : Fin (n + 1) => (M - 1) ^ i.1 *ᵥ v) := by
    rw [isUnit_iff_isUnit_det, ← isUnit_map_iff f, f.map_det, ← isUnit_iff_isUnit_det, ← linearIndependent_rows_iff_isUnit]
    convert h using 1; ext i k
    rw [← map_one (f.mapMatrix (m := Fin (n + 1))), ← map_sub, ← map_pow]; exact f.map_mulVec ((M - 1) ^ i.1) v k
  have on (w) : ∃ η : Fin (n + 1) → R, (∑ i, η i • (M - 1) ^ i.1) *ᵥ v = w := (vecMul_surjective_iff_isUnit.2 u w).imp fun η e => by
    simp only [← e, vecMul_eq_sum, sum_mulVec, smul_mulVec]; rfl
  have cm {X} (c : Commute X M) (η : Fin (n + 1) → R) : Commute X (∑ i, η i • (M - 1) ^ i.1) :=
    .sum_right _ _ _ fun _ _ => ((c.sub_right (.one_right _)).pow_right _).smul_right _
  refine (on (X *ᵥ v)).imp fun η e => mulVec_injective (funext fun w => ?_)
  obtain ⟨θ, rfl⟩ := on w
  rw [mulVec_mulVec, mulVec_mulVec, (cm c θ).eq, (cm (cm (.refl M) η).symm θ).eq, ← mulVec_mulVec, ← mulVec_mulVec, e]

theorem exists_inner {G : Type} [Group G] (ρ : G →* Mat n κ) (s : Submodule.span κ (.range ρ) = ⊤) (d : G → Mat n κ)
    (m : ∀ a b, d (a * b) = d a * ρ b + ρ a * d b) (z : ∀ g, (d g).trace = 0) : ∃ x, ∀ g, d g = ρ g * x - x * ρ g := by
  have sep (y : Mat n κ) (h : ∀ g, (y * ρ g).trace = 0) : y = 0 := ext_iff_trace_mul_right.2 fun x => by
    simpa using LinearMap.congr_fun (LinearMap.ext_on_range (f := traceLinearMap _ κ κ ∘ₗ LinearMap.mulLeft κ y) (g := 0) s h) x
  obtain ⟨σ, e⟩ := (Finsupp.linearCombination κ ρ).exists_rightInverse_of_surjective (by rwa [Finsupp.range_linearCombination])
  obtain ⟨δ, k⟩ : ∃ δ : Mat n κ →ₗ[κ] Mat n κ, ∀ g, δ (ρ g) = d g := by
    refine ⟨Finsupp.linearCombination κ d ∘ₗ σ, fun a => sub_eq_zero.1 (sep _ fun b => ?_)⟩
    have t (a) : (d a * ρ b).trace = -(ρ a * d b).trace := by rw [eq_neg_iff_add_eq_zero, ← trace_add, ← m, z]
    have (c : G →₀ κ) : (Finsupp.linearCombination κ d c * ρ b).trace = -(Finsupp.linearCombination κ ρ c * d b).trace := by
      simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, t]
    simp [sub_mul, this, t, show Finsupp.linearCombination κ ρ (σ (ρ a)) = ρ a from LinearMap.congr_fun e _]
  refine ⟨-∑ i, δ (single i 0 1) * single 0 i 1, fun g => ?_⟩
  have l (y) : δ (ρ g * y) = d g * y + ρ g * δ y := LinearMap.congr_fun (LinearMap.ext_on_range (f := δ ∘ₗ LinearMap.mulLeft κ (ρ g))
    (g := LinearMap.mulLeft κ (d g) + LinearMap.mulLeft κ (ρ g) ∘ₗ δ) s fun b => by simp [← map_mul, k, m]) y
  have c (y : Mat n κ) : ∑ i, δ (y * single i 0 1) * (single 0 i 1 : Mat n κ) = (∑ i, δ (single i 0 1) * single 0 i 1 : Mat n κ) * y := by
    induction y using Matrix.induction_on with
    | h_add _ _ a b => simp [add_mul, mul_add, Finset.sum_add_distrib, a, b]
    | h_std_basis a b r =>
      rw [Finset.sum_mul, Fintype.sum_eq_single b fun i h => by simp [h.symm], Fintype.sum_eq_single a fun i h => by simp [mul_assoc, h],
        show single a b r = r • single a b 1 by simp]
      simp [-smul_single, mul_assoc]
  rw [neg_mul, ← c]
  simp [l, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, sum_single_one]

theorem mem_up {x : Mat n R} : x ∈ tri n R true ↔ x.BlockTriangular id := by simp [mem_tri, Out, BlockTriangular]

theorem blockTriangular_of_commutator {G : Type} (c : G → Mat n κ) (t : ∀ g, (c g).BlockTriangular id) (d : ∀ i k, k < i → ∃ g, c g i i ≠ c g k k) {x : Mat n κ}
    (h : ∀ g, (c g * x - x * c g).BlockTriangular id) : x.BlockTriangular id := fun i => by
  induction i using WellFoundedGT.induction with | _ i a
  intro k
  induction k using WellFoundedLT.induction with | _ k b
  intro (l : k < i)
  obtain ⟨g, ne⟩ := d i k l
  have := h g l
  rw [Matrix.sub_apply, mul_apply, mul_apply, Fintype.sum_eq_single i, Fintype.sum_eq_single k] at this
  · exact mul_left_cancel₀ (sub_ne_zero.2 ne) (by linear_combination this)
  · exact fun j h => h.lt_or_gt.elim (fun h => by rw [b j h (h.trans l), zero_mul]) fun h => by rw [t g h, mul_zero]
  · exact fun j h => h.lt_or_gt.elim (fun h => by rw [t g h, zero_mul]) fun h => by rw [a j h (l.trans h), mul_zero]

theorem diag_mul {x y : Mat n R} (a : x.BlockTriangular id) (b : y.BlockTriangular id) (i) : (x * y) i i = x i i * y i i :=
  Fintype.sum_eq_single i fun _ h => h.lt_or_gt.elim (fun h => mul_eq_zero_of_left (a h) _) fun h => mul_eq_zero_of_right _ (b h)

theorem toMat_chart (t : Fin n → R) (l : Empty → R) (η : Fin (n + 1) → R) (y) :
    toMat t (1 + ∑ i, η i • (scaledMul 0 t l (y - 1))^[i] 1) = 1 + ∑ i, η i • (toMat t y - 1) ^ i.1 := by
  have k (y) : toMat t y = Ot.mat t (ScaledMatrixAlgebra.toTwistedAlgebra isAssociativeExponents_zero t l (ScaledMatrixAlgebra.of _ _ _ y)) := by rw [ScaledMatrixAlgebra.toOt_of_eq_of_scale, Ot.mat_of]; congr; ext; simp [scale]
  simp only [k, map_add, map_sum, map_smul, ScaledMatrixAlgebra.of_iterate, map_sub, ScaledMatrixAlgebra.of_one, map_one, map_pow]

structure Unit' (t : Fin n → R) (l : Empty → R) : Prop where
  unit : ∀ j, IsUnit (t j)

namespace Unit'
section
variable {t : Fin n → R} {l : Empty → R} (u : Unit' t l) {x y z : Mat n R}

def μ : Mat n R ≃ₗ[R] Mat n R := .piCongrRight fun i => .piCongrRight fun k =>
  .smulOfUnit (IsUnit.unit (a := wt t i k) (IsUnit.prod_univ_iff.2 fun j => by split_ifs; exacts [u.1 j, isUnit_one]))
theorem μ_eq : u.μ y = toMat t y := rfl
@[simp] theorem μ_one : u.μ 1 = 1 := toMat_one ..
@[simp] theorem μ_mul : u.μ (scaledMul 0 t l x y) = u.μ x * u.μ y := by simp only [μ_eq, dmul_zero_exp_eq_omul, toMat_orderMul]
theorem μ_up (h : y.BlockTriangular id) : u.μ y = y := by
  ext i k
  rw [μ_eq, toMat_apply]
  by_cases l : k < i
  · simp [h l]
  · rw [wt, Finset.prod_eq_one fun j _ => if_neg (by omega), one_mul]
theorem det (h : IsScaledMulUnit 0 t l y) : IsUnit (u.μ y).det := h.elim fun z e => isUnit_det_of_right_inverse (B := u.μ z) (by rw [← μ_mul, e, μ_one])

def τ : Module.End R (Mat n R) := u.μ.conj (transposeLinearEquiv _ _ R R).toLinearMap
@[simp] theorem τ_μ : u.τ (u.μ y) = u.μ yᵀ := by simp [τ]
@[simp] theorem τ_τ : ∀ y, u.τ (u.τ y) = y := u.μ.surjective.forall.2 (by simp)
theorem τ_mul : ∀ x y, u.τ (x * y) = u.τ y * u.τ x := u.μ.surjective.forall₂.2 fun _ _ => by simp only [← μ_mul, τ_μ, isAssociativeExponents_zero.transpose]

def ad (y : Mat n R) : Module.End R (Mat n R) := .mulLeftRight R (u.μ y, (u.μ y)⁻¹)
theorem ad_eq : u.ad y x = u.μ y * x * (u.μ y)⁻¹ := rfl
@[simp] theorem ad_one : u.ad 1 x = x := by simp [ad_eq]
theorem ad_mul : u.ad (scaledMul 0 t l y z) x = u.ad y (u.ad z x) := by simp [ad_eq, Matrix.mul_inv_rev, mul_assoc]
theorem ad_μ (h : IsScaledMulUnit 0 t l y) (x) : u.ad y x * u.μ y = u.μ y * x := nonsing_inv_mul_cancel_right _ _ (u.det h)
theorem ad_τ (h : IsScaledMulUnit 0 t l y) : u.ad yᵀ (u.τ (u.ad y x)) = u.τ x := by
  rw [ad_eq, ← τ_μ, ← τ_mul, u.ad_μ h, τ_mul, τ_μ, mul_nonsing_inv_cancel_right _ _ (u.det (isAssociativeExponents_zero.unit_transpose h))]
def adE (h : IsScaledMulUnit 0 t l y) : Mat n R ≃ₗ[R] Mat n R := .ofBijective (u.ad y) (h.elim fun z e =>
  Function.bijective_iff_has_inverse.2 ⟨u.ad z, fun _ => by rw [← ad_mul, isAssociativeExponents_zero.comm e, ad_one], fun _ => by rw [← ad_mul, e, ad_one]⟩)

variable {p : ℕ} [Fact p.Prime] (D : Setting p) (g : 𝔾 p)
def sg : Module.End R (Mat n R) := if g ∈ D.E.E then 1 else -u.τ
theorem twistedAction_mul₅ (h) : u.sg D (g * h) x = u.sg D g (u.sg D h x) := by
  have e : g * h ∈ D.E.E ↔ (g ∈ D.E.E ↔ h ∈ D.E.E) := Subgroup.mul_mem_iff_of_index_two D.E.index_eq
  by_cases a : g ∈ D.E.E <;> by_cases b : h ∈ D.E.E <;> simp [sg, a, b, e]
theorem sg_ad_eq_ad_star_sg (h : IsScaledMulUnit 0 t l y) : u.sg D g (u.ad y x) = u.ad (LocalAtP.star D 0 t l g y) (u.sg D g x) := by
  by_cases a : g ∈ D.E.E
  · simp [sg, a, star_of_mem]
  · simp only [sg, if_neg a, LinearMap.neg_apply, map_neg]
    rw [← u.ad_τ (x := x) h, ← ad_mul, isAssociativeExponents_zero.comm (isAssociativeExponents_zero.mul_star a h), ad_one]
end

variable {t : Fin n → κ} {l : Empty → κ} (u : Unit' t l) {x x' y z : Mat n κ} [Algebra κ R] (e : R)

include u in
variable (R) in
theorem up : Unit' (algebraMap κ R ∘ t) (algebraMap κ R ∘ l) := ⟨fun j => (u.1 j).map _⟩

def jet (y x : Mat n κ) : Mat n R := y.map (algebraMap κ R) + e • (u.μ.symm (x * u.μ y)).map (algebraMap κ R)
@[simp] theorem jet_one : u.jet e 1 0 = 1 := by simp [jet]
theorem jet_up (a : y.BlockTriangular id) (b : x.BlockTriangular id) (i k) : u.jet e y x i k = algebraMap κ R (y i k) + e * algebraMap κ R ((x * y) i k) := by
  rw [jet, u.μ_up a, u.μ.symm_apply_eq.2 (u.μ_up (b.mul a)).symm]; rfl
theorem jet_trace : ((u.up R).μ (u.jet e y x)).trace = algebraMap κ R (u.μ y).trace + e * algebraMap κ R (x * u.μ y).trace := by
  have (y : Mat n κ) : (u.up R).μ (y.map (algebraMap κ R)) = (u.μ y).map (algebraMap κ R) := by simp only [μ_eq, map_toMat]
  simp only [jet, map_add, map_smul, this, trace_add, trace_smul, ← AddMonoidHom.map_trace, u.μ.apply_symm_apply, smul_eq_mul]

variable {e} (sq : e * e = 0)
include sq
theorem jet_mul (h : IsScaledMulUnit 0 t l y) : scaledMul 0 (algebraMap κ R ∘ t) (algebraMap κ R ∘ l) (u.jet e y x) (u.jet e z x') = u.jet e (scaledMul 0 t l y z) (x + u.ad y x') := by
  have : u.μ.symm ((x + u.ad y x') * u.μ (scaledMul 0 t l y z)) = scaledMul 0 t l (u.μ.symm (x * u.μ y)) z + scaledMul 0 t l y (u.μ.symm (x' * u.μ z)) :=
    u.μ.injective (by simp [add_mul, ← mul_assoc, u.ad_μ h])
  simp only [jet, this, dmul_add_right, dmul_add_left, dmul_smul_left, dmul_smul_right, Matrix.map_add _ (map_add (algebraMap κ R)), map_scaledMul, smul_add, smul_smul, sq, zero_smul]
  abel

theorem jet_unit (h : IsScaledMulUnit 0 t l y) : IsScaledMulUnit 0 (algebraMap κ R ∘ t) (algebraMap κ R ∘ l) (u.jet e y x) := by
  obtain ⟨x', k : u.ad y x' = _⟩ := (u.adE h).surjective (-x)
  exact h.elim fun z i => ⟨u.jet e z x', by rw [u.jet_mul sq h, i, k, add_neg_cancel, jet_one]⟩

theorem jet_star {p : ℕ} [Fact p.Prime] {D : Setting p} {g} (h : IsScaledMulUnit 0 t l y) :
    LocalAtP.star D 0 (algebraMap κ R ∘ t) (algebraMap κ R ∘ l) g (u.jet e y x) = u.jet e (LocalAtP.star D 0 t l g y) (u.sg D g x) := by
  by_cases a : g ∈ D.E.E
  · simp [sg, a, star_of_mem]
  have : (u.μ.symm (x * u.μ y))ᵀ = u.μ.symm (u.μ yᵀ * u.τ x) := u.μ.injective (by rw [← τ_μ, u.μ.apply_symm_apply, τ_mul]; simp)
  have : (u.jet e y x)ᵀ = u.jet e yᵀ (u.ad yᵀ (u.τ x)) := by rw [jet, jet, u.ad_μ (isAssociativeExponents_zero.unit_transpose h), ← this]; rfl
  refine isAssociativeExponents_zero.star_eq a ?_
  rw [this, u.jet_mul sq (isAssociativeExponents_zero.unit_transpose h), isAssociativeExponents_zero.mul_star a h]
  simp [sg, a]

end Unit'
end ArtinAllFields.EF.ParallelLoci.ParallelWeights
