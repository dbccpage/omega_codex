import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem cl_fix_chi (σ τ : padicInertiaSubgroup p) (k : ℤ) : τ • cyclotomicCharPow p σ k = cyclotomicCharPow p σ k :=
  AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) τ _

theorem cl_smul_mul (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x * y) = σ • x * σ • y :=
  map_mul (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) x y

theorem cl_smul_add (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x + y) = σ • x + σ • y :=
  map_add (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) x y

theorem cl_smul_sum {ι : Type} (s : Finset ι) (σ : padicInertiaSubgroup p) (f : ι → ℂ_[p]) :
    σ • ∑ i ∈ s, f i = ∑ i ∈ s, σ • f i :=
  map_sum (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) f s

theorem cl_inv_smul_smul (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : σ⁻¹ • σ • x = x := inv_smul_smul σ x

theorem cl_smul_inv_smul (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : σ • σ⁻¹ • x = x := smul_inv_smul σ x

theorem cl_smul_alg (σ : padicInertiaSubgroup p) (q : ℚ_[p]) :
    σ • algebraMap ℚ_[p] ℂ_[p] q = algebraMap ℚ_[p] ℂ_[p] q :=
  AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGalois_smul_algebraMap (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) q

theorem cl_chi_zero (σ : padicInertiaSubgroup p) : cyclotomicCharPow p σ 0 = 1 := by
  simp [cyclotomicCharPow]

theorem weightVector_mono_subgroup {X : Type} {a : padicInertiaSubgroup p → X → X} {H H' : Subgroup (padicInertiaSubgroup p)} (hle : H' ≤ H)
    {k : ℤ} {f : X → ℂ_[p]} (hf : WtA p a H k f) : WtA p a H' k f :=
  fun σ hσ => hf σ (hle hσ)

theorem cl_wt_key {X : Type} (a : padicInertiaSubgroup p → X → X) {H : Subgroup (padicInertiaSubgroup p)} {m : ℕ}
    (x : Fin m → X → ℂ_[p]) (k : Fin m → ℤ) (hx : ∀ i, WtA p a H (k i) (x i))
    (hli : LinearIndependent ℂ_[p] x) (c : Fin m → ℂ_[p]) (hφ : WtA p a H 1 (∑ i, c i • x i))
    (σ : padicInertiaSubgroup p) (hσ : σ ∈ H) (j : Fin m) :
    (σ⁻¹ • c j) * cyclotomicCharPow p σ (k j) = cyclotomicCharPow p σ 1 * c j := by
  have hlin : ∑ j, ((σ⁻¹ • c j) * cyclotomicCharPow p σ (k j) - cyclotomicCharPow p σ 1 * c j) • x j = 0 := by
    funext y
    have h1 := hφ σ hσ y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    have hx' : ∀ j y, x j (a σ y) = cyclotomicCharPow p σ (k j) * (σ • x j y) := fun j => hx j σ hσ
    simp only [hx'] at h1
    have h2 : σ⁻¹ • ∑ j, c j * (cyclotomicCharPow p σ (k j) * (σ • x j y)) =
        σ⁻¹ • (cyclotomicCharPow p σ 1 * (σ • ∑ j, c j * x j y)) := by rw [h1]
    rw [cl_smul_mul, cl_fix_chi, cl_inv_smul_smul, cl_smul_sum] at h2
    simp only [cl_smul_mul, cl_fix_chi, cl_inv_smul_smul] at h2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    calc ∑ j, ((σ⁻¹ • c j) * cyclotomicCharPow p σ (k j) - cyclotomicCharPow p σ 1 * c j) * x j y
        = ∑ j, σ⁻¹ • c j * (cyclotomicCharPow p σ (k j) * x j y) -
            cyclotomicCharPow p σ 1 * ∑ j, c j * x j y := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h2, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hlin j)

theorem cl_wt_coef (hT : TateTwistNoInvariants p) (hp : p ≠ 2) {X : Type} (a : padicInertiaSubgroup p → X → X)
    {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {m : ℕ} (x : Fin m → X → ℂ_[p])
    (k : Fin m → ℤ) (hx : ∀ i, WtA p a H (k i) (x i))
    (hli : LinearIndependent ℂ_[p] x) (c : Fin m → ℂ_[p]) (hφ : WtA p a H 1 (∑ i, c i • x i))
    (i : Fin m) (hi : k i = 0) : c i = 0 := by
  refine hT hp H 1 (c i) hH one_ne_zero fun σ hσ => ?_
  have h := cl_wt_key p a x k hx hli c hφ σ hσ i
  rw [hi, cl_chi_zero, mul_one] at h
  have h2 : σ • (σ⁻¹ • c i) = σ • (cyclotomicCharPow p σ 1 * c i) := by rw [h]
  rw [cl_smul_inv_smul, cl_smul_mul, cl_fix_chi] at h2
  exact h2.symm

variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)}

theorem restrictedAction_eq_of_mem (ρ : H0 →* MulAut F) {V : Subgroup F} {σ : padicInertiaSubgroup p} (h0 : σ ∈ H0) (y : V)
    (hm : ρ ⟨σ, h0⟩ (y : F) ∈ V) : acW p ρ V σ y = ⟨ρ ⟨σ, h0⟩ (y : F), hm⟩ := by
  rw [acW, dif_pos ⟨h0, hm⟩]

theorem weightVector_of_eigenvector (ρ : H0 →* MulAut F) {V : Subgroup F} {H : Subgroup (padicInertiaSubgroup p)} (hH0 : H ≤ H0)
    (hK : actionPreservesSubgroup p ρ H V) {k : ℤ} {φ : V → ℂ_[p]} (hφ : isCyclotomicEigenHom p ρ V H k φ) :
    WtA p (acW p ρ V) H k φ := by
  intro σ hσ y
  have hm : ρ ⟨σ, hH0 hσ⟩ (y : F) ∈ V := (hK ⟨σ, hH0 hσ⟩ hσ y).2 y.2
  rw [restrictedAction_eq_of_mem p ρ (hH0 hσ) y hm]
  exact hφ.2 ⟨σ, hH0 hσ⟩ hσ y hm

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
