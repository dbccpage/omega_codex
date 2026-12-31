import Mathlib
set_option autoImplicit false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.GaloisOperatorSign

variable {L V Y : Type*} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V] [AddCommGroup Y] [Module L Y]
  (ρ : Module.End L V →ₐ[L] Module.End L Y)

theorem kill_of {ι : Type*} (A : ι → Module.End L V) {y : Y} (hy : ∀ k, ρ (A k) y = 0) (C : Module.End L V)
    (hC : ∀ v, (∀ k, A k v = 0) → C v = 0) : ρ C y = 0 := by
  classical
  let J : Submodule L (Module.End L V) := LinearMap.ker ((LinearMap.applyₗ y).comp ρ.toLinearMap)
  have hJ : ∀ X, X ∈ J ↔ ρ X y = 0 := fun X => Iff.rfl
  let b := Module.finBasis L J
  let Φ : V →ₗ[L] Fin (Module.finrank L J) → V := LinearMap.pi fun i => (b i : Module.End L V)
  have hker : LinearMap.ker Φ ≤ LinearMap.ker C := by
    intro v hv
    refine LinearMap.mem_ker.2 (hC v fun k => ?_)
    have hv' : ∀ i, (b i : Module.End L V) v = 0 := fun i => congrFun (LinearMap.mem_ker.1 hv) i
    have h := congrArg (fun X : J => (X : Module.End L V) v) (b.sum_repr ⟨A k, (hJ _).2 (hy k)⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.sum_apply, LinearMap.smul_apply, hv',
      smul_zero, Finset.sum_const_zero] at h
    exact h.symm
  obtain ⟨X, hX⟩ := LinearMap.exists_extend (((LinearMap.ker Φ).liftQ C hker).comp Φ.quotKerEquivRange.symm.toLinearMap)
  have hXC : C = ∑ i, (X.comp (LinearMap.single L (fun _ => V) i)) * (b i : Module.End L V) := by
    refine LinearMap.ext fun v => ?_
    have h1 : X (Φ v) = C v := by
      have := LinearMap.congr_fun hX ⟨Φ v, LinearMap.mem_range_self Φ v⟩
      have e : Φ.quotKerEquivRange.symm ⟨Φ v, LinearMap.mem_range_self Φ v⟩ = Submodule.Quotient.mk v :=
        Φ.quotKerEquivRange.symm_apply_eq.2 (Subtype.ext rfl)
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at this
      simpa [e] using this
    rw [← h1]
    conv_lhs => rw [← Finset.univ_sum_single (Φ v), map_sum]
    simp [Φ]
  rw [hXC, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_mul, Module.End.mul_apply, (hJ _).1 (b i).2, map_zero]

theorem fix_of {ι : Type*} (A : ι → Module.End L V) {y : Y} (hy : ∀ k, ρ (A k) y = 0) (R : Module.End L V)
    (hR : ∀ v, (∀ k, A k v = 0) → R v = v) : ρ R y = y := by
  have h := kill_of ρ A hy (1 - R) fun v hv => by simp [hR v hv]
  rw [map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h
  exact h.symm

theorem uniform (P : L[X] → Prop) (h1 : ∃ p, P p) (hd : ∀ p q, P p → P q → ∃ r, P r ∧ p ∣ r ∧ q ∣ r)
    (T R : Module.End L V) (h : ∀ v, ∃ p, P p ∧ aeval T p (R v) = 0) : ∃ p, P p ∧ aeval T p * R = 0 := by
  classical
  let b := Module.finBasis L V
  choose p hp hp0 using fun i => h (b i)
  have key : ∀ s : Finset (Fin (Module.finrank L V)), ∃ r, P r ∧ ∀ i ∈ s, p i ∣ r := by
    intro s
    induction s using Finset.induction_on with
    | empty => obtain ⟨r, hr⟩ := h1; exact ⟨r, hr, by simp⟩
    | insert a s ha ih =>
      obtain ⟨r, hr, hi⟩ := ih
      obtain ⟨q, hq, hra, hrr⟩ := hd _ _ (hp a) hr
      refine ⟨q, hq, fun i hi' => ?_⟩
      rcases Finset.mem_insert.1 hi' with rfl | hi'
      exacts [hra, (hi i hi').trans hrr]
  obtain ⟨r, hr, hi⟩ := key Finset.univ
  refine ⟨r, hr, b.ext fun i => ?_⟩
  obtain ⟨g, hg⟩ := hi i (Finset.mem_univ i)
  rw [hg, mul_comm, map_mul, Module.End.mul_apply, Module.End.mul_apply, hp0, map_zero, LinearMap.zero_apply]

theorem aeval_map (ρ : Module.End L V →ₐ[L] Module.End L Y) (T : Module.End L V) (p : L[X]) : aeval (ρ T) p = ρ (aeval T p) := aeval_algHom_apply ρ T p

end ArtinGaloisProofs.GaloisOperatorSign
