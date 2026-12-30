import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.CharacterScaling

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace PowerAutCommutator

open NrLE CharacterScalingUnderAut

theorem commutator_mem_autFiltration_one {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {l : ℕ} [Fact l.Prime] {ι : Type} [DecidableEq ι] {x : ι → G} {i0 : ι}
    {ch : ι → G →* Multiplicative ℤ_[l]} (hG : Gen x) (hA : IsDualCharacterFamily₂ l x ch) (hAb : AbelianizationIndependence x)
    (hne : ∃ i, i ≠ i0) {H : Type} [Group H] (r' : H → G ≃ₜ* G)
    (hmul : ∀ h h' y, r' (h * h') y = r' h (r' h' y)) (h1 : ∀ y, r' 1 y = y)
    (hZ : ∀ h i, ∃ f : G, (ZpowersClosure x i).map (r' h).toMulEquiv.toMonoidHom = MulAut.conj f • ZpowersClosure x i)
    (h0 : H) (q0 : ℕ) (hq : 1 ≤ q0) (hx0 : ∀ i, ∃ g : G, r' h0 (x i) = g * x i ^ q0 * g⁻¹)
    (h : H) : ExistsConjugatorAtDepth x i0 1 (r' (h0 * h * h0⁻¹ * h⁻¹)) := by
  have ha : ∀ k m, ∃ f : G, ∃ z ∈ ZpowersClosure x m, r' k (x m) = f * z * f⁻¹ := fun k m => by
    obtain ⟨f, hf⟩ := hZ k m
    obtain ⟨z, hz, e⟩ := exists_map_generator_eq_conj _ hf
    exact ⟨f, z, hz, e⟩
  let L : H → ι → ℤ_[l] := fun k i => Multiplicative.toAdd (ch i (r' k (x i)))
  have hL : ∀ k k' i, L (k * k') i = L k i * L k' i := by
    intro k k' i
    show Multiplicative.toAdd (ch i (r' (k * k') (x i))) = _
    rw [hmul]; exact character_map_eq_mul hG hA (r' k) (ha k) i _
  have hL1 : ∀ i, L 1 i = 1 := by intro i; simp [L, h1, hA.2.1]
  have hL0 : ∀ i, L h0 i = q0 := by
    intro i
    obtain ⟨g, hg⟩ := hx0 i
    simp only [L, hg, map_mul, map_inv, map_pow, hA.2.1 i i, ↓reduceIte, toAdd_mul, toAdd_inv,
      toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]
    all_goals ring
  set c := h0 * h * h0⁻¹ * h⁻¹ with hcdef
  have hc : ∀ i, L c i = 1 := by
    intro i
    have e : c * (h * h0) = h0 * h := by rw [hcdef]; group
    have h2 := hL c (h * h0) i
    rw [e, hL h0 h, hL h h0] at h2
    have hh : L h i * L h⁻¹ i = 1 := by rw [← hL, mul_inv_cancel, hL1]
    have hq0 : (q0 : ℤ_[l]) ≠ 0 := by exact_mod_cast (show q0 ≠ 0 by omega)
    have hne0 : L h i * L h0 i ≠ 0 :=
      mul_ne_zero (left_ne_zero_of_mul_eq_one hh) (by rw [hL0]; exact hq0)
    exact mul_right_cancel₀ hne0 (by rw [one_mul]; linear_combination -h2)
  choose f z hz e using ha c
  have hzx : ∀ i, z i = x i := by
    intro i
    have hcz : ch i (f i * z i * (f i)⁻¹) = ch i (z i) := by
      rw [map_mul, map_mul, map_inv, mul_comm (ch i (f i)) _, mul_assoc, mul_inv_cancel, mul_one]
    have hchz : ch i (z i) = ch i (x i) := by
      apply Multiplicative.toAdd.injective
      have := hc i
      simp only [L, e i, hcz] at this
      rw [this, hA.2.1 i i, if_pos rfl, toAdd_ofAdd]
    have hmem : z i * (x i)⁻¹ ∈ ClosedLowerCentralTerm G 2 := by
      refine (hA.2.2 _).mpr (fun k => ?_)
      by_cases hk : k = i
      · subst hk; rw [map_mul, map_inv, hchz, mul_inv_cancel]
      · rw [map_mul, map_inv, dualCharacter_eq_one_of_mem_zpowersClosure_ne hA hk (hz i), hA.2.1 k i, if_neg hk]; simp
    obtain ⟨m, hm⟩ : ∃ m, m ≠ i := by
      obtain ⟨i1, hi1⟩ := hne
      by_cases hi : i = i0
      · subst hi; exact ⟨i1, hi1⟩
      · exact ⟨i0, Ne.symm hi⟩
    have := hAb i m (Ne.symm hm) (z i * (x i)⁻¹)
      ((ZpowersClosure x i).mul_mem (hz i) ((ZpowersClosure x i).inv_mem
        (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))))
      1 (ZpowersClosure x m).one_mem (by rw [mul_one]; exact hmem)
    exact mul_inv_eq_one.mp this
  exact ⟨f, fun i => by rw [e i, hzx i], fun i => mem_closedLowerCentralSeries_one _⟩

end PowerAutCommutator
end G
end PadicSections
