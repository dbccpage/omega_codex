import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TorusIdentityTheorem
open Filter Topology
namespace ArtinSoluble.L.Crys.Site.Loc
open Chars Laurent
variable {p : ℕ} [Fact p.Prime] {ι G C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] [NormedField C]
  [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [Fintype ι] {g : ι → G} {f : Chars G C → C} {r : ℝ} {χ₀ : Chars G C}
  (hg : IsFreeFamily p g) (r0 : 0 < r) (r1 : r < 1) (m₀ : χ₀ ∈ ball C .univ r)
include hg r0 r1 m₀

theorem exists_div (hf : Approx (ball C .univ r) f) (h : ∀ χ ∈ ball C .univ r, (∀ i, χ (g i) = χ₀ (g i)) → f χ = 0) :
    ∃ q : ι → Chars G C → C, (∀ i, Approx (ball C .univ r) (q i)) ∧ ∀ χ ∈ ball C .univ r, f χ = ∑ i, q i χ * ((χ (g i) : C) - χ₀ (g i)) := by
  classical
  obtain ⟨n, b, hb⟩ := exists_torusBasis_sum hg
  obtain ⟨a, lim, ha⟩ := (hb.approx_iff r0 r1).1 (hf.translate_ball r1 m₀)
  choose ρ hρ _ using fun χ : Chars G C => hb.existsUnique (Sum.elim 0 fun j => (χ (b j) : C) - 1) (by simp [norm_sub_one_lt χ])
  have one (m) : ∃ q : ι → Chars G C → C, (∀ i, Hol (q i)) ∧ (∀ i (r : ℝ), 0 ≤ r → ∀ χ ∈ ball C .univ r, ‖q i χ‖ * r ≤ r ^ ∑ j, m j) ∧
      ∀ χ, mon (Sum.elim g b) m χ - mon (Sum.elim g b) m (ρ χ) = ∑ i, ((χ (g i) : C) - 1) * q i χ := by
    by_cases! k : ∀ i, m (.inl i) = 0
    · exact ⟨fun _ _ => 0, fun _ => .const 0, fun _ r h _ _ => by simp [h], fun χ => by simp only [mon, hρ]; simp [k]⟩
    obtain ⟨i, hi⟩ := k
    obtain ⟨m, rfl⟩ : ∃ l : ι ⊕ Fin n → ℕ, m = l + Pi.single (Sum.inl i) 1 := ⟨m - Pi.single (Sum.inl i) 1, funext fun j => by
      by_cases e : j = .inl i <;> simp [e]; omega⟩
    have e (χ : Chars G C) (j) : mon (Sum.elim g b) (Pi.single j 1) χ = χ (Sum.elim g b j) - 1 := by simp [mon, Pi.single_apply]
    refine ⟨fun j χ => if j = i then mon (Sum.elim g b) m χ else 0, fun j => ?_, fun j r h χ k => ?_, fun χ => ?_⟩ <;> dsimp only
    · split_ifs; exacts [hol_mon _ _, .const 0]
    · split_ifs
      · simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single', pow_succ]
        gcongr; exact norm_mon_le _ m k
      · simp [h]
    · simp only [mon_add, e, hρ]; simp [mul_comm]
  choose q q1 q2 q3 using one
  have aff := affinoid_ball (G := G) (C := C) r1
  have key (i) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m in cofinite, ∀ χ ∈ ball C .univ r, ‖a m * q m i χ‖ ≤ ε :=
    (lim.eventually_le_const (mul_pos hε r0)).mono fun m h χ hχ => le_of_mul_le_mul_right (le_trans (by
      rw [norm_mul, mul_assoc]; gcongr; exact q2 m i _ r0.le χ hχ) h) r0
  refine ⟨_, fun i => (Approx.const (χ₀ (g i) : C)⁻¹).mul aff ((UnifLim.tsum (fun m => ((Hol.const (a m)).mul (q1 m i) _ aff).unif) (key i)).approx.translate_ball
    r1 (inv_mem_ball r1 m₀)), (mul_left_surjective χ₀).forall.2 fun χ m => ?_⟩
  replace m : χ ∈ ball C .univ r := by simpa using div_mem_ball r1 m m₀
  have m' : ρ χ ∈ ball C .univ r := (hb.mem_ball r0.le).2 fun i => by rw [hρ]; cases i; exacts [by simp [r0.le], m _ trivial]
  have := ((ha χ m).sub (ha _ m')).unique ((hasSum_sum (s := .univ) fun i _ => (summable fun ε hε =>
    (key i ε hε).mono fun _ h => h χ m).hasSum.mul_left ((χ (g i) : C) - 1)).congr_fun fun m => by
      simp only [← mul_sub, q3, Finset.mul_sum, mul_left_comm])
  rw [h _ (mul_mem_ball r1 m₀ m') fun i => by simpa [sub_eq_zero] using hρ χ (.inl i), sub_zero] at this
  refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
  simp only [inv_mul_cancel_left, mul_apply, Units.val_mul]
  field_simp

theorem exists_path (l : ι) : ∃ η : C → Chars G C, (∀ᶠ z in 𝓝[≠] 0, z ≠ 0 ∧ χ₀ * η z ∈ ball C .univ r ∧ η z ∈ ball C .univ ‖z‖ ∧
    (η z (g l) : C) = 1 + z ∧ ∀ k ≠ l, η z (g k) = 1) ∧
    ∀ f : Chars G C → C, Approx (ball C .univ r) f → Tendsto (fun z => f (χ₀ * η z)) (𝓝[≠] 0) (𝓝 (f χ₀)) := by
  classical
  have le (z : C) (k : ι) : ‖(1 + if k = l then z else 0) - 1‖ ≤ ‖z‖ := by split_ifs <;> simp
  choose! η e m using fun (z : C) (h : ‖z‖ < 1) => exists_of_free hg _ fun k => (le z k).trans_lt h
  have ev {ε : ℝ} (h : 0 < ε) : ∀ᶠ z : C in 𝓝[≠] 0, ‖z‖ < ε := nhdsWithin_le_nhds (tendsto_norm_zero.eventually_lt_const h)
  have t (ε : ℝ) (h : 0 < ε) : ∀ᶠ z in 𝓝[≠] 0, η z ∈ ball C .univ ε := ((ev one_pos).and (ev h)).mono fun z l => m z l.1 ε h.le fun k => (le z k).trans l.2.le
  refine ⟨η, ?_, fun f h => by simpa only [mul_one, Function.comp_def] using ((h.translate_ball r1 m₀).tendsto_tiny r0).comp (tiny_basis.tendsto_right_iff.2 t)⟩
  filter_upwards [self_mem_nhdsWithin, ev one_pos, t r r0] with z z0 z1 h
  exact ⟨z0, mul_mem_ball r1 m₀ h, m z z1 _ (norm_nonneg z) (le z), by simp [e z z1], fun k h => Units.ext (by rw [e z z1]; simp [h])⟩

theorem exists_div_of_ne (hf : Approx (ball C .univ r) f) {s : Finset ι} {l} (hl : l ∉ s)
    (h : ∀ χ ∈ ball C .univ r, (∀ i ∈ s, χ (g i) = χ₀ (g i)) → (χ (g l) : C) ≠ χ₀ (g l) → f χ = 0) :
    ∃ q : ι → Chars G C → C, (∀ i, Approx (ball C .univ r) (q i)) ∧ ∀ χ ∈ ball C .univ r, f χ = ∑ i ∈ s, q i χ * ((χ (g i) : C) - χ₀ (g i)) := by
  classical
  have := Module.punctured_nhds_neBot ℚ_[p] C 0
  obtain ⟨q, a, e⟩ := exists_div (p := p) (g := fun i : s => g i) (fun i => (hg i).imp fun _ h => ⟨h.1, fun j n => h.2 j (Subtype.coe_injective.ne n)⟩) r0 r1 m₀ hf
    fun χ m e => (ne_or_eq _ _).elim (h χ m fun i hi => e ⟨i, hi⟩) fun k => by
      obtain ⟨η, ev, t⟩ := exists_path hg r0 r1 m l
      exact tendsto_nhds_unique_of_eventuallyEq (t f hf) tendsto_const_nhds (ev.mono fun z ⟨z0, m, _, a, b⟩ =>
        h _ m (fun i hi => by simp [b i (ne_of_mem_of_not_mem hi hl), e ⟨i, hi⟩]) (by simp [a, k, z0]))
  exact ⟨fun i => if h : i ∈ s then q ⟨i, h⟩ else f, fun i => by dsimp only; split_ifs; exacts [a _, hf], fun χ m => by rw [e χ m, ← s.sum_coe_sort]; simp⟩

end ArtinSoluble.L.Crys.Site.Loc
