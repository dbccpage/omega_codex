import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.Defs

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology

namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem rm_apply₂ (v : V) (g : SL(2, ℤ)) (k : Fin 2) :
    rm v g k = v 0 * (g.1 0 k : ℝ) + v 1 * (g.1 1 k : ℝ) := by
  simp [rm, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem ep_not_pole (k : Fin 3) : ¬ Pole (ep k) := by
  intro h
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 1
  fin_cases k
  · have : ((-1 : ℤ) : ℝ) = ((2 * b : ℤ) : ℝ) := by rw [← hb]; simp [ep]
    have := Int.cast_injective this
    omega
  · have : ((1 : ℤ) : ℝ) = ((2 * a : ℤ) : ℝ) := by rw [← ha]; simp [ep]
    have := Int.cast_injective this
    omega
  · have : ((1 : ℤ) : ℝ) = ((2 * a : ℤ) : ℝ) := by rw [← ha]; simp [ep]
    have := Int.cast_injective this
    omega

private theorem not_pole_of_not_lat_one {v : V} (h : ¬ Lat 1 v) : ¬ Pole v := by
  intro p
  obtain ⟨a, ha⟩ := p 0
  obtain ⟨b, hb⟩ := p 1
  simp at ha hb
  refine h (Fin.forall_fin_two.2 ⟨⟨2 * a, ?_⟩, ⟨2 * b + 1, ?_⟩⟩) <;> push_cast <;> linarith

private theorem not_pole_of_lat_two_sub {a b : V} (h : Lat 2 (a - b)) (hb : ¬ Pole b) : ¬ Pole a := by
  intro p
  refine hb fun k => ?_
  obtain ⟨m, hm⟩ := h k
  obtain ⟨n, hn⟩ := p k
  refine ⟨n - m, ?_⟩
  rw [Pi.sub_apply] at hm hn ⊢
  push_cast at hm hn ⊢
  linarith

private theorem lat_int {g : SL(2, ℤ)} (hg : G2 g) {v : V} (hv : Lat 1 v) : Lat 2 (rm v g - v) := by
  obtain ⟨a, ha⟩ := hg 0 0
  obtain ⟨b, hb⟩ := hg 0 1
  obtain ⟨c, hc⟩ := hg 1 0
  obtain ⟨d, hd⟩ := hg 1 1
  obtain ⟨m, hm⟩ := hv 0
  obtain ⟨n, hn⟩ := hv 1
  simp at ha hb hc hd
  have ha' : g.1 0 0 = 2 * a + 1 := by linarith
  have hd' : g.1 1 1 = 2 * d + 1 := by linarith
  refine Fin.forall_fin_two.2 ⟨⟨m * a + n * c, ?_⟩, ⟨m * b + n * d, ?_⟩⟩
  · rw [Pi.sub_apply, rm_apply₂, hm, hn, ha', hc]; push_cast; ring
  · rw [Pi.sub_apply, rm_apply₂, hm, hn, hd', hb]; push_cast; ring

private theorem Lat_one_ep (k : Fin 3) : Lat 1 (ep k) := by
  intro i
  fin_cases k <;> fin_cases i <;> first | (refine ⟨0, ?_⟩; simp [ep]; done) | (refine ⟨1, ?_⟩; simp [ep]; done)

private theorem not_Lat_one_rm {v : V} (h : ¬ Lat 1 v) (g : SL(2, ℤ)) : ¬ Lat 1 (rm v g) := by
  intro p
  obtain ⟨m, hm⟩ := p 0
  obtain ⟨n, hn⟩ := p 1
  rw [rm_apply₂] at hm hn
  have hd := g.2
  rw [Matrix.det_fin_two] at hd
  have hd' : (g.1 0 0 : ℝ) * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by exact_mod_cast hd
  push_cast at hm hn
  refine h (Fin.forall_fin_two.2 ⟨⟨g.1 1 1 * m - g.1 1 0 * n, ?_⟩, ⟨g.1 0 0 * n - g.1 0 1 * m, ?_⟩⟩)
  · push_cast
    linear_combination (g.1 1 1 : ℝ) * hm - (g.1 1 0 : ℝ) * hn - v 0 * hd'
  · push_cast
    linear_combination (g.1 0 0 : ℝ) * hn - (g.1 0 1 : ℝ) * hm - v 1 * hd'

private theorem lat_iff (y r : V) : (Lat 2 (y - r) ∨ Lat 2 (y + r)) ↔
    ∃ (s : ℤˣ) (t : Fin 2 → ℤ), y = ((s : ℤ) : ℝ) • r + fun k => ((2 * t k : ℤ) : ℝ) := by
  constructor
  · rintro (h | h) <;> choose t ht using h
    · exact ⟨1, t, funext fun k => by rw [Pi.add_apply, ← ht k]; simp⟩
    · exact ⟨-1, t, funext fun k => by rw [Pi.add_apply, ← ht k]; simp⟩
  · rintro ⟨s, t, rfl⟩
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact .inl fun k => ⟨t k, by simp⟩
    · exact .inr fun k => ⟨t k, by simp⟩

private theorem eqv' {W : ℍ → V → ℂ} (hA : PillowcaseCoordinate W) {g : SL(2, ℤ)} (hg : G2 g) (τ : ℍ) :
    ∃ j : ℂ, j ≠ 0 ∧ (∀ k, W (g • τ) (ep k) = j * W τ (ep k)) ∧
      ∀ v, ¬ Lat 1 v → W (g • τ) v = j * W τ (rm v g) := by
  obtain ⟨j, hj, h⟩ := hA.eqv g τ hg
  refine ⟨j, hj, fun k => ?_, fun v hv => h v (not_pole_of_not_lat_one hv)⟩
  have hl := lat_int hg (Lat_one_ep k)
  rw [h _ (ep_not_pole k), (hA.eq_iff τ _ _ (not_pole_of_lat_two_sub hl (ep_not_pole k)) (ep_not_pole k)).2 (.inl hl)]

theorem rc_fib (W : ℍ → V → ℂ) (hA : PillowcaseCoordinate W) (hB : PillowcaseLambda W) (K : Type) [Finite K] (x y : X K) :
    PillowcaseConfigurationMap W hA K x = PillowcaseConfigurationMap W hA K y ↔ ∃ g s t, IsDeckRelated x y g s t := by
  have key : PillowcaseConfigurationMap W hA K x = PillowcaseConfigurationMap W hA K y ↔
      ∃ c d : ℂ, c ≠ 0 ∧ ∀ i, tup W x i = c * tup W y i + d :=
    eq_comm.trans (Quotient.eq (r := affineSetoid (Fin 3 ⊕ K)) (x := ⟨tup W y, tup_injective W hA y⟩)
      (y := ⟨tup W x, tup_injective W hA x⟩))
  have hi : ∀ g i, W y.1.1 (y.1.2 i) = W y.1.1 (rm (x.1.2 i) g) ↔ _ := fun g i =>
    (hA.eq_iff y.1.1 _ _ (not_pole_of_not_lat_one (y.2.1 i)) (not_pole_of_not_lat_one (not_Lat_one_rm (x.2.1 i) g))).trans (lat_iff _ _)
  rw [key]
  constructor
  · rintro ⟨c, d, hc, h⟩
    have he : ∀ k, W x.1.1 (ep k) = c * W y.1.1 (ep k) + d := fun k => h (.inl k)
    have hp : ∀ i, W x.1.1 (x.1.2 i) = c * W y.1.1 (y.1.2 i) + d := fun i => h (.inr i)
    have hne : W y.1.1 (ep 1) - W y.1.1 (ep 0) ≠ 0 := fun e =>
      absurd (tup_injective W hA y (a₁ := .inl 1) (a₂ := .inl 0) (sub_eq_zero.1 e)) (by simp)
    have hl : lam W y.1.1 = lam W x.1.1 := by
      unfold lam
      rw [he, he, he, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← mul_sub, ← mul_sub,
        mul_div_mul_left _ _ hc]
    obtain ⟨g, hg, hτ⟩ := hB.lam_inj _ _ hl
    obtain ⟨j, hj, e1, e2⟩ := eqv' hA hg y.1.1
    rw [← hτ] at e1 e2
    have hcj : c = j := mul_right_cancel₀ hne (by
      linear_combination e1 1 - e1 0 - he 1 + he 0)
    subst hcj
    have hd : d = 0 := by linear_combination e1 0 - he 0
    have : ∀ i, W y.1.1 (y.1.2 i) = W y.1.1 (rm (x.1.2 i) g) := fun i =>
      mul_left_cancel₀ hc (by linear_combination e2 _ (x.2.1 i) - hp i - hd)
    choose s t hst using fun i => (hi g i).1 (this i)
    exact ⟨g, s, t, hg, hτ, hst⟩
  · rintro ⟨g, s, t, hg, hτ, h⟩
    obtain ⟨j, hj, e1, e2⟩ := eqv' hA hg y.1.1
    rw [← hτ] at e1 e2
    refine ⟨j, 0, hj, ?_⟩
    rintro (k | i) <;> rw [add_zero]
    · exact e1 k
    · exact (e2 _ (x.2.1 i)).trans (congrArg _ ((hi g i).2 ⟨s i, t i, h i⟩).symm)

end PadicSections.GrothendieckTeichmullerTheory.R
