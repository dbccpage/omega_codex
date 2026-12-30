import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Wedge

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open Matrix
noncomputable section
variable {L : Type} {h R : ℕ}

theorem exists_eq_smul_of_mul_comm_entries [Field L] {ι : Type} {x y : ι → L} (hy : y ≠ 0) (hxy : ∀ i j, x i * y j = x j * y i) :
    ∃ c : L, x = c • y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  have hj' : y j ≠ 0 := hj
  refine ⟨x j / y j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj']
  exact hxy i j

theorem koszul_sum_mul_minor_eq_zero [Field L] {E' : Fin R → Fin R → L} {a o w d : Fin R → L}
    (h1 : ∀ x b c, E' x b * a c + E' b c * a x + E' c x * a b + ((w x * a b - w b * a x) * o c +
      (w b * a c - w c * a b) * o x + (w c * a x - w x * a c) * o b) = 0)
    (h2 : ∀ b, ∑ x, E' x b * d x = 0) (h3 : ∀ b, ∑ x, E' b x * d x = 0) (ha : ∑ x, a x * d x = 0)
    (ho : ∑ x, o x * d x = 0) (b c : Fin R) : (∑ x, w x * d x) * (a b * o c - a c * o b) = 0 := by
  have h4 : ∑ x, (E' x b * a c + E' b c * a x + E' c x * a b + ((w x * a b - w b * a x) * o c +
      (w b * a c - w c * a b) * o x + (w c * a x - w x * a c) * o b)) * d x = 0 := by simp [h1]
  have h5 : ∑ x, (E' x b * a c + E' b c * a x + E' c x * a b + ((w x * a b - w b * a x) * o c +
      (w b * a c - w c * a b) * o x + (w c * a x - w x * a c) * o b)) * d x =
      (∑ x, E' x b * d x) * a c + (∑ x, E' c x * d x) * a b + (∑ x, a x * d x) * (E' b c - w b * o c + w c * o b) +
      (∑ x, o x * d x) * (w b * a c - w c * a b) + (∑ x, w x * d x) * (a b * o c - a c * o b) := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h5, h2, h3, ha, ho] at h4
  simpa using h4

theorem bilinear_sum_eq_zero_of_entries_zero [Field L] {F : Fin h → Fin h → L} (hF : ∀ i j, F i j = 0) (s t : Fin h → L) :
    ∑ i, ∑ j, s i * t j * F i j = 0 := by simp [hF]

theorem exists_proportional_of_koszul_relations [Field L] [CharZero L] {om Δ : Fin h → Fin R → L} (hom : LinearIndependent L om)
    (halt : ∀ i j, ∑ r, (Δ i r * om j r + Δ j r * om i r) = 0) {θ : Fin h → L} {a : Fin R → L} (ha0 : a ≠ 0)
    (ha : ∀ r, a r = ∑ i, θ i * om i r) {E : Fin h → Fin R → Fin R → L} {w : Fin R → L}
    (h1 : ∀ i j x b c, E i x b * om j c + E i b c * om j x + E i c x * om j b +
      (E j x b * om i c + E j b c * om i x + E j c x * om i b) = 0)
    (h2 : ∀ i j b, ∑ x, (E i x b * Δ j x + E j x b * Δ i x) = 0)
    (h3 : ∀ i j b, ∑ x, (E i b x * Δ j x + E j b x * Δ i x) = 0)
    (h4 : ∀ x b, w x * a b - w b * a x - ∑ i, θ i * E i x b = 0) :
    ∃ c : L, ∀ i, ∑ x, Δ i x * w x = c * ∑ x, Δ i x * a x := by
  classical
  have hs : ∀ (F G : Fin h → Fin R → L), (∀ i j, ∑ x, (F i x * G j x + F j x * G i x) = 0) → ∀ s : Fin h → L,
      ∑ x, (∑ i, s i * F i x) * ∑ i, s i * G i x = 0 := fun F G hFG s => by
    have e := bilinear_sum_eq_zero_of_entries_zero hFG s s
    have e1 : ∑ x, (∑ i, s i * F i x) * ∑ i, s i * G i x = ∑ i, ∑ j, ∑ x, s i * s j * (F i x * G j x) := by
      simp only [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    have e2 : ∑ i, ∑ j, ∑ x, s i * s j * (F j x * G i x) = ∑ i, ∑ j, ∑ x, s i * s j * (F i x * G j x) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib] at e
    rw [e2, ← e1, ← two_mul] at e
    exact (mul_eq_zero.1 e).resolve_left two_ne_zero
  have halt' : ∀ i j, ∑ r, (om i r * Δ j r + om j r * Δ i r) = 0 := fun i j => by
    rw [← halt i j]; exact Finset.sum_congr rfl fun r _ => by ring
  have h4' : ∀ x b, ∑ i, θ i * E i x b = w x * a b - w b * a x := fun x b => (sub_eq_zero.1 (h4 x b)).symm
  have h0 : ∑ x, w x * ∑ i, θ i * Δ i x = 0 := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 ha0
    have e1 := hs (fun i x => E i x b) Δ (fun i j => h2 i j b) θ
    have e2 := hs om Δ halt' θ
    simp only [h4', ← ha, sub_mul, Finset.sum_sub_distrib] at e1 e2
    have e3 : (∑ x, w x * ∑ i, θ i * Δ i x) * a b - w b * ∑ x, a x * ∑ i, θ i * Δ i x = 0 := by
      rw [← e1, Finset.sum_mul, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun x _ => by ring
    rw [e2, mul_zero, sub_zero] at e3
    exact (mul_eq_zero.1 e3).resolve_right hb
  have key : ∀ s : Fin h → L, ∑ x, a x * ∑ i, s i * Δ i x = 0 → ∑ x, w x * ∑ i, s i * Δ i x = 0 := fun s hsa => by
    by_contra hne
    have e := koszul_sum_mul_minor_eq_zero (E' := fun x b => ∑ i, s i * E i x b) (a := a) (o := fun r => ∑ i, s i * om i r) (w := w)
      (d := fun x => ∑ i, s i * Δ i x) (fun x b c => by
        rw [← bilinear_sum_eq_zero_of_entries_zero (fun i j => h1 i j x b c) s θ]
        simp only [← h4']
        simp only [ha, Finset.sum_mul_sum]
        rw [Finset.sum_comm (f := fun i j => θ i * E i x b * _), Finset.sum_comm (f := fun i j => θ i * E i b c * _),
          Finset.sum_comm (f := fun i j => θ i * E i c x * _)]
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
      (fun b => hs (fun i x => E i x b) Δ (fun i j => h2 i j b) s)
      (fun b => hs (fun i x => E i b x) Δ (fun i j => h3 i j b) s) hsa (hs om Δ halt' s)
    obtain ⟨c, hc⟩ := exists_eq_smul_of_mul_comm_entries (x := fun r => ∑ i, s i * om i r) ha0 fun b c => by
      have := (mul_eq_zero.1 (e b c)).resolve_left hne
      linear_combination -this
    have e2 := Fintype.linearIndependent_iff.1 hom (fun i => s i - c * θ i) (funext fun r => by
      have := congrFun hc r
      simp only [Pi.smul_apply, smul_eq_mul, ha, Finset.mul_sum] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, this, mul_assoc,
        sub_self, Pi.zero_apply])
    apply hne
    rw [← mul_zero c, ← h0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [sub_eq_zero.1 (e2 _), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have sw : ∀ (z : Fin R → L) (s : Fin h → L), ∑ x, z x * ∑ i, s i * Δ i x = ∑ i, s i * ∑ x, Δ i x * z x := fun z s => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  simp only [sw] at key
  by_cases hz : (fun i => ∑ x, Δ i x * a x) = 0
  · refine ⟨0, fun i => ?_⟩
    have := key (Pi.single i 1) (by simp [congrFun hz])
    simpa [Pi.single_apply] using this
  · obtain ⟨c, hc⟩ := exists_eq_smul_of_mul_comm_entries (x := fun i => ∑ x, Δ i x * w x) hz fun i j => by
      have := key (Pi.single i (∑ x, Δ j x * a x) - Pi.single j (∑ x, Δ i x * a x))
        (by simp [Pi.single_apply, sub_mul, Finset.sum_sub_distrib, mul_comm])
      simp only [Pi.sub_apply, Pi.single_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
      linear_combination this
    exact ⟨c, congrFun hc⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
