import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology Module ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {N : Subgroup Q} {z : Q} {f : Q → ℚ_[p]}
theorem mem_newForms_iff : f ∈ NewForms₂ p N z ↔ IsNewForm N z f := ⟨fun h => Submodule.span_induction (fun _ => id) ⟨continuousOn_const, by simp⟩
  (fun a b _ _ u v => ⟨u.1.add v.1, fun x m => by simp [u.2.1 x m, v.2.1 x m], fun x m y o => by simp only [Pi.add_apply, u.2.2.1 x m y o, v.2.2.1 x m y o]; ring, fun x => by simp [Finset.sum_add_distrib, u.2.2.2, v.2.2.2]⟩)
  (fun c a _ u => ⟨u.1.const_smul c, fun x m => by simp [u.2.1 x m], fun x m y o => by simp [u.2.2.1 x m y o, mul_add], fun x => by simp [← Finset.mul_sum, u.2.2.2]⟩) h, fun h => Submodule.subset_span h⟩
theorem IsNewForm.cj (h : IsNewForm N z f) {n} (m : n ∈ N) (y) : f (n * y * n⁻¹) = f y := by
  by_cases o : y ∈ N
  · have := h.2.2.1 _ (mul_mem (mul_mem m o) (inv_mem m)) n m
    rw [inv_mul_cancel_right, h.2.2.1 n m y o] at this
    linear_combination -this
  rw [h.2.1 y o, h.2.1 _ (by rwa [N.mul_mem_cancel_right (inv_mem m), N.mul_mem_cancel_left m])]
theorem IsNewForm.comp (h : IsNewForm N z f) {k : MulAut Q} (c : Continuous k) (e : ∀ x, k x ∈ N ↔ x ∈ N) (w : ∀ i : ℕ, k (z ^ i) * (z ^ i)⁻¹ ∈ N) : IsNewForm N z (f ∘ k) :=
  ⟨h.1.comp c.continuousOn fun x => (e x).2, fun x m => h.2.1 _ (mt (e x).1 m), fun x a y b => (congrArg f (map_mul k x y)).trans (h.2.2.1 _ ((e x).2 a) _ ((e y).2 b)),
    fun x => (Finset.sum_congr rfl fun i _ => (congrArg f (by simp [mul_assoc])).trans (h.cj (w i) _)).trans (h.2.2.2 (k x))⟩
theorem IsNewForm.ho [IsTopologicalGroup Q] (h : IsNewForm N z f) (o : IsOpen (N : Set Q)) : IsZeroExtendedHom N f := ⟨continuous_iff_continuousAt.2 fun x => (em (x ∈ N)).elim (fun m => h.1.continuousAt (o.mem_nhds m)) fun m =>
  continuousAt_const.congr (mem_of_superset ((N.isClosed_of_isOpen o).isOpen_compl.mem_nhds m) fun y a => (h.2.1 y a).symm), h.2.1, h.2.2.1⟩
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
