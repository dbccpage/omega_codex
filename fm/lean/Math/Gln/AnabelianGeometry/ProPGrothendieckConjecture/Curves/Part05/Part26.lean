import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Filter Topology
theorem fr_in {Q F : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Field F] (f : Q →* RingAut F) (o : ∀ z, IsOpen {d | f d z = z}) {v : AbsoluteValue F ℝ} (n : IsNonarchimedean v)
    (h : ∀ d a, v (f d a) = v a) : ∃ I : Subgroup Q, (I : Set Q) = {d | ∀ a, v a ≤ 1 → v (f d a - a) < 1} ∧ I.Normal ∧ IsClosed (I : Set Q) := by
  have m : ∀ d e a, f (d * e) a = f d (f e a) := fun d e a => by rw [map_mul]; rfl
  have u : ∀ a, f 1 a = a := fun a => by rw [map_one]; rfl
  refine ⟨{ carrier := {d | ∀ a, v a ≤ 1 → v (f d a - a) < 1}, mul_mem' := fun {d e} x y a l => ?_, one_mem' := fun a _ => by simp, inv_mem' := fun {d} x a l => ?_ }, rfl, ⟨fun d x g a l => ?_⟩, ?_⟩
  · rw [m, ← sub_add_sub_cancel _ (f e a)]
    exact (n _ _).trans_lt (max_lt (x _ ((h e a).trans_le l)) (y a l))
  · rw [← h d, map_sub, ← m, mul_inv_cancel, u, v.map_sub]
    exact x a l
  · have := x _ ((h g⁻¹ a).trans_le l)
    rwa [← h g, map_sub, ← m, ← m, ← m, mul_inv_cancel, u] at this
  · refine isClosed_of_closure_subset fun d c a l => ?_
    obtain ⟨e, y, x⟩ := mem_closure_iff.1 c _ ((o a).preimage (continuous_const_mul d⁻¹)) (by simp)
    have : f e a = f d a := by rw [← mul_inv_cancel_left d e, m, show f (d⁻¹ * e) a = a from y]
    exact this ▸ x a l
theorem fr_of (a5 : A5) (a6 : A6) : TowerFrameLemma := by
  intro p _ Y T v D x h1 h2 h3 h4 h5 oy
  obtain ⟨a, b⟩ := a5 p Y T v D x h1 h2 h3 h4 h5 oy
  obtain ⟨I, e, n, c⟩ := fr_in T.af T.lin.2 h2 a
  change _ = AuxiliaryGroupSubset T v at e
  rw [← e] at b ⊢
  refine ⟨a, fun O o => ⟨(b O o).1, (b O o).2.1⟩, fun S s => ?_⟩
  obtain ⟨t, t1, t2, t3⟩ := a6 p Y I n c (fun O o => (b O o).2.2) S (top_unique fun q _ => by
    obtain ⟨u, m, l⟩ := s q
    rw [← mul_inv_cancel_left u q]
    exact Subgroup.mul_mem_sup m l)
  exact ⟨t, t1, by rw [t2], t3⟩
end ProPGrothendieck.CurveTowers.G
