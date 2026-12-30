import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.CuspElementsDoubleCosets

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open Topology Filter AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (procyclic_le_of_isClosed₄ self_mem_procyclic)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ} {G : CuspidalGraphOfGroups F k n}

theorem exists_covering_flag_numbering (hD : ∀ v : Fin (G.r + 1), IsClosed (G.D v : Set F)) (N : Subgroup F) [hN : N.Normal] {V B : Type}
    (pv : V → Fin (G.r + 1)) (fv : V → F) (pb : B → GraphFlag k n) (g : B → F) (n1 : Fin (G.r + 1) → ℕ)
    (cf : ∀ v : Fin (G.r + 1), Fin (n1 v) → GraphFlag k n) (tb : ∀ v : Fin (G.r + 1), Fin (n1 v) → F)
    (hV : ∀ (v : Fin (G.r + 1)) (f : F), ∃! w : V, pv w = v ∧ ∃ u ∈ N, ∃ d ∈ G.D v, f = u * fv w * d)
    (hB : ∀ (b : GraphFlag k n) (f : F), ∃! b' : B, pb b' = b ∧ ∃ u ∈ N, ∃ z ∈ Cyc (G.y b), f = u * g b' * z)
    (h1 : ∀ (v : Fin (G.r + 1)) (c : Fin (n1 v)), G.vx (cf v c) = v ∧ tb v c ∈ G.D v)
    (h2 : ∀ (v : Fin (G.r + 1)) (b : GraphFlag k n), G.vx b = v → ∀ d ∈ G.D v,
      ∃! c : Fin (n1 v), cf v c = b ∧ ∃ u ∈ N, ∃ z ∈ Cyc (G.y b), d = u * tb v c * z) :
    ∃ (vx : B → V) (ev : ∀ w : V, Fin (n1 (pv w)) ≃ {b : B // vx b = w}) (fb : B → F),
      (∀ b : B, G.vx (pb b) = pv (vx b) ∧ (fv (vx b))⁻¹ * fb b ∈ G.D (pv (vx b)) ∧ ∃ u ∈ N, fb b = u * g b) ∧
      ∀ (w : V) (c : Fin (n1 (pv w))), pb (ev w c).1 = cf _ c ∧
        ∃ z ∈ Cyc (G.y (cf _ c)), fb (ev w c).1 * z = fv w * tb _ c := by
  have hc : ∀ (b : GraphFlag k n) (v : Fin (G.r + 1)), G.vx b = v → Cyc (G.y b) ≤ G.D v := by
    rintro b _ rfl
    exact procyclic_le_of_isClosed₄ (hD _) (G.hy b)
  choose vx x1 x2 using fun b : B => (hV (G.vx (pb b)) (g b)).exists
  choose fl f1 f2 using fun (w : V) (c : Fin (n1 (pv w))) => (hB (cf _ c) (fv w * tb _ c)).exists
  have f3 : ∀ (w : V) (c : Fin (n1 (pv w))), vx (fl w c) = w := fun w c => by
    obtain ⟨u, hu, z, hz, e⟩ := f2 w c
    have e1 : G.vx (pb (fl w c)) = pv w := by rw [f1, (h1 _ c).1]
    refine (hV _ _).unique ⟨x1 _, x2 _⟩ ⟨e1.symm, u⁻¹, inv_mem hu, tb _ c * z⁻¹, ?_, ?_⟩
    · rw [e1]
      exact mul_mem (h1 _ c).2 (inv_mem (hc _ _ (h1 _ c).1 hz))
    · rw [← mul_assoc, mul_assoc u⁻¹, e]; group
  have f4 : ∀ (w : V) (c c' : Fin (n1 (pv w))), fl w c = fl w c' → c = c' := fun w c c' e => by
    obtain ⟨u, hu, z, hz, e1⟩ := f2 w c
    obtain ⟨u', hu', z', hz', e2⟩ := f2 w c'
    have e3 : cf _ c' = cf _ c := by rw [← f1, ← f1, e]
    rw [e3] at hz'
    refine (h2 _ _ (h1 _ c).1 _ (h1 _ c).2).unique ⟨rfl, 1, one_mem _, 1, one_mem _, by simp⟩
      ⟨e3, _, hN.conj_mem' _ (mul_mem hu (inv_mem hu')) (fv w), z'⁻¹ * z, mul_mem (inv_mem hz') hz, ?_⟩
    rw [eq_inv_mul_of_mul_eq e1, eq_inv_mul_of_mul_eq e2, e]
    group
  have f5 : ∀ b : B, ∃ c : Fin (n1 (pv (vx b))), fl _ c = b := fun b => by
    obtain ⟨u, hu, d, hd, e⟩ := x2 b
    rw [← x1 b] at hd
    obtain ⟨c, ⟨c1, u', hu', z, hz, e'⟩, -⟩ := h2 _ (pb b) (x1 b).symm d hd
    refine ⟨c, (hB _ _).unique ⟨f1 _ c, f2 _ c⟩ ⟨c1.symm, _, mul_mem (hN.conj_mem _ (inv_mem hu') (fv (vx b)))
      (inv_mem hu), z⁻¹, c1 ▸ inv_mem hz, ?_⟩⟩
    rw [e, e']
    group
  have f6 : ∀ b : B, ∃ f : F, (fv (vx b))⁻¹ * f ∈ G.D (pv (vx b)) ∧ (∃ u ∈ N, f = u * g b) ∧
      ∀ (w : V) (c : Fin (n1 (pv w))), fl w c = b → ∃ z ∈ Cyc (G.y (cf _ c)), f * z = fv w * tb _ c := fun b => by
    obtain ⟨c, e⟩ := f5 b
    obtain ⟨u, hu, z, hz, e1⟩ := f2 _ c
    rw [e] at e1
    refine ⟨u * g b, ?_, ⟨u, hu, rfl⟩, fun w c' e' => ?_⟩
    · rw [eq_mul_inv_of_mul_eq e1.symm, mul_assoc, inv_mul_cancel_left]
      exact mul_mem (h1 _ c).2 (inv_mem (hc _ _ (h1 _ c).1 hz))
    · obtain rfl : w = vx b := by rw [← e', f3]
      obtain rfl := f4 _ c c' (e.trans e'.symm)
      exact ⟨z, hz, e1.symm⟩
  choose fb g1 g2 g3 using f6
  refine ⟨vx, fun w => Equiv.ofBijective (fun c => ⟨fl w c, f3 w c⟩) ⟨fun c c' e => f4 w c c' (congrArg Subtype.val e), ?_⟩,
    fb, fun b => ⟨(x1 b).symm, g1 b, g2 b⟩, fun w c => ⟨f1 w c, g3 _ w c rfl⟩⟩
  rintro ⟨b, rfl⟩
  exact (f5 b).imp fun c e => Subtype.ext e

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
