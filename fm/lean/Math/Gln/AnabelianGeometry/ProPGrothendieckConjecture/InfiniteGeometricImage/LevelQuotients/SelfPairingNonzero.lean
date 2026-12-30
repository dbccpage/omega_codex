import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InfiniteOuterImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.PairingVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Levels

noncomputable section
namespace ProPGrothendieck.SO.M
open ProPGrothendieck.SO.C ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem a2_of : A2 := fun p _ M => by
  classical
  obtain ⟨N, hN⟩ := (existsDeepLevels_holds p M).2
  obtain ⟨l, -⟩ := hN N le_rfl
  obtain ⟨-, -, -, -, cr, ri, -⟩ := M.dbl
  refine ⟨l.O, by_contra fun n => ?_⟩
  have H : ∀ a b, PairingVanishesOn (l.O.toSubgroup.comap M.r) (M.i a) (M.i b) := fun a b => by_contra fun k => n ⟨a, b, k⟩
  generalize hW : l.O.toSubgroup.comap M.r = W at H
  have : W.Normal := hW ▸ inferInstance
  have o : IsOpen (W : Set M.Y.Q) := hW ▸ l.O.isOpen.preimage cr
  have e : W.comap M.i = l.O.toSubgroup := Subgroup.ext fun z => by simp [← hW, Subgroup.mem_comap, ri]
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist M.Y
  obtain ⟨ρ, c, r1, -, r3⟩ := gl_holds M l W o e
  obtain ⟨h, x, -, s, -⟩ := exists_surface_generators_dual_basis M.Y o
  obtain ⟨g, y, L, t, B⟩ := exists_surface_generators_dual_basis l.Y (U := ⊤) isOpen_univ
  obtain ⟨ε, he⟩ := pairing_dual_to_system_form hI o s
  let i : Fin g ⊕ Fin g := .inl ⟨0, by have := t.1; omega⟩
  have f1 := (B.1 i).1
  obtain ⟨u, k⟩ := l.sur (y i)
  have uW : M.i u ∈ W := e.ge u.2
  have z := r3 (L i) (I W (M.i u)) f1 (u_ho hI o uW) (fun z => (pairing_zero_iff hI o).1 (H u z)) _ _ _ s.2.1
  obtain ⟨f, f2, f3⟩ : ∃ f, AbsoluteGrothendieck.SecondMomentDistributions.IsHom p W f ∧ ∀ w : W, f w = L i (ρ w) := ⟨fun d => if k : d ∈ W then L i (ρ ⟨d, k⟩) else 0,
    ⟨continuousOn_iff_continuous_domRestrict.2 ((f1.1.comp c).congr fun w => Eq.symm (by exact dif_pos w.2)), fun u i v j => by
      simp only [dif_pos i, dif_pos j, dif_pos (mul_mem i j)]
      exact (congrArg (L _) (map_mul ρ ⟨u, i⟩ ⟨v, j⟩)).trans (f1.2.2 _ trivial _ trivial)⟩, fun w => dif_pos w.2⟩
  have w := he _ uW f f2
  have q : familySymplecticForm (fun i => ((x ∘ Sum.inl) i).1) (fun i => ((x ∘ Sum.inr) i).1) (I W (M.i u)) f = 0 := by
    rw [← neg_eq_zero, ← z]
    simp only [familySymplecticForm, f3, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [q, mul_zero, f3 ⟨_, uW⟩, r1 u _ rfl, k, show L i (y i) = 1 from ((B.1 i).2.2 i).trans (if_pos rfl)] at w
  exact one_ne_zero (neg_eq_zero.1 w.symm)
theorem a2_holds : A2 := a2_of
end ProPGrothendieck.SO.M
