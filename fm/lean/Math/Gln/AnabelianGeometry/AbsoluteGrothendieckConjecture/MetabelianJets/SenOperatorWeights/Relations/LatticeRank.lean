import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.FreeBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ConjugationCosetSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lattice_rank_eq_two_mul {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    {V : Subgroup F} (hV : IsOpen (V : Set F)) {γ : ℕ} {a b : Fin γ → V} (hS : SurfSys p V γ a b)
    {h : ℕ} {ab : F → Fin h → ℤ_[p]} (hab : ∀ i, IsHom p V fun y => ab y i)
    (hon : ∀ a : Fin h → ℤ_[p], ∃ v ∈ V, ab v = a)
    (hfull : ∀ v ∈ V, ab v = 0 → ∀ l, IsHom p V l → l v = 0) : h = 2 * γ := by
  classical
  obtain ⟨π, hπ, he, hrep⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_dual_homs p (AbsoluteGrothendieck.SecondMomentDistributions.MM.gen_of_surf p hS)
  let C : Matrix (Fin h) (Fin γ ⊕ Fin γ) ℤ_[p] := fun j i => ab ((Sum.elim a b i : V) : F) j
  have hC : ∀ v ∈ V, ab v = C.mulVec (fun i => π i v) := by
    intro v hv
    funext j
    rw [hrep _ (hab j) v hv]
    simp [C, Matrix.mulVec, dotProduct]
  have hbij : Function.Bijective (Matrix.mulVecLin C) := by
    refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · obtain ⟨v, hv, hvx⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_coords_eq_of_dual_homs p hV π hπ he (x - y)
      have h0 : ab v = 0 := by
        rw [hC v hv, show (fun i => π i v) = x - y from funext hvx, Matrix.mulVec_sub]
        exact sub_eq_zero.mpr hxy
      funext i
      have := hfull v hv h0 (π i) (hπ i)
      rw [hvx i] at this
      simpa [sub_eq_zero] using this
    · obtain ⟨v, hv, hvz⟩ := hon z
      exact ⟨fun i => π i v, by rw [Matrix.mulVecLin_apply, ← hC v hv, hvz]⟩
  have := (LinearEquiv.ofBijective _ hbij).finrank_eq
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at this
  omega

theorem lattice_rank_eq_genus_index (X : SurfaceGroupLiftData p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h : ℕ} {act : OpenInertiaAction p h}
    {ab : X.F → Fin h → ℤ_[p]} (hP : Pair p X.ρ V act ab)
    (hfull : ∀ v ∈ V, ab v = 0 → ∀ l, IsHom p V l → l v = 0) :
    h = (2 * X.g - 2) * V.index + 2 := by
  obtain ⟨γ, a, b, hS, he⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.exists_surfSys_genus_add_index p X.hyp.2.2.1 _ _ X.lift.2.2.2.2.1 V hV
  have e := lattice_rank_eq_two_mul hV hS hP.2.2.1 hP.2.2.2.1 hfull
  subst e
  have hg := two_le_genus_of_liftData X
  obtain ⟨k, hk⟩ : ∃ k, X.g = k + 2 := ⟨X.g - 2, by omega⟩
  rw [hk] at he ⊢
  rw [show 2 * (k + 2) - 2 = 2 * k + 2 by omega]
  generalize V.index = f at he ⊢
  ring_nf at he ⊢
  linarith

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
