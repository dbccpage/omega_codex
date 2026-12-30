import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.GeneratorChoice
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.AlternatingMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.AbelianHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.DetPart02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.InverseLimit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.MarkedSystem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.FreeSystemCriterion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FinitePGroupNormalForm.Main

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem alternatingMatrixNormalForm_holds : alternatingMatrixNormalForm p := fun h c h0 h1 hnd => a3_alt h c h0 h1 hnd

theorem a3_abP : a3_AbP p := fun _ _ _ _ _ _ _ _ _ x hx w hw A _ _ hA f hf =>
  a3_ab p x hx w hw A hA f hf

theorem a3_of (hF : FinitePGroupRelatorNormalForm p) : MarkedRelatorNormalForm p := by
  intro hB V _ _ _ _ _ _ hP R h m v u y hv hR h2 hgen hsum hnd
  classical
  have hx : a3_Free p (Sum.elim u fun e : Fin m => y e.castSucc) :=
    a3_basis p hB hP v hv (by simp [hR]) _
      (fun l hl h0 => hgen l hl (fun j => h0 (Sum.inl j)) (fun e => h0 (Sum.inr e)))
  choose l hlH hlx using fun i : Fin h ⊕ Fin m =>
    a3_hom p _ hx (fun j => if i = j then (1 : ZMod p) else 0)
  choose T hTlc hTm hTx using fun i j => a3_heis p _ hx (l i) (l j) (hlH i) (hlH j)
  obtain ⟨g, a, b, s, hg, hs, hTz, hgen2⟩ :=
    a3_pick p u y hx hsum l hlH hlx T hTlc hTm hTx (a3_abP p) (alternatingMatrixNormalForm_holds p) hnd
  set z : Fin (m + 1) → V := fun e => s e * y e * (s e)⁻¹ with hzdef
  have hcard : Fintype.card (Fin g ⊕ Fin g ⊕ Fin m) = R := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hx2 : a3_Free p (Sum.elim a (Sum.elim b fun e : Fin m => z e.castSucc)) :=
    a3_basis p hB hP v hv hcard _ (fun f hf h0 => hgen2 f hf (fun k => h0 (Sum.inl k))
      (fun k => h0 (Sum.inr (Sum.inl k))) (fun e => by
        have h3 : f (z e.castSucc) = 0 := h0 (Sum.inr (Sum.inr e))
        rwa [hzdef, a3_add_conj f hf.2] at h3))
  have hz0 : ∀ f, IsHom p (⊤ : Subgroup V) f → f (rel a b z) = 0 := by
    intro f hf
    have hadd : ∀ c d, f (c * d) = f c + f d :=
      fun c d => hf.2 c (Subgroup.mem_top _) d (Subgroup.mem_top _)
    rw [a3_add_rel f hadd]
    simp only [hzdef, a3_add_conj f hadd]
    exact hsum f hf
  obtain ⟨a', b', σ, hσ, hrel, hcong⟩ := a3_lim p hF hP a b z hx2
    (fun P _ _ hPP π hπ => map_mem_commutator_of_heisenberg_maps_kill p _ hx l hlH hlx T hTlc hTm (rel a b z) hz0 hTz P hPP π hπ)
  refine ⟨g, a', b', fun e => σ e * s e, by
    show σ (Fin.last m) * s (Fin.last m) = 1
    rw [hσ, hs, one_mul], ?_⟩
  have e1 : (fun e => σ e * s e * y e * (σ e * s e)⁻¹) = fun e => σ e * z e * (σ e)⁻¹ := by
    funext e
    simp only [hzdef]
    group
  rw [e1]
  refine a3_mark p a' b' _ ?_ hrel (by omega)
  exact a3_basis p hB hP v hv hcard _ (fun f hf h0 => hgen2 f hf
    (fun k => by rw [← (hcong f hf).1 k]; exact h0 (Sum.inl k))
    (fun k => by rw [← (hcong f hf).2 k]; exact h0 (Sum.inr (Sum.inl k)))
    (fun e => by
      have h3 : f (σ e.castSucc * z e.castSucc * (σ e.castSucc)⁻¹) = 0 := h0 (Sum.inr (Sum.inr e))
      rwa [a3_add_conj f hf.2, hzdef, a3_add_conj f hf.2] at h3))

theorem a3_main : MarkedRelatorNormalForm p := a3_of p (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.FinitePGroupNormalForm.finitePGroupRelatorNormalForm_holds p)

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
