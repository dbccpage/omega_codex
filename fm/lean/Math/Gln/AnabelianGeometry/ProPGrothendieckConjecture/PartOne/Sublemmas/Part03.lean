import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Part06

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField Module
open ProPGrothendieck.AbsoluteGenusZero.N.Pf
theorem c1_holds : C1 := by
  intro l _ Ω κ F _ _ _ _ b M q F' _ _ _ _ c M' hq ql ur ht sg sg'
  have aΩ : IsAlgClosed Ω := b.ok.1.1
  have aκ : IsAlgClosed κ := b.ok.1.2.1
  choose π hπ using c1_pi M M' ht
  choose n npos ndeg nnp ngen using fun w => c1_loc M M' hq ql c ur ht (hπ w)
  have inj : ∀ {w i}, (M'.V w).comap (algebraMap F F') = M.V i → π w = i := fun {w i} e => M.ff.2.2.1 ((hπ w).symm.trans e)
  choose g hg using fun i => (PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1).1
  choose g' hg' using fun w => (PadicSections.V.CBaseT_base κ (M'.Fb w) (M'.rd w).1).1
  obtain ⟨G, hG⟩ := (PadicSections.V.CBaseT_base Ω F M.ff.1).1
  obtain ⟨G', hG'⟩ := (PadicSections.V.CBaseT_base Ω F' M'.ff.1).1
  have cz : CharZero Ω := RingHom.charZero b.j
  refine c1_cnt π n (fun i => finrank κ⟮M.red i M.t⟯ (M.Fb i)) q _ (fun i => g i) (fun w => g' w) G G' hq.two_le (fun i => ?_) npos ?_ (fun i no => ⟨?_, fun w e => nnp w (e ▸ no)⟩)
    (fun i p => ?_) (fun w h => ngen w h _ _ (hg _) (hg' w)) (sg G _ hG hg) (sg' G' _ hG' hg') (PadicSections.V.hurwitz_cyclic_cover Ω F F' M.ff.1 M'.ff.1 q (Nat.cast_ne_zero.2 hq.ne_zero) c G G' hG hG')
  · have := c1_fin (M.rd i).1 (c1_tr M i)
    exact finrank_pos
  · show ∑ w, finrank κ⟮M.red (π w) M.t⟯ (M.Fb (π w)) * n w = (∑ i, finrank κ⟮M.red i M.t⟯ (M.Fb i)) * q
    have e3 := c1_tw (k := Ω) (E := F) (E' := F') M.t
    rw [← ht, c.deg] at e3
    rw [hND l Ω κ F b M, ← e3, ← hND l Ω κ F' b M']
    exact Finset.sum_congr rfl fun w _ => (ndeg w).symm
  · obtain ⟨w, e⟩ := c1_up M M' ht i
    exact ⟨w, inj e⟩
  · obtain ⟨f, fi, fo⟩ := cyclicCover_split_of_power M M' hq ql c ht (not_not.1 p)
    exact ⟨f, fi, fun k => inj (fo k)⟩
end ProPGrothendieck.PlaceModelReduction.L.K
