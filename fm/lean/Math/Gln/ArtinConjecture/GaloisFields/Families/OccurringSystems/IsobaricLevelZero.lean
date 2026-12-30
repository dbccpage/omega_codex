import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.HeckePointOfSystem
import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.FiniteOrderCharacters
set_option autoImplicit false
open Filter
open scoped Classical
noncomputable section
open ArtinGalois.Fam in
theorem ArtinGalois.Fam.isobaric_levelZero_holds : ArtinGalois.Fam.LevelZeroIsobaricReduction := by
  unfold ArtinGalois.Fam.LevelZeroIsobaricReduction
  intro hGE hAC hPC _ h53 _ hL1 B D c W0 C hOK hS χ f0 s i hδ hμ hev hocc
  obtain ⟨f, hf, hoc, E0, hE0, hfs⟩ := ArtinGaloisProofs.h0iso0n2.exists_point C f0 s i hocc
  have hL : χ.Lev 0 := fun x => by rw [hδ]; rfl
  have hev' : EvS χ 0 (f.comp (algebraMap (LevelWeightDiamondAlgebra D c 0) (AbstractLevelHeckeAlgebra D c 0))) := by rw [hf]; exact hev
  obtain ⟨wt, m, σ, U, Uw, A, j, hwt, hlev, hcard, hne, hfT⟩ := hGE B D c W0 C hOK hS 0 χ f hμ hL hev' i hoc
  obtain ⟨Sb, hSb⟩ := hL1 B D wt σ hwt U Uw _ A j hlev hcard hne
  have hAl := hAC B D wt m σ hwt U Uw _ A j hlev hcard hne Sb hSb
  refine ⟨Sb, hSb.1, hAl, ?_, fun hr => ?_⟩
  · refine Filter.eventually_cofinite.2 ((hlev.2.1.union hE0).subset fun w hw => ?_)
    by_contra hn
    rw [Set.mem_union, not_or] at hn
    refine hw ⟨A w, hSb.2.2 w hn.1, fun k hk hk' => ?_⟩
    rw [← hfs ⟨w, hn.1⟩ k hn.2]
    exact hfT ⟨w, hn.1⟩ k hk hk'
  · obtain ⟨φ, hcu, hsp, hevF, hdim⟩ := hPC B D c W0 C hOK hS 0 χ f hμ hL hev' i hoc Sb hr hSb.1 hSb.2.1
      fun w => ⟨A w.1, hSb.2.2 w.1 w.2, fun k hk hk' => hfT w k hk hk'⟩
    have hm := ArtinGaloisProofs.FormOccurrence.muZero_holds B D χ hμ
    obtain ⟨hN, hNe⟩ := hOK
    refine ⟨φ, f, ?_, hsp, hevF, E0, hE0, hfs⟩
    by_contra hform
    exact hdim ((h53 B D c W0 C hNe hN hS 0 χ f φ hμ hm hL hcu hsp hevF).2 hform D.β le_rfl)
