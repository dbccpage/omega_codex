import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Existence
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.PrimeDataNonempty
set_option autoImplicit false
open ArtinGalois.Data

theorem ArtinGalois.BNodes13.dataJoin_holds : ArtinGalois.BNodes13.DataJoin := by
  unfold ArtinGalois.BNodes13.DataJoin
  intro h2 h3 h6 h7 h8 h9 h10 h11 hC hB11 hB12 hL21 hL22
  refine ⟨h2 hC, fun d1 d2 M => ?_, fun p _ d1 d2 d3 d4 d5 => ?_⟩
  · obtain ⟨p, hpM, hp, h7', hu, hc, hs, hi⟩ := h3 hC d1 d2 M
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨p, hpM, inferInstance, ArtinGaloisProofs.AuxiliaryFieldData.i3_nonempty h7' hu hc hs hi⟩
  · refine ⟨h6 hB11 hC p d1 d2 d3 d4 d5, fun d6 => ⟨h7 hL21 p d1 d2 d3 d4 d5 d6, fun d7 =>
      ⟨h8 hB12 p d1 d2 d3 d4 d5 d6 d7, fun d8 => ⟨?_, fun d9 => ⟨h10 hL22 p d1 d2 d3 d4 d5 d6 d7 d8 d9,
        fun d10 gs hgs => h11 hC p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 gs hgs⟩⟩⟩⟩⟩
    obtain ⟨m, t, ht, hl⟩ := h9 hL21 p d1 d2 d3 d4 d5 d6 d7 d8
    exact ⟨⟨m, t, ht, hl⟩⟩
