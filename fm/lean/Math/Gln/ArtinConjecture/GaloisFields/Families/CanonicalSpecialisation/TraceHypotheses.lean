import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.TraceConstant
import Gln.ArtinConjecture.GaloisFields.Families.CanonicalSpecialisation.RankBound
set_option autoImplicit false
namespace ArtinGalois.Fam

theorem canHypTrN_holds : CanHypTrN := by
  intro hR h_gT h_hmul h_hone h_gK h_gmul h_form h_sign h_lvl0 h_old h_isoN h_iso0 h_bern h_bernK h_toral k_opL k_iso k_tr k_trE
  intro B D c 𝔊 hOK hC
  obtain ⟨W0, C, hS, rfl⟩ := (ArtinGaloisProofs.CanonicalHypothesesJoin.canon_iff 𝔊).1 hC
  exact ⟨_, C, rfl,
    { rankBounded := ArtinGaloisProofs.CanonicalHypothesesJoin.exists_rank_bound_of_rkBd hR C hOK hS,
        gT := h_gT B D c W0 C hOK hS,
        hmul := h_hmul B D c W0 C hOK hS,
        hone := h_hone B D c W0 C hOK hS,
        gK := h_gK B D c W0 C hOK hS,
        gmul := h_gmul B D c W0 C hOK hS,
        form := h_form B D c W0 C hOK hS,
        sign := h_sign B D c W0 C hOK hS,
        lvl0 := h_lvl0 B D c W0 C hOK hS,
        old := h_old B D c W0 C hOK hS,
        isoN := h_isoN B D c W0 C hOK hS,
        iso0 := h_iso0 B D c W0 C hOK hS,
        bern := h_bern B D c W0 C hOK hS,
        bernK := h_bernK B D c W0 C hOK hS,
        toral := h_toral B D c W0 C hOK hS },
    { opL := k_opL B D c W0 C hOK hS,
      iso := k_iso B D c W0 C hOK hS,
      tr := k_tr B D c W0 C hOK hS },
    k_trE B D c W0 C hOK hS⟩

end ArtinGalois.Fam
