import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.SectionLifting
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinStatements
theorem SymplecticTransfer.tLine : SymplecticTransfer.WhittakerLineUnramifiedObligation := by
  intro F _ _ _ S0 n κ ψ m σ0 ℒ M C l ε hn P I hl
  have J := P.2.2.1
  have iw := fun v => (J.2.2.2.2.2 v).1.2.1
  have hK := fun v => (I.loc v).2.2.2.2
  refine ⟨fun v 𝔣 Λ z hΛ => ⟨fun G hG => E1.lift_sec (M v) (iw v) hΛ hG, fun 𝒲 hW P hP h0 hR =>
    E1.exists_flat_section_zeta_eq_const (M v) (iw v) hn (ψ.loc_cont v) (ψ.ne v) (hK v) hW hΛ z hP h0 hR⟩,
    fun σ 𝒲 h1 h2 v 𝔣 𝔤 z z' Λ Λ' a b a' b' h0 hΛ hΛ' hG hG' s => ?_,
    fun σ 𝒲 h1 h2 v 𝔣 χ Λ a b hg hχ ⟨W, hW, hs⟩ hΛ hG z => SphericalLaurentFactors.unr J P.2.2.2 hl h1 h2 hΛ hg hχ hW hs hG z⟩
  obtain ⟨θ, -, -, C⟩ := SphericalLaurentFactors.ctx J hl h1 h2 hΛ
  obtain ⟨θ', -, -, C'⟩ := SphericalLaurentFactors.ctx J hl h1 h2 hΛ'
  exact E1.line_eq (iw v) hn (ψ.loc_cont v) (ψ.ne v) (hK v) C C' h0 hG hG' s
