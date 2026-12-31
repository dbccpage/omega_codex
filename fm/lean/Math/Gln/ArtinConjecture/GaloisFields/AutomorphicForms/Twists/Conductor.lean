import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.UnramifiedTwistConductor
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.EntireBoundedConductor
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AdaptedCharacters.IdeleNormCharacters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
set_option autoImplicit false
noncomputable section
open NumberField Complex ArtinGalois.Par ArtinGalois.Pair

theorem ArtinGalois.EntirenessBoundedConductor.twCondN_holds : ArtinGalois.EntirenessBoundedConductor.TwCondN := by
  unfold ArtinGalois.EntirenessBoundedConductor.TwCondN ArtinGalois.EntirenessBoundedConductor.TwCond ArtinGalois.Par.AllL ArtinGalois.Par.AllF
  intro hT hNP a ε r hL F _ _ f g hf hg y hTw u U U' hU hU'
  obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.EpsilonGammaBounds.ofForm_ex hT.comp hL hf
  obtain ⟨χ, hn, hχs, hχ⟩ := ArtinGalois.IdeleNormCharacters.absT_holds F (-y)
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.EpsilonGammaBounds.ofForm_ex hT.comp hL hχs
  have hUnr : ArtinGalois.Aut.Unr u χ.φ :=
    ⟨hχs, χ.φ, Submodule.subset_span ⟨hχs, χ.cusp, Filter.Eventually.of_forall fun _ _ h => h⟩, χ.cusp.ne, _,
      (hχ u).1⟩
  have hcU : (c.fin u).Unr := ((hNP a ε r hL F χ c hc).2.2.1 u).2 hUnr
  have hcn : χ.n = c.n := by obtain ⟨h, -⟩ := hc; exact h
  obtain ⟨cn, cfin, cre, cco, cdr, cdc, cunr⟩ := c
  change χ.n = cn at hcn
  rw [hn] at hcn
  subst hcn
  have hten : IsTensorFamily₃ φ ⟨1, cfin, cre, cco, cdr, cdc, cunr⟩ (ArtinGaloisProofs.e_r1.twF φ cfin cre cco cdr cdc cunr) :=
    ⟨fun v => ArtinGaloisProofs.e_r1.isTensor_character_twist _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  have hae : EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum f * cuspFormDatum χ) := by
    refine Filter.Eventually.mono hTw fun v hv m hm => ?_
    rw [hv m hm]
    show cuspFormDatum f v m * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((y : ℂ) * I * (m : ℂ))) = cuspFormDatum f v m * cuspFormDatum χ v m
    congr 1
    show _ = ArtinGalois.Pair.ps (ArtinGalois.Pair.sat χ.φ v) m
    rw [ArtinGaloisProofs.e_tw.sat_eq χ.cusp.ne (hχ v).1]
    simp only [ArtinGalois.Pair.ps, Multiset.map_singleton, Multiset.sum_singleton]
    rw [← Complex.cpow_nat_mul]
    congr 1
    push_cast
    ring
  have hgη := (hT.compTw a ε r hL F f g φ _ hφ hg).2 χ _ hn hc hten hae
  obtain ⟨h1, hp1⟩ := (hT.compF a ε r hL F f hf).2.2 φ hφ
  obtain ⟨h2, hp2⟩ := (hT.compF a ε r hL F g hg).2.2 _ hgη
  rw [← ArtinGaloisProofs.EpsilonGammaBounds.aW_cast_eq h1 U, ArtinGaloisProofs.EpsilonGammaBounds.aW_eq_of_iso ((hp1 u U).1 hU), ← ArtinGaloisProofs.EpsilonGammaBounds.aW_cast_eq h2 U',
    ArtinGaloisProofs.EpsilonGammaBounds.aW_eq_of_iso ((hp2 u U').1 hU')]
  exact (ArtinGaloisProofs.twCond.aW_tw1_eq_of_unramified ε (φ.fin u) (cfin u) hcU).symm
