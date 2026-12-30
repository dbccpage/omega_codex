import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.HeckeRootPowers
import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.TwistedSum
import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.ParameterUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.CharacterTwists
import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.CharacterExistence
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PullbackCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PowerPolynomials
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DescendedCuspSystem
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime
open DworkFamily.St (Fld Ql AbsGaloisRat Gal IsFrob Zb)

theorem deg_pos {K K' : Fld} [NumberField K] [NumberField K'] {w' : RamanujanSelberg.Pl K'} {w : RamanujanSelberg.Pl K} {e : ℕ}
    (h : LiesOverWithResidueDegree w' w e) : 0 < e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · exact absurd (Ideal.absNorm_eq_one_iff.1 (by rw [h.2, pow_zero])) w'.isPrime.ne_top
  · exact he

theorem deg_eq {K K' : Fld} [NumberField K] [NumberField K'] {w' : RamanujanSelberg.Pl K'} {w : RamanujanSelberg.Pl K} {e f : ℕ}
    (he : LiesOverWithResidueDegree w' w e) (hf : LiesOverWithResidueDegree w' w f) : f = e := by
  have h2 : 2 ≤ Ideal.absNorm w.asIdeal := by
    have a : Ideal.absNorm w.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
    have b : Ideal.absNorm w.asIdeal ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact w.isPrime.ne_top
    omega
  exact Nat.pow_right_injective h2 (hf.2.symm.trans he.2)

theorem main : ArtinGalois.Fam.TwistedPointSystem.TwSys := by
  unfold ArtinGalois.Fam.TwistedPointSystem.TwSys
  intro _ hU hI hO _ _ _ _ _ _ _ _ _ _ B D c A φ0 hSeed K1 K2 _ _ h1 h12 h2 l hl hcyc _ φ1 φ2 _ _ hbc _ _ L _
    τ τT hτ 𝔊2 _ T2 x2 hT2 _ H C hC z χ0 hor hover hocc hcl hzτ
  have hpos : 0 < B.p := B.fp.out.pos
  have hN : 0 < D.N := hpos
  have hS0 : D.S0p := hSeed.2.1
  obtain ⟨S, hrk, halg, hsys⟩ := (hU.f72 B (D.sub K1 h1 (h12.trans h2)) c H C hC χ0 z hor.2
    (by rw [hor.1]; exact IsOfFinOrder.one) hover hocc).2.1
  obtain ⟨χ2, -, hpt2⟩ := hT2.2.1
  obtain ⟨η, -, hη, -⟩ := ArtinGaloisProofs.HeckeAlgebraTwist.etaEx K1 K2 D.K l h12 h2 hl hcyc
  have hidx := ArtinGaloisProofs.b1_b91.relIndex_cyc hcyc
  obtain ⟨σ, hσ⟩ : ∃ g : Gal K1, (g : AbsGaloisRat) ∉ Gal K2 := by
    by_contra hno
    push Not at hno
    have hle : CharactersWithLocalConditions.Gal K1 ≤ CharactersWithLocalConditions.Gal K2 := fun x hx => hno ⟨x, hx⟩
    rw [Subgroup.relIndex_eq_one.2 hle] at hidx
    exact hl.one_lt.ne hidx
  have : IsTotallyComplex K1 := ArtinGaloisProofs.F8T_form.tcK (D.sub K1 h1 (h12.trans h2))
  have hcu2 : IsAlmostSphericalCuspForm φ2 := ⟨hbc.2.1, hbc.2.2.2.1⟩
  have hT : ∀ i, ∃ T : RamanujanSelberg.RealIsobaricSum K2, T.Unitary ∧ T.rank = (S.f i).n ∧ (∀ j, ArtinGalois.Aut.Sph (T.f j).φ) ∧
      ∀ᶠ w' in cofinite, ∀ w f a, LiesOverWithResidueDegree w' w f → RamanujanSelberg.Sat w (S.f i).φ a → T.HasIsobaricSatakeParameters w' (a.map (· ^ f)) :=
    fun i => hI.iso K1 K2 h12 l σ η hl hcyc σ.2 hσ hη (S.f i).n (S.f i).pos (S.f i).φ ⟨(S.f i).cusp, (halg i).1⟩
  choose T hTu hTr hTs hTe using hT
  have hg1 := (ArtinGaloisProofs.DescentsExistUnique.ev_off (K := K1) B.p hpos.ne').and hsys
  have hgood := (ArtinGaloisProofs.DescentsExistUnique.ev_off (K := K2) B.p hpos.ne').and ((pull h12 hg1).and
    ((Filter.eventually_all.2 hTe).and hbc.2.2.2.1))
  have key : ∀ w' : RamanujanSelberg.Pl K2, (B.p : 𝓞 K2) ∉ w'.asIdeal →
      ((B.p : 𝓞 K1) ∉ (AutomorphicTensorProduct.und h12 w').asIdeal ∧ ∃ a, S.HasIsobaricSatakeParameters (AutomorphicTensorProduct.und h12 w') a ∧ ∀ j, 0 < j → j ≤ D.N →
        eigensystemAtPoint z (AutomorphicTensorProduct.und h12 w') j = B.iC.symm ((Real.sqrt (RamanujanSelberg.q (AutomorphicTensorProduct.und h12 w')) : ℂ) ^ (j * (D.N - j)) * a.esymm j)) →
      (∀ i, ∀ w f a, LiesOverWithResidueDegree w' w f → RamanujanSelberg.Sat w (S.f i).φ a → (T i).HasIsobaricSatakeParameters w' (a.map (· ^ f))) →
      ∃ (e : ℕ) (a : Multiset ℂ), LiesOverWithResidueDegree w' (AutomorphicTensorProduct.und h12 w') e ∧ S.HasIsobaricSatakeParameters (AutomorphicTensorProduct.und h12 w') a ∧
        (ArtinGaloisProofs.SingleIsobaricComponent.comb S T).HasIsobaricSatakeParameters w' (a.map (· ^ e)) ∧ ∀ a', RamanujanSelberg.Sat w' φ2 a' → a' = a.map (· ^ e) := by
    intro w' hpw' ⟨hpw, a, hSa, hrel⟩ hTg
    obtain ⟨e, he⟩ := ArtinGaloisProofs.F8T_form.exists_liesOverWithResidueDegree_below h12 w'
    obtain ⟨b, hb, hab⟩ := id hSa
    refine ⟨e, a, he, hSa, ArtinGaloisProofs.SingleIsobaricComponent.comb_sat S T hTu (ArtinGaloisProofs.SingleIsobaricComponent.q_eq he.2) b hab
      fun i => hTg i _ e (b i) he (hb i), fun a' ha' => ?_⟩
    have hw := ArtinGaloisProofs.FamilyInductionBase.off_const (D := D.sub K1 h1 (h12.trans h2)) hS0 _ hpw
    have hw' := ArtinGaloisProofs.FamilyInductionBase.off_const (D := D.sub K2 (h1.trans h12) h2) hS0 w' hpw'
    have hS0w : ¬ (D.sub K1 h1 (h12.trans h2)).LiesAbovePlaceSet₂ (D.sub K1 h1 (h12.trans h2)).S0 (AutomorphicTensorProduct.und h12 w') := by
      obtain ⟨n, hn⟩ := hw.exists
      rintro ⟨v, hv, hov⟩
      exact hn ⟨v, Or.inl hv, hov⟩
    refine sat_rel hO hτ hcl hzτ rfl hpt2.1 he hw hw' hS0w ((isobaric_satake_card_eq_rank S hSa).trans hrk) (fun j hj hjN => ?_)
      (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat hcu2 ha') ha'.1
    rw [show z (heckeOperatorFamily (AutomorphicTensorProduct.und h12 w') j) = _ from hrel j hj hjN, RingEquiv.apply_symm_apply]
    rfl
  have hsph2 : ArtinGalois.Aut.Sph φ2 := hbc.2.2.2.1
  have hR2 : (ArtinGaloisProofs.SingleIsobaricComponent.comb S T).r < 2 := by
    by_contra hc
    refine hI.js K2 ⟨D.N, hN, φ2, hbc.2.1⟩ (ArtinGaloisProofs.SingleIsobaricComponent.comb S T) hsph2 (fun k => hTs _ _) (not_lt.1 hc) ?_
    refine hgood.mono fun w' ⟨hpw', hg, hTg, _⟩ a' ha' => ?_
    obtain ⟨e, a, -, -, hR, heq⟩ := key w' hpw' hg hTg
    rw [heq a' ha']
    exact hR
  have hr1 : S.r = 1 := by
    have h1' := ArtinGaloisProofs.SingleIsobaricComponent.comb_r S T fun i =>
      ArtinGaloisProofs.SingleIsobaricComponent.r_pos (T i) (by rw [hTr i]; exact (S.f i).pos)
    have h2' := ArtinGaloisProofs.SingleIsobaricComponent.r_pos S (by rw [hrk]; exact hN)
    omega
  have hx : ∀ i, S.x i = 0 := by
    intro i
    obtain ⟨w', hpw', hg, hTg, a'', ha''⟩ := hgood.exists
    obtain ⟨e, a, he, hSa, -, heq⟩ := key w' hpw' hg hTg
    have hn := ArtinGaloisProofs.IsobaricFromComparison.norm_prod hbc.2.1 ha''
    rw [heq a'' ha'', Multiset.prod_map_pow, Multiset.map_id', norm_pow] at hn
    exact ArtinGaloisProofs.IsobaricFromComparison.exp_eq_zero S hr1 hSa ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (deg_pos he).ne').1 hn) i
  let i0 : Fin S.r := ⟨0, by omega⟩
  have hsub : ∀ j : Fin S.r, j = i0 := fun j => Fin.ext (by have := j.2; show j.val = 0; omega)
  have hn0 : (S.f i0).n = D.N := by
    have e : S.rank = (S.f i0).n := by
      unfold RamanujanSelberg.RealIsobaricSum.rank
      exact Finset.sum_eq_single i0 (fun j _ hj => absurd (hsub j) hj) (by simp)
    exact e.symm.trans hrk
  have hsat0 : ∀ (w : RamanujanSelberg.Pl K1) (a : Multiset ℂ), S.HasIsobaricSatakeParameters w a → RamanujanSelberg.Sat w (S.f i0).φ a := by
    intro w a h
    obtain ⟨b, hb, rfl⟩ := ArtinGaloisProofs.IsobaricFromComparison.single_member S hr1 h i0
    rw [hx i0]
    simpa using hb
  have hfin : ∀ F : RamanujanSelberg.Form K1, F.n = D.N → ArtinGalois.Aut.Sph F.φ → (∀ w a, S.HasIsobaricSatakeParameters w a → RamanujanSelberg.Sat w F.φ a) →
      ∃ φ : RamanujanSelberg.G K1 D.N → ℂ, IsAlmostSphericalCuspForm φ ∧ IsEigensystemOfCuspForm φ (eigensystemAtPoint z) ∧ IsCuspidalBaseChange₃ φ φ2 := by
    intro F hn hsph hsat
    rcases F with ⟨n, npos, φ, hφc⟩
    dsimp only at hn hsph hsat
    subst hn
    have hcu : IsAlmostSphericalCuspForm φ := ⟨hφc, hsph⟩
    refine ⟨φ, hcu, hsys.mono fun w ⟨a, hSa, hrel⟩ => ⟨a, ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat hcu (hsat w a hSa), hrel⟩,
      hφc, hbc.2.1, hsph, hsph2, ?_⟩
    refine hgood.mono fun w' ⟨hpw', hg, hTg, a'', ha''⟩ w f a hov ha => ?_
    obtain ⟨e, a0, he, hSa, -, heq⟩ := key w' hpw' hg hTg
    obtain rfl := ArtinGaloisProofs.F8T_form.eq_placeBelow_of_liesOver h12 hov.1
    obtain rfl := deg_eq he hov
    obtain rfl := ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hφc.ne ha (hsat _ a0 hSa)
    rw [← heq a'' ha'']
    exact ha''
  exact hfin (S.f i0) hn0 (halg i0).1 hsat0

end ArtinGaloisProofs.DescendedCuspSystem

theorem ArtinGalois.Fam.TwistedPointSystem.twSys_holds : ArtinGalois.Fam.TwistedPointSystem.TwSys := by
  unfold ArtinGalois.Fam.TwistedPointSystem.TwSys
  exact ArtinGaloisProofs.DescendedCuspSystem.main
