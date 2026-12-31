import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnitaryGaloisRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.HeckeOperatorTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DensityOfFrobenii
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems RankTwoModularityLifting Polynomial RankTwoModularityLifting.UnitaryGaloisTrace
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 bc)
open AutomorphicRepresentationsGL (Cusp)
open NumberField (IsCMField)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace TotallyRealModularity.FontaineLaffaille
namespace u
variable {l : ℕ} [Fact l.Prime]

theorem base_of {K E₀ : Fld} (bs : IsAdmissibleBasePair K E₀) : UnitarySimilitudeShimura.Base (K ⊔ E₀ : Fld) E₀ := by
  obtain ⟨-, ⟨n, δ, h7, hδ, hE⟩, ⟨-, -, m, x, hm, hx, h⟩, -⟩ := bs
  refine ⟨⟨n, δ, by omega, hδ, hE⟩, le_sup_right, ⟨m, x, hm, hx, h⟩, ⟨n, δ, h7, ?_, hδ⟩⟩
  rw [hE]; exact IntermediateField.mem_adjoin_simple_self ℚ δ

theorem exists_unitary_galois_reps_crystalline (hG : UnitaryTwoGaloisRepresentations) (ex : QuaternionJacquetLanglands.ExQ) {K L E₀ : Fld} [NumberField K] [NumberField L] [IsCMField L] [inst : Algebra K L]
    (hK : IsChainCMExtension K L) (hb : UnitarySimilitudeShimura.Base L E₀) : ∃ (Q : Quat K) (C : AdConj L) (𝒟 : RankTwoUnitaryDatum Q C), ∀ (l : ℕ) [Fact l.Prime]
      (ι : Ql l ≃+* ℂ), 2 < l → EllipticTateModule.SplC l E₀ → ∃ r : 𝒟.uc.X → Rep 2 (Ol l), IsGal 𝒟.uc ι r ∧ RankTwoModularityLifting.Det 𝒟.uc ι r ∧
      ∀ ρb : Rep 2 (kl l), PolarisedDeformation.Big L ρb → (∃ g ∈ Gal L, ‖eps l g + 1‖ < 1 ∧ (ρb g).val.trace = 0) → Cris 𝒟.uc r ρb := by
  have hle : K ≤ L := fun x hx => by
    have h := (algebraMap K L ⟨x, hx⟩).2
    rwa [hK.alg ⟨x, hx⟩] at h
  have e : inst = (IntermediateField.inclusion hle).toRingHom.toAlgebra :=
    Algebra.algebra_ext _ _ fun r => Subtype.ext (hK.alg r)
  subst e
  letI : Algebra K L := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  obtain ⟨ht, h2, hu⟩ := UnitaryAdelicDecomposition.kl_facts hK
  obtain ⟨C⟩ := AutomorphyLiftingStatement.adConjExists L
  obtain ⟨Q⟩ := ex K L h2 hu
  exact ⟨Q, C, hG ⟨K, L, E₀, hle, h2, hb, hu, C, Q⟩ hK⟩

theorem large_unramified_split_compositum {K E₀ : Fld} (hk : PolarisedDeformation.kp (K ⊔ E₀) = K) (h11 : 11 < l) (hu : UnramIn l K) (hs : EllipticTateModule.SplC l E₀) :
    Lru l (K ⊔ E₀) := by
  refine ⟨h11, fun P hP hl => ?_, fun P hP hl => (AuxiliaryPlaceSet.spl_iff hk P).2 (inf_le_left.trans (hs P hP hl))⟩
  show Ine P ≤ Gal (K ⊔ E₀)
  rw [UnitaryFormTowers.Gal_sup]
  exact le_inf (hu P hP hl) ((Ine_le_Dec P).trans (hs P hP hl))

theorem places_dictionary_at_level {K E₀ : Fld} [NumberField K] [NumberField (K ⊔ E₀ : Fld)] {U : Set (Ideal Zb)} (hk : PolarisedDeformation.kp (K ⊔ E₀) = K)
    (lv : IsAuxiliaryLevelSet l K E₀ U) : (PlacesUnder K U).Finite ∧ ∃ S : Finset (TameTaylorWilesSystems.Pl (K ⊔ E₀ : Fld)), Cv (PlacesUnder K U) S ∧
      (∀ (w : TameTaylorWilesSystems.Pl (K ⊔ E₀ : Fld)) P, Ov w P → (Fr S w ↔ PolarisedDeformation.Spl (K ⊔ E₀) P ∧ P ∉ U)) ∧
      (∀ w ∈ S, ∀ P, Ov w P → P ∈ U) ∧ ∀ P ∈ U, ∃ w ∈ S, ∃ P', Ov w P' ∧ Same K P' P := by
  obtain ⟨hV, S, ha, hb, hc⟩ := AuxiliaryPlaceSet.exS lv
  have c : Cv (PlacesUnder K U) S := AuxiliaryPlaceSet.cv hk (fun w hw P h => (AuxiliaryPlaceSet.spl_iff hk P).2 (lv.spl P (ha w hw P h))) ha hb hc
  exact ⟨hV, S, c, fun w P hw => and_congr (AuxiliaryPlaceSet.good_empty_iff_split hw)
    (AuxiliaryPlaceSet.apart_iff le_sup_left hk (fun P hP P' s => AuxiliaryPlaceSet.inU lv hP s) ha hb hw), ha, hb⟩

variable {K L : Fld} [NumberField K] [NumberField L]

theorem phi_ne' [IsCMField L] [Algebra K L] {Q : Quat K} {C : AdConj L} {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin 2)}
    {ρb : Rep 2 (kl l)} {U : Set (Ideal Zb)} (hkp : PolarisedDeformation.kp L = K) (hU : ∃ B : Finset ℕ, ∀ P ∈ U, ¬ Off B P)
    (u2 : ∀ f : FiniteAdelicGL2 K → ℂ, f ≠ 0 → (∀ γ ∈ Q.Γ, ∀ x, f (γ * x) = f x) →
      (∀ (g : U2 C) d z, g.1 = bc K L d * sc z → f d = 0) →
      ∀ (v : TameTaylorWilesSystems.Pl K) P t, Ov v P → ¬ PolarisedDeformation.Spl L P → IsHeckeEigenform₃ f v t → t = 0)
    (ne2 : ∀ B : Finset ℕ, ¬ ∀ (P : Ideal Zb) φ, P.IsMaximal → Off B P → ¬ loc K P ≤ Gal L → IsFrob K P φ →
      (ρb φ⁻¹).val.trace = 0)
    {f : FiniteAdelicGL2 K → ℂ} (hf0 : f ≠ 0) (hfΓ : ∀ γ ∈ Q.Γ, ∀ x, f (γ * x) = f x)
    (hTD : ∀ P hP, P ∉ U → IsHeckeEigenform₃ f (TotallyRealModularity.pl K P hP) (-(TotallyRealModularity.hp2 π' P hP).coeff 1)) (hA : TotallyRealModularity.HeckeCongruentAlmostEverywhere ι π' ρb)
    {Φ : U2 C → ℂ} (hΦ : ∀ (g : U2 C) d z, g.1 = bc K L d * sc z → Φ g = f d) : Φ ≠ 0 := by
  rintro rfl
  obtain ⟨B, hB⟩ := hA
  obtain ⟨B₁, hB₁⟩ := hU
  refine ne2 (B ∪ B₁) fun P φ hP hoff hns hφ => ?_
  obtain ⟨H, h1, h2⟩ := (hB P hP (off_sub hoff Finset.subset_union_left)).2 φ hφ
  have t0 := u2 f hf0 hfΓ (fun g d z e => by simpa using (hΦ g d z e).symm) _ P _ (UnitaryFormTowers.liesOver_place₂ hP)
    (by rw [PolarisedDeformation.Spl, hkp]; exact hns) (hTD P hP fun h => hB₁ P h (off_sub hoff Finset.subset_union_right))
  rw [← h1, coeff_map, coeff_map, neg_eq_zero] at t0
  have e : H.coeff 1 = 0 := am_inj (ι.injective (by rw [map_zero, map_zero]; exact t0))
  rw [trace_eq_neg_charpoly_coeff_one, ← h2, coeff_map, e, map_zero, neg_zero]

theorem trace_eq_residual_trace_of_heckeCongruent {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin 2)} {ρb : Rep 2 (kl l)} {ρ : Rep 2 (Ol l)}
    {𝒰 : DefiniteUnitaryDatum₂ 2 L} {Φ : 𝒰.Γ → ℂ} {f : FiniteAdelicGL2 K → ℂ} {S : Finset (TameTaylorWilesSystems.Pl L)} {U : Set (Ideal Zb)} (hkp : PolarisedDeformation.kp L = K)
    (hGd : ∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → (Gd (PolarisedDeformation.kp L) ∅ w ↔ PolarisedDeformation.Spl L P))
    (hsp : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.Spl L P → GaloisComparison.qq L P = GaloisComparison.qq K P ∧ loc L P = loc K P ∧
      ∀ φ, IsFrob L P φ ↔ IsFrob K P φ) (hFrS : ∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → (Fr S w ↔ PolarisedDeformation.Spl L P ∧ P ∉ U))
    (hU : ∃ B : Finset ℕ, ∀ P ∈ U, ¬ Off B P)
    (hx : ∀ (w : TameTaylorWilesSystems.Pl L) P φ t, Fr S w → Ov w P → (l : Zb) ∉ P → IsFrob L P φ → IsSphericalHeckeEigenform 𝒰 Φ w t →
      ι (gen ρ φ⁻¹).val.trace = t)
    (hTU : ∀ (w : TameTaylorWilesSystems.Pl L) (v : TameTaylorWilesSystems.Pl K) P t, Ov w P → Ov v P → Fr S w → IsHeckeEigenform₃ f v t → IsSphericalHeckeEigenform 𝒰 Φ w t)
    (hTD : ∀ P hP, P ∉ U → IsHeckeEigenform₃ f (TotallyRealModularity.pl K P hP) (-(TotallyRealModularity.hp2 π' P hP).coeff 1)) (hA : TotallyRealModularity.HeckeCongruentAlmostEverywhere ι π' ρb) :
    ∃ B : Finset ℕ, ∀ (w : TameTaylorWilesSystems.Pl L) P φ, Gd K ∅ w → Ov w P → Off B P → IsFrob L P φ →
      (red ρ φ⁻¹).val.trace = (ρb φ⁻¹).val.trace := by
  obtain ⟨B, hB⟩ := hA
  obtain ⟨B₁, hB₁⟩ := hU
  refine ⟨insert l (B ∪ B₁), fun w P φ hw hP hoff hφ => ?_⟩
  have hw' : Gd (PolarisedDeformation.kp L) ∅ w := by rw [hkp]; exact hw
  have hS := (hGd w P hP).1 hw'
  have hPU : P ∉ U := fun h => hB₁ P h (off_sub hoff fun x hx => by simp [hx])
  have hF : Fr S w := (hFrS w P hP).2 ⟨hS, hPU⟩
  obtain ⟨H, h1, h2⟩ := (hB P hP.1 (off_sub hoff fun x hx => by simp [hx])).2 φ (((hsp P hP.1 hS).2.2 φ).1 hφ)
  refine cg_H ι H (hx w P φ _ hF hP (off_l hoff (Finset.mem_insert_self _ _)) hφ
    (hTU w _ P _ hP (UnitaryFormTowers.liesOver_place₂ hP.1) hF (hTD P hP.1 hPU))) ?_ h2
  rw [h1, neg_neg]

end u
end TotallyRealModularity.FontaineLaffaille
end
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems RankTwoModularityLifting Polynomial RankTwoModularityLifting.UnitaryGaloisTrace
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 bc)
open AutomorphicRepresentationsGL (Cusp)
open NumberField (IsCMField)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace TotallyRealModularity.FontaineLaffaille
namespace u
variable {l : ℕ} [Fact l.Prime]

theorem start (hG : UnitaryTwoGaloisRepresentations) (p : Pass) {E₀ K L : Fld} [NumberField K] [NumberField L] [IsCMField L] [Algebra K L]
    (hkl : IsChainCMExtension K L) (hLd : L = K ⊔ E₀) (bs : IsAdmissibleBasePair K E₀) (ι : Ql l ≃+* ℂ) {U : Set (Ideal Zb)} {π' : Cusp K (Fin 2)}
    {ρb : Rep 2 (kl l)} {S : Finset (TameTaylorWilesSystems.Pl L)} (hl : 2 < l) (hs : EllipticTateModule.SplC l E₀) (lv : IsAuxiliaryLevelSet l K E₀ U) (hπ' : Lev U π')
    (hA : HeckeCongruentAlmostEverywhere ι π' ρb) (hfin : (PlacesUnder K U).Finite) (hCv : Cv (PlacesUnder K U) S) (hne : ∀ w ∈ S, ∀ P, Ov w P → (l : Zb) ∉ P)
    (hFrS : ∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → (Fr S w ↔ PolarisedDeformation.Spl L P ∧ P ∉ U))
    (ne2 : ∀ B : Finset ℕ, ¬ ∀ (P : Ideal Zb) φ, P.IsMaximal → Off B P → ¬ loc K P ≤ Gal L → IsFrob K P φ →
      (ρb φ⁻¹).val.trace = 0) :
    ∃ (Q : Quat K) (C : AdConj L) (𝒟 : RankTwoUnitaryDatum Q C) (r : 𝒟.uc.X → Rep 2 (Ol l)) (x₀ : 𝒟.uc.X), Dec Q C ∧ Soft Q ∧
      IsGal 𝒟.uc ι r ∧ RankTwoModularityLifting.Det 𝒟.uc ι r ∧
      (∀ ρ' : Rep 2 (kl l), PolarisedDeformation.Big L ρ' → (∃ g ∈ Gal L, ‖eps l g + 1‖ < 1 ∧ (ρ' g).val.trace = 0) → Cris 𝒟.uc r ρ') ∧
      𝒟.uc.OccursAtLevel₃ S (iwahoriLevelType L 2) 1 x₀ ∧ ∃ B : Finset ℕ, ∀ (w : TameTaylorWilesSystems.Pl L) P φ, Gd K ∅ w → Ov w P → Off B P → IsFrob L P φ →
        (red (r x₀) φ⁻¹).val.trace = (ρb φ⁻¹).val.trace := by
  obtain ⟨hCM, hrk, hsp0, hGd, -⟩ := RankTwoModularityLifting.dict K E₀ L hLd bs
  have hsp := fun P hP => (hsp0 P hP).2
  have hkp := hkl.kp
  obtain ⟨Q, Cc, 𝒟, hG⟩ := exists_unitary_galois_reps_crystalline hG p.ex hkl (hLd ▸ base_of bs)
  obtain ⟨hDec, hSoft⟩ := p.qd K L hkl Q Cc
  obtain ⟨f', hf0, hDF, hTD⟩ := p.d1 p.gl p.ji K Q U π' bs.1 hrk hSoft hfin lv.inv hπ'
  obtain ⟨Φ', hΦ', hSQ', hTU'⟩ := p.u1 K L hkl Q Cc 𝒟 (PlacesUnder K U) S f' hDec hCv hDF
  have hΦ0 : Φ' ≠ 0 := phi_ne' hkp lv.fin (fun f h0 hΓ hv => p.u2 K L hkl Q Cc f hDec h0 hΓ hv) ne2 hf0 hDF.1.1 hTD hA hΦ'
  obtain ⟨r, hrG, hrD, hrC⟩ := hG l ι hl hs
  obtain ⟨x₀, hOcc0, hx0⟩ := (p.pk 2 l L ι 𝒟.uc r S (iwahoriLevelType L 2) 1 (adm_S hCv)).2 hrG hne Φ' hSQ' hΦ0
  obtain ⟨B0, hB0⟩ := trace_eq_residual_trace_of_heckeCongruent hkp hGd hsp hFrS lv.fin (fun w P φ t hF hP hl' hφ hT => hx0 w P φ t hF hP hl' hφ hT) hTU' hTD hA
  exact ⟨Q, Cc, 𝒟, r, x₀, hDec, hSoft, hrG, hrD, hrC, hOcc0, B0, hB0⟩

end u

theorem u.unramifiedLiftingStep_implication : Lift1Of := by
  intro hL hG p
  refine ⟨11, fun l _ K E₀ _ ι U π' R bs hC hu hs lv tg hπ' hA => ?_⟩
  have hl2 : l ≠ 2 := by omega
  set L : Fld := K ⊔ E₀ with hLd
  have fd : PolarisedDeformation.Fd L := bs.2.2.1
  have hkp : PolarisedDeformation.kp L = K := bs.2.2.2
  haveI : FiniteDimensional ℚ L := fd.1.fd
  haveI : NumberField L := {}
  haveI : IsCMField L := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.placesAndPrimesCM_holds L fd).some
  letI : Algebra K L := (IntermediateField.inclusion (le_sup_left : K ≤ K ⊔ E₀)).toRingHom.toAlgebra
  have kl : IsChainCMExtension K L := ⟨fun _ => rfl, fd, hkp⟩
  obtain ⟨hCM, hrk, hsp0, hGd, -⟩ := RankTwoModularityLifting.dict K E₀ L rfl bs
  have hsp := fun P hP => (hsp0 P hP).2
  have hLK := gal_le hCM.le
  have fK : FiniteDimensional ℚ K := bs.1.1
  obtain ⟨hfin, S, hCv, hFrS, ha, hb⟩ := u.places_dictionary_at_level hkp lv
  have hTriv : Triv S (red R) := AuxiliaryPlaceSet.triv le_sup_left hkp hCv lv tg ha
  have hTgt : Tgt S R := AuxiliaryPlaceSet.tgt fK inferInstance le_sup_left hkp tg ha hb
  obtain ⟨Q, Cc, 𝒟, r, x₀, hDec, hSoft, hrG, hrD, hrC, hOcc0, B0, hB0⟩ := u.start hG p kl rfl bs ι (by omega) hs lv hπ' hA
    hfin hCv hTriv.ne hFrS fun B => (p.ne l K L R B hCM hl2 tg.rep tg.det tg.big.1).2
  have hAS := adm_S hCv
  have obj567 : 𝒟.uc.OccursAtTameParahoricLevel l x₀ := live_of_occ_iw hAS hTriv.ne hOcc0
  have Cg0 := p.cg 2 l K L (r x₀) R B0 hCM (hrG.cont x₀ obj567) (rep_mono tg.rep hLK) hB0
  obtain ⟨x₂, hOcc2, hiso2⟩ := (hL l L ι 𝒟.uc r S R x₀ fd.1 (u.large_unramified_split_compositum hkp (by omega) hu hs) hrG
    (hrC (red R) tg.big tg.cx) tg.big hTriv hOcc0 Cg0 hTgt.rep hTgt.pol hTgt.unr).1 hTgt
  have hI := fun {Φ} (h : Φ ∈ ParahoricCharacterForms 𝒟.D (Q.ΔU Cc) S (iwahoriLevelType L 2) 1) w hF => (p.pk 2 l L ι 𝒟.uc r S (iwahoriLevelType L 2) 1 hAS).1 w hF h
  obtain ⟨Φ₂, ⟨hV2, hSQ2⟩, h02⟩ := (Submodule.ne_bot_iff _).1 hOcc2
  have obj569 : 𝒟.uc.OccursAtTameParahoricLevel l x₂ := live_of_occ_iw hAS hTriv.ne hOcc2
  obtain ⟨B2, hB2⟩ := central_character_trivial_at_split_places hrD obj569 hiso2 (fun g hg => tg.det g (hLK hg)) hV2 (hI hSQ2) hGd hFrS lv.fin
  obtain ⟨f, hf0, hDFf, hTDf⟩ := p.u3 K L kl Q Cc 𝒟 (PlacesUnder K U) S Φ₂ hDec hCv h02 hSQ2
    (p.u4 K L kl Q Cc 𝒟 S Φ₂ B2 hDec hSQ2 hB2)
  have hE := eig hsp hFrS (isSphericalHeckeEigenform_trace_frobenius hrG obj569 hV2 h02 (hI hSQ2)) hiso2 hTDf
  rcases p.d2 p.gl p.cc p.gj p.one K Q U f bs.1 hrk hSoft hfin (fun P hP => ⟨lv.max P hP, lv.inv P hP⟩) hf0 hDFf with
    ⟨π, hπU, hπ⟩ | alt
  · exact ⟨π, hπU, fun P hP hU hl hD => frobenius_heckePolynomial_of_trace tg.det hπ P hP hU hl (tg.unr P hP hU hl)
      fun φ hφ => hE P hP φ hU hl ((hsp0 P hP).1.2 fun g hg => hD (Subgroup.mem_inf.1 hg).1) hφ⟩
  · exact (not_alt hkp hGd hsp lv.fin hE (fun B => (p.ne l K L R B hCM hl2 tg.rep tg.det tg.big.1).1) alt).elim

end TotallyRealModularity.FontaineLaffaille
end
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems RankTwoModularityLifting Polynomial RankTwoModularityLifting.UnitaryGaloisTrace
open AutomorphicRepresentationsGL (Cusp)
open NumberField (IsCMField)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace TotallyRealModularity.FontaineLaffaille
namespace u
variable {l : ℕ} [Fact l.Prime]

theorem ex_lift (ρb : Rep 2 (kl l)) : ∃ s : Rep 2 (Ol l), red s = ρb ∧ ∀ g g', ρb g = ρb g' → s g = s g' := by
  have h : ∀ M : GL (Fin 2) (kl l), ∃ X : GL (Fin 2) (Ol l),
      Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) X = M := fun M => by
    obtain ⟨Xm, hXm⟩ : ∃ Xm : Matrix (Fin 2) (Fin 2) (Ol l), Xm.map (IsLocalRing.residue (Ol l)) = M.val :=
      ⟨fun i j => (IsLocalRing.residue_surjective (M.val i j)).choose,
        Matrix.ext fun i j => (IsLocalRing.residue_surjective (M.val i j)).choose_spec⟩
    have hdet : IsUnit Xm.det := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply, hXm]
      exact (M.isUnit.map Matrix.detMonoidHom).ne_zero
    exact ⟨((Matrix.isUnit_iff_isUnit_det Xm).2 hdet).unit, Units.ext hXm⟩
  choose f hf using h
  exact ⟨fun g => f (ρb g), funext fun g => hf (ρb g), fun g g' e => by simp only [e]⟩

theorem cont_s {k : Fld} {ρb : Rep 2 (kl l)} {s : Rep 2 (Ol l)} (hS : Sm (Gal k) ρb) (hh : IsHom (Gal k) ρb)
    (hs : ∀ g g', ρb g = ρb g' → s g = s g') : ContinuousOn (fun g => (gen s g).val.trace) (Gal k) := by
  obtain ⟨N, fd, hN⟩ := hS
  intro g₀ hg₀
  have hW : IsOpen {g : G | g₀⁻¹ * g ∈ Gal N} :=
    (NonsplitFrobeniusTraces.open_Gal fd).preimage (continuous_const.mul continuous_id)
  have ev : (fun g => (gen s g).val.trace) =ᶠ[nhdsWithin g₀ (Gal k)] fun _ => (gen s g₀).val.trace := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds (show g₀⁻¹ * g₀ ∈ Gal N by simp [one_mem])),
      self_mem_nhdsWithin] with g h1 h2
    have h3 : g₀⁻¹ * g ∈ Gal k := mul_mem (inv_mem hg₀) h2
    have e : ρb g = ρb g₀ := by
      have := hh g₀ hg₀ _ h3
      rwa [mul_inv_cancel_left, hN _ h3 h1, mul_one] at this
    simp only [gen, hs g g₀ e]
  exact continuousWithinAt_const.congr_of_eventuallyEq ev rfl

theorem not_trace_inert_frobenius_eq_zero {F L : Fld} [NumberField F] [NumberField L] (hCM : PolarisedDeformation.CM F L) (B : Finset ℕ) {ρb : Rep 2 (kl l)}
    {s : Rep 2 (Ol l)} (hrs : red s = ρb) (hh : IsHom (Gal F) ρb)
    (hc : ContinuousOn (fun g => (gen s g).val.trace) (Gal F)) (hI : Irr (Gal L ⊓ Gal (cyc l)) ρb) :
    ¬ ∀ (P : Ideal Zb) φ, P.IsMaximal → Off B P → ¬ loc F P ≤ Gal L → IsFrob F P φ → (ρb φ⁻¹).val.trace = 0 := by
  subst hrs
  intro hB
  have hHF : Gal L ⊓ Gal (cyc l) ≤ Gal F := inf_le_left.trans (Gal_anti hCM.le)
  have hhom : IsHom (Gal L ⊓ Gal (cyc l)) (red s) := fun a ha b hb => hh a (hHF ha) b (hHF hb)
  have fdF : FiniteDimensional ℚ F := hCM.tr.1
  have hZ := NonsplitFrobeniusTraces.denseF hCM B (NonsplitFrobeniusTraces.closed_res fdF hc)
    fun P φ hP hO hn hφ _ => (NonsplitFrobeniusTraces.tr0 s _).1 (hB P φ hP hO hn hφ)
  obtain ⟨c, hcF, hcL⟩ := NonsplitFrobeniusTraces.exists_conj_F hCM
  have hall : ∀ X : Matrix (Fin 2) (Fin 2) (kl l), ((red s c).val * X).trace = 0 := by
    intro X
    have hX : X ∈ Submodule.span (kl l) ((fun g => (red s g).val) '' (Gal L ⊓ Gal (cyc l) : Subgroup G)) :=
      (burnside (by norm_num) hhom hI) ▸ Submodule.mem_top
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, hh', rfl⟩ := hx
      have e := hh c hcF h (hHF hh')
      have h0 := (NonsplitFrobeniusTraces.tr0 s _).2 (hZ (c * h) (mul_mem hcF (hHF hh')) (fun hm => hcL (by
        simpa using mul_mem hm (inv_mem hh'.1))) (mul_mem hcF (hHF hh')))
      rw [e, Units.val_mul] at h0
      exact h0
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
    | smul c' x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]
  exact Units.ne_zero (red s c) (Matrix.ext fun i j => by
    simpa [Matrix.trace_mul_single] using hall (Matrix.single j i 1))

theorem tr_dense {F L : Fld} [NumberField L] (hCM : PolarisedDeformation.CM F L) {r s : Rep 2 (Ol l)} {B : Finset ℕ} (hr : IsRep (Gal L) r)
    (hc : ContinuousOn (fun g => (gen s g).val.trace) (Gal L))
    (h : ∀ (w : TameTaylorWilesSystems.Pl L) P φ, Gd F ∅ w → Ov w P → Off B P → IsFrob L P φ →
      (red r φ⁻¹).val.trace = (red s φ⁻¹).val.trace) (g : G) (hg : g ∈ Gal L) :
    (red r g).val.trace = (red s g).val.trace := by
  have fdL : FiniteDimensional ℚ L := hCM.fd
  exact (NonsplitFrobeniusTraces.red_tr_eq r s g).2 (TaylorWilesLevels.splitDense F L ∅ B _ hCM
    (NonsplitFrobeniusTraces.closed_res fdL ((NonsplitFrobeniusTraces.cont_tr hr).sub hc))
    (fun w P φ hw hP hB hφ _ => (NonsplitFrobeniusTraces.red_tr_eq r s _).1 (h w P φ hw hP hB hφ)) hg hg)

theorem mkR {H : Subgroup G} {ρb : Rep 2 (kl l)} {r s : Rep 2 (Ol l)} (hs : red s = ρb) (hh : IsHom H ρb)
    (hI : Irr H ρb) (hr : IsRep H r) (e : ∀ g ∈ H, (red r g).val.trace = (ρb g).val.trace) :
    ∃ R : Rep 2 (Ol l), red R = ρb ∧ IsRep H R ∧ ∃ X : GL (Fin 2) (Ol l), ∀ g ∈ H, R g = cj X r g := by
  obtain ⟨X, hX, hXr⟩ := TameTaylorWilesSystems.CommonEigenvectors.lift l 2 H ρb r (by norm_num) hh hI hr e
  have hR : ∀ g ∈ H, (fun g => if g ∈ H then cj X r g else s g) g = cj X r g := fun g hg => if_pos hg
  refine ⟨fun g => if g ∈ H then cj X r g else s g, funext fun g => ?_, ⟨fun a ha b hb => ?_, ?_⟩, X, hR⟩
  · by_cases hg : g ∈ H
    · show Matrix.GeneralLinearGroup.map _ (if g ∈ H then cj X r g else s g) = _
      rw [if_pos hg]; exact hXr g hg
    · show Matrix.GeneralLinearGroup.map _ (if g ∈ H then cj X r g else s g) = _
      rw [if_neg hg, ← hs]; rfl
  · rw [hR _ (mul_mem ha hb), hR a ha, hR b hb]; exact hX.1 a ha b hb
  · exact hX.2.congr fun g hg => by simp only [gen, hR g hg]

theorem trace_eq_of_eq_conj {R r : Rep 2 (Ol l)} {H : Subgroup G} {X : GL (Fin 2) (Ol l)} (h : ∀ g ∈ H, R g = cj X r g) {g : G}
    (hg : g ∈ H) : (gen R g).val.trace = (gen r g).val.trace := by
  rw [tr_gen, tr_gen, h g hg]
  simp only [cj, Units.val_mul]
  rw [show (X⁻¹).val = (↑(X⁻¹) : Matrix (Fin 2) (Fin 2) (Ol l)) from rfl]
  exact congrArg _ (Matrix.trace_units_conj X _)

theorem conj_mem {F L : Fld} (hCM : PolarisedDeformation.CM F L) {s g : G} (hs : s ∈ Gal F) (hn : s ∉ Gal L) (hg : g ∈ Gal L) :
    s * g * s⁻¹ ∈ Gal L :=
  hCM.two _ (mul_mem hs (Gal_anti hCM.le hg)) _ (inv_mem hs) (fun h => hn (by simpa using mul_mem h (inv_mem hg)))
    fun h => hn (by simpa using inv_mem h)

theorem pol_of {L : Fld} (hCM : PolarisedDeformation.CM (PolarisedDeformation.kp L) L) {e : G → Ql l} {a b : Rep 2 (Ql l)}
    (h : ∀ g ∈ Gal L, (a g).val.trace = (b g).val.trace) (hp : PolarisedDeformation.Pol (PolarisedDeformation.kp L) L e b) : PolarisedDeformation.Pol (PolarisedDeformation.kp L) L e a := by
  intro s hs hn g hg
  rw [h _ (conj_mem hCM hs hn hg), h _ (inv_mem hg)]
  exact hp s hs hn g hg

theorem pol_lift {K L : Fld} (hCM : PolarisedDeformation.CM K L) (hkp : PolarisedDeformation.kp L = K) {E : Cf l} {A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R}
    (hh : IsHom (Gal K) r) (hd : KhareWintenbergerLifts.Det E (Gal K) r) :
    PolarisedDeformation.Pol (PolarisedDeformation.kp L) L (fun g => algebraMap _ A.R (PolarisedDeformation.integralCyclotomicChar E g)) r := by
  intro s hs _ g hg
  rw [hkp] at hs
  have hgK := Gal_anti hCM.le hg
  have e : (r (s * g * s⁻¹)).val.trace = (r g).val.trace := by
    rw [hh _ (mul_mem hs hgK) _ (inv_mem hs), hh _ hs _ hgK, AuxiliaryPlaceSet.hom_inv hh hs]
    exact Matrix.trace_units_conj _ _
  rw [e, AuxiliaryPlaceSet.hom_inv hh hgK, ← AuxiliaryPlaceSet.tr_inv (r g), show (2 - 1 : ℕ) = 1 from rfl, pow_one, ← mul_assoc,
    hd g hgK, one_mul]

theorem lim_le {E : Cf l} {H H' : Subgroup G} (e : H' = H) {ρb : Rep 2 (kl l)} {A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R}
    {S S' : Rep 2 (Ol l) → Prop} (h : PolarisedDeformation.Lim H ρb A r S) (hS : ∀ σ, S σ → S' σ) : PolarisedDeformation.Lim H' ρb A r S' := by
  subst e
  obtain ⟨B, σ, u, γ, Z, a, b, c, d, f⟩ := h
  exact ⟨B, σ, u, γ, Z, a, b, c, d, fun y hy σ' hp => hS _ (f y hy σ' hp)⟩

theorem box_res {K L : Fld} (fK : FiniteDimensional ℚ K) (fL : FiniteDimensional ℚ L) (hKL : K ≤ L) {σ : Rep 2 (Ol l)}
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (h : TameTaylorWilesSystems.Box 2 1 K P σ) : TameTaylorWilesSystems.Box 2 1 L P σ := by
  obtain ⟨c, M, d, bd⟩ := h
  have rep : IsRep (loc K P) σ := c.1.2.2.2
  have W := BreuilKisin.deformationRing_hypotheses_holds.L.res 2 l K L P σ σ ⟨fK, hP, hl⟩ ⟨fL, hP, hl⟩ (AuxiliaryPlaceSet.loc_le hKL P) rep
    (rep.mono (AuxiliaryPlaceSet.loc_le hKL P)) ⟨1, fun h _ => by simp⟩
  exact ⟨W.1 c, M, W.2 M d, bd⟩

end u

theorem u.finitenessInCharacteristicL_implication : FinUOf := by
  intro hL hG p
  refine ⟨11, fun l _ K E₀ _ ι U π ρb bs hC hu hs lv hπ hA hh hB hcx hU => ?_⟩
  by_cases hS : Sm (Gal K) ρb
  swap
  · exact ⟨⊥, inferInstance, fun E _ _ A r _ _ hlift => (hS (TameTaylorWilesSystems.TameRingComponents.over_of hlift).2.1).elim⟩
  set L : Fld := K ⊔ E₀ with hLd
  have fd : PolarisedDeformation.Fd L := bs.2.2.1
  have hkp : PolarisedDeformation.kp L = K := bs.2.2.2
  haveI : FiniteDimensional ℚ L := fd.1.fd
  haveI : NumberField L := {}
  haveI : IsCMField L := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.placesAndPrimesCM_holds L fd).some
  letI : Algebra K L := (IntermediateField.inclusion (le_sup_left : K ≤ K ⊔ E₀)).toRingHom.toAlgebra
  have hkl : IsChainCMExtension K L := ⟨fun _ => rfl, fd, hkp⟩
  obtain ⟨hCM, hrk, hsp0, hGd, -⟩ := RankTwoModularityLifting.dict K E₀ L rfl bs
  have hsp := fun P hP => (hsp0 P hP).2
  have hLK := gal_le hCM.le
  have fK : FiniteDimensional ℚ K := bs.1.1
  have lru := u.large_unramified_split_compositum hkp (by omega) hu hs
  obtain ⟨hfin, S, hCv, hFrS, ha, hb⟩ := u.places_dictionary_at_level hkp lv
  obtain ⟨s, hsr, hsc⟩ := u.ex_lift ρb
  have hcK := u.cont_s hS hh hsc
  have hne : ∀ w ∈ S, ∀ P, Ov w P → (l : Zb) ∉ P := fun w hw P h => lv.ne P (ha w hw P h)
  obtain ⟨Q, Cc, 𝒟, r, x₀, hDec, hSoft, hrG, hrD, hrC, hOcc0, B0, hB0⟩ := u.start hG p hkl rfl bs ι (by omega) hs lv hπ hA
    hfin hCv hne hFrS fun B => u.not_trace_inert_frobenius_eq_zero hCM B hsr hh hcK hB.1
  have hAS := adm_S hCv
  have obj567 : 𝒟.uc.OccursAtTameParahoricLevel l x₀ := live_of_occ_iw hAS hne hOcc0
  have hrep := hrG.cont x₀ obj567
  have hTr : ∀ g ∈ Gal L, (red (r x₀) g).val.trace = (ρb g).val.trace := by
    have := u.tr_dense hCM hrep (hcK.mono hLK) (B := B0) fun w P φ a b c d => by rw [hsr]; exact hB0 w P φ a b c d
    rwa [hsr] at this
  have hIL : Irr (Gal L) ρb := PolarisedDeformation.hu.irr_mono inf_le_left hB.1
  obtain ⟨R, rfl, hRrep, X, hX⟩ := u.mkR hsr (fun a ha b hb => hh a (hLK ha) b (hLK hb)) hIL hrep hTr
  have hTriv : Triv S (red R) := ⟨hCv.gd, hCv.ap, hne, fun w hw P h => (AuxiliaryPlaceSet.loc_le le_sup_left P).trans (lv.q P (ha w hw P h)),
    fun w hw P h g hg => hU P (ha w hw P h) g (AuxiliaryPlaceSet.loc_le le_sup_left P hg)⟩
  have polarization_condition : PolarisedDeformation.Pol (PolarisedDeformation.kp L) L (eps l) (gen R) := u.pol_of (hkp.symm ▸ hCM) (fun g hg => u.trace_eq_of_eq_conj hX hg) (hrG.pol x₀ obj567)
  obtain ⟨Φ₀, ⟨hV0, hSQ0⟩, h00⟩ := (Submodule.ne_bot_iff _).1 hOcc0
  have hnU : ∀ P, (∀ w ∈ S, ∀ P', Ov w P' → ¬ Same (PolarisedDeformation.kp L) P' P) → P ∉ U := fun P hn hPU => by
    obtain ⟨w, hw, P', h', e⟩ := hb P hPU
    exact hn w hw P' h' (by rw [hkp]; exact e)
  have hunr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (∀ w ∈ S, ∀ P', Ov w P' → ¬ Same (PolarisedDeformation.kp L) P' P) → Unram L P R := by
    intro P hP hl hn g hg
    have hu0 : Unram L P (r x₀) := by
      by_cases hsp' : PolarisedDeformation.Spl L P
      · have hw := UnitaryFormTowers.liesOver_place₂ (K := L) hP
        have hF := (hFrS _ P hw).2 ⟨hsp', hnU P hn⟩
        exact (hrG.sph x₀ _ P obj567 hF.1 hw hl ((Submodule.ne_bot_iff _).2
          ⟨Φ₀, ⟨hV0, (p.pk 2 l L ι 𝒟.uc r S (iwahoriLevelType L 2) 1 hAS).1 _ hF hSQ0⟩, h00⟩)).1
      · exact hrG.inert x₀ P obj567 hP hl hsp'
    rw [hX g hg.2]
    simp [cj, hu0 g hg]
  obtain ⟨-, E₁, hE₁, hall⟩ := hL l L ι 𝒟.uc r S R x₀ fd.1 lru hrG (hrC (red R) hB hcx) hB hTriv hOcc0 hTr hRrep polarization_condition hunr
  refine ⟨E₁, hE₁, fun E hE fE A r' _ _ hlift hdet hunr' hbox huni => ?_⟩
  refine hall E hE fE A r' ⟨fun a ha b hb => hlift.hom a (hLK ha) b (hLK hb), TameTaylorWilesSystems.TameRingComponents.rep_continuous_mono hlift.cont hLK,
    fun g hg => hlift.red g (hLK hg)⟩ (u.pol_lift hCM hkp hlift.hom hdet) ?_ ?_ ?_
  · intro P hP hl hn g hg
    exact hunr' P hP (hnU P hn) hl g ⟨hg.1, hLK hg.2⟩
  · intro P hP hl
    exact u.lim_le (hsp P hP (lru.2.2 P hP hl)).2.1 (hbox P hP hl) fun σ h => u.box_res fK inferInstance le_sup_left hP hl h
  · intro w hw P hP
    have hPU := ha w hw P hP
    exact u.lim_le (hsp P (lv.max P hPU) ((AuxiliaryPlaceSet.spl_iff hkp P).2 (lv.spl P hPU))).2.1 (huni P hPU)
      fun σ h g hg => h g ⟨hg.1, hLK hg.2⟩

end TotallyRealModularity.FontaineLaffaille
end
end
section

namespace TotallyRealModularity.FontaineLaffaille

theorem uGalUOf : UGalUOf := fun I d hK => u.exists_unitary_galoisRep_det_crystalline I d hK

theorem lift1Of : Lift1Of := u.unramifiedLiftingStep_implication

theorem finUOf : FinUOf := u.finitenessInCharacteristicL_implication

end TotallyRealModularity.FontaineLaffaille

end
