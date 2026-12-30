import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.FrobeniusApproximation
import Gln.Functoriality.SmallRank.NumberFields.CMFields.SplitDegreeOnePlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.AdmissibleCharacters.Places
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.TraceComparisonCM.GenericElement
import Gln.Functoriality.SmallRank.ClassFieldTheory.Chebotarev.DegreeOnePlaces
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.AdmissibleCharacterExistence DerivedPatching.AbelianFunctionsCommutators

noncomputable section
namespace DerivedPatching.W.AdmissibleCharacterUnramifiedPrime
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

theorem prime_w {ρb : Rep 2 (kl l)} {N : Fld} (fd : FiniteDimensional ℚ N) (h : Res F E ρb) (hpe : PrimeEx)
    (B : Finset ℕ) : ∃ (r : ℕ) (q : Pl F), r.Prime ∧ r ∉ B ∧ r ≡ 1 [MOD 53] ∧ qw q = r ∧
      ∀ P : Ideal Zb, P.IsMaximal → (r : Zb) ∈ P → Ine P ≤ Gal F ∧ Ine P ≤ Gal N ∧ ∀ g ∈ Ine P, ρb g = 1 := by
  obtain ⟨B₁, hB₁⟩ := DworkFamily.CharacterTwistImage.ram_B fd
  obtain ⟨r, q, hr, hrB, h1, h2, hI⟩ := hpe l E F ρb h (B ∪ B₁)
  refine ⟨r, q, hr, fun e => hrB (Finset.mem_union_left _ e), h1, h2, fun P hm hrP =>
    ⟨(hI P hm hrP).1, hB₁ P hm fun p hp pp hpP => ?_, (hI P hm hrP).2⟩⟩
  have hne : p ≠ r := fun e => hrB (Finset.mem_union_right _ (e ▸ hp))
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes pp hr).2 hne)
  have e' := congrArg (Int.cast : ℤ → Zb) e
  push_cast at e'
  have m := add_mem (P.mul_mem_left (a : Zb) hpP) (P.mul_mem_left (b : Zb) hrP)
  rw [e'] at m
  exact hm.ne_top ((Ideal.eq_top_iff_one _).2 m)

theorem auxiliaryCondition₂ : NoncongruentPrimeExists := by
  intro l _ ι E E' F _ _ D ρb c w₀ X θ R N₁ N₂ hP hb U Z hU
  have hcm := hP.res.bs.2.2
  have fd : FiniteDimensional ℚ F := hcm.fd
  obtain ⟨s, hs, hs'⟩ := ex_s hcm
  have hcj : ∀ g, g ∈ Gal F ↔ s * g * s⁻¹ ∈ Gal F := RankTwoModularityLifting.FiniteOrderCharacterChoice.conj_iff hcm hs hs'
  obtain ⟨fN, hFN, gN⟩ := hP.two.n1
  obtain ⟨h, hc₁, d1, d2⟩ := hP.two.big s hs hs'
  have hGN : Gal N₁ ≤ Gal F := DworkFamily.M.MonodromyResidueSums.gal_anti hFN
  have hc : h ∈ ⁅Gal F, Gal F⁆ := Subgroup.commutator_mono hGN hGN hc₁
  have hF := comm_le hc
  have hN := comm_le hc₁
  obtain ⟨Θ₁, a1, ⟨M₁, f1, l1⟩, t1⟩ := LocalGlobalTorsion.T.cft_holds F c.T.R (productRayClassChar c θ) hP.fin
  obtain ⟨Θ₂, a2, ⟨M₂, f2, l2⟩, t2⟩ := LocalGlobalTorsion.T.cft_holds F _ (ray hU) (ray_fin hU)
  obtain ⟨hom, ⟨M₃, f3, l3⟩, -⟩ := hP.res.ovr
  obtain ⟨z, hz⟩ := ex_root (l := l) (Fact.out : l.Prime).pos
  obtain ⟨Bd, hBd⟩ := unr_fin (ray hU)
  have hzi : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  let M₄ : Fld := IntermediateField.adjoin ℚ {z}
  have f4 : FiniteDimensional ℚ M₄ := IntermediateField.adjoin.finiteDimensional hzi
  have := f1
  have := f2
  have := f3
  have := fN
  obtain ⟨N, fdN, hle, hn⟩ := exists_normal (F ⊔ M₁ ⊔ M₂ ⊔ M₃ ⊔ M₄ ⊔ N₁)
  have hNK : Gal N ≤ Gal M₁ ⊓ Gal M₂ ⊓ Gal M₃ ⊓ Gal M₄ := le_inf (le_inf (le_inf
    (DworkFamily.M.MonodromyResidueSums.gal_anti (le_trans (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))) hle))
    (DworkFamily.M.MonodromyResidueSums.gal_anti (le_trans (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))) hle)))
    (DworkFamily.M.MonodromyResidueSums.gal_anti (le_trans (le_sup_right.trans (le_sup_left.trans le_sup_left)) hle)))
    (DworkFamily.M.MonodromyResidueSums.gal_anti (le_trans (le_sup_right.trans le_sup_left) hle))
  obtain ⟨w, P, φ, hw, hne, o, hφ, L1, kN⟩ :=
    ChebotarevSecondField.near_w (D.B ∪ X ∪ R ∪ Z ∪ Bd) fdN (DworkFamily.M.MonodromyResidueSums.gal_anti (le_trans le_sup_right hle)) hGN hn hN hs hs'
  have k1 := hNK kN
  have k2 := hNK (hn s _ kN)
  rw [show s * (h⁻¹ * φ⁻¹) * s⁻¹ = (s * h * s⁻¹)⁻¹ * (s * φ⁻¹ * s⁻¹) by group] at k2
  simp only [Finset.mem_union, not_or] at hw
  obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := hw
  have hx : φ⁻¹ ∈ Gal F := inv_mem hφ.1
  have hx' := (hcj _).1 hx
  have hh' := (hcj _).1 hF
  have cpp : cP (E := F) (cP (E := F) w) = w := AutomorphyLiftingStatement.cPl_cPl w
  have cB : cP (E := F) w ∉ D.B := fun e => b1 (cpp ▸ hP.ok.cj.1 _ e)
  have cX : cP (E := F) w ∉ X := fun e => b2 (cpp ▸ hP.xc _ e)
  have cR : cP (E := F) w ∉ R := fun e => b3 (cpp ▸ (hb.cj _ e).1)
  have sub := hP.ok.sub.2.2
  have o' : TameTaylorWilesSystems.Ov (cP (E := F) w) (s • P) := by
    have := TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_conjPlace_smul o hs hs'
    rwa [UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply] at this
  have f' : IsFrob F (s • P) (s * φ * s⁻¹) := AutomorphicRepresentationsGL.frob_conj AutomorphicRepresentationsGL.GaloisRepresentationBasics.satRes' fd hcj o.1 hφ
  have ei : (s * φ * s⁻¹)⁻¹ = s * φ⁻¹ * s⁻¹ := by group
  have L2 : Dec (s • P) ≤ Gal N₁ := fun d hd => by
    simpa [mul_assoc] using gN.2 s hs _ (L1 (mem_Dec_smul.1 hd))
  have e1 : c.eta θ w (D.ϖ w) = 1 := by
    rw [← productRayClassChar_loc]
    exact unif_one _ fd t1 o hφ ((lc_eq l1 hF hx k1.1.1.1).trans (hom_comm a1 hc))
      (productRayClassChar_unramified (hP.unr w b2 fun e => b1 (sub e)) (hb.unr w b3)) _ (hP.ok.unif w)
  have e1' : c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)) = 1 := by
    rw [← productRayClassChar_loc]
    refine unif_one _ fd t1 o' f' ?_
      (productRayClassChar_unramified (hP.unr _ cX fun e => cB (sub e)) (hb.unr _ cR)) _ (hP.ok.unif _)
    rw [ei]
    exact (lc_eq l1 hh' hx' k2.1.1.1).trans (hom_comm (hom_conj a1 hcj) hc)
  have e2 := unif_one _ fd t2 o hφ ((lc_eq l2 hF hx k1.1.1.2).trans (hom_units a2 hc)) (hBd w b5) _ (hP.ok.unif w)
  have hl : (l : Zb) ∉ P := fun e => b1 (sub (show (l : 𝓞 F) ∈ w.asIdeal by
    rw [← o.2]
    exact Ideal.mem_comap.2 (by simpa using e)))
  have fz : φ z = z := by
    have u : (h⁻¹ * φ⁻¹) z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 k1.2 z
      (IntermediateField.subset_adjoin _ _ rfl)
    have hfix := fix_comm (Fact.out : l.Prime).pos hz hc
    have : φ⁻¹ z = z := by
      have e : φ⁻¹ = h * (h⁻¹ * φ⁻¹) := by group
      rw [e, AlgEquiv.mul_apply, u, hfix]
    calc φ z = φ (φ⁻¹ z) := by rw [this]
      _ = z := by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  have l3' : ∀ g ∈ Gal F, ∀ u ∈ Gal F, u ∈ Gal M₃ → ρb (g * u) = ρb g := fun g hg u hu hM => by
    rw [hom g hg u hu, l3 u hu hM, mul_one]
  have m1 : ρb φ⁻¹ = ρb h := lc_eq l3' hF hx k1.1.2
  have m2 : ρb (s * φ⁻¹ * s⁻¹) = ρb (s * h * s⁻¹) := lc_eq l3' hh' hx' k2.1.2
  have r1 := hP.residueDatum w b1 hne P φ o hφ (Or.inl L1)
  have r2 := hP.residueDatum _ cB (by rw [cpp]; exact hne.symm) _ _ o' f' (Or.inl L2)
  rw [m1] at r1
  rw [ei, m2] at r2
  obtain ⟨H, H1, H2⟩ := p4_res c θ w e1 e1' (q_one o hl hφ hz fz) r1 r2
  refine ⟨w, ?_, hne, ray_ex (y := (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (D.ϖ w)).2) ?_, q_one o hl hφ hz fz, H, H1, ?_⟩
  · simp only [Finset.mem_union, not_or]
    exact ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩
  · simpa [RC.loc, ray] using e2
  · rw [H2]
    exact mul_ne_zero (two_sub _ (det_one hom hc) d1)
      (two_sub _ (det_one (ρb := fun g => ρb (s * g * s⁻¹)) (hom_conj hom hcj) hc) d2)
end DerivedPatching.W.AdmissibleCharacterUnramifiedPrime
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.AdmissibleCharacterExistence

noncomputable section
namespace DerivedPatching.W.AdmissibleCharacterUnramifiedPrime
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

def ThetaW : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X Z Av : Finset (Pl F)) (χ : ∀ w : Pl F, Fv w → (OE E')ˣ)
  (N₁ N₂ : Fld), WeightZeroPiece ι ρb c w₀ X N₁ N₂ → Disjoint Z X → (∀ w ∈ Z, w ∉ UnitaryTraceFormula.ovP F l) → (∀ w ∈ Z, cP (E := F) w ≠ w) →
  (∀ w ∈ Z, ∃ n : ℕ, n.Prime ∧ n ≠ 2 ∧ n ≠ l ∧ (∀ y, χ w y ^ n = 1) ∧ (∀ y z, y ≠ 0 → z ≠ 0 → χ w (y * z) = χ w y * χ w z) ∧
    ∀ y, Valued.v (y - 1) < 1 → χ w y = 1) →
  ∃ (θ : RC F (OE E')) (R : Finset (Pl F)) (q : Pl F), (∀ w ∈ Z, ∀ y, y ≠ 0 → θ.loc w y = χ w y) ∧
    (∀ w ∈ R, w ∈ Av → w ∈ Z ∨ cP (E := F) w ∈ Z) ∧ q ∈ R ∧ q ∉ Av ∧ ¬ θ.Unr q ∧ θ.Unr (cP (E := F) q) ∧
    Base c X θ R ∧ TwistWithUnramifiedPrime N₁ ρb X θ R

set_option maxHeartbeats 1600000 in
theorem theta (hchr : T.Chr) (hsd : SplitDeg1) (hpe : PrimeEx) (hl53 : TameCharacterOrder53) : ThetaW := by
  intro l _ ι E E' F _ _ D ρb c w₀ X Z Av χ N₁ N₂ hP hZX hZl hZc hχ
  choose! nw hnw using hχ
  let S₀ : Finset (Pl F) := Av ∪ X ∪ Z
  let B : Finset ℕ := ((S₀.image fun w => qw w).biUnion Nat.primeFactors) ∪ {l, 53}
  have hlB : l ∈ B := Finset.mem_union_right _ (by simp)
  have h53B : 53 ∈ B := Finset.mem_union_right _ (by simp)
  have hmB : ∀ {w : Pl F} {p : ℕ}, w ∈ S₀ → p.Prime → (p : 𝓞 F) ∈ w.asIdeal → p ∈ B :=
    fun hw hp h => Finset.mem_union_left _ (mem_B hw hp h)
  have hAv : ∀ {w}, w ∈ Av → w ∈ S₀ := fun h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hXS : ∀ {w}, w ∈ X → w ∈ S₀ := fun h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have hZS : ∀ {w}, w ∈ Z → w ∈ S₀ := fun h => Finset.mem_union_right _ h
  obtain ⟨r, q, hr, hrB, hr53, hq, hrI⟩ := prime_w hP.two.n1.1 hP.res hpe B
  have hqr : (r : 𝓞 F) ∈ q.asIdeal := hq ▸ residueCard_mem_asIdeal q
  have hqP : (qw q).Prime := hq ▸ hr
  obtain ⟨χ5, χ5t, u, hu1, hu5⟩ := hl53 F q hqP (hq ▸ hr53)
  let Pr : Finset (Pl F) := (places_fin r hr.ne_zero).toFinset
  have hPr : ∀ w, w ∈ Pr ↔ (r : 𝓞 F) ∈ w.asIdeal := fun w => by simp [Pr]
  have hqPr : q ∈ Pr := (hPr q).2 hqr
  have hrS : ∀ w ∈ S₀, (r : 𝓞 F) ∉ w.asIdeal := fun w hw h => hrB (hmB hw hr h)
  have hZPr : ∀ w ∈ Z, w ∉ Pr := fun w hw h => hrS w (hZS hw) ((hPr w).1 h)
  have h53p : Nat.Prime 53 := by norm_num
  have hl60 : 60 < l := hP.big
  let Ns0 : Finset ℕ := (Z.filter fun w => HasPrimeOrderComponent χ w (nw w)).image nw
  let Ns : Finset ℕ := insert 53 Ns0
  have hz53 : ∃ ζ : (OE E')ˣ, IsPrimitiveRoot ζ 53 := by
    obtain ⟨ζ, hζ⟩ := hP.ζ
    exact ⟨(hζ.isUnit (by norm_num)).unit, IsPrimitiveRoot.coe_units_iff.1 (by simpa using hζ)⟩
  have hNs : ∀ n ∈ Ns, n.Prime ∧ n ≠ 2 ∧ n ≠ l ∧ ∃ ζ : (OE E')ˣ, IsPrimitiveRoot ζ n := fun n hn => by
    rcases Finset.mem_insert.1 hn with e | hn
    · subst e
      exact ⟨h53p, by norm_num, by omega, hz53⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨hw, hg⟩ := Finset.mem_filter.1 hw
      exact ⟨(hnw w hw).1, (hnw w hw).2.1, (hnw w hw).2.2.1, prim_ex hg⟩
  have htame : ∀ w ∈ Z, ∀ y, Valued.v (y - 1) < 1 → χ w y = 1 := fun w hw => (hnw w hw).2.2.2.2.2
  have hex : ∀ n, ∃ T : RC F (OE E'), n ∈ Ns → PrimeOrderCharacterProperties χ Z Pr B nw q n T ∧
      (n = 53 → ∃ x : (OE E')ˣ, (∀ k : ℕ, x ^ k = 1 → 53 ∣ k) ∧ T.loc q u = x) := fun n => by
    by_cases hn : n ∈ Ns
    · obtain ⟨p1, p2, -, p4⟩ := hNs n hn
      by_cases h53 : n = 53
      · subst h53
        obtain ⟨T, hT, hTq⟩ := exists_primeOrderCharacterProperties hchr 53 p1 p2 (zeta_prim p4) χ Z Pr B nw q hZPr hqPr htame (at1 q χ5)
          (fun w _ ho => singlePlaceCharacter_of_ne χ5 (ho.resolve_right (by simp))) (fun w _ y hy => by
            by_cases e : w = q
            · subst e
              rw [singlePlaceCharacter_self]; exact χ5t y hy
            · rw [singlePlaceCharacter_of_ne χ5 e]; rfl)
        refine ⟨T, fun _ => ⟨hT, fun _ => ⟨iota (zeta_prim p4) (χ5 u), fun k hk => ?_, ?_⟩⟩⟩
        · rw [← map_pow] at hk
          have h1 : χ5 u ^ k = 1 := iota_inj (zeta_prim p4) (by rw [hk, map_one])
          have h2 : orderOf (χ5 u) = 53 := by
            haveI : NeZero 53 := ⟨by norm_num⟩
            rcases h53p.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (pow_zmod 53 (χ5 u))) with e | e
            · exact absurd (orderOf_eq_one_iff.1 e) hu5
            · exact e
          exact h2 ▸ orderOf_dvd_of_pow_eq_one h1
        · rw [hTq, singlePlaceCharacter_self]
      · obtain ⟨T, hT, -⟩ := exists_primeOrderCharacterProperties hchr n p1 p2 (zeta_prim p4) χ Z Pr B nw q hZPr hqPr htame (fun _ => 1)
          (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        exact ⟨T, fun _ => ⟨hT, fun e => absurd e h53⟩⟩
    · exact ⟨rcOne F _, fun e => absurd e hn⟩
  choose Ts hTs using hex
  let θ : RC F (OE E') := rcProd Ns Ts
  have h53N : 53 ∈ Ns := Finset.mem_insert_self _ _
  have hθZ : ∀ w ∈ Z, ∀ y, y ≠ 0 → θ.loc w y = χ w y := fun w hw y y0 => by
    have e : ∀ n ∈ Ns, (Ts n).loc w y = if nw w = n ∧ HasPrimeOrderComponent χ w n then χ w y else 1 := fun n hn => by
      simpa using (hTs n hn).1.2.1 w hw (Units.mk0 y y0)
    rw [show θ.loc w y = _ from loc_prod Ns Ts w y, Finset.prod_congr rfl e]
    by_cases hG : HasPrimeOrderComponent χ w (nw w)
    · have hm : nw w ∈ Ns := Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hw, hG⟩))
      rw [Finset.prod_eq_single (nw w) (fun b _ hb => if_neg fun h => hb h.1.symm)
        (fun h => absurd hm h), if_pos ⟨rfl, hG⟩]
    · have h1 : χ w y = 1 := by
        by_contra hne
        exact hG ⟨(hnw w hw).1, (hnw w hw).2.2.2.1, (hnw w hw).2.2.2.2.1, y, y0, hne⟩
      rw [h1]
      exact Finset.prod_eq_one fun n _ => by
        split_ifs with hc
        · rfl
        · rfl
  have hθP : ∀ w ∈ Pr, w ≠ q → θ.Unr w := fun w hw hne =>
    unr_prod fun n hn y hy => by
      have y0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
      simpa using (hTs n hn).1.2.2.1 w hw (Units.mk0 y y0) (Or.inl hne)
  obtain ⟨x, hx, hx'⟩ := (hTs 53 h53N).2 rfl
  have hθq : θ.loc q u = x := by
    rw [show θ.loc q u = _ from loc_prod Ns Ts q u, Finset.prod_eq_single 53 (fun b hb hne => ?_)
      (fun h => absurd h53N h), hx']
    exact (hTs b hb).1.2.2.1 q hqPr u (Or.inr hne)
  have hx1 : x ≠ 1 := fun e => by
    have := hx 1 (by rw [pow_one, e])
    omega
  have hnq : ¬ θ.Unr q := fun h => hx1 (by rw [← hθq]; exact h u hu1)
  have hnew : ∀ w ∉ Z ∪ Pr, ¬ θ.Unr w → (qw w).Prime ∧ qw w ∉ B ∧
      ∀ P : Ideal Zb, P.IsMaximal → ((qw w : ℕ) : Zb) ∈ P → Ine P ≤ Gal F := fun w hw hn => by
    by_contra hc
    exact hn (unr_prod fun n hm => by
      by_contra hu
      exact hc ((hTs n hm).1.2.2.2.2 w hw hu))
  have hθt : ∀ w y, Valued.v (y - 1) < 1 → θ.loc w y = 1 := fun w y hy => by
    rw [show θ.loc w y = _ from loc_prod Ns Ts w y]
    exact Finset.prod_eq_one fun n hn => (hTs n hn).1.2.2.2.1 w y hy
  obtain ⟨S, hS⟩ := ram_fin θ
  let R0 : Finset (Pl F) := S.filter fun w => ¬ θ.Unr w
  let R : Finset (Pl F) := Z ∪ Z.image (fun w => cP (E := F) w) ∪ R0 ∪ R0.image (fun w => cP (E := F) w)
  have hR0 : ∀ w, ¬ θ.Unr w → w ∈ R0 := fun w h =>
    Finset.mem_filter.2 ⟨by_contra fun e => h (hS w e), h⟩
  have hcc : ∀ w : Pl F, cP (E := F) (cP (E := F) w) = w := fun w => AutomorphyLiftingStatement.cPl_cPl w
  let Gp : Pl F → Prop := fun w => cP (E := F) w ≠ w ∧ w ∉ UnitaryTraceFormula.ovP F l ∧ w ∉ X
  have hGc : ∀ w, Gp w → Gp (cP (E := F) w) := fun w ⟨h1, h2, h3⟩ =>
    ⟨by rw [hcc]; exact h1.symm, fun e => h2 ((natCast_mem_conjugatePlace₃ w l).1 e),
      fun e => h3 (by simpa [hcc] using hP.xc _ e)⟩
  have hGZ : ∀ w ∈ Z, Gp w := fun w hw =>
    ⟨hZc w hw, hZl w hw, fun e => Finset.disjoint_left.1 hZX hw e⟩
  have hlr : (l : 𝓞 F) ∉ q.asIdeal := fun e => by
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) hqP).1 (dvd_residueCard Fact.out e)
    exact hrB (by rw [← hq, ← this]; exact hlB)
  have hGq : Gp q := ⟨hsd F q hqP (fun P hm h => (hrI P hm (by rwa [hq] at h)).1), hlr,
    fun e => hrS q (hXS e) hqr⟩
  have hGn : ∀ w, (qw w).Prime → qw w ∉ B → (∀ P : Ideal Zb, P.IsMaximal → ((qw w : ℕ) : Zb) ∈ P → Ine P ≤ Gal F) →
      Gp w ∧ w ∉ S₀ := fun w h1 h2 h3 => by
    have hS' : w ∉ S₀ := fun e => h2 (hmB e h1 (residueCard_mem_asIdeal w))
    refine ⟨⟨hsd F w h1 h3, fun e => ?_, fun e => hS' (hXS e)⟩, hS'⟩
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) h1).1 (dvd_residueCard Fact.out e)
    exact h2 (this ▸ hlB)
  have hcl : ∀ w ∈ R0, w ∈ Z ∨ w = q ∨ (Gp w ∧ w ∉ S₀ ∧ cP (E := F) w ∉ S₀) := fun w hw => by
    have hn := (Finset.mem_filter.1 hw).2
    by_cases hz : w ∈ Z
    · exact Or.inl hz
    by_cases hp : w ∈ Pr
    · by_cases e : w = q
      · exact Or.inr (Or.inl e)
      · exact absurd (hθP w hp e) hn
    · obtain ⟨h1, h2, h3⟩ := hnew w (by simp [hz, hp]) hn
      obtain ⟨g1, g2⟩ := hGn w h1 h2 h3
      exact Or.inr (Or.inr ⟨g1, g2, fun e => h2 (hmB e h1 ((natCast_mem_conjugatePlace₃ w _).2 (residueCard_mem_asIdeal w)))⟩)
  have hGR : ∀ w ∈ R0, Gp w := fun w hw => by
    rcases hcl w hw with h | h | h
    · exact hGZ w h
    · exact h ▸ hGq
    · exact h.1
  have hRcases : ∀ w ∈ R, w ∈ Z ∨ (∃ z ∈ Z, cP (E := F) z = w) ∨ w ∈ R0 ∨ ∃ z ∈ R0, cP (E := F) z = w := fun w hw => by
    simp only [R, Finset.mem_union, Finset.mem_image] at hw
    rcases hw with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hcR : ∀ w ∈ R, cP (E := F) w ∈ R := fun w hw => by
    simp only [R, Finset.mem_union, Finset.mem_image]
    rcases hRcases w hw with h | ⟨z, hz, rfl⟩ | h | ⟨z, hz, rfl⟩
    · exact Or.inl (Or.inl (Or.inr ⟨w, h, rfl⟩))
    · rw [hcc]; exact Or.inl (Or.inl (Or.inl hz))
    · exact Or.inr ⟨w, h, rfl⟩
    · rw [hcc]; exact Or.inl (Or.inr hz)
  have hqR0 : q ∈ R0 := hR0 q hnq
  have hqR : q ∈ R := by
    simp only [R, Finset.mem_union]
    exact Or.inl (Or.inr hqR0)
  have hqAv : ∀ w, (r : 𝓞 F) ∈ w.asIdeal → w ∉ S₀ := fun w h e => hrS w e h
  refine ⟨θ, R, q, hθZ, fun w hw hA => ?_, hqR, fun e => hqAv q hqr (hAv e), hnq,
    hθP _ ((hPr _).2 ((natCast_mem_conjugatePlace₃ q r).2 hqr)) hGq.1, ⟨?_, hθt, fun w hw => ?_, fun w hw => ?_⟩, ?_⟩
  · rcases hRcases w hw with h | ⟨z, hz, rfl⟩ | h | ⟨z, hz, rfl⟩
    · exact Or.inl h
    · rw [hcc]; exact Or.inr hz
    · rcases hcl w h with h' | h' | h'
      · exact Or.inl h'
      · exact absurd (hAv hA) (hqAv w (h' ▸ hqr))
      · exact absurd (hAv hA) h'.2.1
    · rcases hcl z hz with h' | h' | h'
      · rw [hcc]; exact Or.inr h'
      · subst h'
        exact absurd (hAv hA) (hqAv _ ((natCast_mem_conjugatePlace₃ _ r).2 hqr))
      · exact absurd (hAv hA) h'.2.2
  · refine ⟨∏ n ∈ Ns, n, fun hd => ?_, fun a => ?_⟩
    · obtain ⟨n, hn, hd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime Fact.out) _).1 hd
      exact (hNs n hn).2.2.1 ((Nat.prime_dvd_prime_iff_eq Fact.out (hNs n hn).1).1 hd).symm
    · show (∏ n ∈ Ns, (Ts n).η) a ^ _ = 1
      rw [MonoidHom.finsetProd_apply, ← Finset.prod_pow]
      refine Finset.prod_eq_one fun n hn => ?_
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun n : ℕ => n) hn
      rw [hk, pow_mul, (hTs n hn).1.1 a, one_pow]
  · by_contra hu
    have := hR0 w hu
    exact hw (by simp only [R, Finset.mem_union]; exact Or.inl (Or.inr this))
  · refine ⟨hcR w hw, ?_⟩
    rcases hRcases w hw with h | ⟨z, hz, rfl⟩ | h | ⟨z, hz, rfl⟩
    · exact hGZ w h
    · exact hGc z (hGZ z hz)
    · exact hGR w h
    · exact hGc z (hGR z hz)
  · refine ⟨r, q, hr, fun e => hrB (e ▸ hlB), fun e => hrB (e ▸ h53B), hq, hqR, fun P hm h => hrI P hm h,
      fun w hw => ⟨fun e => hqAv w hw (hXS e), fun hne => hθP w ((hPr w).2 hw) hne⟩, u, hu1, fun k hk => ?_⟩
    rw [hθq] at hk
    exact hx k hk

end DerivedPatching.W.AdmissibleCharacterUnramifiedPrime
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.AdmissibleCharacterExistence

noncomputable section
namespace DerivedPatching.W.AdmissibleCharacterUnramifiedPrime
variable {l : ℕ} [Fact l.Prime] {E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]

theorem tw_sq {N : Fld} {ρb : Rep 2 (kl l)} {X : Finset (Pl F)} {θ : RC F (OE E')} {R : Finset (Pl F)}
    (h : TwistWithUnramifiedPrime N ρb X θ R) : TwistWithUnramifiedPrime N ρb X θ.sq R := by
  obtain ⟨r, q, hr, hrl, hr53, hq, hqR, hI, hU, u, hu, h53⟩ := h
  refine ⟨r, q, hr, hrl, hr53, hq, hqR, hI, fun w hw => ⟨(hU w hw).1, fun hne y hy => ?_⟩, u, hu, fun k hk => ?_⟩
  · rw [loc_sq, (hU w hw).2 hne y hy, one_pow]
  · rw [loc_sq, ← pow_mul] at hk
    exact (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 53 2)).1 (h53 _ hk)
end DerivedPatching.W.AdmissibleCharacterUnramifiedPrime

namespace DerivedPatching.W
theorem noncongruent_prime_exists : NoncongruentPrimeExists := AdmissibleCharacterUnramifiedPrime.auxiliaryCondition₂

theorem admissible_of_generic_exists (hg : GenExW) : AdmW := by
  intro l _ ι E E' F _ _ D ρb c w₀ X Z Av χ N₁ N₂ hP hZX hZl hZc hχ
  obtain ⟨θ, R, q, h1, h2, h3, h4, h5, h6, hb, htw⟩ :=
    AdmissibleCharacterUnramifiedPrime.theta LocalGlobalTorsion.T.chebotarev_degree_one_places_holds splitDeg1_holds primeEx_holds splitPlace_localStatement_holds l ι E E' F D ρb c w₀ X Z Av χ N₁ N₂ hP hZX hZl hZc hχ
  have g := fun θ R hb ht => hg l ι E E' F D ρb c w₀ X θ R N₁ N₂ hP hb ht
  have n := fun θ R hb => noncongruent_prime_exists l ι E E' F D ρb c w₀ X θ R N₁ N₂ hP hb
  exact ⟨θ, R, q, h1, h2, h3, h4, h5, h6, adm_mk hb (g _ _ hb htw) (n _ _ hb),
    adm_mk (base_sq hb) (g _ _ (base_sq hb) (AdmissibleCharacterUnramifiedPrime.tw_sq htw)) (n _ _ (base_sq hb))⟩
end DerivedPatching.W
end
end
