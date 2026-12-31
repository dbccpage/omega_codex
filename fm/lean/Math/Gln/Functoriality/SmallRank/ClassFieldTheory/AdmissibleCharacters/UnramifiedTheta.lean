import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.ThirdPlace
import Gln.Functoriality.SmallRank.ClassFieldTheory.AdmissibleCharacters.Places
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.Statements
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.AdmissibleCharacterExistence

noncomputable section
namespace LocalGlobalTorsion.UnramifiedAdmissibleExistence
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}


set_option maxHeartbeats 1600000 in
theorem thetaExU_of_chr_of_splitDeg1_of_primeEx (hchr : T.Chr) (hsd : SplitDeg1) (hpe : PrimeEx) (hl53 : TameCharacterOrder53) : ThetaExU := by
  intro l _ ι E E' F _ _ D ρb ab c w₀ X Z Av χ hP hZX hZl hZc hχ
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
  obtain ⟨r, q, hr, hrB, hr53, hq, hrI⟩ := hpe l E F ρb hP.res B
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


end LocalGlobalTorsion.UnramifiedAdmissibleExistence
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedPiece
open LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem std (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) : Std F c.T :=
  ⟨inferInstance, hP.fd, hP.pc.fin, by have := hP.big; omega⟩

theorem run (hadm : AdmExU) (hgf : GaloisFamilyExistsUnramified) (hq : QuoOf) {ρ : Rep 2 c.T.R} {Zc : Finset (Pl F)}
    (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) (hco : CoreOut ι ρb c w₀ X ρ Zc) (Z Av : Finset (Pl F)) (χ : ∀ w : Pl F, Fv w → (OE E')ˣ)
    (hZX : Disjoint Z X) (hZl : ∀ w ∈ Z, w ∉ UnitaryTraceFormula.ovP F l) (hZc : ∀ w ∈ Z, cP (E := F) w ≠ w)
    (hχ : ∀ w ∈ Z, ∃ n : ℕ, n.Prime ∧ n ≠ 2 ∧ n ≠ l ∧ (∀ y, χ w y ^ n = 1) ∧
      (∀ y z, y ≠ 0 → z ≠ 0 → χ w (y * z) = χ w y * χ w z) ∧ ∀ y, Valued.v (y - 1) < 1 → χ w y = 1)
    (hAv : Zc ⊆ Av) (hYAv : D.Y ⊆ Av) (hZZ : ∀ w ∈ Zc, w ∉ Z ∧ cP (E := F) w ∉ Z) : Nonempty (GaloisFamilyData ι c w₀ X ρ Z Av χ) := by
  obtain ⟨θ, R, q, hθZ, hRAv, hqR, hqAv, hqu, hqu', hadm1, -⟩ :=
    hadm l ι E E' F D ρb ab c w₀ X Z Av χ hP hZX hZl hZc hχ
  obtain ⟨Θ, J, r, σ, t, hg⟩ := hgf l ι E E' F D ρb ab c w₀ X θ R hP (hP.lft θ R hadm1)
  obtain ⟨s, hs, hs'⟩ := exS F hP.res.bs.2.2
  have hdis : Disjoint R Zc := by
    rw [Finset.disjoint_left]; intro w hR hZ
    rcases hRAv w hR (hAv hZ) with h | h
    · exact (hZZ w hZ).1 h
    · exact (hZZ w hZ).2 h
  have hb := hco.blk θ R hadm1 hdis ⟨q, hqR, hqu, hqu', Or.inl fun h => hqAv (hYAv h)⟩ Θ J r σ t hg s (em2 E' c.T.R) hs hs'
    (em2_hom E' c.T.R) (em2_spec E' c.T.R)
  obtain ⟨h1, -, h3⟩ := hq l E' F c.T 4 D.S J (fun z => c.ev (D.s z)) t r (fun j => σ j) _ _ (std hP) hg.fam hb
  exact ⟨⟨θ, R, Θ, J, r, σ, t, s, em2 E' c.T.R, hθZ, hRAv, hadm1, hg, hb, h1, fun g hgF hr => (h3 g hgF hr).1, hs, hs'⟩⟩

theorem ne_w0 (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) {w : Pl F} (hw : w ∉ UnitaryTraceFormula.ovP F l) : w ≠ w₀ ∧ w ≠ cP (E := F) w₀ :=
  ⟨fun h => hw (h ▸ hP.w0), fun h => hw (h ▸ UnitaryTraceFormula.AttachedGaloisRepresentation.conjPlace_mem_placesOver₆ hP.w0)⟩

theorem unr (hadm : AdmExU) (hgf : GaloisFamilyExistsUnramified) (hq : QuoOf) {ρ : Rep 2 c.T.R} {Zc : Finset (Pl F)}
    (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) (hco : CoreOut ι ρb c w₀ X ρ Zc) :
    ∀ w ∉ D.Y ∪ X, w ∉ UnitaryTraceFormula.ovP F l → ∀ P, TameTaylorWilesSystems.Ov w P → Unram F P ρ := by
  intro w hw hwl P hO
  obtain ⟨d⟩ := run hadm hgf hq hP hco ∅ (insert w (Zc ∪ D.Y)) (fun _ _ => 1) (by simp) (by simp) (by simp) (by simp)
    (fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
    (fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)) (by simp)
  have hwR : w ∉ d.R := fun h => by simpa using d.av w h (Finset.mem_insert_self _ _)
  have hΘ := eq_one_on_inertia_of_unramified_via_artin d.gf.art hO (eta_one (hP.pc.unr w (fun h => hw (by simp [h])) hwl) (d.adm.unr w hwR))
  intro g hg
  refine eq_one_of_twist_eq_one (d.one g hg.2 fun j => ?_) (hΘ g hg)
  obtain ⟨Pi, -, -, hsph, -, -, -, -, hfr⟩ := d.gf.pi j
  have hs := hsph w (by simp only [Finset.mem_union, not_or] at hw ⊢; exact ⟨hw, hwR⟩) (ne_w0 hP hwl).1 (ne_w0 hP hwl).2
  exact (hfr w ⟨P, hO.1, hO.2.symm⟩ hwl hs).1 g hg

end LocalGlobalTorsion.T.UnramifiedPiece
end
end
