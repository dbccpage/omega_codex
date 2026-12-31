import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.UnramifiedCharacterSums
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.DegreeOnePlaces
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F13_zero
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

variable {B : Base} {D : Datum B}

theorem gal_le' {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := IntermediateField.fixingSubgroup_antitone h

theorem isTotallyComplex_of_le {K : Fld} [NumberField K] (h : B.E ≤ K) : IsTotallyComplex K := by
  letI : Algebra B.E K := (IntermediateField.inclusion h).toRingHom.toAlgebra
  exact isTotallyComplex_of_algebra B.E K

theorem n_pos (B : Base) (D : Datum B) : 0 < D.N := B.fp.out.pos

theorem frobenius_exists_unit_and_weil_element_deg_neg_one {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {K : Type} [Field K] [NumberField K] {w : RamanujanSelberg.Pl K} (y : (lf w).K)
    (hy : Valued.v y = WithZero.exp (-1 : ℤ)) :
    ∃ (u : (lf w).Kˣ) (g : (lf w).W), (u : (lf w).K) = y ∧ a (lf w) g = u ∧ LocalCorrespondence.LF.deg g = -1 := by
  have h0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact WithZero.exp_ne_zero hy.symm
  obtain ⟨g, hg⟩ := (ha (lf w)).1 (Units.mk0 y h0)
  exact ⟨Units.mk0 y h0, g, rfl, hg, deg_of_val ha (by rw [hg]; rfl) hy⟩

theorem blk (hs : StrongMultiplicityOneHypothesis) (hap : BaseChangeTowerProperties) (K1 : Fld) [NumberField K1] (h : D.kF ≤ K1) (h' : K1 ≤ D.K)
    (hr : Reach K1 D.K) {φ1 : RamanujanSelberg.G K1 D.N → ℂ} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (hbc : IsCuspidalBaseChange₃ φ1 φ0)
    (hu : ∀ w, UnrAt w φ1) (ht1 : ∀ w, Toral w φ1) (ht0 : ∀ w, Toral w φ0)
    (χ : Arith (D.sub K1 h h')) (hδ : χ.δ = 1) (χ0 : Arith D) (i : Fin D.r) (n : ℕ)
    (h0 : ∀ w, PlaceLiesAbove w (D.q i n) → Blk χ0 i n w φ0)
    (w : RamanujanSelberg.Pl K1) (hw : PlaceLiesAbove w (D.q i n)) : Blk (D := D.sub K1 h h') χ i n w φ1 := by
  intro a ε r hL V V' hV hp hd
  have hF1 : D.F ≤ K1 := le_sup_right.trans h
  haveI : IsTotallyComplex K1 := isTotallyComplex_of_le (le_sup_left.trans h)
  obtain ⟨P, hP, hPw⟩ := lies_ex w
  haveI := hP
  have hPq := under_eq_of_over hF1 hw P hP hPw
  have hD := D.q_splitsCompletely i n P hP hPq
  obtain ⟨w', hPw'⟩ := exists_place_under_of_le h' w P hP hPw
  have hn1 := (deg_one h' P hPw' hPw
    (le_trans (inf_le_inf_left _ (gal_le' hF1)) hD)).1
  obtain ⟨-, ⟨e0, he0⟩, hv0⟩ := deg_one D.hFK P hPw' hPq hD
  have hv1 := (deg_one hF1 P hPw hPq (hD.trans (gal_le' h'))).2.2
  obtain ⟨am, ham⟩ := hu w
  have hdeg : LiesOverWithResidueDegree w' w 1 := ⟨⟨P, hP, hPw', hPw⟩, by rw [pow_one]; exact hn1⟩
  have ham0 : SatAt w' φ0 am := by
    simpa using (hap B K1 D.K D.N (n_pos B D) hr φ1 φ0 hbc).1 w' w 1 am hdeg ham
  obtain ⟨c1, c0, s1, s0, -⟩ := hbc
  obtain ⟨-, -, hsat1⟩ := (hs K1 D.N φ1 (n_pos B D) ⟨c1, s1⟩).1 a ε r hL w
  obtain ⟨⟨V0, hV0⟩, -, hsat0⟩ := (hs D.K D.N φ0 (n_pos B D) ⟨c0, s0⟩).1 a ε r hL w'
  obtain ⟨uV, rV⟩ := (hsat1 V am hV).1 ham
  obtain ⟨uV0, rV0⟩ := (hsat0 V0 am hV0).1 ham0
  obtain ⟨U1, hU1⟩ := ht1 w a ε r hL V hV
  obtain ⟨U0, hU0⟩ := ht0 w' a ε r hL V0 hV0
  obtain ⟨u0, g0, eu0, eg0, dg0⟩ := frobenius_exists_unit_and_weil_element_deg_neg_one hL.1 (e0.f (D.unif i n)) ((hv0 e0 he0 _).trans (D.hunif i n))
  haveI : NumberField ↥(B.E ⊔ D.F) := {}
  haveI : NumberField D.kF := ‹NumberField ↥(B.E ⊔ D.F)›
  have hiff : PlaceLiesAbove w (D.qt i n) ↔ PlaceLiesAbove w' (D.qt i n) :=
    ⟨fun ho => ⟨P, hP, hPw', under_eq_of_over h ho P hP hPw⟩, fun ho => ⟨P, hP, hPw, under_eq_of_over (h.trans h') ho P hP hPw'⟩⟩
  have key : ∃ (V0' : LocalCorrespondence.WD (lf w') D.N) (W1 : Fin D.N → LocalCorrespondence.WD (lf w) 1),
      (PlaceLiesAbove w' (D.qt i n) → V0' = V0) ∧ (¬ PlaceLiesAbove w' (D.qt i n) → LocalCorrespondence.WD.IsDual V0 V0') ∧ V'.Unr ∧ V0'.Unr ∧
      LocalCorrespondence.WD.IsSum W1 0 V' ∧ ∀ g : (lf w).W, LocalCorrespondence.LF.deg g = -1 → (V'.ρ g).charpoly.roots = (V0'.ρ g0).charpoly.roots := by
    by_cases ho : PlaceLiesAbove w (D.qt i n)
    · obtain rfl := hp ho
      exact ⟨V0, U1, fun _ => rfl, fun hn => absurd (hiff.1 ho) hn, uV, uV0, hU1,
        fun g hg => (rV g hg).trans (rV0 g0 dg0).symm⟩
    · have hdu := hd ho
      obtain ⟨V0', hdu0⟩ := ex_dual uV0.1
      refine ⟨V0', fun j => inverseCharacter₅ (U1 j), fun ho' => absurd (hiff.2 ho') ho, fun _ => hdu0, dual_unr uV hdu,
        dual_unr uV0 hdu0, sum_dual uV.1 hU1 hdu, fun g hg => ?_⟩
      rw [sum_roots (sum_dual uV.1 hU1 hdu), sum_roots (sum_dual uV0.1 hU0 hdu0)]
      have e := (rV g hg).trans (rV0 g0 dg0).symm
      rw [sum_roots hU1, sum_roots hU0] at e
      simp only [cval_inverseCharacter]
      have e' := congrArg (Multiset.map fun z : ℂ => z⁻¹) e
      rw [Multiset.map_map, Multiset.map_map] at e'
      exact e'
  obtain ⟨V0', W1, hp0, hd0, uV', uV0', hW1, hroots⟩ := key
  obtain ⟨U, hU, hUe⟩ := h0 w' ⟨P, hP, hPw', hPq⟩ a ε r hL V0 V0' hV0 hp0 hd0
  have hUu := sum_unr uV0' hU
  have hW1u := sum_unr uV' hW1
  by_cases hex : ∃ g : (lf w).W, LocalCorrespondence.LF.deg g = -1
  case neg =>
    refine ⟨W1, hW1, fun e he j => ?_⟩
    have hy : Valued.v (e.f (D.unif i n)) = WithZero.exp (-1 : ℤ) := (hv1 e he _).trans (D.hunif i n)
    obtain ⟨-, g, -, -, hg⟩ := frobenius_exists_unit_and_weil_element_deg_neg_one hL.1 _ hy
    exact absurd ⟨g, hg⟩ hex
  obtain ⟨g1, dg1⟩ := hex
  have hm := hroots g1 dg1
  rw [sum_roots hW1, sum_roots hU] at hm
  obtain ⟨p, hpm⟩ := exists_perm hm
  refine ⟨fun j => W1 (p j), sum_perm hW1 p, fun e he j => ?_⟩
  have hy : Valued.v (e.f (D.unif i n)) = WithZero.exp (-1 : ℤ) := (hv1 e he _).trans (D.hunif i n)
  have hval : ∀ (x : (lf w).Kˣ) (z : ℂ), (x : (lf w).K) = e.f (D.unif i n) →
      ChV (D := D.sub K1 h h') a (W1 (p j)) x z → z = cval (U j) g0 ∧ ChV (D := D) a (U j) u0 z := by
    intro x z hx hz
    obtain ⟨g, hg⟩ := (hL.1 (lf w)).1 x
    have dg : LocalCorrespondence.LF.deg g = -1 := deg_of_val hL.1 (by rw [hg]; exact hx) hy
    have hz0 : z = cval (U j) g0 :=
      (hz g hg).symm.trans ((cval_eq_of_deg_eq (hW1u (p j)) (dg.trans dg1.symm)).trans (hpm j))
    refine ⟨hz0, fun k hk => ?_⟩
    have dk : LocalCorrespondence.LF.deg k = -1 :=
      deg_of_val hL.1 (by rw [hk]; exact eu0) ((hv0 e0 he0 _).trans (D.hunif i n))
    exact (cval_eq_of_deg_eq (hUu j) (dk.trans dg0.symm)).trans hz0.symm
  refine ⟨fun hj => ⟨hW1u (p j), fun x z hx hz => ?_⟩, fun hj => ⟨?_, fun x z hx hz => ?_⟩⟩
  · exact ((hUe e0 he0 j).1 hj).2 u0 z eu0 (hval x z hx hz).2
  · intro u y t hu1 _ _ g hg
    have dg : LocalCorrespondence.LF.deg g = 0 := deg_of_val hL.1 (by rw [hg]) (hu1.trans WithZero.exp_zero.symm)
    rw [rho_one (hW1u (p j)) dg]
    simp [Arith.dl, hδ]
  · exact ((hUe e0 he0 j).2 hj).2 u0 z eu0 (hval x z hx hz).2

end ArtinGaloisProofs.F13_zero
