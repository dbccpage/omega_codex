import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryDescent.Statement
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.BlocksAtLimitPrime
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOneExtensions
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOnePlaces
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedCharacter.DegreeOneExtensions
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise WithZeroTopology
noncomputable section
namespace ArtinGaloisProofs.BlockDescent
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open LocalCorrespondence (lf)
open ArtinGaloisProofs.F13_zero ArtinGaloisProofs.F8f_blk

theorem res_down {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {w : RamanujanSelberg.Pl K} {w' : RamanujanSelberg.Pl K'}
    {n : ℕ} (e : LocalCorrespondence.Ext (lf w) (lf w')) (hd : e.deg = 1) (hq : (lf w').q = (lf w).q)
    (hdeg : ∀ g' g, e.Im g' g → LocalCorrespondence.LF.deg g' = LocalCorrespondence.LF.deg g)
    {V : LocalCorrespondence.WD (lf w) n} {V' : LocalCorrespondence.WD (lf w') n} (h : LocalCorrespondence.WD.IsRes e V V') (hu : V'.Unr) :
    V.Unr ∧ ∀ g g', LocalCorrespondence.LF.deg g = -1 → LocalCorrespondence.LF.deg g' = -1 →
      (V.ρ g).charpoly.roots = (V'.ρ g').charpoly.roots := by
  obtain ⟨X, hN, hρ⟩ := h
  have hN0 : V.N = 0 := by
    rw [hu.1, zero_mul] at hN
    exact X.isUnit.mul_right_eq_zero.1 hN.symm
  have hV : V.Unr := by
    refine unr_of hN0 fun g hg => ?_
    obtain ⟨g', hg'⟩ := ArtinGaloisProofs.InducedCharacterIsobaricSum.im_surj e hd hq g
    have h1 := hρ g' g hg'
    rw [rho_one hu ((hdeg g' g hg').trans hg), one_mul] at h1
    exact X.isUnit.mul_eq_left.1 h1.symm
  refine ⟨hV, fun g g' hg hg' => ?_⟩
  obtain ⟨k', hk'⟩ := ArtinGaloisProofs.InducedCharacterIsobaricSum.im_surj e hd hq g
  have h1 := hρ k' g hk'
  have h2 : V'.ρ g' = V'.ρ k' := by
    have h3 : LocalCorrespondence.LF.deg (g' * k'⁻¹) = 0 := by
      rw [deg_mul, deg_inv, hg', hdeg k' g hk', hg, add_neg_cancel]
    calc V'.ρ g' = V'.ρ (g' * k'⁻¹ * k') := by rw [inv_mul_cancel_right]
      _ = V'.ρ k' := by rw [map_mul, rho_one hu h3, one_mul]
  have h4 : V'.ρ k' = X.val * V.ρ g * X⁻¹.val := by rw [← h1, mul_assoc, Units.mul_inv, mul_one]
  rw [h2, h4, Matrix.coe_units_inv, Matrix.charpoly_units_conj]

theorem blk_n {B : Base} {D D' : Datum B} (L : DatumLiesOver D D') (hI : AutomorphicInputs) (hT : BaseChangeTowerProperties) {n : ℕ}
    {χ' : Arith D'} {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ}
    (hbc : IsCuspidalBaseChange₃ φ φ') (htor : ∀ w, Toral w φ) (htor' : ∀ w, Toral w φ') (hform0 : IsForm 0 χ' φ')
    (hblk : ∀ (i : Fin D'.r) (w : RamanujanSelberg.Pl D'.K), PlaceLiesAbove w (D'.q i n) → Blk χ' i n w φ')
    (hov : ∀ i', PlaceLiesAbove (D'.q i' n) (D.q (L.ρ i') n) ∧ PlaceLiesAbove (D'.qt i' n) (D.qt (L.ρ i') n))
    (hall : ∀ i v', PlaceLiesAbove v' (D.q i n) → ∃ i', L.ρ i' = i ∧ v' = D'.q i' n)
    (hspl : ∀ i P, Lies P (D.q i n) → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D'.F)
    (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S) (nn : Ideal (𝓞 D.F)) (hnn : nn ≠ ⊥)
    (χ : Arith (D.lev S h hq nn hnn)) (hδ : χ.δ = 1) (i : Fin D.r) (w : RamanujanSelberg.Pl D.K) (hw : PlaceLiesAbove w (D.q i n)) :
    Blk χ i n w φ := by
  haveI := ArtinGaloisProofs.F8T_form.tcK D
  have hK : D.K ≤ D'.K := ArtinGaloisProofs.F8T_form.reach_le L.reach
  obtain ⟨P, hP, hPw⟩ := lies_ex w
  haveI := hP
  have hPq : P.under (𝓞 D.F) = (D.q i n).asIdeal := under_eq_of_over D.hFK hw P hP hPw
  obtain ⟨v', hPv'⟩ := exists_place_under_of_le L.hF _ P hP hPq
  obtain ⟨i', rfl, rfl⟩ := hall i v' ⟨P, hP, hPv', hPq⟩
  obtain ⟨w', hPw'⟩ := exists_place_under_of_le hK w P hP hPw
  have hD1 : DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D'.F := hspl _ P ⟨hP, hPq⟩
  have hD : DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D'.K := fun g hg =>
    D'.q_splitsCompletely i' n P hP hPv' (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, hD1 hg⟩)
  have hD2 : DecompositionGroupAt P ⊓ Gal D.K ≤ Gal D'.K := fun g hg => hD (Subgroup.mem_inf.2
    ⟨(Subgroup.mem_inf.1 hg).1, ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le D.hFK (Subgroup.mem_inf.1 hg).2⟩)
  have hiff : PlaceLiesAbove w' (D'.qt i' n) ↔ PlaceLiesAbove w (D.qt (L.ρ i') n) :=
    liesOver_iff_of_decomposition_le L.hF hK (sup_le D.hEK D.hFK) (sup_le D'.hEK D'.hFK) (hov i').2 (D'.hqt i' n) P hPw hPw' hPv' hD
  obtain ⟨-, ⟨eK, heK⟩, -⟩ := deg_one hK P hPw' hPw hD2
  obtain ⟨hdK, hqK, hvK⟩ := deg1 hK P hPw' hPw hD2 eK heK
  have hDl' : DecompositionGroupAt P ⊓ Gal D'.F ≤ Gal D'.K := D'.q_splitsCompletely i' n P hP hPv'
  have hDl : DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D.K := D.q_splitsCompletely _ n P hP hPq
  obtain ⟨-, ⟨e', he'⟩, hv'⟩ := deg_one D'.hFK P hPw' hPv' hDl'
  obtain ⟨-, ⟨e0, he0⟩, hv⟩ := deg_one D.hFK P hPw hPq hDl
  intro a ε r hL V A hV hsame hdual
  have hnat := ((hI.llc.2.2.2.2.2.2 a ε r hL).2 _ _ eK).1
  have hdeg : ∀ g' g, eK.Im g' g → LocalCorrespondence.LF.deg g' = LocalCorrespondence.LF.deg g := fun g' g hg => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v ((a (lf w) g : (lf w).Kˣ) : (lf w).K) = WithZero.exp m :=
      ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 (Units.ne_zero _))).symm⟩
    rw [deg_of_val hL.1 rfl hm]
    refine deg_of_val hL.1 rfl ?_
    rw [← hm, hnat g' g hg, ← hvK, embedding_localNorm_of_deg_one eK hdK]
  have hap := (hT B D.K D'.K D.N (n_pos B D) L.reach φ φ' hbc).2.2.1 hK w' w ⟨P, hP, hPw', hPw⟩ (htor w)
  obtain ⟨c1, c0, s1, s0, -⟩ := hbc
  obtain ⟨⟨V0, hV0⟩, huniq, hsat0⟩ := (hI.smo D'.K D'.N φ' (n_pos B D) ⟨c0, s0⟩).1 a ε r hL w'
  obtain ⟨R, hR⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex eK V
  have hres : LocalCorrespondence.WD.IsRes eK V V0 := res_iso hR (huniq R V0 (hap.2 a ε r hL eK V R heK hV hR) hV0)
  have hunr : ArtinGalois.Aut.Unr w' φ' := by
    refine hform0.2.2.2.1 w' fun ⟨v, hv0, ho⟩ => ?_
    rcases hv0 with hv0 | hv0
    · have hPv := under_eq_of_over D'.hFK ho P hP hPw'
      rw [show v = D'.q i' n from HeightOneSpectrum.ext (hPv.symm.trans hPv')] at hv0
      exact D'.qS i' n hv0
    · simp [Datum.AuxiliaryPlaceSet₂] at hv0
  obtain ⟨-, ψ, hψ, hψ0, am, ham⟩ := hunr
  obtain ⟨uV0, -⟩ := (hsat0 V0 am hV0).1 ⟨ψ, hψ, hψ0, ham⟩
  obtain ⟨uV, hrV⟩ := res_down eK hdK hqK hdeg hres uV0
  obtain ⟨U1, hU1⟩ := htor w a ε r hL V hV
  obtain ⟨U0, hU0⟩ := htor' w' a ε r hL V0 hV0
  obtain ⟨u0, g0, eu0, eg0, dg0⟩ := frobenius_exists_unit_and_weil_element_deg_neg_one hL.1 (e'.f (D'.unif i' n)) ((hv' e' he' _).trans (D'.hunif i' n))
  have key : ∃ (A' : LocalCorrespondence.WD (lf w') D'.N) (W1 : Fin D.N → LocalCorrespondence.WD (lf w) 1),
      (PlaceLiesAbove w' (D'.qt i' n) → A' = V0) ∧ (¬ PlaceLiesAbove w' (D'.qt i' n) → LocalCorrespondence.WD.IsDual V0 A') ∧ A.Unr ∧ A'.Unr ∧
      LocalCorrespondence.WD.IsSum W1 0 A ∧ ∀ g : (lf w).W, LocalCorrespondence.LF.deg g = -1 → (A.ρ g).charpoly.roots = (A'.ρ g0).charpoly.roots := by
    by_cases ho : PlaceLiesAbove w (D.qt (L.ρ i') n)
    · obtain rfl := hsame ho
      exact ⟨V0, U1, fun _ => rfl, fun hn => absurd (hiff.2 ho) hn, uV, uV0, hU1, fun g hg => hrV g g0 hg dg0⟩
    · have hdu := hdual ho
      obtain ⟨A', hdu0⟩ := ex_dual uV0.1
      refine ⟨A', fun j => inverseCharacter₅ (U1 j), fun ho' => absurd (hiff.1 ho') ho, fun _ => hdu0, dual_unr uV hdu,
        dual_unr uV0 hdu0, sum_dual uV.1 hU1 hdu, fun g hg => ?_⟩
      have e := hrV g g0 hg dg0
      rw [sum_roots hU1, sum_roots hU0] at e
      rw [sum_roots (sum_dual uV.1 hU1 hdu), sum_roots (sum_dual uV0.1 hU0 hdu0)]
      simp only [cval_inverseCharacter]
      have e2 := congrArg (Multiset.map fun z : ℂ => z⁻¹) e
      rw [Multiset.map_map, Multiset.map_map] at e2
      exact e2
  obtain ⟨A', W1, hp0, hd0, uA, uA', hW1, hroots⟩ := key
  obtain ⟨U, hU, hUe⟩ := hblk i' w' ⟨P, hP, hPw', hPv'⟩ a ε r hL V0 A' hV0 hp0 hd0
  have hUu := sum_unr uA' hU
  have hW1u := sum_unr uA hW1
  have hy0 : Valued.v (e0.f (D.unif (L.ρ i') n)) = WithZero.exp (-1 : ℤ) := (hv e0 he0 _).trans (D.hunif _ n)
  obtain ⟨u1, g1, eu1, eg1, dg1⟩ := frobenius_exists_unit_and_weil_element_deg_neg_one hL.1 _ hy0
  have hm := hroots g1 dg1
  rw [sum_roots hW1, sum_roots hU] at hm
  obtain ⟨p, hpm⟩ := exists_perm hm
  refine ⟨fun j => W1 (p j), sum_perm hW1 p, fun e he j => ?_⟩
  have hy : Valued.v (e.f (D.unif (L.ρ i') n)) = WithZero.exp (-1 : ℤ) := (hv e he _).trans (D.hunif _ n)
  have hval : ∀ (x : (lf w).Kˣ) (z : ℂ), (x : (lf w).K) = e.f (D.unif (L.ρ i') n) →
      ChV (D := D.lev S h hq nn hnn) a (W1 (p j)) x z → ChV (D := D') a (U j) u0 z := by
    intro x z hx hz
    obtain ⟨g, hg⟩ := (hL.1 (lf w)).1 x
    have dg : LocalCorrespondence.LF.deg g = -1 := deg_of_val hL.1 (by rw [hg]; exact hx) hy
    have hz0 : z = cval (U j) g0 :=
      (hz g hg).symm.trans ((cval_eq_of_deg_eq (hW1u (p j)) (dg.trans dg1.symm)).trans (hpm j))
    intro k hk
    have dk : LocalCorrespondence.LF.deg k = -1 :=
      deg_of_val hL.1 (by rw [hk]; exact eu0) ((hv' e' he' _).trans (D'.hunif i' n))
    exact (cval_eq_of_deg_eq (hUu j) (dk.trans dg0.symm)).trans hz0.symm
  refine ⟨fun hj => ⟨hW1u (p j), fun x z hx hz => ?_⟩, fun hj => ⟨?_, fun x z hx hz => ?_⟩⟩
  · exact ((hUe e' he' j).1 hj).2 u0 z eu0 (hval x z hx hz)
  · intro u y t hu1 _ _ g hg
    have dg : LocalCorrespondence.LF.deg g = 0 := deg_of_val hL.1 (by rw [hg]) (hu1.trans WithZero.exp_zero.symm)
    rw [rho_one (hW1u (p j)) dg]
    simp [Arith.dl, hδ]
  · exact ((hUe e' he' j).2 hj).2 u0 z eu0 (hval x z hx hz)

end ArtinGaloisProofs.BlockDescent

open ArtinGalois.Fam ArtinGaloisProofs.BlockDescent in
theorem ArtinGalois.Fam.CyclicDescentOldform.blocksDescend_holds : ArtinGalois.Fam.CyclicDescentOldform.BlocksDescend := by
  unfold ArtinGalois.Fam.CyclicDescentOldform.BlocksDescend
  intro _ hyp B D D' c A A' f Y G0 φ0 F0 a G' φ0' F' t0 _ _ _ _ _ _ g Q _ _ _ _ S h hq _ _ χ' x' φ' hanc _ _ _ _ φ _ hbc htor
  obtain ⟨-, hI, -, -, -, -, hT, -⟩ := hyp
  obtain ⟨-, hold, -, -, -, htor'⟩ := hanc
  filter_upwards [Y.L.hR, hold.2] with n hn hform
  obtain ⟨hov, hall, hspl, -⟩ := hn
  intro nn hnn χ hδ i w hn0 hw
  exact blk_n Y.L hI hT hbc htor htor' hold.1 (fun i w hw => hform.2.2.2.2.2.2 i w hn0 hw)
    hov hall hspl S h hq nn hnn χ hδ i w hw
