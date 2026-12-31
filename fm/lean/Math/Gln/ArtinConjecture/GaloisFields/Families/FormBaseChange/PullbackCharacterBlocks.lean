import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.Statements
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOneExtensions
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOnePlaces
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.BlocksAtLimitPrime
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Transfer.IsomorphicCompletions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedCharacter.DegreeOneExtensions
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise WithZeroTopology
noncomputable section
namespace ArtinGaloisProofs.F8f_blk
open ArtinGalois.Fam ArtinGalois.Fam.F8T_form
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open LocalCorrespondence (lf)

theorem dl_eq_of_pull {B : Base} {D D' : Datum B} (L : DatumLiesOver D D') {χ : Arith D} {χ' : Arith D'} (h : Pull L χ χ')
    (i : Fin D'.r) (n : ℕ) (m : ZMod (B.p ^ n)) : χ'.dl i n m = χ.dl (L.ρ i) n m := by
  have hg := h.1 (1, Multiplicative.ofAdd (Pi.single i ((m.val : ℕ) : ℤ_[B.p])))
  rw [L.νD, map_one, map_one, Units.val_one, one_mul, one_mul] at hg
  show (χ'.δ _ : DworkFamily.St.Ql B.p) = χ.δ _
  rw [hg]
  congr 3
  funext k
  show (∑ i' with L.ρ i' = k, Pi.single i ((m.val : ℕ) : ℤ_[B.p]) i') = (Pi.single (L.ρ i) ((m.val : ℕ) : ℤ_[B.p]) : Fin D.r → ℤ_[B.p]) k
  rw [Finset.sum_pi_single', Pi.single_apply]
  simp [Finset.mem_filter, eq_comm]

theorem blk_n {B : Base} {D D' : Datum B} (L : DatumLiesOver D D') (hI : AutomorphicInputs) (hT : BaseChangeTowerProperties) {n : ℕ} (hn : n ≠ 0)
    (hov : ∀ i', PlaceLiesAbove (D'.q i' n) (D.q (L.ρ i') n) ∧ PlaceLiesAbove (D'.qt i' n) (D.qt (L.ρ i') n))
    (hspl : ∀ i P, Lies P (D.q i n) → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D'.F)
    (hunif : ∀ i' (e : LocalCorrespondence.Ext (lf (D.q (L.ρ i') n)) (lf (D'.q i' n))),
      EOv L.hF e → e.f (D.unif (L.ρ i') n) = D'.unif i' n)
    (hlg : ∀ (i' : Fin D'.r) (y : 𝓞 D.F) (y' : 𝓞 D'.F) (t : (𝓞 D.F ⧸ (D.q (L.ρ i') n).asIdeal)ˣ)
      (t' : (𝓞 D'.F ⧸ (D'.q i' n).asIdeal)ˣ), ((y' : D'.F) : Qb) = ((y : D.F) : Qb) →
      (t : 𝓞 D.F ⧸ (D.q (L.ρ i') n).asIdeal) = Ideal.Quotient.mk _ y →
      (t' : 𝓞 D'.F ⧸ (D'.q i' n).asIdeal) = Ideal.Quotient.mk _ y' → D'.lg i' n t' = D.lg (L.ρ i') n t)
    {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} {χ' : Arith D'}
    (hS : ToralFormBaseChangeSetting n χ φ φ') (hp : Pull L χ χ') (i : Fin D'.r) (w' : RamanujanSelberg.Pl D'.K) (hw' : PlaceLiesAbove w' (D'.q i n)) :
    Blk χ' i n w' φ' := by
  obtain ⟨-, hform, htor, hbc⟩ := hS
  obtain ⟨-, -, -, -, -, -, hblk⟩ := hform
  haveI := ArtinGaloisProofs.F8T_form.tcK D
  have hK : D.K ≤ D'.K := ArtinGaloisProofs.F8T_form.reach_le L.reach
  obtain ⟨P, hP, hPw', hPq'⟩ := hw'
  haveI := hP
  have hPq : P.under (𝓞 D.F) = (D.q (L.ρ i) n).asIdeal := ArtinGaloisProofs.F13_zero.under_eq_of_over L.hF (hov i).1 P hP hPq'
  obtain ⟨w, hPw⟩ := down hK w' P hPw'
  have hD1 : DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D'.F := hspl _ P ⟨hP, hPq⟩
  have hD : DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D'.K := fun g hg =>
    D'.q_splitsCompletely i n P hP hPq' (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, hD1 hg⟩)
  have hD2 : DecompositionGroupAt P ⊓ Gal D.K ≤ Gal D'.K := fun g hg => hD (Subgroup.mem_inf.2
    ⟨(Subgroup.mem_inf.1 hg).1, ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le D.hFK (Subgroup.mem_inf.1 hg).2⟩)
  have hww : PlaceLiesAbove w' w := ⟨P, hP, hPw', hPw⟩
  have hiff : PlaceLiesAbove w' (D'.qt i n) ↔ PlaceLiesAbove w (D.qt (L.ρ i) n) :=
    liesOver_iff_of_decomposition_le L.hF hK (sup_le D.hEK D.hFK) (sup_le D'.hEK D'.hFK) (hov i).2 (D'.hqt i n) P hPw hPw' hPq' hD
  obtain ⟨-, ⟨eK, heK⟩, -⟩ := ArtinGaloisProofs.F13_zero.deg_one hK P hPw' hPw hD2
  obtain ⟨hdK, hqK, hvK⟩ := deg1 hK P hPw' hPw hD2 eK heK
  obtain ⟨-, ⟨eF, heF⟩, -⟩ := ArtinGaloisProofs.F13_zero.deg_one L.hF P hPq' hPq hD1
  obtain ⟨hdF, -, hvF⟩ := deg1 L.hF P hPq' hPq hD1 eF heF
  have hDl : DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D.K := D.q_splitsCompletely _ n P hP hPq
  have hDl' : DecompositionGroupAt P ⊓ Gal D'.F ≤ Gal D'.K := D'.q_splitsCompletely i n P hP hPq'
  obtain ⟨-, ⟨e, he⟩, -⟩ := ArtinGaloisProofs.F13_zero.deg_one D.hFK P hPw hPq hDl
  obtain ⟨hde, -, hve⟩ := deg1 D.hFK P hPw hPq hDl e he
  intro a ε r hL V V' hV hsame hdual
  have hLLC := hI.llc
  have hSan : LocalCorrespondence.LocalDataNonempty := hLLC.2.1
  have hnat := ((hLLC.2.2.2.2.2.2 a ε r hL).2 _ _ eK).1
  have hap := (hT B D.K D'.K D.N (ArtinGaloisProofs.F13_zero.n_pos B D) L.reach φ φ' hbc).2.2.1 hK w' w hww (htor w)
  obtain ⟨c1, c0, s1, s0, -⟩ := hbc
  obtain ⟨⟨V0, hV0⟩, -⟩ := (hI.smo D.K D.N φ (ArtinGaloisProofs.F13_zero.n_pos B D) ⟨c1, s1⟩).1 a ε r hL w
  obtain ⟨R, hR⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex eK V0
  have hRF := hap.2 a ε r hL eK V0 R heK hV0 hR
  have hres : LocalCorrespondence.WD.IsRes eK V0 V :=
    res_iso hR (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.finiteParameter_unique (ArtinGaloisProofs.F13_zero.n_pos B D) φ' c0 hL w' R V hRF hV)
  obtain ⟨u0, hu0⟩ := htor w a ε r hL V0 hV0
  have hN0 : V0.N = 0 := by
    obtain ⟨J, hJ, hJN, -⟩ := ArtinGaloisProofs.F13_zero.sum_mat hu0
    have h1 : ∀ k, (u0 k).N 0 0 = 0 := fun k => by
      have := (Matrix.isNilpotent_trace_of_isNilpotent (u0 k).nil).eq_zero
      rwa [Matrix.trace_fin_one] at this
    exact hJ.mul_left_eq_zero.1 (by rw [hJN]; simp [h1])
  obtain ⟨A, hA1, hA2, hAV⟩ : ∃ A : LocalCorrespondence.WD (lf w) D.N, (PlaceLiesAbove w (D.qt (L.ρ i) n) → A = V0) ∧
      (¬ PlaceLiesAbove w (D.qt (L.ρ i) n) → LocalCorrespondence.WD.IsDual V0 A) ∧ LocalCorrespondence.WD.IsRes eK A V' := by
    by_cases hc : PlaceLiesAbove w (D.qt (L.ρ i) n)
    · exact ⟨V0, fun _ => rfl, fun h => absurd hc h, by rw [hsame (hiff.2 hc)]; exact hres⟩
    · obtain ⟨A, hA⟩ := ArtinGaloisProofs.F13_zero.ex_dual hN0
      exact ⟨A, fun h => absurd h hc, fun _ => hA, res_dual hN0 hres hA (hdual fun h => hc (hiff.1 h))⟩
  obtain ⟨U, hU, hUb⟩ := hblk (L.ρ i) w hn ⟨P, hP, hPw, hPq⟩ a ε r hL V0 A hV0 hA1 hA2
  choose U' hU' using fun j => ArtinGaloisProofs.LocalParameterResInd.res_ex eK (U j)
  have hex : ∀ g', ∃ g, eK.Im g' g := fun g' => (hSan.2.1 _ _ eK g').exists
  refine ⟨U', ArtinGaloisProofs.DegreeOneInductionRestriction.isSum_res eK hex (fun _ => rfl) hU hU' hAV, fun e' he' j => ?_⟩
  obtain ⟨hd', -, hv'⟩ := deg1 D'.hFK P hPw' hPq' hDl' e' he'
  have hsq : ∀ z, e'.f (eF.f z) = eK.f (e.f z) := sq L.hF hK D.hFK D'.hFK heF heK he he'
  have hcv : ∀ (x' : (lf w').Kˣ) (x : (lf w).Kˣ) (z : ℂ), (x' : (lf w').K) = eK.f (x : (lf w).K) →
      ∀ g' g, eK.Im g' g → (a (lf w') g' = x' ↔ a (lf w) g = x) := by
    intro x' x z hx g' g hg
    have h1 := hnat g' g hg
    constructor
    · intro h2
      exact Units.ext (by rw [h1, h2, hx, localNorm_embedding_of_deg_one eK hdK])
    · intro h2
      refine Units.ext ((embedding_localNorm_of_deg_one eK hdK _).symm.trans ?_)
      rw [← h1, h2, hx]
  have hdown : ∀ (x' : (lf w').Kˣ) (x : (lf w).Kˣ) (z : ℂ), (x' : (lf w').K) = eK.f (x : (lf w).K) →
      ChV a (U' j) x' z → ChV a (U j) x z := by
    intro x' x z hx hz g hg
    obtain ⟨g', hg'⟩ := ArtinGaloisProofs.InducedCharacterIsobaricSum.im_surj eK hdK hqK g
    rw [← res_val (hU' j) hg']
    exact hz g' ((hcv x' x z hx g' g hg').2 hg)
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · obtain ⟨hu, hb⟩ := (hUb e he j).1 hj
    refine ⟨ArtinGaloisProofs.LocalParameterResInd.unr_res (hU' j) hu, fun x z hx hz => hb (dn eK hdK x) z ?_ (hdown x _ z (f_dn eK hdK x).symm hz)⟩
    refine eK.f.injective ?_
    rw [f_dn, hx, ← hsq, hunif i eF heF]
  · obtain ⟨hb1, hb2⟩ := (hUb e he j).2 hj
    refine ⟨fun u y t hu ht hy g' hg' => ?_, fun x z hx hz => hb2 (dn eK hdK x) z ?_ (hdown x _ z (f_dn eK hdK x).symm hz)⟩
    · obtain ⟨g, hg⟩ := hex g'
      obtain ⟨b, b', hbb, hyb, hbn⟩ := res_lift L.hF (hov i).1
        (ArtinGaloisProofs.F13_zero.deg_one L.hF P hPq' hPq hD1).1 y
      have hyn : y ∉ (D'.q i n).asIdeal := fun h => t.ne_zero (ht.trans (Ideal.Quotient.eq_zero_iff_mem.2 h))
      letI := Ideal.Quotient.field (D.q (L.ρ i) n).asIdeal
      have hb0 : (Ideal.Quotient.mk (D.q (L.ρ i) n).asIdeal b) ≠ 0 := fun h =>
        hbn hyn (Ideal.Quotient.eq_zero_iff_mem.1 h)
      let t0 : (𝓞 D.F ⧸ (D.q (L.ρ i) n).asIdeal)ˣ := Units.mk0 _ hb0
      have hlg0 : D'.lg i n t = D.lg (L.ρ i) n t0 :=
        hlg i b b' t0 t hbb rfl (ht.trans (Ideal.Quotient.eq.2 hyb))
      have key := hb1 (dn eK hdK u) b t0 ?_ rfl ?_ g ((hcv u _ 0 (f_dn eK hdK u).symm g' g hg).1 hg')
      · rw [res_val (hU' j) hg, key, hlg0, dl_eq_of_pull L hp]
      · rw [← hvK, f_dn, hu]
      · rw [← hvF, map_sub]
        have e1 : eF.f (e.nm (dn eK hdK u : (lf w).K)) = e'.nm u := by
          refine e'.f.injective ?_
          rw [hsq, embedding_localNorm_of_deg_one e hde, f_dn, embedding_localNorm_of_deg_one e' hd']
        rw [e1, heF, show e'.nm (u : (lf w').K) - _ = (e'.nm (u : (lf w').K) -
          algebraMap D'.F ((D'.q i n).adicCompletion D'.F) (y : D'.F)) +
          algebraMap D'.F ((D'.q i n).adicCompletion D'.F) ((y - b' : 𝓞 D'.F) : D'.F) from ?_]
        · refine (Valuation.map_add _ _ _).trans_lt (max_lt hy ?_)
          rw [WeilDeligneTheory.F.val_alg, HeightOneSpectrum.valuation_lt_one_iff_mem]
          exact hyb
        · have hb' : (b' : D'.F) = IntermediateField.inclusion L.hF (b : D.F) := Subtype.ext hbb
          rw [show ((y - b' : 𝓞 D'.F) : D'.F) = (y : D'.F) - (b' : D'.F) from
            map_sub (algebraMap (𝓞 D'.F) D'.F) y b', map_sub, hb']
          exact (sub_add_sub_cancel _ _ _).symm
    · refine eK.f.injective ?_
      rw [f_dn, hx, ← hsq, hunif i eF heF]

end ArtinGaloisProofs.F8f_blk

open ArtinGalois.Fam ArtinGaloisProofs.F8f_blk in
theorem ArtinGalois.Fam.F8T_form.pBlk_holds : ArtinGalois.Fam.F8T_form.BaseChangeTwoBlocks := by
  unfold ArtinGalois.Fam.F8T_form.BaseChangeTwoBlocks
  intro B D D' L _ _ _ hI _ hT
  rw [Filter.eventually_sup, Filter.eventually_pure]
  refine ⟨?_, fun χ φ φ' χ' _ _ _ i w h => absurd rfl h⟩
  filter_upwards [L.hR] with n hn
  obtain ⟨hov, -, hspl, hunif, hlg⟩ := hn
  intro χ φ φ' χ' hS hp _ i w hn hw
  exact blk_n L hI hT hn hov hspl hunif hlg hS hp i w hw
