import Gln.ArtinConjecture.GaloisFields.Families.DescendedForm.SplitStepStatement
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.BlocksAtLimitPrime
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOneExtensions
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOnePlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.ExtensionComposition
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
namespace ArtinGaloisProofs.SplitStepBlockDescent
open ArtinGalois.Fam ArtinGalois.Fam.DescendedFormExistence
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open LocalCorrespondence (lf)
open ArtinGaloisProofs.F13_zero ArtinGaloisProofs.F8f_blk ArtinGaloisProofs.DescentAtP

theorem sum_N {x : LocalCorrespondence.LF} {n : ℕ} {U : Fin n → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.IsSum U 0 V) : V.N = 0 := by
  obtain ⟨J, hJ, hJN, -⟩ := sum_mat h
  have h1 : ∀ k, (U k).N 0 0 = 0 := fun k => by
    have := (Matrix.isNilpotent_trace_of_isNilpotent (U k).nil).eq_zero
    rwa [Matrix.trace_fin_one] at this
  exact hJ.mul_left_eq_zero.1 (by rw [hJN]; simp [h1])

theorem blk_down (hI : AutomorphicInputs) (hT : BaseChangeTowerProperties) {B : Base} (D : Datum B) (K1 K2 : Fld) [NumberField K1] [NumberField K2]
    (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) (hr : Reach K1 K2)
    (χ : Arith (D.sub K2 (h1.trans h12) h2)) {φ : RamanujanSelberg.G K1 D.N → ℂ} {Φ : RamanujanSelberg.G K2 D.N → ℂ} (hbc : IsCuspidalBaseChange₃ φ Φ)
    (i : Fin D.r) (n : ℕ) (w : RamanujanSelberg.Pl K1) (hw : PlaceLiesAbove w (D.q i n))
    (hsp : ∀ P : Ideal Zb, Lies P w → DecompositionGroupAt P ⊓ Gal K1 ≤ Gal K2) (htor : Toral w φ)
    (hblk : ∀ w' : RamanujanSelberg.Pl K2, PlaceLiesAbove w' w → Blk (D := D.sub K2 (h1.trans h12) h2) χ i n w' Φ) :
    Blk (D := D.sub K1 h1 (h12.trans h2)) (arithCharTransfer D K1 K2 h1 h12 h2 χ) i n w φ := by
  have hF1 : D.F ≤ K1 := le_sup_right.trans h1
  haveI : IsTotallyComplex K1 := isTotallyComplex_of_le (le_sup_left.trans h1)
  haveI : NumberField ↥(B.E ⊔ D.F) := {}
  haveI : NumberField D.kF := ‹NumberField ↥(B.E ⊔ D.F)›
  obtain ⟨P, hP, hPw⟩ := lies_ex w
  haveI := hP
  have hPq := under_eq_of_over hF1 hw P hP hPw
  obtain ⟨w', hPw'⟩ := exists_place_under_of_le h12 w P hP hPw
  have hD2 : DecompositionGroupAt P ⊓ Gal K1 ≤ Gal K2 := hsp P ⟨hP, hPw⟩
  have hDF : DecompositionGroupAt P ⊓ Gal D.F ≤ Gal K2 := (D.q_splitsCompletely i n P hP hPq).trans (gal_le' h2)
  have hD1 : DecompositionGroupAt P ⊓ Gal D.F ≤ Gal K1 := hDF.trans (gal_le' h12)
  obtain ⟨-, ⟨eK, heK⟩, -⟩ := deg_one h12 P hPw' hPw hD2
  obtain ⟨hdK, hqK, hvK⟩ := deg1 h12 P hPw' hPw hD2 eK heK
  have hww : PlaceLiesAbove w' w := ⟨P, hP, hPw', hPw⟩
  have hiff : PlaceLiesAbove w (D.qt i n) ↔ PlaceLiesAbove w' (D.qt i n) :=
    ⟨fun ho => ⟨P, hP, hPw', under_eq_of_over h1 ho P hP hPw⟩, fun ho => ⟨P, hP, hPw, under_eq_of_over (h1.trans h12) ho P hP hPw'⟩⟩
  intro a ε r hL V V' hV hsame hdual
  have hLLC := hI.llc
  have hSan : LocalCorrespondence.LocalDataNonempty := hLLC.2.1
  have hnat := ((hLLC.2.2.2.2.2.2 a ε r hL).2 _ _ eK).1
  have hap := (hT B K1 K2 D.N (n_pos B D) hr φ Φ hbc).2.2.1 h12 w' w hww htor
  obtain ⟨c1, c0, s1, s0, -⟩ := hbc
  obtain ⟨R, hR⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex eK V
  have hRF := hap.2 a ε r hL eK V R heK hV hR
  obtain ⟨⟨V0, hV0⟩, -⟩ := (hI.smo K2 D.N Φ (n_pos B D) ⟨c0, s0⟩).1 a ε r hL w'
  have hres : LocalCorrespondence.WD.IsRes eK V V0 :=
    res_iso hR (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.finiteParameter_unique (n_pos B D) Φ c0 hL w' R V0 hRF hV0)
  obtain ⟨u0, hu0⟩ := hap.1 a ε r hL V0 hV0
  have hN0 : V0.N = 0 := sum_N hu0
  have hresI : LocalCorrespondence.WD.IsRes (extInv eK hdK) V0 V := isRes_inv eK hdK hres
  obtain ⟨A, hA1, hA2, hAV⟩ : ∃ A : LocalCorrespondence.WD (lf w') D.N, (PlaceLiesAbove w' (D.qt i n) → A = V0) ∧
      (¬ PlaceLiesAbove w' (D.qt i n) → LocalCorrespondence.WD.IsDual V0 A) ∧ LocalCorrespondence.WD.IsRes (extInv eK hdK) A V' := by
    by_cases hc : PlaceLiesAbove w' (D.qt i n)
    · exact ⟨V0, fun _ => rfl, fun h => absurd hc h, by rw [hsame (hiff.2 hc)]; exact hresI⟩
    · obtain ⟨A, hA⟩ := ex_dual hN0
      exact ⟨A, fun h => absurd h hc, fun _ => hA, res_dual hN0 hresI hA (hdual fun h => hc (hiff.1 h))⟩
  obtain ⟨U', hU', hUb⟩ := hblk w' hww a ε r hL V0 A hV0 hA1 hA2
  choose U hU using fun j => ArtinGaloisProofs.LocalParameterResInd.res_ex (extInv eK hdK) (U' j)
  have hex : ∀ g : (lf w).W, ∃ g', (extInv eK hdK).Im g g' := fun g =>
    (hSan.2.1 _ _ (extInv eK hdK) g).exists
  refine ⟨U, ArtinGaloisProofs.DegreeOneInductionRestriction.isSum_res _ hex (fun _ => rfl) hU' hU hAV, fun e he j => ?_⟩
  obtain ⟨hde, -, -⟩ := deg1 hF1 P hPw hPq hD1 e he
  let e' : LocalCorrespondence.Ext (lf (D.q i n)) (lf w') := extComp e eK
  have he' : EOv (le_sup_right.trans (h1.trans h12)) e' := fun x => by
    show eK.f (e.f _) = _
    rw [he x]
    exact heK _
  have hde' : e'.deg = 1 := extComp_deg e eK hde hdK
  have hup : ∀ (x : (lf w).Kˣ) (x' : (lf w').Kˣ) (z : ℂ), (x' : (lf w').K) = eK.f (x : (lf w).K) →
      ChV (D := D.sub K1 h1 (h12.trans h2)) a (U j) x z →
      ChV (D := D.sub K2 (h1.trans h12) h2) a (U' j) x' z := by
    intro x x' z hx hz g' hg'
    obtain ⟨g, hg⟩ := (hSan.2.1 _ _ eK g').exists
    rw [← res_val (hU j) (extInv_im eK hdK hg)]
    refine hz g (Units.ext ?_)
    rw [hnat g' g hg, hg', hx, localNorm_embedding_of_deg_one eK hdK]
  let up : (lf w).Kˣ → (lf w').Kˣ := fun x => Units.map eK.f.toMonoidHom x
  have hupv : ∀ x, (up x : (lf w').K) = eK.f (x : (lf w).K) := fun _ => rfl
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · obtain ⟨hu, hb⟩ := (hUb e' he' j).1 hj
    refine ⟨ArtinGaloisProofs.LocalParameterResInd.unr_res (hU j) hu, fun x z hx hz => hb (up x) z ?_ (hup x _ z (hupv x) hz)⟩
    show eK.f (x : (lf w).K) = eK.f (e.f _)
    rw [hx]
  · obtain ⟨hb1, hb2⟩ := (hUb e' he' j).2 hj
    refine ⟨fun u y t hu ht hy => ?_, fun x z hx hz => hb2 (up x) z ?_ (hup x _ z (hupv x) hz)⟩
    · have hnm : e'.nm (up u : (lf w').K) = e.nm (u : (lf w).K) := by
        have h3 : (up u : (lf w').K) = e'.f (e.nm (u : (lf w).K)) := by
          rw [hupv, extComp_f, embedding_localNorm_of_deg_one e hde]
        rw [h3, localNorm_embedding_of_deg_one e' hde']
      have hb := hb1 (up u) y t (by rw [hupv, hvK]; exact hu) ht (by rw [hnm]; exact hy)
      intro g hg
      obtain ⟨g', hg'⟩ := hex g
      rw [res_val (hU j) hg']
      refine hb g' (Units.ext ?_)
      rw [hupv, ← hg, hnat g' g (im_of_inv eK hdK hg'), embedding_localNorm_of_deg_one eK hdK]
    · show eK.f (x : (lf w).K) = eK.f (e.f _)
      rw [hx]

end ArtinGaloisProofs.SplitStepBlockDescent

open ArtinGalois.Fam ArtinGaloisProofs.SplitStepBlockDescent in
theorem ArtinGalois.Fam.DescendedForm.blkDown1_holds : ArtinGalois.Fam.DescendedForm.BlkDown1 := by
  unfold ArtinGalois.Fam.DescendedForm.BlkDown1
  intro _ hI hT B D K1 K2 _ _ h1 h12 h2 l _ hcyc χ φ Φ hbc i n w _ hw hsp htor hblk
  exact blk_down hI hT D K1 K2 h1 h12 h2 (Relation.ReflTransGen.single ⟨l, hcyc⟩) χ hbc i n w hw hsp htor hblk
