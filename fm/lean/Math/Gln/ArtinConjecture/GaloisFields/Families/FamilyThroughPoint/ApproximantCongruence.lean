import Gln.ArtinConjecture.GaloisFields.Statements.FamilyThroughBasePoint.RankComparison
import Gln.ArtinConjecture.GaloisFields.Families.SimplePoints.UniquePointOfForm
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.SmallValueIdeal
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.ApproximantLocalProperties
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertialClassConstancy
open ArtinGalois.Fam ArtinGaloisProofs.F8R_O
open DworkFamily.St (Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem part1 {C : Cx D c H} {χ0 : Arith D} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (hsph : ArtinGalois.Aut.Sph φ0)
    {Z : Cmp D c} (hZ : IsLocalFiniteAnchorFamily C χ0 φ0 Z)
    (χ : Arith D) (x : Z.A →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ) (hx : Z.Cls C χ x) (hF : Z.IsApproximantSequence χ x Fs) :
    ∀ᶠ n in NatHyperfilter₂, ∀ f f0 : AbstractLevelHeckeAlgebra D c n →+* Ql B.p, EvF n χ (Fs n) f → EvF n χ0 φ0 f0 → ∀ (w : PlaceOutsideLevel D n) (i : ℕ),
      ‖f (T D c n w i) - f0 (T D c n w i)‖ < 1 := by
  obtain ⟨hloc, -, hfin, -, x0, ⟨hold, hO⟩, -⟩ := hZ
  haveI := hloc
  haveI := hfin
  obtain ⟨-, hμ, hev⟩ := hx
  have hxle : ∀ a, ‖x a‖ ≤ 1 := int_le (R := WeightDiamondIwasawaAlgebra D c) x fun r => evSr_le χ hμ _ hev r
  have hcoordNormLeOne : ∀ a, ‖x0 a‖ ≤ 1 := fun a => (mem_Oof.1 (hO a)).2
  let ι : Ql B.p → Z.A := fun z =>
    if h : z ∈ Oof B c.Ep then algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A (algebraMap c.O (WeightDiamondIwasawaAlgebra D c) ⟨z, h⟩) else 0
  have hι : ∀ a, x (ι (x0 a)) = x0 a ∧ x0 (ι (x0 a)) = x0 a := fun a => by
    simp only [ι, dif_pos (hO a)]
    exact ⟨hev.1 ⟨_, hO a⟩, x0_O x0 hold ⟨_, hO a⟩⟩
  have hcong := cong_local x x0 hxle hcoordNormLeOne ι hι
  obtain ⟨⟨fs, hfs, hlim⟩, hinv⟩ := hF
  obtain ⟨-, f0s, hf0, hlim0⟩ := hold
  let t : bT D c := show ∀ n, AbstractLevelHeckeAlgebra D c n from fun n =>
    if h : ∃ w : PlaceOutsideLevel D n, ∃ i, ¬ ‖fs n (T D c n w i) - f0s n (T D c n w i)‖ < 1
    then T D c n h.choose h.choose_spec.choose else 0
  have ht := ((hlim t).sub (hlim0 t)).norm
  have hsmall : ∀ᶠ n in NatHyperfilter₂, ‖fs n (t n) - f0s n (t n)‖ < 1 := ht.eventually_lt_const (hcong (Z.π t))
  filter_upwards [hsmall, hfs, hf0, hinv] with n hn hfn hf0n hin
  intro f f0 ef ef0 w i
  rw [ArtinGalois.Fam.formPointUnique_holds B D c n χ (Fs n) f (fs n) hfn.1 hin.1 ef hfn.2,
    ArtinGalois.Fam.formPointUnique_holds B D c n χ0 φ0 f0 (f0s n) hf0n.1 hsph ef0 hf0n.2]
  by_contra hb
  have h : ∃ w : PlaceOutsideLevel D n, ∃ i, ¬ ‖fs n (T D c n w i) - f0s n (T D c n w i)‖ < 1 := ⟨w, i, hb⟩
  simp only [t, dif_pos h] at hn
  exact h.choose_spec.choose_spec hn

end ArtinGaloisProofs.InertialClassConstancy

theorem ArtinGalois.Fam.familyToralOfRankConstancy_holds : ArtinGalois.Fam.FamilyToralOfRankConstancy := by
  unfold ArtinGalois.Fam.FamilyToralOfRankConstancy
  intro hS _ _ _ hR B D c H C hC hOK hG χ0 φ0 hA hsph ho hsm hic Z hZ hZc χ x Fs hx hF
  have hRk : ArtinGaloisProofs.InertialClassConstancy.RkH C χ0 φ0 Z := hR B D c H C hC hOK hG χ0 φ0 hA hsph ho Z hZ hZc
  filter_upwards [ArtinGaloisProofs.InertialClassConstancy.part1 hsph hZ χ x Fs hx hF,
    ArtinGaloisProofs.InertialClassConstancy.part23 hS hC hA hsph hsm hic hZ hRk χ x Fs hx hF] with n h1 h2
  exact ⟨h1, h2⟩
