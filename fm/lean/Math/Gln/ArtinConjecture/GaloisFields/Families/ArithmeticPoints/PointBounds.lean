import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.SquareRoots
import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.IsobaricSums
import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.Normalization
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PowerPolynomials
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DeterminantAtArithmeticPoints
open ArtinGalois.Fam ArtinGalois.Fam.HeckePolysInterpolate ArtinGalois.Fam.HeckePointsOverArithmetic
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

variable {B : Base} {D : Datum B}

theorem coeff_pow (a : Multiset ℂ) (k : ℕ) (hc : Multiset.card a = B.p) :
    (hp B (a.map (· ^ k))).coeff B.p = (-1) ^ B.p * (B.iC.symm a.prod) ^ k := by
  have h := ArtinGaloisProofs.HeckePolysInterpolate.hp_coeff B (a.map (· ^ k))
  rw [Multiset.card_map, hc] at h
  rw [h, Multiset.prod_map_pow, map_pow]
  simp

theorem det_one (A : F0 D) (c : Coef B) (hV : A.ValIn c) {g : AbsGaloisRat} (hg : g ∈ Gal D.K) :
    (IR A 1 g).det = ((ArtinSoluble.Iwasawa.aug c.O A.Wax (A.InducedAxisMatrix c g).det : c.O) : Ql B.p) := by
  set e1 : A.AxisIwasawaAlgebra c →+* Ql B.p := (Oof B c.Ep).subtype.comp (ArtinSoluble.Iwasawa.aug c.O A.Wax).toRingHom with he1d
  have he1 : A.EvI 1 e1 := ⟨fun o => by simp [e1], fun g => by simp [e1]⟩
  show (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta 1) g).val.det = _
  rw [ArtinGaloisProofs.HeckePolysInterpolate.indRep_val A c hV he1 hg,
    show (A.InducedAxisMatrix c g).map e1 = e1.mapMatrix (A.InducedAxisMatrix c g) from rfl, ← RingHom.map_det]
  rfl

theorem e_close (hO : CoefficientRingProperties) (A : F0 D) (c : Coef B) (e : A.AxisIwasawaAlgebra c →+* Ql B.p)
    (he1 : ∀ o : c.O, e (algebraMap c.O _ o) = o) (x : A.AxisIwasawaAlgebra c) :
    ‖e x - ((ArtinSoluble.Iwasawa.aug c.O A.Wax x : c.O) : Ql B.p)‖ < 1 := by
  have := ArtinGaloisProofs.AnchorFamilyExistence.pComplete_coefficientRing c hO
  have hb : ∀ z, ‖e z‖ ≤ 1 := ArtinGaloisProofs.HeckePointsOverArithmetic.ev_le c hO e he1
  set z := x - algebraMap c.O (A.AxisIwasawaAlgebra c) (ArtinSoluble.Iwasawa.aug c.O A.Wax x) with hz
  have hz0 : ArtinSoluble.Iwasawa.aug c.O A.Wax z = 0 := by rw [hz, map_sub, AlgHom.commutes]; simp
  have h := small_of_units e hb z fun m hm => by
    rw [ArtinSoluble.Iwasawa.isUnit_iff, map_sub, map_pow, hz0, zero_pow hm.ne', map_one, zero_sub]
    exact isUnit_one.neg
  rwa [hz, map_sub, he1] at h

variable [CanP]

theorem tt_facts (hUp : Up) (hF : FamilyThroughAnchorTheorems) {c : Coef B} {D' : Datum B} {𝔊 : Loci D' c} {φ : RamanujanSelberg.G D'.K D'.N → ℂ}
    (𝓕 : FamilyThroughAnchor 𝔊 φ) : IsLocalRing 𝓕.TT ∧ Module.Finite (WeightDiamondIwasawaAlgebra D' c) 𝓕.TT := by
  obtain ⟨H, C, hloci, hC0, -⟩ := hUp.spec B D' c 𝔊 𝓕.ok.1 𝓕.can
  subst hloci
  obtain ⟨-, -, -, -, -, hfin, -, hloc, -⟩ := (hF B D' c H C 𝓕.can hC0).2 φ 𝓕
  exact ⟨hloc, hfin⟩

theorem origin (hUp : Up) (hF : FamilyThroughAnchorTheorems) (hS : WeightRingProperties) (hdesc : DescentsExistUnique) (h10 : AxisWeightMapUnique) (A : F0 D) (c : Coef B)
    (hMidK : A.Mid D.K) (hS0 : D.S0p)
    {𝔊1 : Loci (D.noR D.K (kF_le D)) c} {φ1 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕1 : FamilyThroughAnchor 𝔊1 φ1) (hd1 : A.IsDescE 1 D.K φ1)
    (ho1 : 𝓕1.χ0.IsOrigin) :
    ∃ x1 : 𝓕1.TT →+* Ql B.p, (∀ z : WeightDiamondIwasawaAlgebra (D.noR D.K (kF_le D)) c,
        x1 (@algebraMap _ _ _ _ (FamilyThroughAnchor.instAlgebraTwistedAdjointStarRingT 𝓕1) z) = ((ArtinSoluble.Iwasawa.aug c.O _ z : c.O) : Ql B.p)) ∧
      ∀ (w : RamanujanSelberg.Pl D.K) P g, (B.p : 𝓞 D.K) ∉ w.asIdeal → Lies P w → IsFrob D.K P g →
        x1 ((𝓕1.FamilyHeckePolynomial fun _ => w).coeff B.p) = (-1) ^ B.p * (IR A 1 g⁻¹).det := by
  obtain ⟨H, C, hloci, hC0, -⟩ := hUp.spec B (D.noR D.K (kF_le D)) c 𝔊1 𝓕1.ok.1 𝓕1.can
  subst hloci
  letI : Algebra (WeightDiamondIwasawaAlgebra (D.noR D.K (kF_le D)) c) 𝓕1.TT := FamilyThroughAnchor.instAlgebraTwistedAdjointStarRingT 𝓕1
  letI : Algebra (WeightDiamondIwasawaAlgebra (D.noR D.K (kF_le D)) c) 𝓕1.A := 𝓕1.toCmp.alg
  obtain ⟨-, -, -, -, hg, -, -, -, hext, -, -, -, happr, -⟩ := (hF B _ c H C 𝓕1.can hC0).2 φ1 𝓕1
  obtain ⟨x1, hx1, -⟩ := hext (Ql B.p) 𝓕1.x0 hg
  have hπ : x1.comp 𝓕1.πT = 𝓕1.x0.comp 𝓕1.π := by
    rw [FamilyThroughAnchor.πT, ← RingHom.comp_assoc, hx1]
  have hbase : ∀ z : WeightDiamondIwasawaAlgebra (D.noR D.K (kF_le D)) c,
      x1 (algebraMap _ 𝓕1.TT z) = ((ArtinSoluble.Iwasawa.aug c.O _ z : c.O) : Ql B.p) := by
    intro z
    have h1 : x1 (algebraMap _ 𝓕1.TT z) = 𝓕1.x0 (algebraMap _ 𝓕1.A z) := by
      rw [← hx1]; rfl
    rw [h1]
    exact ArtinGaloisProofs.F9_germ.isPt_base hS 𝓕1.hx0 ho1 z
  refine ⟨x1, hbase, fun w P g hw hP hg' => ?_⟩
  have hAri1 : A.Ari 1 := ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h10 IsOfFinOrder.one
  have hEv : EvSr 𝓕1.χ0 (x1.comp (algebraMap (WeightDiamondIwasawaAlgebra (D.noR D.K (kF_le D)) c) 𝓕1.TT)) := by
    have e : x1.comp (algebraMap (WeightDiamondIwasawaAlgebra (D.noR D.K (kF_le D)) c) 𝓕1.TT) =
        (Oof B c.Ep).subtype.comp (ArtinSoluble.Iwasawa.aug c.O _).toRingHom := RingHom.ext hbase
    rw [e]; exact ArtinGaloisProofs.F9_germ.aug_evSr _ ho1
  have hAppr : 𝓕1.Appr 𝓕1.χ0 x1 (fun _ => φ1) := by
    refine ⟨⟨?_, 𝓕1.anc.2.2.1, hEv⟩, ?_, Filter.Eventually.of_forall fun _ => 𝓕1.anc.1⟩
    · show C.Good (x1.comp 𝓕1.πT)
      rw [hπ]; exact hg
    · rw [hπ]; exact 𝓕1.hx0.1.2
  have hoff := ArtinGaloisProofs.HeckePointsOverArithmetic.off_of (D' := D.noR D.K (kF_le D)) rfl hS0 w hw
  obtain ⟨a, hsat, hlim⟩ := happr 𝓕1.χ0 x1 (fun _ => φ1) (fun _ => w) hAppr hoff
  have hl := hlim B.p
  rw [Polynomial.coeff_map] at hl
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
  filter_upwards [hsat] with n hn
  have hd := ((hdesc B D A 1 hAri1 D.K hMidK).2.2.2 φ1 w P g (a n) hd1 hw hP hg' hn).1
  obtain ⟨ψ, -, -, hs⟩ := hn
  have hca : Multiset.card (a n) = B.p := hs.1
  have h2 := ArtinGaloisProofs.HeckePolysInterpolate.hp_coeff B (a n)
  rw [hca] at h2
  rw [h2, hd]

theorem y_facts (hUp : Up) (hF : FamilyThroughAnchorTheorems) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (A : F0 D) (c : Coef B)
    (K2 : Fld) [NumberField K2] (h2 : D.kF ≤ K2) (L : DatumLiesOver (D.noR D.K (kF_le D)) (D.noR K2 h2))
    (hsm : ∀ s, L.sm c s = s)
    {𝔊1 : Loci (D.noR D.K (kF_le D)) c} {φ1 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕1 : FamilyThroughAnchor 𝔊1 φ1)
    {𝔊2 : Loci (D.noR K2 h2) c} {φ2 : RamanujanSelberg.G K2 D.N → ℂ} (𝓕2 : FamilyThroughAnchor 𝔊2 φ2)
    (f : 𝓕2.TT →+* 𝓕1.TT) (α : 𝓕2.TT →+* A.AxisIwasawaAlgebra c) (j : WeightGroup D →* A.Wax) (hj : A.IsWeightToAxisArtinMap j) (hBC : IsFamilyBaseChangeMap 𝓕2 𝓕1 L f)
    (hαS : ∀ s : WeightDiamondIwasawaAlgebra (D.noR K2 h2) c, α (@algebraMap _ _ _ _ (FamilyThroughAnchor.instAlgebraTwistedAdjointStarRingT 𝓕2) s) =
      iwasawaAlgebraMap (RingHom.id _) (j.comp (MonoidHom.fst (WeightGroup D) (Dg (D.noR K2 h2)))) (hj.1.comp continuous_fst) s)
    (η : A.Wax →* (Ql B.p)ˣ) (e : A.AxisIwasawaAlgebra c →+* Ql B.p) (y : 𝓕1.TT →+* Ql B.p) (he : A.EvI η e)
    (hy : y.comp f = e.comp α) :
    (∀ o : c.O, y (@algebraMap _ _ _ _ (FamilyThroughAnchor.instAlgebraTwistedAdjointStarRingT 𝓕1) (algebraMap c.O (WeightDiamondIwasawaAlgebra (D.noR D.K (kF_le D)) c) o)) = o) ∧
      ∀ t, ‖y t‖ ≤ 1 := by
  letI : Algebra (WeightDiamondIwasawaAlgebra (D.noR D.K (kF_le D)) c) 𝓕1.TT := FamilyThroughAnchor.instAlgebraTwistedAdjointStarRingT 𝓕1
  set fS : WeightDiamondIwasawaAlgebra (D.noR D.K (kF_le D)) c →+* Ql B.p := y.comp (algebraMap _ 𝓕1.TT) with hfSd
  have hfS : ∀ s, fS s = e (iwasawaAlgebraMap (RingHom.id _) (j.comp (MonoidHom.fst (WeightGroup D) (Dg (D.noR K2 h2))))
      (hj.1.comp continuous_fst) s) := by
    intro s
    have h1 := (hBC.1.1 s).trans (congrArg _ (hsm s))
    have h2' := congrArg y h1
    have h3 := DFunLike.congr_fun hy (@algebraMap _ _ _ _ (FamilyThroughAnchor.instAlgebraTwistedAdjointStarRingT 𝓕2) s)
    simp only [RingHom.comp_apply] at h3
    rw [← hαS s, ← h3, h2']
    rfl
  have h1 : ∀ o : c.O, fS (algebraMap c.O _ o) = o := by
    intro o; rw [hfS]; exact (congrArg e (ArtinGaloisProofs.HeckePointsOverArithmetic.iwasawaAlgebraMap_algebraMap c _ _ o)).trans (he.1 o)
  have := (ArtinGaloisProofs.AnchorFamilyExistence.grp (D := D.noR D.K (kF_le D)) c hS).1
  have hb : ∀ s, ‖fS s‖ ≤ 1 := ArtinGaloisProofs.HeckePointsOverArithmetic.ev_le c hO fS h1
  obtain ⟨-, hfin⟩ := tt_facts hUp hF 𝓕1
  have := hfin
  have hint : (algebraMap (WeightDiamondIwasawaAlgebra (D.noR D.K (kF_le D)) c) 𝓕1.TT).IsIntegral := fun t =>
    Algebra.IsIntegral.isIntegral (R := WeightDiamondIwasawaAlgebra (D.noR D.K (kF_le D)) c) t
  exact ⟨h1, norm_le_of_integral _ hint y hb⟩

end ArtinGaloisProofs.DeterminantAtArithmeticPoints
