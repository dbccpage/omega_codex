import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.ComponentUniqueness
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyInductionBase
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

theorem main [CanP] (hU : Up) (hS : WeightRingProperties) (hF : FamilyThroughAnchorTheorems) (hR : ApiRec) (hlev : FamilyLevelIndependence) (h2b : FamilyGermAtOrigin)
    (h10 : FamilyAxisTheorem) (hdesc : DescentsExistUnique) (hanc : TwistedFormsAreAnchors) {B : Base} {D : Datum B} {c : Coef B}
    {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (A : F0 D) (hA : Seed A c φ0)
    (h : D.kF ≤ D.K) : SubfieldDescentAt 𝓕 A D.K h le_rfl := by
  intro φ1 hφ1 _ _ 𝔊1 hcan1
  obtain ⟨⟨-, hunr⟩, h10f⟩ := h10 B D A c φ0 hA
  have hor : 𝓕.χ0.IsOrigin := ((h10f 𝔊 𝓕.can).2 𝓕).1
  obtain ⟨ax⟩ := ((h10f 𝔊 𝓕.can).2 𝓕).2.1
  have hari : A.Ari 1 := ⟨continuous_const, ax.j, 𝓕.χ0, ax.hj, by rw [hor.1, MonoidHom.one_comp]⟩
  have hmid : A.Mid D.K := by
    obtain ⟨σ, h1, h2, h3⟩ := A.onto 1 1 (Or.inl rfl)
    exact ⟨⟨h, σ, h1, h2, h3⟩, le_sup_left⟩
  have hd0 : A.IsDescE 1 D.K φ0 := (hanc B D A 1 φ0 hA.1 hA.2.1 IsOfFinOrder.one hA.2.2.2).1
  have hsp : ArtinGalois.Aut.SatakeSpan φ0 = ArtinGalois.Aut.SatakeSpan φ1 := (hdesc B D A 1 hari D.K hmid).2.1 φ0 φ1 hd0 hφ1
  obtain ⟨𝓕1⟩ := (h10f 𝔊1 hcan1).1
  have hor1 : 𝓕1.χ0.IsOrigin := ((h10f 𝔊1 hcan1).2 𝓕1).1
  have hχ : 𝓕1.χ0 = 𝓕.χ0 := origin_unique c hS hor1 hor
  have hker : ∀ t, 𝓕1.π t = 0 ↔ 𝓕.π t = 0 :=
    (hlev B D c 𝔊 φ0 𝓕 D.nn D.hnn le_rfl hA.1 𝔊1 hcan1).2 𝓕1 (fun g => congrArg (fun χ : Arith D => χ.μ g) hχ)
  have hpt : 𝓕1.x0.comp 𝓕1.π = 𝓕.x0.comp 𝓕.π :=
    isOldFormLimitPoint_unique hS 𝓕1.hx0.1 (hχ.symm ▸ 𝓕.hx0.1)
  have hold : IsOld 𝓕.χ0 φ0 := 𝓕.hx0.1.1
  have hS0 : ArtinGalois.Aut.Sph φ0 := ArtinGaloisProofs.F8F_rec.sph_of_form hold.1
  have hpt1 : 𝓕1.toCmp.IsPt 𝓕1.χ0 𝓕1.x0 φ1 := ⟨isConstantSequenceLimitPoint_of_sp_eq hφ1.1 hS0 hsp 𝓕1.hx0.1, 𝓕1.hx0.2⟩
  obtain ⟨H, C, hCl, hC, h9⟩ := hU.spec B D c 𝔊1 𝓕1.ok.1 hcan1
  subst hCl
  obtain ⟨h21, -, hcomp, -, hgood, -, -, -, -, -, -, hzero, -⟩ := (hF B D c H C hcan1 hC).2 φ0 𝓕1
  refine ⟨𝓕1.toCmp, 𝓕1.x0, hcomp, ⟨𝓕1.χ0, hor1, hpt1⟩, ?_, off_const hA.2.1, ?_, ?_, ?_⟩
  · rintro T' x' hT' ⟨χ, hχ', hpt'⟩
    refine comp_unique hR 𝓕1 hcomp hgood T' hT' x' ?_
    obtain rfl := origin_unique c hS hχ' hor1
    exact isOldFormLimitPoint_unique hS hpt'.1 hpt1.1
  · refine ⟨h21.1, h21.2.2.1, h21.2.1, ?_, dense_unr C 𝓕1.toCmp h21 hunr⟩
    intro Q _ hQ
    obtain ⟨-, -, -, -, x, hx, ⟨J, -, ⟨a, haJ, hax⟩, -, het⟩, -⟩ := h21
    have he : x = 𝓕1.x0 := by
      refine RingHom.ext fun t => ?_
      obtain ⟨u, rfl⟩ := 𝓕1.toCmp.surj t
      exact RingHom.congr_fun (isOldFormLimitPoint_unique hS hx.1 𝓕1.hx0.1) u
    refine isEtaleAt_of_away a (het a haJ) Q ?_
    rw [hQ, RingHom.mem_ker, ← he]
    exact hax
  · have hle : RingHom.ker 𝓕.π ≤ RingHom.ker 𝓕1.π := fun t ht => (hker t).2 ht
    let e : 𝓕.A →+* 𝓕1.A := 𝓕.π.liftOfSurjective 𝓕.toCmp.surj ⟨𝓕1.π, hle⟩
    have he : ∀ t, e (𝓕.π t) = 𝓕1.π t :=
      fun t => RingHom.liftOfRightInverse_comp_apply _ _ _ _ t
    have hcomp' : e.comp 𝓕.π = 𝓕1.π := RingHom.ext he
    have hx : 𝓕1.x0.comp e = 𝓕.x0 := by
      refine RingHom.ext fun a => ?_
      obtain ⟨t, rfl⟩ := 𝓕.toCmp.surj a
      show 𝓕1.x0 (e (𝓕.π t)) = _
      rw [he]
      exact RingHom.congr_fun hpt t
    have halg : ∀ s : WeightDiamondIwasawaAlgebra D c, e (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A s) = algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕1.A s := by
      intro s
      obtain ⟨-, ⟨l, lsurj, hl⟩, -⟩ := hS B D c
      obtain ⟨s', rfl⟩ := lsurj s
      rw [← 𝓕.toCmp.compat s' (l s') ((hl s' _).2 rfl), he]
      exact 𝓕1.toCmp.compat s' (l s') ((hl s' _).2 rfl)
    refine ⟨e, ?_, hx, halg, ?_, ?_⟩
    · refine (injective_iff_map_eq_zero e).2 fun a ha => ?_
      obtain ⟨t, rfl⟩ := 𝓕.toCmp.surj a
      rw [he] at ha
      exact (hker t).1 ha
    · intro w' w f _ hov
      show PowRoots D.N f ((LimitHeckePolynomial₂ D c w).map 𝓕1.π) (((LimitHeckePolynomial₂ D c w').map 𝓕.π).map e)
      rw [Polynomial.map_map, hcomp']
      exact powRoots_of_eq _ hzero w' w f hov
    · obtain ⟨g, hg, -⟩ := (h2b B D c _ φ0 𝓕1 hor1).1
      refine ⟨g, hg, ?_, ?_, ?_, ?_⟩
      · intro o; rw [RingHom.comp_apply, halg]; exact hg.1 o
      · intro w; rw [RingHom.comp_apply, halg]; exact hg.2.1 w
      · intro i; rw [RingHom.comp_apply, halg]; exact hg.2.2.1 i
      · intro t
        rw [RingHom.comp_apply, hg.2.2.2, ← hx]
        rfl
  · intro χ x hχ' hev
    exact system_at C hU.occurringPointsClosed₂ hC h9 hA.2.1 𝓕1.toCmp hcomp.1 χ x hχ' hev

end ArtinGaloisProofs.FamilyInductionBase

theorem ArtinGalois.Fam.solubleDescent_baseCase_holds : ArtinGalois.Fam.InductionBaseImplication := by
  unfold ArtinGalois.Fam.InductionBaseImplication
  intro _ hU _ hS hF hR hlev h2b h10 hdesc hanc B D c 𝔊 φ0 𝓕 A hA h
  exact ArtinGaloisProofs.FamilyInductionBase.main hU hS hF hR hlev h2b h10 hdesc hanc 𝓕 A hA h
