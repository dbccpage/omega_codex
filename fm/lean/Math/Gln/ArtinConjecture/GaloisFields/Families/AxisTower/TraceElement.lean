import Gln.ArtinConjecture.GaloisFields.Families.AxisTower.Statements
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.QuotientIsomorphism
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.ArithmeticCharacterExt
import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.LimitMap
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F10_three
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine IsFrob)

variable {B : Base}

theorem hp_coeff (a : Multiset ℂ) : (hp B a).coeff 0 = 1 ∧ (hp B a).coeff 1 = -B.iC.symm a.sum := by
  induction a using Multiset.induction_on with
  | empty => simp [hp, Polynomial.coeff_one]
  | cons z a ih =>
    have e : hp B (z ::ₘ a) = (1 - C (B.iC.symm z) * X) * hp B a := by simp [hp]
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [mul_coeff_zero]; simp [ih.1]
    · rw [sub_mul, coeff_sub, one_mul, mul_assoc, coeff_C_mul, coeff_X_mul, ih.1, ih.2]
      simp [Multiset.sum_cons, map_add]
      ring

theorem iwLim_neg {O G : Type} [CommRing O] [CommGroup G] [TopologicalSpace G] {p : ℕ} {x : ℕ → ArtinSoluble.Iwasawa O G}
    {y : ArtinSoluble.Iwasawa O G} (h : IsIwasawaUltralimit p x y) : IsIwasawaUltralimit p (fun n => -x n) (-y) := by
  intro U k
  filter_upwards [h U k] with n hn
  have : ArtinSoluble.Iwasawa.proj U (-x n - -y) = -ArtinSoluble.Iwasawa.proj U (x n - y) := by
    rw [show -x n - -y = -(x n - y) by ring, map_neg]
  rw [this]; exact (Ideal.neg_mem_iff _).2 hn

section fam
variable [CanP] {D : Datum B} {c : Coef B} {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ0}

theorem seedPoint_eq_augmentation (hUp : Up) (hFk : FamilyThroughAnchorTheorems) (h101 : FamilyAxisTheorem) (a : Axis A 𝓕) (hseed : Seed A c φ0)
    {x : 𝓕.TT →+* Ql B.p} (hx : 𝓕.LiesOverAnchor x) (t : 𝓕.TT) :
    x t = ((ArtinSoluble.Iwasawa.aug c.O A.Wax (a.α t) : c.O) : Ql B.p) := by
  have ho : 𝓕.χ0.IsOrigin := (((h101 B D A c φ0 hseed).2 𝔊 𝓕.can).2 𝓕).1
  let e1 : A.AxisIwasawaAlgebra c →+* Ql B.p := (Oof B c.Ep).subtype.comp (ArtinSoluble.Iwasawa.aug c.O A.Wax).toRingHom
  have he : A.EvI 1 e1 := ⟨fun o => by simp [e1], fun g => by simp [e1]⟩
  obtain ⟨χ, hμ, ha, ha'⟩ := a.cl 1 e1 φ0 IsOfFinOrder.one he hseed.2.2.2
  have hχ : χ = 𝓕.χ0 := ArtinGaloisProofs.F8R_S.arith_ext (by rw [hμ, ho.1]; rfl) (by rw [ha.2.2.2.1, ho.2])
  subst hχ
  have h := ArtinGaloisProofs.AnchorFamilyExistence.lim_unique ha'.2.1 𝓕.hx0.1.2
  have hx' : 𝓕.LiesOverAnchor (e1.comp a.α) := by
    refine RingHom.ext fun z => ?_
    obtain ⟨b, rfl⟩ := 𝓕.surj z
    exact RingHom.congr_fun h b
  obtain ⟨H, C, rfl, hH, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  have hP := (hFk B D c H C 𝓕.can hH).2 φ0 𝓕
  have := (hP.2.2.2.2.2.2.2.2.1 (Ql B.p) 𝓕.x0 hP.2.2.2.2.1).unique hx hx'
  rw [this]; rfl

theorem alpha_tr (hS : WeightRingProperties) (a : Axis A 𝓕) {w : ℕ → RamanujanSelberg.Pl D.K} (hw : Off D w) {P : ℕ → Ideal Zb} {f : ℕ → AbsGaloisRat}
    (hPf : ∀ n, Lies (P n) (w n) ∧ IsFrob D.K (P n) (f n)) {τ : A.AxisIwasawaAlgebra c}
    (hτ : IsIwasawaUltralimit B.p (fun n => (A.InducedAxisMatrix c (f n)⁻¹).trace) τ) : a.α (-(𝓕.FamilyHeckePolynomial w).coeff 1) = τ := by
  have h1 := a.αH w hw P f hPf 1
  simp only [Matrix.coeff_charpolyRev_eq_neg_trace] at h1
  have h2 := iwLim_neg h1
  simp only [neg_neg] at h2
  rw [map_neg, ← Polynomial.coeff_map]
  exact (ArtinGaloisProofs.F10_one.lim_unique hS A _).unique h2 hτ
end fam

end ArtinGaloisProofs.F10_three
