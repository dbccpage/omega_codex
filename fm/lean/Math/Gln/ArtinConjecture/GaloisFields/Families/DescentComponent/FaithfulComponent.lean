import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.NoetherianQuotient
import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.PrimeAvoidance
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.DescentMinimalPrime
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

section J0
variable {B : Base} {D1 D2 : Datum B} {c : Coef B} {H : Type} (C : Cx D1 c H)
  (lm : bS D1 c →+* WeightDiamondIwasawaAlgebra D1 c) (hlm : ∀ s x, IsLimS D1 c s x ↔ lm s = x)
  (T2 : Cmp D2 c) (τT : bT D2 c →+* bT D1 c)

theorem ker_le_J (t : bT D2 c) (ht : T2.π t = 0) : pi0 C lm hlm (τT t) ∈ DescentLimitClosureIdeal C lm hlm T2 τT := by
  rw [mem_descentLimitClosureIdeal]
  intro ψ hψ
  obtain ⟨-, x', hx'⟩ := hψ
  have := RingHom.congr_fun hx' t
  simp only [RingHom.comp_apply] at this
  rw [this, ht, map_zero]

def j0 : T2.A →+* (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT :=
  (Ideal.Quotient.lift (RingHom.ker T2.π) ((Ideal.Quotient.mk _).comp ((pi0 C lm hlm).comp τT)) fun t ht => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact ker_le_J C lm hlm T2 τT t ht).comp
    (RingHom.quotientKerEquivOfSurjective T2.surj).symm.toRingHom

theorem j0_pi (t : bT D2 c) : j0 C lm hlm T2 τT (T2.π t) = Ideal.Quotient.mk _ (pi0 C lm hlm (τT t)) := by
  have e : (RingHom.quotientKerEquivOfSurjective T2.surj).symm (T2.π t) = Ideal.Quotient.mk _ t := by
    rw [RingEquiv.symm_apply_eq]; rfl
  simp only [j0, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e,
    Ideal.Quotient.lift_mk]

theorem j0_inj (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses) (x2 : T2.A →+* Ql B.p)
    (Sm : (T2.A →+* Ql B.p) → Prop)
    (hden2 : ∀ a : T2.A, (∀ (χ : Arith D2) (x' : T2.A →+* Ql B.p) Fs, IsOfFinOrder χ.μ → LimOf χ (x'.comp T2.π) Fs →
      (∀ᶠ n in NatHyperfilter₂, ∀ w : RamanujanSelberg.Pl D2.K, ¬ D2.LiesAbovePlaceSet₂ (D2.P ∪ D2.AuxiliaryPlaceSet₂ n) w → UnrAt w (Fs n)) → x' a = 0) → a = 0)
    (hopen : ∃ g : T2.A, x2 g ≠ 0 ∧ ∀ x' : T2.A →+* Ql B.p, x' g ≠ 0 → Sm x')
    (hdesc : ∀ (χ : Arith D2) (x' : T2.A →+* Ql B.p), IsOfFinOrder χ.μ → Sm x' → IsUnramifiedLimitOfForms D2 χ (x'.comp T2.π) →
      ∃ (χ1 : Arith D1) (y : bT D1 c →+* Ql B.p), IsOfFinOrder χ1.μ ∧ IsUnramifiedLimitOfForms D1 χ1 y ∧ y.comp τT = x'.comp T2.π)
    (a : T2.A) (ha : j0 C lm hlm T2 τT a = 0) : a = 0 := by
  obtain ⟨g, hg, hgs⟩ := hopen
  obtain ⟨t, rfl⟩ := T2.surj a
  rw [j0_pi, Ideal.Quotient.eq_zero_iff_mem, pi0_mem_descentLimitClosureIdeal C lm hlm T2 τT hS h61 hC] at ha
  have hag : T2.π t * g = 0 := by
    apply hden2
    intro χ x' Fs hμ hlim hun
    rw [map_mul]
    by_cases hx : x' g = 0
    · rw [hx, mul_zero]
    · obtain ⟨χ1, y, hμ1, hy1, hyx⟩ := hdesc χ x' hμ (hgs x' hx) ⟨Fs, hlim, hun⟩
      have hyY : y ∈ LimitsOfDescents T2 τT := ⟨⟨χ1, hμ1, hy1⟩, x', hyx⟩
      have h1 := ha y hyY
      have h2 := RingHom.congr_fun hyx t
      simp only [RingHom.comp_apply] at h2
      rw [← h2, h1, zero_mul]
  have hg0 : g ≠ 0 := fun h => hg (by rw [h, map_zero])
  exact (mul_eq_zero.1 hag).resolve_right hg0

end J0

section Pt
variable {B : Base} {D1 D2 : Datum B} {c : Coef B} {H : Type} (C : Cx D1 c H)
  (lm : bS D1 c →+* WeightDiamondIwasawaAlgebra D1 c) (hlm : ∀ s x, IsLimS D1 c s x ↔ lm s = x)
  (T2 : Cmp D2 c) (τT : bT D2 c →+* bT D1 c)

theorem quot_reduced (I : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C)) (hI : I.radical = I) :
    Ideal.radical (R := (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ I) ⊥ = ⊥ := by
  refine le_antisymm (fun x hx => ?_) Ideal.le_radical
  obtain ⟨n, hn⟩ := hx
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
  rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, ← hI]
  exact ⟨n, hn⟩

theorem exists_z (hC : C.FamilyComplexHypotheses) (hinj : ∀ a, j0 C lm hlm T2 τT a = 0 → a = 0)
    (ι : (ArtinGaloisProofs.F8F_rec.base lm hlm).A →+* T2.A)
    (hι : ∀ a, j0 C lm hlm T2 τT (ι a) =
      Ideal.Quotient.mk (DescentLimitClosureIdeal C lm hlm T2 τT) (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a)) (x2 : T2.A →+* Ql B.p) :
    ∃ (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT))
      (z : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT →+* Ql B.p),
      Q ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT) ∧ Q.comap (j0 C lm hlm T2 τT) = ⊥ ∧
      Q ≤ RingHom.ker z ∧ z.comp (j0 C lm hlm T2 τT) = x2 := by
  classical
  haveI := X_noeth C lm hlm hC
  set X := (ArtinGaloisProofs.F8F_rec.base lm hlm).X C
  set J := DescentLimitClosureIdeal C lm hlm T2 τT
  obtain ⟨Q, hQ, hQc⟩ := exists_min_comap_bot (R := T2.A) (S := X ⧸ J) (⊥ : Ideal (X ⧸ J))
    (quot_reduced C lm hlm J (radical_JX_eq C lm hlm T2 τT)) (j0 C lm hlm T2 τT) (fun r hr => hinj r (by simpa using hr))
  have hQp : Q.IsPrime := hQ.1.1
  haveI : Module.Finite (ArtinGaloisProofs.F8F_rec.base lm hlm).A X := ArtinGalois.Fam.heckeSupportFiniteOverBase_holds B D1 c H C hC _
  have hXi : (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A X).IsIntegral :=
    (Algebra.IsIntegral.isIntegral (R := (ArtinGaloisProofs.F8F_rec.base lm hlm).A) (A := X) ·)
  let q : X →+* (X ⧸ J) ⧸ Q := (Ideal.Quotient.mk Q).comp (Ideal.Quotient.mk J)
  have hq : q.IsIntegral := RingHom.isIntegral_of_surjective _
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
  let g : T2.A →+* (X ⧸ J) ⧸ Q := (Ideal.Quotient.mk Q).comp (j0 C lm hlm T2 τT)
  have hgι : g.comp ι = q.comp (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A X) := by
    ext a
    simp only [g, q, RingHom.comp_apply, hι]
    rfl
  have hgI : g.IsIntegral := by
    apply RingHom.IsIntegral.tower_top ι g
    rw [hgι]
    exact RingHom.IsIntegral.trans _ _ hXi hq
  have hginj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : a ∈ Q.comap (j0 C lm hlm T2 τT) := by
      rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]; exact ha
    rw [hQc] at this
    exact this
  letI : Algebra T2.A ((X ⧸ J) ⧸ Q) := g.toAlgebra
  haveI : Algebra.IsIntegral T2.A ((X ⧸ J) ⧸ Q) := ⟨hgI⟩
  obtain ⟨z, hz⟩ := exists_point_over (R := T2.A) (S := (X ⧸ J) ⧸ Q) hginj x2
  refine ⟨Q, z.comp (Ideal.Quotient.mk Q), hQ, hQc, fun u hu => ?_, ?_⟩
  · rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hu, map_zero]
  · rw [← hz]; rfl

end Pt
end ArtinGaloisProofs.DescentMinimalPrime
