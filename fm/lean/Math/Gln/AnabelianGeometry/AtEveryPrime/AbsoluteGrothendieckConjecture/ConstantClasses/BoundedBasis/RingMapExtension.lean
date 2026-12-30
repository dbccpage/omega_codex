import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.RingMapExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.FractionFieldEmbedding

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxRing Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {D : PBAtEveryPrime p h} {n : ℕ} (hG : spectralNormMultiplicativeAtEveryPrime D n)

def restrictToLevelRingAtEveryPrime (φ : IteratedPowerSeries D.K →+* IteratedPowerSeries D.K) (hφ : ∀ f, D.A n D.F f → D.A n D.F (φ f)) : bkSAtEveryPrime D n →+* bkSAtEveryPrime D n where
  toFun x := ⟨φ x, (mem_levelSubring_iff_atEveryPrime D n).2 (hφ x ((mem_levelSubring_iff_atEveryPrime D n).1 x.2))⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' x y := Subtype.ext (map_mul φ (x : IteratedPowerSeries D.K) y)
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ (x : IteratedPowerSeries D.K) y)

theorem restrictToLevelRing_inj_atEveryPrime (φ : IteratedPowerSeries D.K →+* IteratedPowerSeries D.K) (hφ : ∀ f, D.A n D.F f → D.A n D.F (φ f))
    (hi : ∀ f, D.A n D.F f → φ f = 0 → f = 0) : Function.Injective ((bkιAtEveryPrime hG).comp (restrictToLevelRingAtEveryPrime φ hφ)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h1 : restrictToLevelRingAtEveryPrime φ hφ x = 0 := (map_eq_zero_iff _ (bkι_inj_atEveryPrime hG)).1 hx
  have h2 : φ x = 0 := congrArg Subtype.val h1
  exact Subtype.ext (hi x ((mem_levelSubring_iff_atEveryPrime D n).1 x.2) h2)

theorem withAbs_equiv_eq_algebraMap_fractionRing_atEveryPrime (x : bkSAtEveryPrime D n) : WithAbs.equiv (fractionFieldAbsoluteValueAtEveryPrime hG) (bkιAtEveryPrime hG x) = algebraMap _ (FractionRing (bkSAtEveryPrime D n)) x := by
  unfold bkιAtEveryPrime
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]

def fractionFieldExtension₂AtEveryPrime (φ : IteratedPowerSeries D.K →+* IteratedPowerSeries D.K) (hφ : ∀ f, D.A n D.F f → D.A n D.F (φ f))
    (hi : ∀ f, D.A n D.F f → φ f = 0 → f = 0) : bkΦAtEveryPrime hG →+* bkΦAtEveryPrime hG :=
  (IsFractionRing.lift (A := bkSAtEveryPrime D n) (K := FractionRing (bkSAtEveryPrime D n)) (restrictToLevelRing_inj_atEveryPrime hG φ hφ hi)).comp
    (WithAbs.equiv (fractionFieldAbsoluteValueAtEveryPrime hG)).toRingHom
variable {φ : IteratedPowerSeries D.K →+* IteratedPowerSeries D.K} {hφ : ∀ f, D.A n D.F f → D.A n D.F (φ f)}
  {hi : ∀ f, D.A n D.F f → φ f = 0 → f = 0}

theorem fractionFieldExtension_toLevelFractionField_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : fractionFieldExtension₂AtEveryPrime hG φ hφ hi (toLevelFractionFieldAtEveryPrime hG f) = toLevelFractionFieldAtEveryPrime hG (φ f) := by
  rw [toLevelFractionField_eq_atEveryPrime hG hf, toLevelFractionField_eq_atEveryPrime hG (hφ f hf)]
  unfold fractionFieldExtension₂AtEveryPrime
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, withAbs_equiv_eq_algebraMap_fractionRing_atEveryPrime,
    IsFractionRing.lift_algebraMap]
  rfl

theorem norm_fractionFieldExtension_atEveryPrime (hn : ∀ f, D.A n D.F f → D.sp n (φ f) = D.sp n f) (x : bkΦAtEveryPrime hG) :
    ‖fractionFieldExtension₂AtEveryPrime hG φ hφ hi x‖ = ‖x‖ := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := exists_eq_toLevelFractionField_div_atEveryPrime hG x
  rw [map_div₀, norm_div, norm_div, fractionFieldExtension_toLevelFractionField_atEveryPrime hG ha, fractionFieldExtension_toLevelFractionField_atEveryPrime hG hb, norm_toLevelFractionField_atEveryPrime hG (hφ a ha), norm_toLevelFractionField_atEveryPrime hG (hφ b hb),
    norm_toLevelFractionField_atEveryPrime hG ha, norm_toLevelFractionField_atEveryPrime hG hb, hn a ha, hn b hb]

end

end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
