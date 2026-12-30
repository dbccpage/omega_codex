import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.FormalGroupTaylorMap.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.RankOneBase

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De

noncomputable section

open MvPowerSeries

section Int

variable {Cp : Type*} [NontriviallyNormedField Cp] [IsUltrametricDist Cp]

def unitBallSubring₂ : Subring Cp where
  carrier := {c | ‖c‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := @fun a b ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  neg_mem' := @fun a ha => by
    show ‖-a‖ ≤ 1
    rw [norm_neg]
    exact ha
  mul_mem' := @fun a b ha hb => by
    show ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb

variable (T : Subring (MvPowerSeries (Fin 1) Cp))
    (hT : ∀ f, f ∈ T ↔ ∀ I, ‖coeff I f‖ ≤ 1)

def toUnitBallSeriesFun (f : T) : MvPowerSeries (Fin 1) (unitBallSubring₂ (Cp := Cp)) :=
  fun I => ⟨coeff I (f : MvPowerSeries (Fin 1) Cp), (hT _).1 f.2 I⟩

theorem map_toOFun (f : T) :
    map (unitBallSubring₂ (Cp := Cp)).subtype (toUnitBallSeriesFun T hT f) = f := by
  ext I
  rw [coeff_map]
  rfl

theorem map_unitBallSubring_inj {a b : MvPowerSeries (Fin 1) (unitBallSubring₂ (Cp := Cp))}
    (h : map (unitBallSubring₂ (Cp := Cp)).subtype a = map (unitBallSubring₂ (Cp := Cp)).subtype b) : a = b := by
  ext I
  have := congrArg (coeff I) h
  simpa [coeff_map] using this

def toUnitBallSeries : T →+* MvPowerSeries (Fin 1) (unitBallSubring₂ (Cp := Cp)) where
  toFun := toUnitBallSeriesFun T hT
  map_one' := map_unitBallSubring_inj (by simp [map_toOFun])
  map_mul' f g := map_unitBallSubring_inj (by simp [map_toOFun])
  map_zero' := map_unitBallSubring_inj (by simp [map_toOFun])
  map_add' f g := map_unitBallSubring_inj (by simp [map_toOFun])

theorem map_toO (f : T) :
    map (unitBallSubring₂ (Cp := Cp)).subtype (toUnitBallSeries T hT f) = f :=
  map_toOFun T hT f

def ofUnitBallSeries : MvPowerSeries (Fin 1) (unitBallSubring₂ (Cp := Cp)) →+* T :=
  (map (unitBallSubring₂ (Cp := Cp)).subtype).codRestrict T fun a => (hT _).2 fun I => by
    rw [coeff_map]
    exact (coeff I a).2

def integralMulTaylor : T →+* MvPowerSeries (Fin 1) T :=
  (map (ofUnitBallSeries T hT)).comp ((mulTaylorMap (unitBallSubring₂ (Cp := Cp))).comp (toUnitBallSeries T hT))

theorem integralMulTaylor_val (f : T) (J : Fin 1 →₀ ℕ) :
    ((coeff J (integralMulTaylor T hT f) : T) : MvPowerSeries (Fin 1) Cp) =
      map (unitBallSubring₂ (Cp := Cp)).subtype (coeff J (mulTaylorMap _ (toUnitBallSeries T hT f))) := by
  rw [integralMulTaylor, RingHom.comp_apply, RingHom.comp_apply, coeff_map]
  rfl

theorem integralMulTaylor_zero (f : T) : constantCoeff (integralMulTaylor T hT f) = f := by
  apply Subtype.ext
  rw [← coeff_zero_eq_constantCoeff_apply, integralMulTaylor_val, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_mulTaylorMap, map_toO]

theorem integralMulTaylor_coeff (f : T) (I : Fin 1 →₀ ℕ) :
    constantCoeff ((coeff I (integralMulTaylor T hT f) : T) : MvPowerSeries (Fin 1) Cp) =
      coeff I (f : MvPowerSeries (Fin 1) Cp) := by
  rw [integralMulTaylor_val, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_coeff_mulTaylorMap]
  rfl

theorem integralMulTaylor_lin (c : Cp) (f g : T) (hc : ‖c‖ ≤ 1)
    (hg : (g : MvPowerSeries (Fin 1) Cp) = C c * (f : MvPowerSeries (Fin 1) Cp))
    (I : Fin 1 →₀ ℕ) :
    ((coeff I (integralMulTaylor T hT g) : T) : MvPowerSeries (Fin 1) Cp) =
      C c * ((coeff I (integralMulTaylor T hT f) : T) : MvPowerSeries (Fin 1) Cp) := by
  have hg' : toUnitBallSeries T hT g = C (⟨c, hc⟩ : unitBallSubring₂ (Cp := Cp)) * toUnitBallSeries T hT f := by
    apply map_unitBallSubring_inj
    rw [map_toO, map_mul, map_C, map_toO, hg]
    rfl
  rw [integralMulTaylor_val, integralMulTaylor_val, hg', map_mul, mulTaylorMap_C, coeff_C_mul, map_mul, map_C]
  rfl

end Int

section Base

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def baseTaylorMap (P : discreteValuedGaloisData p Cp G) :
    (rankOneBase P).integralPowerSeries →+* MvPowerSeries (Fin (rankOneBase P).g) (rankOneBase P).integralPowerSeries :=
  integralMulTaylor (rankOneBase P).integralPowerSeries fun _ => Iff.rfl

theorem baseTaylorMap_zero (P : discreteValuedGaloisData p Cp G) (f : (rankOneBase P).integralPowerSeries) :
    constantCoeff (baseTaylorMap P f) = f :=
  integralMulTaylor_zero _ _ f

theorem baseTaylorMap_coeff (P : discreteValuedGaloisData p Cp G) (f : (rankOneBase P).integralPowerSeries)
    (I : Fin (rankOneBase P).g →₀ ℕ) :
    constantCoeff ((coeff I (baseTaylorMap P f) : (rankOneBase P).integralPowerSeries) :
        MvPowerSeries (Fin (rankOneBase P).g) Cp) =
      coeff I (f : MvPowerSeries (Fin (rankOneBase P).g) Cp) :=
  integralMulTaylor_coeff _ _ f I

theorem baseTaylorMap_lin (P : discreteValuedGaloisData p Cp G) (c : Cp) (f g : (rankOneBase P).integralPowerSeries)
    (hc : ‖c‖ ≤ 1)
    (hg : (g : MvPowerSeries (Fin (rankOneBase P).g) Cp) =
      C c * (f : MvPowerSeries (Fin (rankOneBase P).g) Cp)) (I : Fin (rankOneBase P).g →₀ ℕ) :
    ((coeff I (baseTaylorMap P g) : (rankOneBase P).integralPowerSeries) :
        MvPowerSeries (Fin (rankOneBase P).g) Cp) =
      C c * ((coeff I (baseTaylorMap P f) : (rankOneBase P).integralPowerSeries) :
        MvPowerSeries (Fin (rankOneBase P).g) Cp) :=
  integralMulTaylor_lin _ _ c f g hc hg I

end Base

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De
