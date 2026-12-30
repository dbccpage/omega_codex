import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.FractionFieldEmbedding

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxRing Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ} {D : PB p h} {n : ℕ} (hG : spectralNormMultiplicative D n)

def restrictToLevelRing (φ : IteratedPowerSeries D.K →+* IteratedPowerSeries D.K) (hφ : ∀ f, D.A n D.F f → D.A n D.F (φ f)) : bkS D n →+* bkS D n where
  toFun x := ⟨φ x, (mem_levelSubring_iff D n).2 (hφ x ((mem_levelSubring_iff D n).1 x.2))⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' x y := Subtype.ext (map_mul φ (x : IteratedPowerSeries D.K) y)
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ (x : IteratedPowerSeries D.K) y)

theorem restrictToLevelRing_inj (φ : IteratedPowerSeries D.K →+* IteratedPowerSeries D.K) (hφ : ∀ f, D.A n D.F f → D.A n D.F (φ f))
    (hi : ∀ f, D.A n D.F f → φ f = 0 → f = 0) : Function.Injective ((bkι hG).comp (restrictToLevelRing φ hφ)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h1 : restrictToLevelRing φ hφ x = 0 := (map_eq_zero_iff _ (bkι_inj hG)).1 hx
  have h2 : φ x = 0 := congrArg Subtype.val h1
  exact Subtype.ext (hi x ((mem_levelSubring_iff D n).1 x.2) h2)

theorem withAbs_equiv_eq_algebraMap_fractionRing (x : bkS D n) : WithAbs.equiv (fractionFieldAbsoluteValue hG) (bkι hG x) = algebraMap _ (FractionRing (bkS D n)) x := by
  unfold bkι
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]

def fractionFieldExtension₂ (φ : IteratedPowerSeries D.K →+* IteratedPowerSeries D.K) (hφ : ∀ f, D.A n D.F f → D.A n D.F (φ f))
    (hi : ∀ f, D.A n D.F f → φ f = 0 → f = 0) : bkΦ hG →+* bkΦ hG :=
  (IsFractionRing.lift (A := bkS D n) (K := FractionRing (bkS D n)) (restrictToLevelRing_inj hG φ hφ hi)).comp
    (WithAbs.equiv (fractionFieldAbsoluteValue hG)).toRingHom

variable {φ : IteratedPowerSeries D.K →+* IteratedPowerSeries D.K} {hφ : ∀ f, D.A n D.F f → D.A n D.F (φ f)}
  {hi : ∀ f, D.A n D.F f → φ f = 0 → f = 0}

theorem fractionFieldExtension_toLevelFractionField {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : fractionFieldExtension₂ hG φ hφ hi (toLevelFractionField hG f) = toLevelFractionField hG (φ f) := by
  rw [toLevelFractionField_eq hG hf, toLevelFractionField_eq hG (hφ f hf)]
  unfold fractionFieldExtension₂
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, withAbs_equiv_eq_algebraMap_fractionRing,
    IsFractionRing.lift_algebraMap]
  rfl

theorem norm_fractionFieldExtension (hn : ∀ f, D.A n D.F f → D.sp n (φ f) = D.sp n f) (x : bkΦ hG) :
    ‖fractionFieldExtension₂ hG φ hφ hi x‖ = ‖x‖ := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := exists_eq_toLevelFractionField_div hG x
  rw [map_div₀, norm_div, norm_div, fractionFieldExtension_toLevelFractionField hG ha, fractionFieldExtension_toLevelFractionField hG hb, norm_toLevelFractionField hG (hφ a ha), norm_toLevelFractionField hG (hφ b hb),
    norm_toLevelFractionField hG ha, norm_toLevelFractionField hG hb, hn a ha, hn b hb]

theorem fractionFieldExtension_comp {ψ χ : IteratedPowerSeries D.K →+* IteratedPowerSeries D.K} {hψ : ∀ f, D.A n D.F f → D.A n D.F (ψ f)}
    {hiψ : ∀ f, D.A n D.F f → ψ f = 0 → f = 0} {hχ : ∀ f, D.A n D.F f → D.A n D.F (χ f)}
    {hiχ : ∀ f, D.A n D.F f → χ f = 0 → f = 0} (he : ∀ f, D.A n D.F f → φ (ψ f) = χ f) (x : bkΦ hG) :
    fractionFieldExtension₂ hG φ hφ hi (fractionFieldExtension₂ hG ψ hψ hiψ x) = fractionFieldExtension₂ hG χ hχ hiχ x := by
  have := levelFractionField_ringHom_ext hG ((fractionFieldExtension₂ hG φ hφ hi).comp (fractionFieldExtension₂ hG ψ hψ hiψ)) (fractionFieldExtension₂ hG χ hχ hiχ) (fun f hf => by
    rw [RingHom.comp_apply, fractionFieldExtension_toLevelFractionField hG hf, fractionFieldExtension_toLevelFractionField hG (hψ f hf), fractionFieldExtension_toLevelFractionField hG hf, he f hf])
  exact congrArg (fun F => F x) this

theorem fractionFieldExtension_eq_self (he : ∀ f, D.A n D.F f → φ f = f) (x : bkΦ hG) : fractionFieldExtension₂ hG φ hφ hi x = x := by
  have := levelFractionField_ringHom_ext hG (fractionFieldExtension₂ hG φ hφ hi) (RingHom.id _) (fun f hf => by
    rw [fractionFieldExtension_toLevelFractionField hG hf, he f hf, RingHom.id_apply])
  exact congrArg (fun F => F x) this

end
end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
