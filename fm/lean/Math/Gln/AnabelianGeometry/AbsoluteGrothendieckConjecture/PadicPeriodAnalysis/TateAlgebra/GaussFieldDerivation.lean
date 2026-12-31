import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂ MvPowerSeries Filter Topology

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem fracGaussAbsoluteValue_nonarch {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) :
    IsNonarchimedean (fracGaussAbsoluteValue C' hrh : FractionRing (polyradiusTateAlgebra C' g rh) → ℝ) := by
  intro x y
  have h := (fracGaussValuation C' hrh).map_add x y
  change (fracGaussValuation C' hrh (x + y) : ℝ) ≤ max (fracGaussValuation C' hrh x : ℝ) (fracGaussValuation C' hrh y : ℝ)
  exact_mod_cast h

theorem fracGaussAbsoluteValue_alg {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (f : polyradiusTateAlgebra C' g rh) :
    fracGaussAbsoluteValue C' hrh (algebraMap (polyradiusTateAlgebra C' g rh) (FractionRing (polyradiusTateAlgebra C' g rh)) f) =
      polyradiusGaussNorm rh (f : MvPowerSeries (Fin g) C') := by
  change (fracGaussValuation C' hrh (algebraMap _ _ f) : ℝ) = _
  rw [fracGaussValuation, Valuation.extendToLocalization_apply_map_apply]
  rfl

theorem fracGaussAbsoluteValue_sub_le {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i)
    (x y : FractionRing (polyradiusTateAlgebra C' g rh)) :
    fracGaussAbsoluteValue C' hrh (x - y) ≤ max (fracGaussAbsoluteValue C' hrh x) (fracGaussAbsoluteValue C' hrh y) := by
  rw [sub_eq_add_neg, ← (fracGaussAbsoluteValue C' hrh).map_neg y]
  exact fracGaussAbsoluteValue_nonarch hrh x (-y)

def tatePartialDeriv (C' : Type*) [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
    {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g) :
    polyradiusTateAlgebra C' g rh →+ polyradiusTateAlgebra C' g rh where
  toFun x := ⟨powerSeriesPartialDeriv i (x : MvPowerSeries (Fin g) C'), isRestricted_powerSeriesPartialDeriv hrh i x.2⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp

theorem tatePartialDeriv_coe {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g) (x : polyradiusTateAlgebra C' g rh) :
    ((tatePartialDeriv C' hrh i x : polyradiusTateAlgebra C' g rh) : MvPowerSeries (Fin g) C') =
      powerSeriesPartialDeriv i (x : MvPowerSeries (Fin g) C') := rfl

theorem tatePartialDeriv_mul {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g)
    (x y : polyradiusTateAlgebra C' g rh) : tatePartialDeriv C' hrh i (x * y) = x * tatePartialDeriv C' hrh i y + y * tatePartialDeriv C' hrh i x := by
  apply Subtype.ext
  simp only [tatePartialDeriv_coe, Subring.coe_mul, Subring.coe_add, Derivation.leibniz, smul_eq_mul]

def tateDualNumberHom (C' : Type*) [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
    {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g) :
    polyradiusTateAlgebra C' g rh →+*
      TrivSqZeroExt (FractionRing (polyradiusTateAlgebra C' g rh)) (FractionRing (polyradiusTateAlgebra C' g rh)) where
  toFun a := TrivSqZeroExt.inl (algebraMap _ _ a) + TrivSqZeroExt.inr (algebraMap _ _ (tatePartialDeriv C' hrh i a))
  map_one' := by
    have h1 : tatePartialDeriv C' hrh i (1 : polyradiusTateAlgebra C' g rh) = 0 := by
      apply Subtype.ext; simp [tatePartialDeriv_coe]
    ext <;> simp [h1]
  map_mul' x y := by
    ext
    · simp
    · rw [TrivSqZeroExt.snd_mul]
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add,
        smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, tatePartialDeriv_mul, map_add,
        map_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext <;> simp only [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add]


theorem tateDualNumberHom_apply {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g) (a : polyradiusTateAlgebra C' g rh) :
    tateDualNumberHom C' hrh i a = TrivSqZeroExt.inl (algebraMap _ _ a) +
      TrivSqZeroExt.inr (algebraMap _ (FractionRing (polyradiusTateAlgebra C' g rh)) (tatePartialDeriv C' hrh i a)) := rfl

theorem tateDualNumberHom_unit (C' : Type*) [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
    {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g)
    (s : nonZeroDivisors (polyradiusTateAlgebra C' g rh)) : IsUnit (tateDualNumberHom C' hrh i (s : polyradiusTateAlgebra C' g rh)) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, tateDualNumberHom_apply]
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  exact IsLocalization.map_units _ s

def fracDualNumberHom (C' : Type*) [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
    {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g) :
    FractionRing (polyradiusTateAlgebra C' g rh) →+*
      TrivSqZeroExt (FractionRing (polyradiusTateAlgebra C' g rh)) (FractionRing (polyradiusTateAlgebra C' g rh)) :=
  IsLocalization.lift (M := nonZeroDivisors (polyradiusTateAlgebra C' g rh)) (tateDualNumberHom_unit C' hrh i)

theorem fracDualNumberHom_alg {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g) (a : polyradiusTateAlgebra C' g rh) :
    fracDualNumberHom C' hrh i (algebraMap _ _ a) = tateDualNumberHom C' hrh i a :=
  IsLocalization.lift_eq (tateDualNumberHom_unit C' hrh i) a

theorem fracDualNumberHom_fst {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g)
    (z : FractionRing (polyradiusTateAlgebra C' g rh)) : (fracDualNumberHom C' hrh i z).fst = z := by
  have h : ((TrivSqZeroExt.fstHom (FractionRing (polyradiusTateAlgebra C' g rh))
      (FractionRing (polyradiusTateAlgebra C' g rh)) (FractionRing (polyradiusTateAlgebra C' g rh))).toRingHom.comp
        (fracDualNumberHom C' hrh i)) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (polyradiusTateAlgebra C' g rh))
    ext a
    simp [fracDualNumberHom_alg, tateDualNumberHom_apply]
  exact RingHom.congr_fun h z

def fracTatePartialDeriv (C' : Type*) [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
    {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g) :
    FractionRing (polyradiusTateAlgebra C' g rh) →+ FractionRing (polyradiusTateAlgebra C' g rh) where
  toFun z := (fracDualNumberHom C' hrh i z).snd
  map_zero' := by
    show (fracDualNumberHom C' hrh i 0).snd = 0
    rw [RingHom.map_zero, TrivSqZeroExt.snd_zero]
  map_add' x y := by
    show (fracDualNumberHom C' hrh i (x + y)).snd = (fracDualNumberHom C' hrh i x).snd + (fracDualNumberHom C' hrh i y).snd
    rw [RingHom.map_add, TrivSqZeroExt.snd_add]

theorem fracTatePartialDeriv_apply {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g)
    (z : FractionRing (polyradiusTateAlgebra C' g rh)) : fracTatePartialDeriv C' hrh i z = (fracDualNumberHom C' hrh i z).snd := rfl

theorem fracTatePartialDeriv_mul {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g)
    (z w : FractionRing (polyradiusTateAlgebra C' g rh)) :
    fracTatePartialDeriv C' hrh i (z * w) = fracTatePartialDeriv C' hrh i z * w + z * fracTatePartialDeriv C' hrh i w := by
  simp only [fracTatePartialDeriv_apply, map_mul, TrivSqZeroExt.snd_mul, fracDualNumberHom_fst, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

theorem fracTatePartialDeriv_alg {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g) (a : polyradiusTateAlgebra C' g rh) :
    fracTatePartialDeriv C' hrh i (algebraMap _ _ a) = algebraMap _ _ (tatePartialDeriv C' hrh i a) := by
  rw [fracTatePartialDeriv_apply, fracDualNumberHom_alg, tateDualNumberHom_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_inr, zero_add]

theorem fracTatePartialDeriv_le {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) (i : Fin g)
    (z : FractionRing (polyradiusTateAlgebra C' g rh)) :
    fracGaussAbsoluteValue C' hrh (fracTatePartialDeriv C' hrh i z) ≤ fracGaussAbsoluteValue C' hrh z / rh i := by
  have hdom : IsDomain (MvPowerSeries (Fin g) C') := NoZeroDivisors.to_isDomain _
  set v := fracGaussAbsoluteValue C' hrh
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (polyradiusTateAlgebra C' g rh)) z
  simp only
  set z := IsLocalization.mk' (FractionRing (polyradiusTateAlgebra C' g rh)) a s with hz
  set w : FractionRing (polyradiusTateAlgebra C' g rh) := algebraMap _ _ (s : polyradiusTateAlgebra C' g rh)
  have hzw : z * w = algebraMap _ _ a := IsLocalization.mk'_spec _ a s
  have hw0 : w ≠ 0 := IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors _ le_rfl s.2
  have hvw : 0 < v w := v.pos hw0
  have hri := hrh i
  have hda : v (algebraMap _ _ (tatePartialDeriv C' hrh i a)) ≤ v (algebraMap _ _ a) / rh i := by
    rw [fracGaussAbsoluteValue_alg, fracGaussAbsoluteValue_alg, tatePartialDeriv_coe]
    exact polyradiusGaussNorm_powerSeriesPartialDeriv_le hrh i a.2
  have hds : v (fracTatePartialDeriv C' hrh i w) ≤ v w / rh i := by
    rw [fracTatePartialDeriv_alg, fracGaussAbsoluteValue_alg, fracGaussAbsoluteValue_alg, tatePartialDeriv_coe]
    exact polyradiusGaussNorm_powerSeriesPartialDeriv_le hrh i (s : polyradiusTateAlgebra C' g rh).2
  have key : fracTatePartialDeriv C' hrh i z * w = algebraMap _ _ (tatePartialDeriv C' hrh i a) - z * fracTatePartialDeriv C' hrh i w := by
    have := fracTatePartialDeriv_mul hrh i z w
    rw [hzw, fracTatePartialDeriv_alg] at this
    rw [this]; ring
  have hmain : v (fracTatePartialDeriv C' hrh i z) * v w ≤ v z / rh i * v w := by
    rw [← map_mul, key]
    refine (fracGaussAbsoluteValue_sub_le hrh _ _).trans (max_le ?_ ?_)
    · calc _ ≤ v (algebraMap _ _ a) / rh i := hda
        _ = v z / rh i * v w := by rw [← hzw, map_mul]; ring
    · rw [map_mul]
      calc v z * v (fracTatePartialDeriv C' hrh i w) ≤ v z * (v w / rh i) :=
            mul_le_mul_of_nonneg_left hds (v.nonneg z)
        _ = v z / rh i * v w := by ring
  exact le_of_mul_le_mul_right hmain hvw

theorem gaussFieldDerivationExtension_thm : gaussFieldDerivationExtension C' g := by
  intro rh hrh
  refine ⟨fracGaussAbsoluteValue C' hrh, fracGaussAbsoluteValue_nonarch hrh, fracGaussAbsoluteValue_alg hrh, fun i => ?_⟩
  refine ⟨fracTatePartialDeriv C' hrh i, fracTatePartialDeriv_mul hrh i, fun f hf => ?_, fracTatePartialDeriv_le hrh i⟩
  rw [fracTatePartialDeriv_alg]
  rfl

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
