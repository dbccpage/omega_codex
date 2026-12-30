import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.AdditiveTaylorMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.BinomialExponential

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

def seriesToAinfHom : MvPowerSeries (Fin 1) Cp →+* (rankOneBase P).Ainf :=
  ((Ideal.Quotient.mk _).comp AddMonoidAlgebra.singleZeroRingHom :
    (rankOneBase P).PS →+* (rankOneBase P).Ainf)

theorem seriesToAinfHom_apply (f : MvPowerSeries (Fin 1) Cp) : seriesToAinfHom P f = (rankOneBase P).mono 0 f := rfl

def ainfScaledLog (n : ℕ) : Fin 1 → MvPowerSeries (Fin 1) (rankOneBase P).Ainf :=
  fun _ => map ((seriesToAinfHom P).comp C) (C ((p : Cp) ^ n) * logOneAddSeries)

theorem ainfScaledLog_const (n : ℕ) (i : Fin 1) : constantCoeff (ainfScaledLog P n i) = 0 := by
  rw [ainfScaledLog, constantCoeff_map, logOneAddSeries_smul_const, map_zero]

theorem hasSubst_Z (n : ℕ) : HasSubst (ainfScaledLog P n) :=
  hasSubst_of_constantCoeff_zero (ainfScaledLog_const P n)

def taylorCoeffMap (n : ℕ) : MvPowerSeries (Fin 1) Cp →+* MvPowerSeries (Fin 1) (rankOneBase P).Ainf :=
  (substAlgHom (hasSubst_Z P n)).toRingHom.comp ((map (seriesToAinfHom P)).comp (addTaylor (R := Cp)))

theorem taylorCoeffMap_apply (n : ℕ) (f : MvPowerSeries (Fin 1) Cp) :
    taylorCoeffMap P n f = subst (ainfScaledLog P n) (map (seriesToAinfHom P) (addTaylor (R := Cp) f)) := by
  rw [taylorCoeffMap, RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_substAlgHom]

theorem taylorCoeffMap_ex (n : ℕ) (c : Cp) :
    taylorCoeffMap P n (expScaledSeriesOneVar c) =
      C (seriesToAinfHom P (expScaledSeriesOneVar c)) * map ((seriesToAinfHom P).comp C) (expMulLog ((p : Cp) ^ n * c)) := by
  have hs : HasSubst (fun _ : Fin 1 => C ((p : Cp) ^ n) * (logOneAddSeries : MvPowerSeries (Fin 1) Cp)) :=
    hasSubst_of_constantCoeff_zero fun _ => logOneAddSeries_smul_const _
  have h2 : subst (ainfScaledLog P n) (map ((seriesToAinfHom P).comp C) (expScaledSeriesOneVar c)) =
      map ((seriesToAinfHom P).comp C)
        (subst (fun _ : Fin 1 => C ((p : Cp) ^ n) * (logOneAddSeries : MvPowerSeries (Fin 1) Cp))
          (expScaledSeriesOneVar c)) :=
    (map_subst hs _).symm
  rw [taylorCoeffMap_apply, addTaylor_ex, map_mul, map_C, subst_mul (hasSubst_Z P n), subst_C,
    map_map, h2, expScaledSeriesOneVar_subst]

theorem rankOneBase_mono_add_one (a b : padicRationalSpace p (rankOneBase P).h) :
    (rankOneBase P).mono (a + b) 1 = (rankOneBase P).mono a 1 * (rankOneBase P).mono b 1 := by
  unfold W4Base.mono
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]

def taylorGroupCharacter (n : ℕ) :
    Multiplicative (padicRationalSpace p (rankOneBase P).h) →* MvPowerSeries (Fin 1) (rankOneBase P).Ainf where
  toFun a := C ((rankOneBase P).mono (Multiplicative.toAdd a) 1) *
    map ((seriesToAinfHom P).comp C) (expMulLog ((p : Cp) ^ n * (rankOneBase P).c 0 (Multiplicative.toAdd a)))
  map_one' := by
    rw [toAdd_one, map_zero, mul_zero, expMulLog_zero, map_one, mul_one]
    show C (Ideal.Quotient.mk _ (AddMonoidAlgebra.single 0 1)) = 1
    rw [← AddMonoidAlgebra.one_def, map_one, map_one]
  map_mul' a b := by
    rw [toAdd_mul, map_add, mul_add, expMulLog_add, map_mul, rankOneBase_mono_add_one, map_mul]
    ring

def groupAlgebraTaylor (n : ℕ) : AddMonoidAlgebra (rankOneBase P).PS (padicRationalSpace p (rankOneBase P).h) →+*
    MvPowerSeries (Fin 1) (rankOneBase P).Ainf :=
  AddMonoidAlgebra.liftNCRingHom (k := (rankOneBase P).PS) (taylorCoeffMap P n) (taylorGroupCharacter P n)
    fun _ _ => Commute.all _ _

theorem groupAlgebraTaylor_single (n : ℕ) (a : padicRationalSpace p (rankOneBase P).h) (f : (rankOneBase P).PS) :
    groupAlgebraTaylor P n (AddMonoidAlgebra.single a f) =
      taylorCoeffMap P n f * taylorGroupCharacter P n (Multiplicative.ofAdd a) :=
  AddMonoidAlgebra.liftNC_single _ _ _ _

theorem taylorCoeffMap_one (n : ℕ) : taylorCoeffMap P n (1 : (rankOneBase P).PS) = 1 := map_one _

theorem rankOneBase_expLin_lin (t : padicRationalSpace p (rankOneBase P).h) :
    (rankOneBase P).expLin ((rankOneBase P).lin t) = expScaledSeriesOneVar ((rankOneBase P).c 0 t) :=
  (expLin_eq P t).trans (expScaledSeriesOneVar_eq _).symm

theorem rankOneBase_mono_one_of_mem_T (t : padicRationalSpace p (rankOneBase P).h) (ht : t ∈ (rankOneBase P).T) :
    (rankOneBase P).mono t 1 = seriesToAinfHom P (expScaledSeriesOneVar ((rankOneBase P).c 0 t)) := by
  rw [seriesToAinfHom_apply]
  unfold W4Base.mono
  rw [Ideal.Quotient.eq]
  refine Ideal.subset_span ⟨t, ht, ?_⟩
  rw [rankOneBase_expLin_lin]

theorem taylorCoeffMap_expLin (n : ℕ) (t : padicRationalSpace p (rankOneBase P).h) (ht : t ∈ (rankOneBase P).T) :
    taylorCoeffMap P n ((rankOneBase P).expLin ((rankOneBase P).lin t)) =
      taylorGroupCharacter P n (Multiplicative.ofAdd t) := by
  refine (congrArg (taylorCoeffMap P n) (rankOneBase_expLin_lin P t)).trans ?_
  rw [taylorCoeffMap_ex, ← rankOneBase_mono_one_of_mem_T P t ht]
  rfl

theorem span_rel_le_ker_groupAlgebraTaylor (n : ℕ) : Ideal.span (rankOneBase P).rel ≤ RingHom.ker (groupAlgebraTaylor P n) := by
  rw [Ideal.span_le]
  rintro y ⟨t, ht, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, groupAlgebraTaylor_single, groupAlgebraTaylor_single, sub_eq_zero,
    taylorCoeffMap_one, one_mul, ofAdd_zero, map_one, mul_one, taylorCoeffMap_expLin P n t ht]

def levelTaylorMap (n : ℕ) : (rankOneBase P).Ainf →+* MvPowerSeries (Fin 1) (rankOneBase P).Ainf :=
  Ideal.Quotient.lift _ (groupAlgebraTaylor P n) fun _ hx => RingHom.mem_ker.mp (span_rel_le_ker_groupAlgebraTaylor P n hx)

theorem levelTaylorMap_mono (n : ℕ) (a : padicRationalSpace p (rankOneBase P).h) (f : (rankOneBase P).PS) :
    levelTaylorMap P n ((rankOneBase P).mono a f) =
      C ((rankOneBase P).mono a 1) *
        map ((seriesToAinfHom P).comp C) (expMulLog ((p : Cp) ^ n * P.ιq (a ⟨0, Nat.zero_lt_one⟩))) *
        subst (ainfScaledLog P n) (map (seriesToAinfHom P) (addTaylor (R := Cp) f)) := by
  rw [W4Base.mono, levelTaylorMap, Ideal.Quotient.lift_mk, groupAlgebraTaylor_single, mul_comm]
  exact congrArg₂ (· * ·) rfl (taylorCoeffMap_apply P n f)

theorem levelTaylorMap_const (n : ℕ) (x : (rankOneBase P).Ainf) : constantCoeff (levelTaylorMap P n x) = x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single a f =>
    have h := levelTaylorMap_mono P n a f
    rw [W4Base.mono] at h
    have hE : constantCoeff (expMulLog ((p : Cp) ^ n * P.ιq (a ⟨0, Nat.zero_lt_one⟩))) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, expMulLog_coeff]
      simp
    rw [h, map_mul, map_mul, constantCoeff_C, constantCoeff_map, hE, map_one, mul_one,
      constantCoeff_subst_eq_constantCoeff₃ (ainfScaledLog_const P n), constantCoeff_map,
      show constantCoeff (addTaylor (R := Cp) f) = f from addTaylor_const f]
    show Ideal.Quotient.mk _ (AddMonoidAlgebra.single a 1) *
      Ideal.Quotient.mk _ (AddMonoidAlgebra.single 0 f) = _
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps
