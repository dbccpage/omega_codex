import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.CuspFormClasses

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal NNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r : ℕ}

namespace MatrixEulerProduct
open LocalHaarMeasure CuspClassStability
variable {v : Place E}

def prj : List (Place E) → GA r E → GA r E
  | [], x => Spectrum.archGL (compArch x)
  | v :: L, x => prj L x * matrixAt v (comp v x)

theorem continuous_prj : ∀ L : List (Place E), Continuous (prj L : GA r E → GA r E)
  | [] => Spectrum.continuous_archGL.comp continuous_compArch
  | _ :: L => (continuous_prj L).mul (continuous_matrixAt.comp continuous_comp)

theorem arch_prj (x : GA r E) : ∀ L : List (Place E), compArch (prj L x) = compArch x
  | [] => Spectrum.compArch_archGL _
  | _ :: L => by rw [prj, map_mul, arch_prj x L, compArch_matrixAt, mul_one]

theorem comp_prj_not (x : GA r E) : ∀ L : List (Place E), v ∉ L → comp v (prj L x) = 1
  | [], _ => Spectrum.comp_archGL _
  | _ :: L, h => by
    rw [List.mem_cons, not_or] at h
    rw [prj, map_mul, comp_prj_not x L h.2, comp_matrixAt_ne h.1, mul_one]

theorem comp_prj (x : GA r E) : ∀ L : List (Place E), L.Nodup → v ∈ L → comp v (prj L x) = comp v x
  | [], _, h => by simp at h
  | w :: L, hn, h => by
    rw [List.nodup_cons] at hn
    rw [prj, map_mul]
    rcases List.mem_cons.1 h with rfl | h
    · rw [comp_prj_not x L hn.1, comp_matrixAt, one_mul]
    · rw [comp_prj x L hn.2 h, comp_matrixAt_ne (fun e : v = w => hn.1 (e ▸ h)), mul_one]

theorem prj_mul (x : GA r E) (a : GL (Fin r) (Loc v)) : ∀ L : List (Place E), v ∉ L → prj L (x * matrixAt v a) = prj L x
  | [], _ => by rw [prj, prj, map_mul, compArch_matrixAt, mul_one]
  | w :: L, h => by
    rw [List.mem_cons, not_or] at h
    rw [prj, prj, prj_mul x a L h.2, map_mul, comp_matrixAt_ne (Ne.symm h.1), mul_one]

theorem power_prj (z : ℂ) (x : GA r E) : ∀ L : List (Place E), L.Nodup →
    power z (prj L x) = power z (Spectrum.archGL (compArch x)) * ∏ v ∈ L.toFinset, power z (matrixAt v (comp v x))
  | [], _ => by simp [prj]
  | w :: L, hn => by
    rw [List.nodup_cons] at hn
    rw [prj, Grand.Jacquet.power_mul, power_prj z x L hn.2, List.toFinset_cons, Finset.prod_insert (by simpa using hn.1)]
    ring

theorem split' : MeasurePreserving (fun p : GA r E × GL (Fin r) (Loc v) => p.1 * matrixAt v ((comp v p.1)⁻¹ * p.2))
    ((Measure.haar.restrict (comp v ⁻¹' maximalCompact r v)).prod (muAt r v)) .haar :=
  split.comp ((MeasurePreserving.id _).skew_product (g := fun y a => (comp v y)⁻¹ * a)
    ((continuous_comp.measurable.comp measurable_fst).inv.mul measurable_snd)
    (Eventually.of_forall fun _ => map_mul_left_eq_self _ _))

variable (k : ∀ v : Place E, GL (Fin r) (Loc v) → ℂ) (W : GL (Fin r) (mixedEmbedding.mixedSpace E) → ℂ)

def opv (h : GA r E → ℂ) (v : Place E) (g : GA r E) : ℂ := ∫ a, k v a * h (g * matrixAt v a) ∂muAt r v
def kerS (S : Finset (Place E)) : GA r E → ℂ :=
  ((unitsOff r S : Subgroup (GA r E)) : Set (GA r E)).indicator fun x => W (compArch x) * ∏ v ∈ S, k v (comp v x)

variable {k W}

theorem kerS_insert {S : Finset (Place E)} (hv : v ∉ S) {y : GA r E} (hy : comp v y ∈ maximalCompact r v) (a : GL (Fin r) (Loc v)) :
    kerS k W (insert v S) (y * matrixAt v ((comp v y)⁻¹ * a)) = kerS k W S y * k v a := by
  have h1 : ∀ w ≠ v, comp w (y * matrixAt v ((comp v y)⁻¹ * a)) = comp w y := fun w hw => by
    rw [map_mul, comp_matrixAt_ne hw, mul_one]
  have h2 : y * matrixAt v ((comp v y)⁻¹ * a) ∈ unitsOff r (insert v S) ↔ y ∈ unitsOff r S := by
    simp only [mem_unitsOff, Finset.mem_insert, not_or]
    refine ⟨fun h p hp => ?_, fun h p hp => (h1 p hp.1).symm ▸ h p hp.2⟩
    by_cases e : p = v
    · exact e ▸ hy
    · exact h1 p e ▸ h p ⟨e, hp⟩
  unfold kerS
  by_cases h : y ∈ unitsOff r S
  · rw [Set.indicator_of_mem (h2.2 h), Set.indicator_of_mem h, Finset.prod_insert hv,
      Finset.prod_congr rfl fun w hw => congrArg (k w) (h1 w fun e => hv (e ▸ hw)), map_mul, compArch_matrixAt, mul_one, map_mul,
      comp_matrixAt, mul_inv_cancel_left]
    ring
  · rw [Set.indicator_of_notMem (mt h2.1 h), Set.indicator_of_notMem h, zero_mul]

theorem ae_K : ∀ᵐ p ∂(Measure.haar.restrict (comp v ⁻¹' maximalCompact r v)).prod (muAt r v), comp v (p.1 : GA r E) ∈ maximalCompact r v :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (Grand.Jacquet.measurableSet_compact v))

variable (hk : ∀ v, Continuous (k v)) (hi : ∀ v, Integrable (k v) (muAt r v)) (hW : Continuous W) (h0 : Integrable (kerS k W ∅) .haar)
include hk hW in
theorem meas_kerS (S : Finset (Place E)) : Measurable (kerS k W S) :=
  ((hW.comp continuous_compArch).mul (continuous_finsetProd _ fun v _ => (hk v).comp continuous_comp)).measurable.indicator
    isOpen_unitsOff.measurableSet

include hk hi hW h0

theorem int_kerS (S : Finset (Place E)) : Integrable (kerS k W S) .haar := by
  induction S using Finset.induction_on with
  | empty => exact h0
  | insert v S hv ih =>
    rw [← (split' (r := r) (v := v)).integrable_comp (meas_kerS hk hW _).aestronglyMeasurable]
    refine (ih.restrict.mul_prod (hi v)).congr ?_
    filter_upwards [ae_K] with p hp
    exact (kerS_insert hv hp _).symm

theorem unfold (g : GA r E) : ∀ (L : List (Place E)) (h : GA r E → ℂ), L.Nodup → IsCusp h →
    ∫ x, kerS k W L.toFinset x * h (g * prj L x) ∂.haar = ∫ x, kerS k W ∅ x * L.foldl (opv k) h (g * prj [] x) ∂.haar
  | [], _, _, _ => rfl
  | v :: L, h, hn, hh => by
    rw [List.nodup_cons] at hn
    have hv : v ∉ L.toFinset := by simpa using hn.1
    have h1 := hh.integrable (int_kerS hk hi hW h0 (v :: L).toFinset) (h := fun x => g * prj (v :: L) x)
      (continuous_const.mul (continuous_prj (v :: L))).measurable
    have h2 := (split' (r := r) (v := v)).integrable_comp_of_integrable h1
    have h3 := integral_map (split' (r := r) (v := v)).measurable.aemeasurable ((split' (r := r) (v := v)).map_eq.symm ▸ h1.aestronglyMeasurable)
    rw [split'.map_eq] at h3
    rw [List.foldl_cons, ← unfold g L (opv k h v) hn.2 (hh.integral (hi v) continuous_matrixAt.measurable), h3]
    refine (integral_prod _ h2).trans ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := .haar) (s := comp v ⁻¹' maximalCompact r v)]
    · refine setIntegral_congr_fun (Grand.Jacquet.measurableSet_compact v) fun y hy => ?_
      simp only [Function.comp, opv]
      rw [← integral_const_mul]
      congr 1
      funext a
      rw [List.toFinset_cons, kerS_insert hv hy, prj, prj_mul _ _ _ hn.1, map_mul, comp_matrixAt, mul_inv_cancel_left, mul_assoc,
        mul_assoc g]
    · intro y hy
      rw [kerS, Set.indicator_of_notMem (fun h => hy (mem_unitsOff.1 h v hv)), zero_mul]

end MatrixEulerProduct
end GeneralLinearForms.Arcs
