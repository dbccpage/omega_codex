import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
open MeasureTheory MeasureTheory.Measure Matrix
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace UnitaryTraceFormula.ParabolicDescentClasses
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {V : Type} [AddCommGroup V] [Module (Fv F v) V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [MeasurableSpace V] [BorelSpace V]
theorem scale {d : ℕ} (e : V ≃ₗ[Fv F v] (Fin d → Fv F v)) (he : Continuous e) (he' : Continuous e.symm)
    (μ : Measure V) [μ.IsAddHaarMeasure] (L : V ≃ₗ[Fv F v] V) :
    μ.map L = ENNReal.ofReal ‖LinearMap.det L.toLinearMap‖⁻¹ • μ := by
  let E : V ≃ₜ+ (Fin d → Fv F v) := { e.toAddEquiv with continuous_toFun := he, continuous_invFun := he' }
  have hE : MeasurableEmbedding e := E.toHomeomorph.measurableEmbedding
  let ν := μ.map e
  have : ν.IsAddHaarMeasure := E.isAddHaarMeasure_map μ
  let Lw : (Fin d → Fv F v) ≃ₗ[Fv F v] (Fin d → Fv F v) := e.symm.trans (L.trans e)
  let M : Matrix (Fin d) (Fin d) (Fv F v) := (LinearMap.toMatrix' Lw.toLinearMap)ᵀ
  have hdet : M.det = LinearMap.det L.toLinearMap := by
    rw [Matrix.det_transpose, LinearMap.det_toMatrix']
    exact LinearMap.det_conj L.toLinearMap e
  have hu : IsUnit M.det := by
    rw [hdet]; exact (LinearEquiv.isUnit_det' L)
  let g : GL (Fin d) (Fv F v) := (Matrix.nonsingInvUnit M hu)
  have hg : g.val = M := rfl
  have h1 := SymplecticTransfer.vec_map_vecMul ν g
  have hL : ∀ z, z ᵥ* g.val = Lw z := fun z => by
    rw [hg, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]; rfl
  have hLc : Continuous L := by
    have : (L : V → V) = e.symm ∘ (fun z => z ᵥ* g.val) ∘ e := by
      funext z; simp [hL, Lw]
    rw [this]
    exact he'.comp ((continuous_id.matrix_vecMul continuous_const).comp he)
  have h2 : (μ.map L).map e = (ENNReal.ofReal ‖g.val.det‖⁻¹ • μ).map e := by
    rw [Measure.map_smul (hf := he.measurable.aemeasurable)]
    show _ = ENNReal.ofReal ‖g.val.det‖⁻¹ • ν
    rw [← h1]
    show _ = Measure.map _ (Measure.map e μ)
    have hc : Continuous fun z : Fin d → Fv F v => z ᵥ* g.val := continuous_id.matrix_vecMul continuous_const
    rw [Measure.map_map he.measurable hLc.measurable, Measure.map_map hc.measurable he.measurable]
    congr 1; funext z; simp [Function.comp, hL, Lw]
  rw [hg, hdet] at h2
  have := congrArg (Measure.comap e) h2
  rwa [hE.comap_map, hE.comap_map] at this
theorem int_lin {d : ℕ} (e : V ≃ₗ[Fv F v] (Fin d → Fv F v)) (he : Continuous e) (he' : Continuous e.symm)
    (μ : Measure V) [μ.IsAddHaarMeasure] (L : V ≃ₗ[Fv F v] V) (φ : V → ℂ) :
    ∫ n, φ n ∂μ = (‖LinearMap.det L.toLinearMap‖ : ℂ) * ∫ u, φ (L u) ∂μ := by
  have hLc : Continuous L := by
    have : (L : V → V) = e.symm ∘ (e.symm.trans (L.trans e)).toLinearMap.toFun ∘ e := by
      funext z; simp
    have c : Continuous (e.symm.trans (L.trans e)).toLinearMap.toFun :=
      LinearMap.continuous_on_pi (e.symm.trans (L.trans e)).toLinearMap
    rw [this]
    exact he'.comp (c.comp he)
  have hLc' : Continuous L.symm := by
    have : (L.symm : V → V) = e.symm ∘ (e.symm.trans (L.symm.trans e)).toLinearMap.toFun ∘ e := by
      funext z; simp
    have c : Continuous (e.symm.trans (L.symm.trans e)).toLinearMap.toFun :=
      LinearMap.continuous_on_pi (e.symm.trans (L.symm.trans e)).toLinearMap
    rw [this]
    exact he'.comp (c.comp he)
  let E : V ≃ₜ V := { L.toEquiv with continuous_toFun := hLc, continuous_invFun := hLc' }
  have hE : MeasurableEmbedding L := E.measurableEmbedding
  have h := hE.integral_map (μ := μ) φ
  rw [scale e he he' μ L, integral_smul_measure] at h
  have hd : ‖LinearMap.det L.toLinearMap‖ ≠ 0 := norm_ne_zero_iff.2 (LinearEquiv.isUnit_det' L).ne_zero
  rw [← h, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hd), one_mul]
end
section
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [MeasurableSpace V] [BorelSpace V]
theorem int_coset (μ : Measure V) [μ.IsAddHaarMeasure] (V0 : AddSubgroup V) (hO : IsOpen (V0 : Set V))
    (hm : μ V0 = 1) (ψ : V → ℂ) (hψ : ∀ u, ∀ d ∈ V0, ψ (u + d) = ψ u)
    (hf : {q : V ⧸ V0 | ψ q.out ≠ 0}.Finite) : ∫ u, ψ u ∂μ = ∑ᶠ q : V ⧸ V0, ψ q.out := by
  classical
  let cs : V ⧸ V0 → Set V := fun q => (fun z => -q.out + z) ⁻¹' (V0 : Set V)
  have hcs : ∀ q, MeasurableSet (cs q) := fun q => (hO.preimage (by fun_prop)).measurableSet
  have hmu : ∀ q, μ (cs q) = 1 := fun q => by rw [measure_preimage_add, hm]
  have mem : ∀ q u, u ∈ cs q ↔ (u : V ⧸ V0) = q := fun q u => by
    show -q.out + u ∈ V0 ↔ _
    rw [← QuotientAddGroup.eq, QuotientAddGroup.out_eq', eq_comm]
  have inv : ∀ u, ψ u = ψ ((u : V ⧸ V0).out) := fun u => by
    have : -(u : V ⧸ V0).out + u ∈ V0 := (mem _ u).2 rfl
    have h2 := hψ (u : V ⧸ V0).out _ this
    rwa [add_neg_cancel_left] at h2
  have key : ψ = fun u => ∑ q ∈ hf.toFinset, (cs q).indicator (fun _ => ψ q.out) u := by
    funext u
    simp only [Set.indicator_apply, mem]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · exact inv u
    · rw [inv u]; simpa using h
  conv_lhs => rw [key]
  rw [integral_finsetSum _ fun q _ => IntegrableOn.integrable_indicator (integrableOn_const (by rw [hmu]; simp)) (hcs q)]
  rw [finsum_eq_sum_of_support_subset (s := hf.toFinset) _ (by intro q hq; simpa using hq)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_indicator_const _ (hcs q), Measure.real, hmu]; simp
end
end UnitaryTraceFormula.ParabolicDescentClasses
