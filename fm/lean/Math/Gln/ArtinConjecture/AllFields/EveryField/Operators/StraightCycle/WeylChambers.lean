import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaCocycle.Stokes
noncomputable section
open MeasureTheory Function Matrix
namespace ArtinAllFields.EF.Op.StraightCycle
open ArtinSoluble.L.Op.Th
variable {X Y : Type} [Fintype X] [DecidableEq X] {n : ℕ} (π : X ≃ Fin n) {t : X → ℝ}

def low (R : Type) [CommRing R] : Matrix X X R := of fun x y => if π y ≤ π x then 1 else 0

theorem det_low (R : Type) [CommRing R] : (low π R).det = 1 := by
  rw [← det_submatrix_equiv_self π.symm, det_of_lowerTriangular]; · simp [low]
  exact fun i j h => if_neg (by simpa using h)

def cumulativeSum (t : X → ℝ) (x : X) : ℝ := ∑ y with π y ≤ π x, t y

theorem cumulativeSum_lt_iff (h : ∀ x, 0 < t x) (x y) : cumulativeSum π t x < cumulativeSum π t y ↔ π x < π y :=
  StrictMono.lt_iff_lt (f := fun i => ∑ y with π y ≤ i, t y) fun i j k =>
    Finset.sum_lt_sum_of_subset (i := π.symm j) (fun a => by simp; omega) (by simp) (by simpa) (h _) fun _ _ _ => (h _).le

theorem cumulativeSum_le_iff (h : ∀ x, 0 < t x) (x y) : cumulativeSum π t x ≤ cumulativeSum π t y ↔ π x ≤ π y := le_iff_le_iff_lt_iff_lt.2 (cumulativeSum_lt_iff π h y x)

def chamber : Set (X → ℝ) := {s | (∀ x, 0 < s x) ∧ StrictMono fun i => s (π.symm i)}

theorem measurableSet_chamber : MeasurableSet (chamber π) := by unfold chamber StrictMono; measurability

theorem measurePreserving_cumulativeSum : MeasurePreserving (cumulativeSum π) (orth X) (volume.restrict (chamber π)) := by
  have : MeasurePreserving (cumulativeSum π) := ⟨by unfold cumulativeSum; fun_prop, by
    rw [show cumulativeSum π = toLin' (low π ℝ) by ext; simp [cumulativeSum, low, mulVec, dotProduct, Finset.sum_filter], Real.map_matrix_volume_pi_eq_smul_volume_pi] <;> simp [det_low]⟩
  rw [← orth_eq]
  suffices e : {t : X → ℝ | ∀ i, 0 < t i} = cumulativeSum π ⁻¹' chamber π from e ▸ this.restrict_preimage (measurableSet_chamber π)
  refine Set.ext fun t => ⟨fun h => ⟨fun x => Finset.sum_pos (fun _ _ => h _) ⟨x, by simp⟩, fun i j k => by simpa [cumulativeSum_lt_iff π h]⟩, fun h x => ?_⟩
  have e : cumulativeSum π t x = t x + ∑ y with π y < π x, t y := by
    rw [← Finset.sum_insert (by simp), cumulativeSum]; congr 1; ext; simp [le_iff_eq_or_lt]
  by_cases z : (π x).1 = 0
  · simpa [e, Fin.lt_def, z] using h.1 x
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, j ≤ i ↔ j < π x := ⟨⟨π x - 1, by omega⟩, fun j => by simp only [Fin.le_def]; omega⟩
  have := h.2 ((hi i).1 le_rfl)
  simp only [π.symm_apply_apply, e] at this
  simpa [cumulativeSum, hi] using this

theorem ae_injective : ∀ᵐ s : X → ℝ, Injective s := by
  refine ae_all_iff.2 fun x => ae_all_iff.2 fun y => ?_
  by_cases h : x = y; · simp [h]
  refine measure_mono_null (fun s => by simp +contextual) (Measure.addHaar_submodule volume (LinearMap.eqLocus (.proj x : (X → ℝ) →ₗ[ℝ] ℝ) (.proj y)) fun k => ?_)
  simpa [h] using k.ge (Submodule.mem_top (x := Pi.single y 1))

theorem orth_eq_sum : orth X = .sum fun π : X ≃ Fin (Fintype.card X) => volume.restrict (chamber π) := by
  rw [← Measure.restrict_iUnion _ measurableSet_chamber, ← orth_eq]
  · refine Measure.restrict_congr_set (ae_injective.mono fun s hs => propext ⟨fun h => Set.mem_iUnion.2 ?_, fun h => (Set.mem_iUnion.1 h).elim fun _ h => h.1⟩)
    let e := Fintype.equivFin X
    exact ⟨e.trans (Tuple.sort (s ∘ e.symm)).symm, h, (Tuple.monotone_sort (s ∘ e.symm)).strictMono_of_injective ((hs.comp e.symm.injective).comp (Equiv.injective _))⟩
  refine fun π π' ne => Set.disjoint_left.2 fun s h k => ne (Equiv.ext fun x => ?_)
  have : StrictMono fun i => π (π'.symm i) := fun i j l => h.2.lt_iff_lt.1 (by simpa using k.2 l)
  simpa using le_antisymm this.apply_le (this.le_apply (x := π' x))

theorem measurableEmbedding_cumulativeSum : MeasurableEmbedding (cumulativeSum π) := (measurePreserving_cumulativeSum π).measurable.measurableEmbedding (by
  rw [show cumulativeSum π = (low π ℝ).mulVec by ext; simp [cumulativeSum, low, mulVec, dotProduct, Finset.sum_filter]]
  exact mulVec_injective_of_isUnit (by simp [isUnit_iff_isUnit_det, det_low]))

theorem sum_chambers {D L : Type} [Fintype D] [Fintype L] [DecidableEq D] [DecidableEq L] [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    (f : Y → (D ⊕ L → ℝ) → ℂ) {g : D ⊕ L ≃ Fin (Fintype.card (D ⊕ L)) → Y → (D ⊕ L → ℝ) → ℂ} (hg : ∀ π, Integrable (uncurry (g π)) (μ.prod (orth _)))
    (h : ∀ π τ t, (∀ x, 0 < t x) → g π τ t = f τ (cumulativeSum π t)) :
    ∫ τ, ∑ π, ∫ t, g π τ t ∂orth _ ∂μ = ∫ s, ∫ τ, ∫ y, f τ (Sum.elim y s) ∂orth D ∂μ ∂orth L := by
  have k (π) : Integrable (uncurry f) (μ.prod (volume.restrict (chamber π))) ∧ ∫ τ, ∫ t, g π τ t ∂orth _ ∂μ = ∫ z, uncurry f z ∂μ.prod (volume.restrict (chamber π)) := by
    have m := (MeasurePreserving.id μ).prod (measurePreserving_cumulativeSum π)
    have e := (MeasurableEmbedding.id (mα := ‹_›)).prodMap (measurableEmbedding_cumulativeSum π)
    have : uncurry (g π) =ᵐ[μ.prod (orth _)] uncurry f ∘ Prod.map id (cumulativeSum π) := (Measure.quasiMeasurePreserving_snd.ae ae_orth).mono fun z => h π z.1 z.2
    exact ⟨(m.integrable_comp_emb e).1 ((hg π).congr this), (integral_integral (hg π)).trans ((integral_congr_ae this).trans (m.integral_comp e _))⟩
  have i := (integrable_finsetSum_measure (s := .univ)).2 fun π _ => (k π).1
  rw [integral_finsetSum, Fintype.sum_congr _ _ fun π => (k π).2, ← integral_finsetSum_measure fun π _ => (k π).1]; swap
  · exact fun π _ => (hg π).integral_prod_left
  rw [← Measure.sum_fintype, ← Measure.prod_sum_right, ← orth_eq_sum] at i ⊢
  have m : MeasurePreserving (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl Y).prodCongr (MeasurableEquiv.prodComm.trans (MeasurableEquiv.sumPiEquivProdPi fun _ : D ⊕ L => ℝ).symm)))
      ((μ.prod (orth L)).prod (orth D)) (μ.prod (orth _)) :=
    ((MeasurePreserving.id μ).prod ((measurePreserving_sumPiEquivProdPi_symm fun _ : D ⊕ L => volume.restrict (Set.Ioi (0 : ℝ))).comp Measure.measurePreserving_swap)).comp (measurePreserving_prodAssoc _ _ _)
  have i := m.integrable_comp_of_integrable i
  exact (m.integral_comp' _).symm.trans ((integral_prod _ i).trans (integral_prod_symm _ i.integral_prod_left))

end ArtinAllFields.EF.Op.StraightCycle
