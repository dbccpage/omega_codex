import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open MeasureTheory
open scoped ENNReal

namespace GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure

section
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
  (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]

theorem shear1 (Q : ι → Prop) [DecidablePred Q] (f : ι → (ι → E) → E) (hf : ∀ i, Measurable (f i))
    (hd : ∀ i, ¬ Q i → ∀ u v : ι → E, (∀ j, Q j → u j = v j) → f i u = f i v) :
    MeasurePreserving (fun (u : ι → E) i => if Q i then u i else u i + f i u) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => E) Q
  have he : MeasurePreserving e (Measure.pi fun _ => μ) _ := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) Q
  let g : ({i // Q i} → E) → ({i // ¬ Q i} → E) → ({i // ¬ Q i} → E) := fun x y i => f i.1 (e.symm (x, 0)) + y i
  have hg : Measurable (Function.uncurry g) := by
    refine measurable_pi_lambda fun i => ?_
    refine Measurable.add ?_ ((measurable_pi_apply i).comp measurable_snd)
    exact (hf i.1).comp (e.symm.measurable.comp (measurable_fst.prodMk measurable_const))
  have hS := (MeasurePreserving.id (Measure.pi fun _ : {i // Q i} => μ)).skew_product (g := g)
    (μc := Measure.pi fun _ : {i // ¬ Q i} => μ) (μd := Measure.pi fun _ : {i // ¬ Q i} => μ) hg
    (Filter.Eventually.of_forall fun x => by
      have : g x = fun y => (fun i : {i // ¬ Q i} => f i.1 (e.symm (x, 0))) + y := by funext y i; rfl
      rw [this]; exact map_add_left_eq_self _ _)
  have h3 := (he.symm e).comp (hS.comp he)
  convert h3 using 1
  funext u i
  by_cases hi : Q i
  · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi]
  · have : f i u = f i (e.symm ((fun j : {i // Q i} => u j.1), 0)) := by
      refine hd i hi _ _ fun j hj => ?_
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hj]
    simp only [hi, if_false, this]
    simp [e, g, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi, add_comm]

theorem shearK (r : ι → ℕ) (f : ι → (ι → E) → E) (hf : ∀ i, Measurable (f i))
    (hd : ∀ i, ∀ u v : ι → E, (∀ j, r i < r j → u j = v j) → f i u = f i v) (k : ℕ) :
    MeasurePreserving (fun (u : ι → E) i => if r i < k then u i + f i u else u i) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  induction k with
  | zero => simp only [Nat.not_lt_zero, if_false]; exact MeasurePreserving.id _
  | succ k ih =>
    have h1 := shear1 μ (fun i => r i ≠ k) f hf (fun i hi u v h => hd i u v fun j hj => h j (by
      have : r i = k := not_not.1 hi
      omega))
    convert h1.comp ih using 1
    funext u i
    simp only [Function.comp]
    by_cases hi : r i = k
    · have : f i (fun i => if r i < k then u i + f i u else u i) = f i u := by
        refine hd i _ _ fun j hj => ?_
        rw [if_neg (by omega)]
      simp [hi, this]
    · have : (r i < k + 1) ↔ r i < k := by omega
      simp [hi, this]

theorem shear (r : ι → ℕ) (f : ι → (ι → E) → E) (hf : ∀ i, Measurable (f i))
    (hd : ∀ i, ∀ u v : ι → E, (∀ j, r i < r j → u j = v j) → f i u = f i v) :
    MeasurePreserving (fun (u : ι → E) i => u i + f i u) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  convert shearK μ r f hf hd (Finset.univ.sup r + 1) using 1
  funext u i
  rw [if_pos (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))]
end

theorem scale {ι E : Type} [Fintype ι] [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] (c : ι → E → E) (hc : ∀ i, Measurable (c i))
    (k : ι → ℝ≥0∞) (h0 : ∀ i, k i ≠ 0) (ht : ∀ i, k i ≠ ⊤) (h : ∀ i, μ.map (c i) = k i • μ) :
    (Measure.pi fun _ : ι => μ).map (fun u i => c i (u i)) = (∏ i, k i) • Measure.pi fun _ : ι => μ := by
  have hm : Measurable (fun (u : ι → E) i => c i (u i)) := measurable_pi_lambda fun i => (hc i).comp (measurable_pi_apply i)
  have hP0 : (∏ i, k i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h0 i
  have hPt : (∏ i, k i) ≠ ⊤ := ENNReal.prod_ne_top fun i _ => ht i
  have := Measure.pi_eq (μ := fun _ : ι => μ) (μ' := (∏ i, k i)⁻¹ • (Measure.pi fun _ : ι => μ).map (fun u i => c i (u i))) (fun s hs => by
    rw [Measure.smul_apply, Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have : (fun (u : ι → E) i => c i (u i)) ⁻¹' Set.pi Set.univ s = Set.pi Set.univ fun i => c i ⁻¹' s i := by
      ext u; simp
    rw [this, Measure.pi_pi]
    have h2 : ∀ i, μ (c i ⁻¹' s i) = k i * μ (s i) := fun i => by
      rw [← Measure.map_apply (hc i) (hs i), h i]; rfl
    simp only [h2, Finset.prod_mul_distrib, smul_eq_mul]
    rw [← mul_assoc, ENNReal.inv_mul_cancel hP0 hPt, one_mul])
  conv_rhs => rw [this]
  rw [smul_smul, ENNReal.mul_inv_cancel hP0 hPt, one_smul]

end GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure
