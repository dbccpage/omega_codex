import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Taylor
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Analytic
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Transport

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Hecke
open Filter Topology MvPowerSeries ProP.Comparison

variable (ι : ℂ ≃+* ℂ_[2]) {F G : ℂ → ℂ} {v w : ℂ} {ε δ : ℝ}

structure SumsTo (F : ℂ → ℂ) (v : ℂ) : Prop where
  analyticAt : AnalyticAt ℂ F 0
  hasSum : HasTaylorSum ι F v

def IsBoundedGerm (ε : ℝ) (F : ℂ → ℂ) : Prop :=
  ∃ P, HasTaylor (fun z : Unit → ℂ => F (2⁻¹ * z ())) P ∧ BoundedBy ε (map (ι : ℂ →+* ℂ_[2]) P)

variable {ι}

namespace SumsTo

theorem unique (h : SumsTo ι F v) (k : SumsTo ι G w) (e : ∀ᶠ z in 𝓝 0, F z = G z) : v = w :=
  ι.injective <| HasSum.unique h.2 <| by
    simpa only [HasTaylorSum, Filter.EventuallyEq.iteratedDeriv_eq _ e] using k.2

theorem const (c : ℂ) : SumsTo ι (fun _ => c) c :=
  ⟨analyticAt_const, by
    simpa [HasTaylorSum] using hasSum_single (f := fun j =>
      ι (iteratedDeriv j (fun _ : ℂ => c) 0 / j.factorial)) 0 fun j hj => by simp [iteratedDeriv_const, hj]⟩

theorem id : SumsTo ι (fun z => z) 1 :=
  ⟨analyticAt_id, by
    simpa [HasTaylorSum] using hasSum_single (f := fun j =>
      ι (iteratedDeriv j (fun z : ℂ => z) 0 / j.factorial)) 1 fun j hj => by
        simp [iteratedDeriv_fun_id_zero, hj]⟩

theorem add (h : SumsTo ι F v) (k : SumsTo ι G w) : SumsTo ι (fun z => F z + G z) (v + w) :=
  ⟨h.1.add k.1, by
    simpa only [HasTaylorSum, iteratedDeriv_fun_add h.1.contDiffAt k.1.contDiffAt, add_div, map_add]
      using HasSum.add h.2 k.2⟩

theorem sum {J : Type} (s : Finset J) {F : J → ℂ → ℂ} {v : J → ℂ} (h : ∀ j, SumsTo ι (F j) (v j)) :
    SumsTo ι (fun z => ∑ j ∈ s, F j z) (∑ j ∈ s, v j) := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons j s _ ih => simpa only [Finset.sum_cons] using (h j).add ih

theorem mul (h : SumsTo ι F v) (k : SumsTo ι G w) : SumsTo ι (fun z => F z * G z) (v * w) := by
  have : NonarchimedeanRing ℂ_[2] := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  refine ⟨h.1.mul k.1, ?_⟩
  rw [HasTaylorSum, map_mul]
  refine (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2
    (HasSum.mul_of_nonarchimedean h.2 k.2)).sigma fun n => ?_
  convert hasSum_fintype _
  · exact Eq.symm <| (Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal n) fun i =>
      ι (iteratedDeriv i.1 F 0 / i.1.factorial) * ι (iteratedDeriv i.2 G 0 / i.2.factorial)).trans <| by
      rw [iteratedDeriv_fun_mul h.1.contDiffAt k.1.contDiffAt, Finset.sum_div, map_sum,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← map_mul, Nat.cast_choose _ (Finset.mem_range_succ_iff.1 hi)]
      have := n.factorial_ne_zero
      congr 1
      field_simp

end SumsTo

theorem norm_two : ‖(2 : ℂ_[2])‖ = 2⁻¹ := by
  rw [← map_ofNat (algebraMap ℚ_[2] ℂ_[2]) 2, norm_algebraMap']
  exact_mod_cast Padic.norm_p (p := 2)

theorem norm_const_two_lt : ‖fun _ : Unit => (2 : ℂ_[2])‖ < 1 := by
  rw [pi_norm_const, norm_two]
  norm_num

theorem coeff_taylorSeries_comp_mul (c : ℂ) (j : ℕ) (h : AnalyticAt ℂ F 0) :
    coeff (Finsupp.single () j) (MumfordTateTateForms.tc fun z : Unit → ℂ => F (c * z ())) =
      c ^ j * (iteratedDeriv j F 0 / j.factorial) := by
  induction j generalizing F with
  | zero => rw [Finsupp.single_zero, MumfordTateTateForms.taylorCoeff_zero₄]; simp
  | succ j ih =>
    let L : (Unit → ℂ) →L[ℂ] ℂ := c • .proj ()
    have e : MumfordTateTateForms.partialDerivAt () (fun z : Unit → ℂ => F (c * z ())) =ᶠ[𝓝 0] fun z => c * deriv F (c * z ()) := by
      filter_upwards [(L.continuous.tendsto' 0 0 L.map_zero).eventually h.eventually_analyticAt] with z hz
      exact (congr($((hz.differentiableAt.hasDerivAt.comp_hasFDerivAt z L.hasFDerivAt).fderiv)
        (Pi.single () 1))).trans (by simp [L, mul_comm])
    have H := MumfordTateTateForms.coeff_taylorSeries_partialDeriv (F := fun z : Unit → ℂ => F (c * z ())) (h.comp_of_eq (L.analyticAt 0) L.map_zero) ()
      (Finsupp.single () j)
    rw [MumfordTateTateForms.taylorSeries_congr₂ e, MumfordTateTateForms.coeff_taylorSeries_const_mul, ih h.deriv, ← Finsupp.single_add, Finsupp.single_eq_same] at H
    have h0 := Nat.cast_add_one_ne_zero (R := ℂ) j
    refine mul_left_cancel₀ h0 (H.symm.trans ?_)
    rw [iteratedDeriv_succ', Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem sumsTo_evalAt {P} (h : HasTaylor (fun z : Unit → ℂ => F (2⁻¹ * z ())) P)
    (b : BoundedBy ε (map (ι : ℂ →+* ℂ_[2]) P)) :
    SumsTo ι F (ι.symm (evalAt (fun _ => 2) (map (ι : ℂ →+* ℂ_[2]) P))) := by
  have a : AnalyticAt ℂ F 0 := by
    simpa [Function.comp_def] using h.1.comp_of_eq (f := fun (z : ℂ) (_ : Unit) => 2 * z) (x := 0)
      (.pi fun _ => by fun_prop) (by simp [Pi.zero_def])
  refine ⟨a, ?_⟩
  rw [HasTaylorSum, ι.apply_symm_apply]
  refine (((Finsupp.single_injective ()).hasSum_iff fun d hd =>
    (hd ⟨d (), (Finsupp.unique_single d).symm⟩).elim).2 (b.isConvergent.hasSum norm_const_two_lt)).congr_fun
    fun j => ?_
  simp only [Function.comp_apply, coeff_map, ← h.2, coeff_taylorSeries_comp_mul _ _ a]
  simp [map_ofNat]
  field_simp

namespace IsBoundedGerm

theorem exists_sumsTo (h : IsBoundedGerm ι ε F) : ∃ v, SumsTo ι F v ∧ ‖ι v‖ ≤ ε :=
  let ⟨_, h, b⟩ := h
  ⟨_, sumsTo_evalAt h b, by simpa using b.norm_evalAt_le norm_const_two_lt⟩

theorem mono (h : IsBoundedGerm ι ε F) (k : ε ≤ δ) : IsBoundedGerm ι δ F :=
  h.imp fun _ => And.imp_right (Analytic.boundedBy_mono · k)

theorem const {c : ℂ} (h : ‖ι c‖ ≤ ε) : IsBoundedGerm ι ε fun _ => c :=
  ⟨_, hasTaylor_const c, by simpa using Analytic.boundedBy_C (σ := Unit) h⟩

theorem add (h : IsBoundedGerm ι ε F) (k : IsBoundedGerm ι ε G) : IsBoundedGerm ι ε fun z => F z + G z :=
  let ⟨_, h, a⟩ := h
  let ⟨_, k, b⟩ := k
  ⟨_, h.add k, by simpa using a.add b⟩

theorem mul (h : IsBoundedGerm ι ε F) (k : IsBoundedGerm ι δ G) :
    IsBoundedGerm ι (ε * δ) fun z => F z * G z :=
  let ⟨_, h, a⟩ := h
  let ⟨_, k, b⟩ := k
  ⟨_, h.mul k, by simpa using a.mul b⟩

theorem linear {c : ℂ} (h : 2 * ‖ι c‖ ≤ ε) : IsBoundedGerm ι ε fun z => z * c := by
  refine .mono (.mul (F := fun z => z) ⟨_, (hasTaylor_apply ()).const_mul 2⁻¹, ?_⟩ (.const le_rfl)) h
  simpa [map_ofNat, norm_two] using (Analytic.boundedBy_C (c := ι 2⁻¹) le_rfl).mul (Analytic.boundedBy_X ())

theorem sum {J : Type} (s : Finset J) {F : J → ℂ → ℂ} (hε : 0 ≤ ε) (h : ∀ j, IsBoundedGerm ι ε (F j)) :
    IsBoundedGerm ι ε fun z => ∑ j ∈ s, F j z := by
  induction s using Finset.cons_induction with
  | empty => exact const (c := 0) (by simpa)
  | cons j s _ ih => simpa only [Finset.sum_cons] using (h j).add ih

theorem inv (h : IsBoundedGerm ι 1 F) (h1 : F 0 = 1) : IsBoundedGerm ι 1 fun z => (F z)⁻¹ := by
  obtain ⟨P, h, b⟩ := h
  have c : constantCoeff P = 1 := by simp [h.constantCoeff_eq, h1]
  refine ⟨_, h.inv (by simp [h1]), ?_⟩
  convert Analytic.boundedBy_inv b (by simp [c])
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by simp [c]), ← map_mul, MvPowerSeries.inv_mul_cancel _ (by simp [c]),
    map_one]

theorem matrix_inv {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ} (h : ∀ i j, IsBoundedGerm ι 1 (A · i j))
    (h1 : A 0 = 1) (i j) : IsBoundedGerm ι 1 fun z => (A z)⁻¹ i j := by
  let R : Subring (ℂ → ℂ) :=
    { carrier := {F | IsBoundedGerm ι 1 F}
      zero_mem' := const (c := 0) (by simp)
      one_mem' := const (c := 1) (by simp)
      add_mem' := add
      mul_mem' h k := (mul h k).mono (by simp)
      neg_mem' h := by simpa [Pi.neg_def] using (const (ι := ι) (c := -1) le_rfl).mul h }
  let B : Matrix (Fin n) (Fin n) R := .of fun i j => ⟨(A · i j), h i j⟩
  have e z : A z = ((Pi.evalRingHom _ z).comp R.subtype).mapMatrix B := rfl
  have det z : (A z).det = B.det.1 z := by rw [e, ← RingHom.map_det]; rfl
  have adj z : (A z).adjugate i j = (B.adjugate i j).1 z := by rw [e, ← RingHom.map_adjugate]; rfl
  simpa [Matrix.inv_def, det, adj] using (inv B.det.2 (by simp [← det, h1])).mul (B.adjugate i j).2

end IsBoundedGerm

variable (ι) in
theorem exists_sumsTo_comp (σ : Type) [Fintype σ] [DecidableEq σ] (C : ℝ) : ∃ ε > (0 : ℝ),
    ∀ (f : (σ → ℂ) → ℂ) (M : ℝ), AnalyticAt ℂ f 0 → (∀ e, ‖ι ((MumfordTateTateForms.tc f).coeff e)‖ ≤ M * C ^ e.degree) →
    ∀ s : σ → ℂ, ∃ v, ∀ p : ℂ → σ → ℂ, p 0 = 0 → (∀ i, IsBoundedGerm ι ε (p · i) ∧ SumsTo ι (p · i) (s i)) →
      SumsTo ι (fun z => f (p z)) v := by
  obtain ⟨q, q0, hq⟩ := ι.surjective.exists.1 (NormedField.exists_norm_lt ℂ_[2] (r := (|C| + 1)⁻¹) (by positivity))
  have hq0 : q ≠ 0 := by simpa using q0
  have hqC : ‖ι q‖ * |C| ≤ 1 := by
    rw [← one_div, lt_div_iff₀ (by positivity)] at hq
    linarith
  refine ⟨‖ι q‖, q0, fun f M hf hM s => ?_⟩
  have T : HasTaylor (fun z => f (q • z)) (rescale (fun _ => q) (MumfordTateTateForms.tc f)) := by
    rw [rescale_eq_subst]
    exact (hasTaylor hf).comp (fun i => by simpa [smul_eq_C_mul] using (hasTaylor_apply i).const_mul q) (by simp)
  have B : BoundedBy |M| (map (ι : ℂ →+* ℂ_[2]) (rescale (fun _ => q) (MumfordTateTateForms.tc f))) := fun e => by
    rw [coeff_map, coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum, map_mul, map_pow, norm_mul, norm_pow]
    calc _ ≤ ‖ι q‖ ^ e.degree * |M * C ^ e.degree| :=
          mul_le_mul_of_nonneg_left ((hM e).trans (le_abs_self _)) (by positivity)
      _ = |M| * (‖ι q‖ * |C|) ^ e.degree := by rw [abs_mul, abs_pow]; ring
      _ ≤ |M| := mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by positivity) hqC)
  generalize rescale (fun _ => q) (MumfordTateTateForms.tc f) = Q at T B
  refine ⟨ι.symm (evalAt (fun i => ι (q⁻¹ * s i)) (map (ι : ℂ →+* ℂ_[2]) Q)), fun p p0 hp => ?_⟩
  have H i : IsBoundedGerm ι 1 fun z => q⁻¹ * p z i :=
    ((IsBoundedGerm.const le_rfl).mul (hp i).1).mono (by simp [hq0])
  choose P hP bP using H
  have c i : constantCoeff (P i) = 0 := by simp [(hP i).constantCoeff_eq, p0]
  have c' i : constantCoeff (map (ι : ℂ →+* ℂ_[2]) (P i)) = 0 := by simp [c]
  have e := map_subst (h := (ι : ℂ →+* ℂ_[2])) (hasSubst_of_constantCoeff_zero c) Q
  have T' : HasTaylor (fun z : Unit → ℂ => f (p (2⁻¹ * z ()))) (subst P Q) := by
    simpa [hq0] using T.comp (φ := fun z => q⁻¹ • p (2⁻¹ * z ())) hP (by simp [p0])
  have S := sumsTo_evalAt (ι := ι) (F := fun z => f (p z)) T' (e ▸ B.subst c' bP)
  rw [e, evalAt_subst B.isConvergent c' bP norm_const_two_lt] at S
  convert S with i
  exact ι.eq_symm_apply.1 <| ((SumsTo.const q⁻¹).mul (hp i).2).unique
    (sumsTo_evalAt (F := fun z => q⁻¹ * p z i) (hP i) (bP i)) (.of_forall fun _ => rfl)

end MainClauses.AnabelianReciprocity.ProP.Two.Hecke
