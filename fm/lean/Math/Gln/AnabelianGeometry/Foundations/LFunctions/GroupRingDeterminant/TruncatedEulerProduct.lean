import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.GaussianElimination
noncomputable section
open Classical Matrix PowerSeries
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TruncatedEulerProduct
open GaussianElimination
variable {Λ R d a : Type} [Ring Λ] [CommRing R] [Fintype d] [DecidableEq d] (ρ : Λ →+* Matrix d d R)
def ps : Λ⟦X⟧ →+* Matrix d d R⟦X⟧ where
  toFun f := Matrix.of fun i j => PowerSeries.mk fun n => ρ (coeff n f) i j
  map_zero' := by ext; simp
  map_add' f g := by ext; simp
  map_one' := by ext i j n; by_cases h : i = j <;> by_cases h' : n = 0 <;> simp [coeff_one, one_apply, h, h']
  map_mul' f g := by
    ext i j n
    simp only [of_apply, coeff_mk, coeff_mul, map_sum, map_mul, Matrix.sum_apply, mul_apply]; exact Finset.sum_comm
def hd : Λ⟦X⟧ →* R⟦X⟧ := detMonoidHom.comp (ps ρ).toMonoidHom
theorem ex_det [Fintype a] [DecidableEq a] (A : Matrix a a R) (r : ℕ) :
    ((Polynomial.expand R r A.charpolyRev : Polynomial R) : R⟦X⟧) = (1 - A.map (monomial r)).det := by
  have e : ((Polynomial.expand R r A.charpolyRev : Polynomial R) : R⟦X⟧) =
    (Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.expand R r).toRingHom) A.charpolyRev := rfl
  rw [e, charpolyRev, RingHom.map_det, map_sub, map_one]
  congr 2; ext1 i j
  rw [map_apply, monomial_eq_C_mul_X_pow, mul_comm, RingHom.mapMatrix_apply, map_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_mul]
  simp
theorem ps_mon (r : ℕ) (x : Λ) : ps ρ (monomial r x) = (ρ x).map (monomial r) := by
  ext i j n; by_cases h : n = r <;> simp [ps, coeff_monomial, h]
theorem hd_one_sub_monomial (r : ℕ) (x : Λ) : hd ρ (1 - monomial r x) = (Polynomial.expand R r (ρ x).charpolyRev : Polynomial R) := by
  rw [ex_det, ← ps_mon]; simp [hd]
def PowerSeriesCongruentBelow (n : ℕ) (f g : Λ⟦X⟧) : Prop := ∀ j < n, coeff j f = coeff j g
theorem PowerSeriesCongruentBelow.mul {n : ℕ} {f g f' g' : Λ⟦X⟧} (h : PowerSeriesCongruentBelow n f g) (h' : PowerSeriesCongruentBelow n f' g') : PowerSeriesCongruentBelow n (f * f') (g * g') := fun j hj => by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [h _ (by omega), h' _ (by omega)]
theorem PowerSeriesCongruentBelow.hd {n : ℕ} {f g : Λ⟦X⟧} (h : PowerSeriesCongruentBelow n f g) : X ^ n ∣ hd ρ f - hd ρ g := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  show Ideal.Quotient.mk _ (det (ps ρ f)) = Ideal.Quotient.mk _ (det (ps ρ g))
  rw [RingHom.map_det, RingHom.map_det]
  congr 1; ext1 i j
  refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (X_pow_dvd_iff.2 fun m hm => ?_))
  simp [ps, h m hm]
variable {ι : Type} (s : ι → Prop) (dg : ι → ℕ) (x : ι → Λ)
def eu (n : ℕ) : Polynomial R := ∏ᶠ (o : ι) (_ : s o ∧ dg o < n), Polynomial.expand R (dg o) (ρ (x o)).charpolyRev
theorem fin_lt (hf : ∀ n, {o | s o ∧ dg o = n}.Finite) (n : ℕ) : {o | s o ∧ dg o < n}.Finite :=
  ((Set.finite_lt_nat n).biUnion fun k _ => hf k).subset fun o ho => Set.mem_biUnion ho.2 ⟨ho.1, rfl⟩
theorem exE (hf : ∀ n, {o | s o ∧ dg o = n}.Finite) (h0 : ∀ o, s o → 1 ≤ dg o) : ∃ E : Λ⟦X⟧, constantCoeff E = 1 ∧
    ∀ (R d : Type) [CommRing R] [Fintype d] [DecidableEq d] (ρ : Λ →+* Matrix d d R) (n : ℕ), X ^ n ∣ hd ρ E - ((eu ρ s dg x n : Polynomial R) : R⟦X⟧) := by
  let B : ℕ → Λ⟦X⟧ := fun k => ((hf k).toFinset.toList.map fun o => 1 - monomial k (x o)).prod
  have hB : ∀ k, PowerSeriesCongruentBelow k (B k) 1 := fun k => List.prod_induction (PowerSeriesCongruentBelow k · 1) (fun a b ha hb => by simpa using ha.mul hb) (fun _ _ => rfl) fun f hf' => by
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 hf'
    intro j hj; simp [coeff_monomial, hj.ne]
  let E : ℕ → Λ⟦X⟧ := fun n => Nat.rec 1 (fun k e => e * B k) n
  have hE : ∀ k m, k ≤ m → PowerSeriesCongruentBelow k (E m) (E k) := fun k m hm => by
    induction m, hm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hm ih =>
      have := ih.mul (f' := B m) (g' := 1) fun j hj => hB m j (by omega)
      rwa [mul_one] at this
  refine ⟨mk fun j => coeff j (E (j + 1)), ?_, fun R d _ _ _ ρ n => ?_⟩
  · have : (hf 0).toFinset = ∅ := by
      ext o; simp only [Set.Finite.mem_toFinset, Finset.notMem_empty, iff_false]
      exact fun h => by have := h0 o h.1; have := h.2; omega
    simp [← coeff_zero_eq_constantCoeff_apply, E, B, this]
  have : hd ρ (E n) = eu ρ s dg x n := by
    induction n with
    | zero => simp [E, eu]
    | succ n ih =>
      have e : {o | s o ∧ dg o < n + 1} = {o | s o ∧ dg o < n} ∪ {o | s o ∧ dg o = n} := by
        ext o; simp only [Set.mem_union, Set.mem_setOf_eq]; rw [← and_or_left, Nat.lt_succ_iff_lt_or_eq]
      show hd ρ (E n * B n) = (∏ᶠ o ∈ {o | s o ∧ dg o < n + 1}, _ : Polynomial R)
      rw [map_mul, ih, e, finprod_mem_union (Set.disjoint_left.2 fun o h h' => h.2.ne h'.2) (fin_lt s dg hf n) (hf n), Polynomial.coe_mul,
        finprod_mem_eq_finite_toFinset_prod _ (hf n)]
      congr 1
      rw [map_list_prod, List.map_map, Finset.prod_map_toList, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
      refine Finset.prod_congr rfl fun o ho => ?_
      rw [((hf n).mem_toFinset.1 ho).2]; exact hd_one_sub_monomial ρ _ _
  rw [← this]
  exact PowerSeriesCongruentBelow.hd ρ fun j hj => by rw [coeff_mk]; exact (hE (j + 1) n hj j j.lt_succ_self).symm
theorem exU (hf : ∀ n, {o | s o ∧ dg o = n}.Finite) (h0 : ∀ o, s o → 1 ≤ dg o) (m r : ℕ) (hr : 1 ≤ r) (A : Matrix (Fin m) (Fin m) Λ) (c : Λ) :
    ∃ (D : ℕ) (u : Matrix (Fin D) (Fin D) Λ⟦X⟧), u.map (coeff 0) = 1 ∧ ∀ (R d : Type) [CommRing R] [Fintype d] [DecidableEq d] (ρ : Λ →+* Matrix d d R),
      (bm (ps ρ) u).det = 1 ↔ ∀ n, Polynomial.X ^ n ∣ Polynomial.expand R r (bm ρ A).charpolyRev * eu ρ s dg x n - Polynomial.expand R r (ρ c).charpolyRev := by
  obtain ⟨E, hE, H⟩ := exE s dg x hf h0
  let e : Fin (m + 1) ≃ Fin m ⊕ Unit := Fintype.equivOfCardEq (by simp)
  have z : ∀ y : Λ, constantCoeff (monomial r y) = 0 := fun y => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, if_neg (by omega)]
  have hv := mul_invOfUnit (1 - monomial r c) 1 (by simp [z])
  refine ⟨_, (fromBlocks (1 - A.map (monomial r)) 0 0 (Matrix.of fun _ _ => E * invOfUnit (1 - monomial r c) 1)).submatrix e e, ?_, fun R d _ _ _ ρ => ?_⟩
  · rw [← submatrix_map, ← submatrix_one_equiv e]; congr 1
    ext (i | i) (j | j)
    · by_cases h : i = j <;> simp [z, one_apply, h]
    all_goals simp [hE]
  have e1 : bm (ps ρ) (A.map (monomial r)) = (bm ρ A).map (monomial r) := by ext1 i j; simp [bm, ps_mon]
  rw [det_bm_submatrix_equiv, det_bm_fromBlocks, bm_map_zero, bm_map_zero, det_fromBlocks_zero₂₁, det_bm_unit, bm_map_sub, blockMatrix_one₈, e1, ← ex_det]
  have hv' := congrArg (hd ρ) hv
  rw [map_mul, map_one, hd_one_sub_monomial] at hv'
  show _ * hd ρ (E * _) = 1 ↔ _
  rw [map_mul]
  generalize hd ρ (invOfUnit _ _) = v at hv' ⊢
  generalize Polynomial.expand R r (ρ c).charpolyRev = Q at hv' ⊢
  generalize Polynomial.expand R r (bm ρ A).charpolyRev = P
  have e2 : ∀ n : ℕ, Polynomial.X ^ n ∣ P * eu ρ s dg x n - Q ↔ X ^ n ∣ (P : R⟦X⟧) * hd ρ E - (Q : R⟦X⟧) := fun n => by
    rw [dvd_iff_dvd_of_dvd_sub (b := (P : R⟦X⟧) * hd ρ E - (Q : R⟦X⟧)) (c := ((P * eu ρ s dg x n - Q : Polynomial R) : R⟦X⟧))
      (by convert (H R d ρ n).mul_left P using 1; push_cast; ring), X_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
    simp only [Polynomial.coeff_coe]
  simp only [e2]
  constructor
  · intro h n
    have : (P : R⟦X⟧) * hd ρ E - (Q : R⟦X⟧) = 0 := by linear_combination (Q : R⟦X⟧) * h - (P * hd ρ E) * hv'
    rw [this]; exact dvd_zero _
  · intro h
    have : (P : R⟦X⟧) * hd ρ E - (Q : R⟦X⟧) = 0 := by
      ext n; exact X_pow_dvd_iff.1 (h (n + 1)) n n.lt_succ_self
    linear_combination v * this + hv'
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TruncatedEulerProduct
