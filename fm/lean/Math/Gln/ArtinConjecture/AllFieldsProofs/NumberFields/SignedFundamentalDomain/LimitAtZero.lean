import Gln.ArtinConjecture.AllFieldsProofs.NumberFields.SignedFundamentalDomain.CountIndependence
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical Topology
open Matrix Filter MeasureTheory Finset
namespace ArtinAllFieldsLemmas.SignedFundamentalDomain

variable {n : ℕ}

theorem ae_gen (L : Fin n → Vx n) (s : ℝ) : ∀ᵐ x : Vx n, Gen L s x :=
  ae_all_iff.2 fun _ => ae_all_iff.2 fun _ => (ae_G1 _).and (ae_G2 _)

theorem ae_pair (L : Fin n → Vx n) (s : ℝ) (x' : Vx n) : ∀ᵐ x : Vx n, Pair L s x x' :=
  ae_all_iff.2 fun _ => ae_all_iff.2 fun _ => ae_all_iff.2 fun _ => ae_G1 _

theorem exists_mem {U : Set (Vx n)} (hU : IsOpen U) (hne : U.Nonempty) {P : Vx n → Prop} (h : ∀ᵐ x, P x) :
    ∃ x ∈ U, P x := by
  by_contra hc
  push Not at hc
  exact (hU.measure_pos volume hne).ne' (measure_mono_null (fun x hx => hc x hx) (ae_iff.1 h))

def pos (n : ℕ) : Set (Vx n) := {x | ∀ j, 0 < x j}

theorem isOpen_pos : IsOpen (pos n) := by
  simp only [pos, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)

theorem pos_ne : (pos n).Nonempty := ⟨fun _ => 1, fun _ => one_pos⟩

theorem exists_const {L : Fin n → Vx n} (hL : LinearIndependent ℝ L) (hL0 : ∀ i, ∑ j, L i j = 0) {s : ℝ}
    (hs : 0 < s) : ∃ K : ℤ, ∀ᵐ x : Vx n, (∀ j, 0 < x j) → N L s x = K := by
  obtain ⟨x', hx', g'⟩ := exists_mem isOpen_pos pos_ne (ae_gen L s)
  refine ⟨N L s x', ?_⟩
  filter_upwards [ae_gen L s, ae_pair L s x'] with x g gp hx using N_eq hL hL0 hs hx hx' g g' gp

theorem N_eq_sum {L : Fin n → Vx n} (hL : LinearIndependent ℝ L) (hL0 : ∀ i, ∑ j, L i j = 0) {x : Vx n}
    {s c C B : ℝ} (hs : 0 < s)
    (hy : ∀ j, x j ∈ Set.Icc (Real.exp (c - C)) (Real.exp (c + C))) (hB : C / s + coordinateBound₂ L ≤ B) :
    N L s x = ∑ z ∈ (fin_pt hL (2 * B)).toFinset,
      ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) * cc x (ConeVertexMatrix L s z π) :=
  finsum_eq_sum_of_support_subset _ (by simpa using N_support hL0 hs hy hB)

theorem sum_coneVertexMatrix_pos (L : Fin n → Vx n) (s : ℝ) (z : Fin n → ℤ) (π : Equiv.Perm (Fin n)) (i : Fin (n + 1)) :
    0 < ∑ j, ConeVertexMatrix L s z π i j := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem N_eventually {L : Fin n → Vx n} (hL : LinearIndependent ℝ L) (hL0 : ∀ i, ∑ j, L i j = 0) {s₀ : ℝ}
    (hs : 0 < s₀) {x₀ : Vx n} (hx : ∀ j, 0 < x₀ j) (g : Gen L s₀ x₀) :
    ∀ᶠ p : ℝ × Vx n in 𝓝 (s₀, x₀), N L p.1 p.2 = N L s₀ x₀ := by
  obtain ⟨C, hC⟩ := exists_box x₀ hx
  have hC0 : 0 ≤ C := by
    by_contra h
    have := (hC 0).1.trans (hC 0).2
    rw [Real.exp_lt_exp] at this
    linarith
  set B := C / (s₀ / 2) + coordinateBound₂ L
  set Z := (fin_pt hL (2 * B)).toFinset
  have e1 : ∀ᶠ p : ℝ × Vx n in 𝓝 (s₀, x₀), s₀ / 2 < p.1 :=
    continuousAt_fst.eventually (eventually_gt_nhds (by linarith))
  have e2 : ∀ᶠ p : ℝ × Vx n in 𝓝 (s₀, x₀), ∀ j, p.2 j ∈ Set.Ioo (Real.exp (-C)) (Real.exp C) :=
    eventually_all.2 fun j =>
      ((continuous_apply j).comp continuous_snd).continuousAt.eventually (isOpen_Ioo.mem_nhds (hC j))
  have e3 : ∀ᶠ p : ℝ × Vx n in 𝓝 (s₀, x₀), ∀ z ∈ Z, ∀ π, cc p.2 (ConeVertexMatrix L p.1 z π) = cc x₀ (ConeVertexMatrix L s₀ z π) := by
    refine (Z.eventually_all).2 fun z _ => eventually_all.2 fun π => ?_
    have hc : Continuous fun p : ℝ × Vx n => (p.2, ConeVertexMatrix L p.1 z π) := by
      refine continuous_snd.prodMk (continuous_matrix fun i j => ?_)
      simp only [ConeVertexMatrix, ex, Matrix.of_apply]
      fun_prop
    exact hc.continuousAt.eventually (cc_eventually (g z π).1 (g z π).2 (sum_coneVertexMatrix_pos L s₀ z π))
  have e0 : N L s₀ x₀ = ∑ z ∈ Z, ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) * cc x₀ (ConeVertexMatrix L s₀ z π) :=
    N_eq_sum hL hL0 hs (c := 0) (C := C) (fun j => by rw [zero_sub, zero_add]; exact Set.Ioo_subset_Icc_self (hC j))
      (add_le_add_left (div_le_div_of_nonneg_left hC0 (by linarith) (by linarith)) _)
  filter_upwards [e1, e2, e3] with p a b c
  rw [e0, N_eq_sum hL hL0 (x := p.2) (by linarith : 0 < p.1) (c := 0) (C := C)
    (fun j => by rw [zero_sub, zero_add]; exact Set.Ioo_subset_Icc_self (b j))
    (add_le_add_left (div_le_div_of_nonneg_left hC0 (by linarith) a.le) _)]
  exact Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun π _ => by rw [c z hz π]

def RescaledExponential (s a : ℝ) : ℝ := dslope (fun t : ℝ => Real.exp (t * a)) 0 s

theorem exp_eq (s a : ℝ) : Real.exp (s * a) = 1 + s * RescaledExponential s a := by
  have := sub_smul_dslope (fun t : ℝ => Real.exp (t * a)) 0 s
  simp at this
  simp only [RescaledExponential]; linarith

theorem rescaledExponential_zero (a : ℝ) : RescaledExponential 0 a = a := by
  rw [RescaledExponential, dslope_same, _root_.deriv_exp (by fun_prop), zero_mul, Real.exp_zero, one_mul, deriv_mul_const_field]
  simp

theorem continuousAt_rescaledExponential_zero (a : ℝ) : ContinuousAt (fun s => RescaledExponential s a) 0 :=
  continuousAt_dslope_same.2 (by fun_prop)

def avg (v : Vx n) : ℝ := (∑ j, v j) / (n + 1)

def A (s : ℝ) (y : Vx n) : Vx n := fun j => s * (y j - avg y) + avg y

def RescalingMatrix (n : ℕ) (s : ℝ) : Mx n := .of fun i => A s (Pi.single i 1)

theorem A_eq (s : ℝ) (y : Vx n) : A s y = y ᵥ* RescalingMatrix n s := by
  funext j
  have h : ∀ i, avg (Pi.single i 1 : Vx n) = ((n : ℝ) + 1)⁻¹ := fun i => by
    simp [avg]
  simp only [Matrix.vecMul, dotProduct, RescalingMatrix, Matrix.of_apply, A, h]
  simp only [Finset.mem_univ, if_true, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, ← Finset.sum_mul, avg]
  ring

theorem avg_A (s : ℝ) (y : Vx n) : avg (A s y) = avg y := by
  simp only [avg, A, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem det_rescalingMatrix_ne_zero {s : ℝ} (hs : s ≠ 0) : (RescalingMatrix n s).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  rw [← A_eq] at e
  have ha := avg_A s v
  rw [e] at ha
  simp [avg] at ha
  refine hv (funext fun j => ?_)
  have := congrFun e j
  have h0 : avg v = 0 := by simpa [avg] using ha.symm
  simpa [A, h0, hs] using this

theorem cc_mul {M : Mx n} (hM : M.det ≠ 0) (y : Vx n) (w : Mx n) :
    cc (y ᵥ* M) (w * M) = (SignType.sign M.det : ℤ) * cc y w := by
  have : InCone (y ᵥ* M) (w * M) ↔ InCone y w := by
    simp only [InCone, ← Matrix.vecMul_eq_sum, ← Matrix.vecMul_vecMul]
    refine exists_congr fun t => and_congr_right fun _ => ⟨fun h => ?_, fun h => by rw [h]⟩
    exact Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hM)) h
  simp only [cc, Matrix.det_mul, sign_mul, SignType.coe_mul, this]
  ring

def RescaledVertexMatrix (L : Fin n → Vx n) (s : ℝ) (z : Fin n → ℤ) (π : Equiv.Perm (Fin n)) : Mx n :=
  .of fun k j =>
    let E : Vx n := fun j => RescaledExponential s (pt L (z + vz π k) j)
    E j - avg E + 1 + s * avg E

theorem Ws_mul_AM (L : Fin n → Vx n) (s : ℝ) (z : Fin n → ℤ) (π : Equiv.Perm (Fin n)) :
    RescaledVertexMatrix L s z π * RescalingMatrix n s = ConeVertexMatrix L s z π := by
  ext k j
  rw [Matrix.mul_apply_eq_vecMul, ← A_eq]
  simp only [RescaledVertexMatrix, ConeVertexMatrix, ex, Matrix.of_apply, A, avg, exp_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem Ws_zero_apply {L : Fin n → Vx n} (hL0 : ∀ i, ∑ j, L i j = 0) (z : Fin n → ℤ) (π : Equiv.Perm (Fin n))
    (k j : Fin (n + 1)) : RescaledVertexMatrix L 0 z π k j = 1 + pt L (z + vz π k) j := by
  have h : ∀ z, avg (pt L z) = 0 := fun z => by simp [avg, pt, sum_realLatticePoint_eq_zero hL0]
  simp [RescaledVertexMatrix, rescaledExponential_zero, h]
  ring

def eta (n : ℕ) : Fin n → ℝ := fun i => 1 - ((i : ℝ) + 1) / (n + 1)

def y0 (L : Fin n → Vx n) : Vx n := fun j => 1 + ptR L (eta n) j

def tail (t : Vx n) (i : Fin n) : ℝ := ∑ k : Fin (n + 1), if i.val < k.val then t k else 0

theorem bary {L : Fin n → Vx n} (hL : LinearIndependent ℝ L) (hL0 : ∀ i, ∑ j, L i j = 0) (z : Fin n → ℤ)
    (π : Equiv.Perm (Fin n)) (t : Vx n) (a : ℝ) (b : Fin n → ℝ)
    (h : ∀ j, a + ptR L b j = ∑ k, t k * RescaledVertexMatrix L 0 z π k j) :
    ∑ k, t k = a ∧ ∀ i, b (π i) = a * z (π i) + tail t i := by
  have h1 : ∑ k, t k = a := by
    have := Finset.sum_congr (rfl : (univ : Finset (Fin (n + 1))) = univ) fun j _ => h j
    rw [Finset.sum_comm] at this
    simp only [Ws_zero_apply hL0, Finset.sum_add_distrib, ← Finset.mul_sum, sum_realLatticePoint_eq_zero hL0] at this
    simp [pt, sum_realLatticePoint_eq_zero hL0] at this
    rw [← Finset.sum_mul] at this
    exact mul_right_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0) (by linarith)
  refine ⟨h1, fun i => ?_⟩
  have h2 : ptR L b = ptR L fun i => a * z i + ∑ k, t k * (vz π k i : ℝ) := by
    funext j
    have := h j
    simp only [Ws_zero_apply hL0, mul_add, Finset.sum_add_distrib, mul_one, h1, pt_add, Pi.add_apply, ← Finset.sum_mul] at this
    simp only [pt, ptR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_assoc] at this ⊢
    rw [Finset.sum_comm (f := fun i k => t k * ((vz π k i : ℝ) * L i j))]
    linarith
  have := congrFun (hL.fintypeLinearCombination_injective
    (show Fintype.linearCombination ℝ L b = Fintype.linearCombination ℝ L _ from h2)) (π i)
  rw [this, tail]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [vz]

theorem tail_step (t : Vx n) (i : Fin n) :
    (if h : i.val = 0 then ∑ k, t k else tail t ⟨i.val - 1, by omega⟩) = t i.castSucc + tail t i := by
  have hs : t i.castSucc = ∑ k : Fin (n + 1), if k = i.castSucc then t k else 0 := by simp
  split_ifs with h <;> rw [hs, tail] <;> try rw [tail]
  all_goals
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fin.ext_iff, Fin.val_castSucc]
    split_ifs <;> first | (exfalso; omega) | simp

theorem tail_last (t : Vx n) (i : Fin n) (h : i.val + 1 = n) : tail t i = t (Fin.last n) := by
  rw [tail, Finset.sum_eq_single (Fin.last n)]
  · rw [if_pos (by simp)]
  · intro k _ hk
    exact if_neg fun h' => hk (Fin.ext (by simp; omega))
  · simp

theorem det_rescaledVertexMatrix_zero_ne_zero {L : Fin n → Vx n} (hL : LinearIndependent ℝ L) (hL0 : ∀ i, ∑ j, L i j = 0) (z : Fin n → ℤ)
    (π : Equiv.Perm (Fin n)) : (RescaledVertexMatrix L 0 z π).det ≠ 0 := by
  intro h
  obtain ⟨t, ht, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  obtain ⟨h1, h2⟩ := bary hL hL0 z π t 0 0 (fun j => by
    have := congrFun e j
    simp [Matrix.vecMul, dotProduct] at this
    simp [ptR, this])
  have h3 : ∀ i, tail t i = 0 := fun i => by simpa using (h2 i).symm
  refine ht (funext fun k => ?_)
  cases k using Fin.lastCases with
  | last =>
    by_cases hn : n = 0
    · subst hn; simpa using h1
    · rw [← tail_last t ⟨n - 1, by omega⟩ (by simp; omega)]; exact h3 _
  | cast i =>
    have := tail_step t i
    split_ifs at this <;> simp [h1, h3] at this <;> exact this.symm

end ArtinAllFieldsLemmas.SignedFundamentalDomain
