import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentStabilizer.ModulusPolynomialGrowth
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.StabiliserUnipotent
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

def vv : RamanujanSelberg.Ad k := ((fun w => (2 : w.Completion)⁻¹ : InfiniteAdeleRing k), 1)
def uu : RamanujanSelberg.Ad k := ((fun w => (2 : w.Completion) : InfiniteAdeleRing k), 1)

theorem evalInfinite_archHalf (w : InfinitePlace k) : evI w (vv : RamanujanSelberg.Ad k) = (2 : w.Completion)⁻¹ := rfl
theorem evalFinite_archHalf : evF (vv : RamanujanSelberg.Ad k) = 1 := rfl

def cond (b : Bool) (A Z : AdelicMatrix₄ k N) : Prop :=
  (∀ a b' (w : InfinitePlace k), ‖evI w (Z a b')‖ ≤ 1) ∧ ∀ i < N, ∀ a b', evF (act b (A ^ i) Z a b') ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k

theorem ball_compact (w : InfinitePlace k) : IsCompact {x : w.Completion | ‖x‖ ≤ 1} := by
  have hi := InfinitePlace.Completion.isometry_extensionEmbedding w
  have e : {x : w.Completion | ‖x‖ ≤ 1} = (InfinitePlace.Completion.extensionEmbedding w) ⁻¹' {z : ℂ | ‖z‖ ≤ 1} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hi.norm_map_of_map_zero (map_zero _)]
  rw [e]
  have e2 : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall 0 1 := by ext z; simp [Metric.mem_closedBall, dist_zero_right]
  rw [e2]
  exact hi.isClosedEmbedding.isCompact_preimage (isCompact_closedBall (0 : ℂ) 1)

theorem B_compact : IsCompact {x : RamanujanSelberg.Ad k | (∀ w : InfinitePlace k, ‖evI w x‖ ≤ 1) ∧ evF x ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k} := by
  have h1 : IsCompact (Set.pi Set.univ fun w : InfinitePlace k => {x : w.Completion | ‖x‖ ≤ 1}) :=
    isCompact_univ_pi fun w => ball_compact w
  have h2 := h1.prod (AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄ (K := k))
  have e : {x : RamanujanSelberg.Ad k | (∀ w : InfinitePlace k, ‖evI w x‖ ≤ 1) ∧ evF x ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k} =
      ((Set.pi Set.univ fun w : InfinitePlace k => {x : w.Completion | ‖x‖ ≤ 1}) ×ˢ (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) :
        Set (InfiniteAdeleRing k × IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)) := by
    ext x; exact ⟨fun h => ⟨fun w _ => h.1 w, h.2⟩, fun h => ⟨fun w => h.1 w trivial, h.2⟩⟩
  rw [e]; exact h2

theorem cond_entry {b : Bool} {A Z : AdelicMatrix₄ k N} (h : cond b A Z) (a b' : Fin N) : evF (Z a b') ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k := by
  have := h.2 0 (by have := a.2; omega) a b'
  rwa [pow_zero, act_one] at this

theorem K_compact (b : Bool) (A : AdelicMatrix₄ k N) : IsCompact {Z : AdelicMatrix₄ k N | cond b A Z} := by
  have hB := B_compact (k := k)
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin N => Set.pi Set.univ fun _ : Fin N =>
      {x : RamanujanSelberg.Ad k | (∀ w : InfinitePlace k, ‖evI w x‖ ≤ 1) ∧ evF x ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k}) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hB
  refine hbox.of_isClosed_subset ?_ ?_
  · have c1 : IsClosed {Z : AdelicMatrix₄ k N | ∀ a b' (w : InfinitePlace k), ‖evI w (Z a b')‖ ≤ 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun b' => isClosed_iInter fun w =>
        isClosed_le (((continuous_evalInfinite w).comp ((continuous_apply b').comp (continuous_apply a))).norm) continuous_const
    have c2 : IsClosed {Z : AdelicMatrix₄ k N | ∀ i < N, ∀ a b', evF (act b (A ^ i) Z a b') ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun a => isClosed_iInter fun b' =>
        AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.isClosed.preimage (continuous_evalFinite.comp ((continuous_apply b').comp ((continuous_apply a).comp
          (act_cont b _))))
    exact c1.inter c2
  · intro Z hZ
    exact Set.mem_univ_pi.2 fun a => Set.mem_univ_pi.2 fun b' => ⟨fun w => hZ.1 a b' w, cond_entry hZ a b'⟩

theorem U_open (b : Bool) (A : AdelicMatrix₄ k N) : IsOpen {Z : AdelicMatrix₄ k N | (∀ a b' (w : InfinitePlace k), ‖evI w (Z a b')‖ < 1) ∧
    ∀ i : Fin N, ∀ a b', evF (act b (A ^ i.val) Z a b') ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k} := by
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsOpen.inter (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b' =>
    isOpen_iInter_of_finite fun w => isOpen_lt (((continuous_evalInfinite w).comp ((continuous_apply b').comp
      (continuous_apply a))).norm) continuous_const) (isOpen_iInter_of_finite fun i =>
      isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b' => ?_)
  exact (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄ (K := k)).preimage (continuous_evalFinite.comp ((continuous_apply b').comp ((continuous_apply a).comp
    (act_cont b _))))

theorem act_sum_right₂ (b : Bool) (P : AdelicMatrix₄ k N) {ι : Type} (s : Finset ι) (X : ι → AdelicMatrix₄ k N) :
    act b P (∑ i ∈ s, X i) = ∑ i ∈ s, act b P (X i) := by
  cases b <;> simp [act, Finset.mul_sum, Finset.sum_mul]
theorem act_nsmul_right (b : Bool) (P X : AdelicMatrix₄ k N) (m : ℕ) : act b P (m • X) = m • act b P X := by
  cases b
  · simp only [act, Bool.false_eq_true, if_false]; exact smul_mul_assoc m X P
  · simp only [act, if_true]; exact mul_smul_comm m P X

theorem expand (A : AdelicMatrix₄ k N) (hA : SU A) (n : ℕ) : (1 + A) ^ n = ∑ i ∈ Finset.range N, n.choose i • A ^ i := by
  have h1 : (1 + A) ^ n = ∑ i ∈ Finset.range (n + 1), n.choose i • A ^ i := by
    rw [add_comm, (Commute.one_right A).add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one]; exact (nsmul_eq_mul' _ _).symm
  rw [h1]
  have h2 : ∑ i ∈ Finset.range (n + 1), n.choose i • A ^ i = ∑ i ∈ Finset.range (n + 1 + N), n.choose i • A ^ i :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => by
      rw [Finset.mem_range, not_lt] at hi
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
  have h3 : ∑ i ∈ Finset.range N, n.choose i • A ^ i = ∑ i ∈ Finset.range (n + 1 + N), n.choose i • A ^ i :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => by
      rw [Finset.mem_range, not_lt] at hi
      rw [pow_N hA hi, smul_zero]
  rw [h2, h3]

theorem choose_le (n i : ℕ) (hi : i < N) : (n.choose i : ℝ) ≤ ((n : ℝ) + 1) ^ N := by
  have h1 : n.choose i ≤ n ^ i := Nat.choose_le_pow n i
  have h2 : (n.choose i : ℝ) ≤ (n : ℝ) ^ i := by exact_mod_cast h1
  calc (n.choose i : ℝ) ≤ (n : ℝ) ^ i := h2
    _ ≤ ((n : ℝ) + 1) ^ i := pow_le_pow_left₀ (by positivity) (by linarith) i
    _ ≤ ((n : ℝ) + 1) ^ N := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hi.le

theorem grow (b : Bool) {A Y : AdelicMatrix₄ k N} (hA : SU A) (hY : cond b A Y) (R : ℝ)
    (hR : ∀ i < N, ∀ a b' (w : InfinitePlace k), ‖evI w (act b (A ^ i) Y a b')‖ ≤ R) (n m : ℕ)
    (hnm : N * R * ((n : ℝ) + 1) ^ N ≤ 2 ^ m) : cond b A ((vv : RamanujanSelberg.Ad k) ^ m • act b ((1 + A) ^ n) Y) := by
  have hexp : act b ((1 + A) ^ n) Y = ∑ i ∈ Finset.range N, n.choose i • act b (A ^ i) Y := by
    rw [expand A hA n, act_sum]
    exact Finset.sum_congr rfl fun i _ => act_nsmul b _ _ _
  rw [hexp]
  constructor
  · intro a b' w
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, map_mul, map_pow, evalInfinite_archHalf, map_sum, norm_mul, norm_pow,
      norm_inv, norm_two']
    have hs : ‖∑ i ∈ Finset.range N, evI w ((n.choose i • act b (A ^ i) Y) a b')‖ ≤ N * R * ((n : ℝ) + 1) ^ N := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i ∈ Finset.range N, ‖evI w ((n.choose i • act b (A ^ i) Y) a b')‖
          ≤ ∑ i ∈ Finset.range N, R * ((n : ℝ) + 1) ^ N := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Matrix.smul_apply, map_nsmul]
            refine norm_nsmul_le.trans ?_
            have h1 := hR i (Finset.mem_range.1 hi) a b' w
            have h2 := choose_le n i (Finset.mem_range.1 hi)
            have R0 : 0 ≤ R := (norm_nonneg _).trans h1
            calc (n.choose i : ℝ) * ‖evI w (act b (A ^ i) Y a b')‖ ≤ ((n : ℝ) + 1) ^ N * R :=
                  mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
              _ = _ := mul_comm _ _
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    calc (2 : ℝ)⁻¹ ^ m * ‖∑ i ∈ Finset.range N, evI w ((n.choose i • act b (A ^ i) Y) a b')‖
        ≤ (2 : ℝ)⁻¹ ^ m * (N * R * ((n : ℝ) + 1) ^ N) := by gcongr
      _ ≤ (2 : ℝ)⁻¹ ^ m * 2 ^ m := by gcongr
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  · intro i hi a b'
    rw [act_smul, act_sum_right₂]
    simp_rw [act_nsmul_right, act_pow]
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, map_mul, map_pow, evalFinite_archHalf, one_pow, one_mul, map_sum]
    refine Subring.sum_mem _ fun j _ => ?_
    rw [Matrix.smul_apply, map_nsmul]
    refine nsmul_mem ?_ _
    by_cases h : i + j < N
    · exact hY.2 (i + j) h a b'
    · rw [pow_N hA (not_lt.1 h), act_zero, Matrix.zero_apply, map_zero]
      exact zero_mem _

end ArtinGaloisProofs.StabiliserUnipotent
