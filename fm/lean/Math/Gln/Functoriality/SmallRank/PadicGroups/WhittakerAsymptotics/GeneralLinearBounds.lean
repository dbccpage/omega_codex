import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.GeneralLinear
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.LB
open AdelicSymplecticBasics LA
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle} {𝔣 : Fam n v}
theorem laurent_bd {σ κ : Type} [Fintype σ] [Finite κ] {q : ℝ} (hq : 1 < q) (X : ℝ) {G : κ → (σ → ℂ) → ℂ}
    (h : ∀ j, LocalFactorsTheory.Laurent q (G j)) : ∃ C, ∀ z, (∀ i, |(z i).re| ≤ X) → ∀ j, ‖G j z‖ ≤ C := by
  have hp : 0 < q := one_pos.trans hq
  have : ∀ j, ∃ C, ∀ z, (∀ i, |(z i).re| ≤ X) → ‖G j z‖ ≤ C := fun j => by
    obtain ⟨P, N, h⟩ := h j
    have hK : IsCompact (Set.univ.pi fun _ : σ => Metric.closedBall (0 : ℂ) (q ^ X) \ Metric.ball 0 (q ^ (-X))) :=
      isCompact_univ_pi fun _ => (isCompact_closedBall _ _).diff Metric.isOpen_ball
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun w => MvPolynomial.eval w P / (∏ i, w i) ^ N)
      ((MvPolynomial.continuous_eval P).continuousOn.div (by fun_prop) fun w hw =>
        pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ e => (hw i trivial).2 (by simp [e]; positivity)))
    refine ⟨C, fun z hz => ?_⟩
    rw [eq_div_of_mul_eq (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => by simp [LocalFactorsTheory.powerPoint, hp.ne'])) (h z)]
    refine hC _ fun i _ => ?_
    simp only [LocalFactorsTheory.powerPoint, Set.mem_diff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt,
      Complex.norm_cpow_eq_rpow_re_of_pos hp]
    exact ⟨Real.rpow_le_rpow_of_exponent_le hq.le (abs_le.1 (hz i)).2,
      Real.rpow_le_rpow_of_exponent_le hq.le (abs_le.1 (hz i)).1⟩
  choose C hC using this
  obtain ⟨C', hC'⟩ := (Set.finite_range C).bddAbove
  exact ⟨C', fun z hz j => (hC j z hz).trans (hC' ⟨j, rfl⟩)⟩
theorem sort_le (x : Fin n → ℝ) (i : Fin n) (I : Finset (Fin n)) (hI : I.card = i + 1) :
    ∑ j, x (Tuple.sort x j) * om n (i + 1) j ≤ ∑ a ∈ I, x a := by
  have hm := Tuple.monotone_sort x
  let I' := I.map (Tuple.sort x).symm.toEmbedding
  have h' : I'.card = i + 1 := by simp [I', hI]
  have e1 : ∑ a ∈ I, x a = ∑ j : Fin (i + 1), (x ∘ Tuple.sort x) (I'.orderEmbOfFin h' j) := by
    refine Eq.trans ?_ (Finset.sum_map Finset.univ (I'.orderEmbOfFin h').toEmbedding (x ∘ Tuple.sort x))
    rw [Finset.map_orderEmbOfFin_univ]
    simp [I']
  have e2 : ∑ j, x (Tuple.sort x j) * om n (i + 1) j =
      ∑ j : Fin (i + 1), (x ∘ Tuple.sort x) (Fin.castLE i.2 j) := by
    refine Eq.trans ?_ (Finset.sum_map Finset.univ (Fin.castLEEmb i.2) (x ∘ Tuple.sort x))
    simp only [om, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨b, h⟩ => h ▸ b.2⟩
  rw [e1, e2]
  refine Finset.sum_le_sum fun ⟨j, hj⟩ _ => hm ?_
  change j ≤ (I'.orderEmbOfFin h' ⟨j, hj⟩ : ℕ)
  induction j with
  | zero => omega
  | succ j ih =>
    have := ih (by omega) (Finset.mem_univ _)
    have h2 : (I'.orderEmbOfFin h' ⟨j, by omega⟩ : ℕ) < I'.orderEmbOfFin h' ⟨j + 1, hj⟩ :=
      (I'.orderEmbOfFin h').strictMono (by simp)
    omega
theorem whittakerBoundGL_of_ne_one (hn : 1 ≤ n) (hc : Continuous ψ) (hψ : ψ ≠ 1) : WhittakerBoundGL 𝔣 ψ := by
  intro hA hE Λ hΛ du ξ hξ X
  obtain ⟨c0, h0⟩ := exists_whittakerFamily_support_bound hψ hΛ du hξ
  obtain ⟨c1, hc⟩ := stMatGL hc hψ hA hE Λ hΛ du ξ hξ
  obtain ⟨D, U, l, u, hu, q1, q2, q3, h1, h2⟩ := hc (max c0 c1) (le_max_right _ _)
  have hcc : c0 ≤ max c0 c1 := le_max_left _ _
  generalize max c0 c1 = c at *
  have hq := one_lt_residueCard₇ v
  have hp := residueCard_pos₃ v
  obtain ⟨C₁, hC₁⟩ := lc_bd hu (fun x C => ∀ z : 𝔣.Z, (∀ i, |(z i).re| ≤ X) → ∀ j, ‖x z j‖ ≤ C)
    (fun _ _ _ h h' z hz j => (h' z hz j).trans h) fun k => laurent_bd hq X (q3 k)
  obtain ⟨C₂, hC₂⟩ := laurent_bd hq X fun p : Fin n × Fin D × Fin D => q1 p.1 p.2.1 p.2.2
  obtain ⟨C₃, hC₃⟩ := laurent_bd hq X q2
  obtain ⟨K, E, hK⟩ := bd n D c hq (max C₁ (max C₂ C₃)) (n + X)
  refine ⟨|K|, c0, E, fun z hz μ k hk => ⟨h0 z k hk μ, ?_⟩⟩
  set x : Fin n → ℝ := fun a => (sgn 𝔣 du z (𝔣.β.blk a)).re with hx
  have hxX : ∀ a, |x a| ≤ X := fun a => by cases du <;> simpa [x, sgn] using hz _
  let y : Fin n → ℝ := fun j => -(((n : ℝ) - 1) / 2 - j) - x (Tuple.sort x j)
  have e : ∀ μ : Fin n → ℤ, ∑ j, y j * μ j = rh μ + -∑ i, μ i * x (Tuple.sort x i) := fun μ => by
    rw [rh, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨Tuple.sort x, ?_⟩
  change _ ≤ _ * δnh v μ * qv v ^ (-∑ i, μ i * x (Tuple.sort x i)) * _
  rw [mul_assoc |K|, LC.δnh_eq, ← Real.rpow_add hp, ← rh, ← e]
  by_cases hW : Λ z (rt (signedDualTwist du (tμ n v μ * k)) (ξ z)) = 0
  · rw [hW, norm_zero]; positivity
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set s : ℤ := μ (Fin.last m) + c with hs
  obtain ⟨a, ha⟩ := exists_eq_cumulativeExponent c (μ + fun _ => -s) (next_sub_le_of_succ_sub_le _ c (fun i j e => by
    have := h0 z k hk μ hW i j e; simp only [Pi.add_apply]; omega) (by rw [LC.lastZ_eq_apply_last]; simp [s]))
  have hμ : μ = cumulativeExponent c a + fun _ => s := by rw [← ha]; funext; simp
  obtain ⟨κ, k1, k2⟩ : ∃ κ : ℂ, ‖κ‖ = qv v ^ (-((s : ℝ) * ∑ a, x a)) ∧
      ∀ ξ ∈ 𝔣.InducedFamilySpace z, rt (tw du (tμ _ v fun _ => s)) ξ = κ • ξ := by
    cases du
    · exact Pi_cen hA z s
    · obtain ⟨κ, k1, k2⟩ := Pi_cen hA z (-s)
      exact ⟨κ, by simpa [x, sgn] using k1, by rw [tw_t]; exact k2⟩
  have h3 : Λ z (rt (signedDualTwist du (tμ _ v μ * k)) (ξ z)) = κ * Λ z (rt (signedDualTwist du (tμ _ v (cumulativeExponent c a) * k)) (ξ z)) := by
    conv_lhs => rw [hμ, tμ_add, mul_assoc, ← t_cen, ← mul_assoc, SymplecticTransfer.signedDualTwist_mul, rightTranslate_mul₂, k2 _ (hξ.1 z), rightTranslate_smul,
      map_smul, smul_eq_mul]
  have h4 := (hK y (fun i => U i z) (l z) (u ⟨k, hk⟩ z) (fun j => ?_)
    (fun i j k => le_max_of_le_right (le_max_of_le_left (hC₂ z hz (i, j, k))))
    (fun j => le_max_of_le_right (le_max_of_le_right (hC₃ z hz j)))
    (fun j => le_max_of_le_left (hC₁ _ z hz j)) (fun i w hw => ?_) a (1 + ∑ j, |(μ j : ℝ)|)
    (le_add_of_nonneg_right (by positivity)) fun i => a_le c a μ i ?_).1
  · rw [h3, (h2 z ⟨k, hk⟩).1 a, norm_mul, k1]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
    have : qv v ^ ∑ j, y j * μ j = qv v ^ (-((s : ℝ) * ∑ a, x a)) * qv v ^ ∑ j, y j * cumulativeExponent c a j := by
      rw [← Real.rpow_add hp, e, e]
      conv_lhs => rw [hμ, rh_add_const]
      simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        Equiv.sum_comp (Tuple.sort x) x]
      ring_nf
    rw [this, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_comm |K|]
    gcongr; exact le_abs_self K
  · have h3 : (j : ℝ) < (m + 1 : ℕ) := by exact_mod_cast j.2
    have h4 : (0 : ℝ) ≤ (j : ℕ) := by positivity
    have h5 : (0 : ℝ) ≤ m := by positivity
    have := abs_le.1 (hxX (Tuple.sort x j))
    simp only [y]; push_cast at h3 ⊢
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨I, hI, h⟩ := h1 i z w hw
    refine h.trans ?_
    rw [LC.δnh_eq, ← Real.rpow_add hp, ← rh, e]
    refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
    have := sort_le x i I hI
    simp only [mul_comm (x _)] at this
    linarith
  · have := cumulative_succ c a i
    rw [← ha] at this
    simp only [nxt, Pi.add_apply] at this ⊢
    split_ifs at this ⊢ with h
    · left; omega
    · right
      have : i = Fin.last m := Fin.ext (by simp; omega)
      subst this; omega
end SymplecticTransfer.LB
