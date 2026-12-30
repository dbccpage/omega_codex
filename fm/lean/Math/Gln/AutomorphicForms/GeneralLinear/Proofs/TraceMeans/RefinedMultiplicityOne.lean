import Gln.AutomorphicForms.GeneralLinear.Proofs.TraceMeans.TraceBounds

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.RefinedMultiplicityOne₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.PairGroupings GeneralLinearForms.TraceMeans

theorem main : NumberFieldPlaces.St_q1 → St_mean → RefinedMultiplicityOneStatement := by
  intro hq hm k _ _ S f g a b hf hg hu hne ε hε
  obtain ⟨hsum, hM⟩ := hm k S
  have hq2 := (hq k).1
  have hw : ∀ (σ : ℝ) (v : Pl k), 0 ≤ W σ v := fun σ v =>
    mul_nonneg (Real.log_nonneg (by linarith [hq2 v])) (Real.rpow_nonneg (by linarith [hq2 v]) _)
  have ca : satakeSystemTheory.Cusp S a := ⟨f, hf⟩
  have cb : satakeSystemTheory.Cusp S b := ⟨g, hg⟩
  have ua : ∀ v ∉ S, ∀ z ∈ a v, ‖z‖ = 1 := fun v hv z hz => hu v hv z (Multiset.mem_add.2 (Or.inl hz))
  have ub : ∀ v ∉ S, ∀ z ∈ b v, ‖z‖ = 1 := fun v hv z hz => hu v hv z (Multiset.mem_add.2 (Or.inr hz))
  have nab : ¬ EqOff S a b := fun h => by obtain ⟨v, hv, h'⟩ := hne; exact h' (h v hv)
  have nba : ¬ EqOff S b a := fun h => by obtain ⟨v, hv, h'⟩ := hne; exact h' (h v hv).symm
  have t1 := hM a a ca ca (fun v hv z hz => (Multiset.mem_add.1 hz).elim (ua v hv z) (ua v hv z))
  have t2 := hM a b ca cb hu
  have t3 := hM b a cb ca (fun v hv z hz => (Multiset.mem_add.1 hz).elim (ub v hv z) (ua v hv z))
  have t4 := hM b b cb cb (fun v hv z hz => (Multiset.mem_add.1 hz).elim (ub v hv z) (ub v hv z))
  rw [if_pos (show EqOff S a a from fun v _ => rfl)] at t1
  rw [if_pos (show EqOff S b b from fun v _ => rfl)] at t4
  rw [if_neg nab] at t2
  rw [if_neg nba] at t3
  have T := (Complex.continuous_re.tendsto _).comp (((t1.sub t2).sub t3).add t4)
  set N : ℝ := (f.n + g.n : ℝ) with hN
  have hNpos : 0 < N := by have := f.pos; have : (0:ℝ) < f.n := by exact_mod_cast this
                           positivity
  have xa : ∀ v ∉ S, ‖(a v).sum‖ ≤ f.n := fun v hv => by
    have := tr_le (a v) (ua v hv); rwa [(hf v hv).1] at this
  have xb : ∀ v ∉ S, ‖(b v).sum‖ ≤ g.n := fun v hv => by
    have := tr_le (b v) (ub v hv); rwa [(hg v hv).1] at this
  have hlt : (2 : ℝ) - ε * N ^ 2 < ((1 : ℂ) - 0 - 0 + 1).re := by
    norm_num; positivity
  filter_upwards [T.eventually (lt_mem_nhds hlt), self_mem_nhdsWithin] with σ h1 h2
  have hσ : (1 : ℝ) < σ := h2
  have hs : Summable (W (k := k) σ) := hsum σ hσ
  have bd : ∀ (x y : Pl k → ℂ) (A B : ℝ), 0 ≤ A → 0 ≤ B → (∀ v ∉ S, ‖x v‖ ≤ A) → (∀ v ∉ S, ‖y v‖ ≤ B) →
      Summable fun v => if v ∈ S then (0 : ℂ) else (x v * conj (y v)) * (W σ v : ℝ) := fun x y A B hA hB hx hy =>
    summable_trace_weighted S hs (hw σ) _ (A * B) (mul_nonneg hA hB) fun v hv => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hx v hv) (hy v hv) (norm_nonneg _) hA
  have nf : (0 : ℝ) ≤ f.n := Nat.cast_nonneg _
  have ng : (0 : ℝ) ≤ g.n := Nat.cast_nonneg _
  have L := mean_lin S (σ := σ) _ _ _ _ (bd _ _ _ _ nf nf xa xa) (bd _ _ _ _ nf ng xa xb) (bd _ _ _ _ ng nf xb xa)
    (bd _ _ _ _ ng ng xb xb)
  simp only [Function.comp] at h1
  rw [← L] at h1
  have e1 : (fun v => (a v).sum * conj (a v).sum - (a v).sum * conj (b v).sum - (b v).sum * conj (a v).sum
      + (b v).sum * conj (b v).sum) = fun v => ((normSq ((a v).sum - (b v).sum) : ℝ) : ℂ) := by
    funext v; rw [← Complex.mul_conj, map_sub]; ring
  have e2 : (fun v => if (a v).sum = (b v).sum then (0 : ℂ) else 1)
      = fun v => ((if (a v).sum = (b v).sum then 0 else 1 : ℝ) : ℂ) := by
    funext v; split_ifs <;> simp
  rw [e1, mean_real] at h1
  rw [e2, mean_real]
  have key : (∑' v, if v ∈ S then 0 else normSq ((a v).sum - (b v).sum) * W σ v)
      ≤ N ^ 2 * ∑' v, if v ∈ S then 0 else (if (a v).sum = (b v).sum then 0 else 1 : ℝ) * W σ v := by
    rw [← tsum_mul_left]
    have sR : Summable fun v => N ^ 2 * (if v ∈ S then 0 else (if (a v).sum = (b v).sum then 0 else 1 : ℝ) * W σ v) := by
      refine Summable.mul_left _ (Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) hs)
      · split_ifs <;> simp [hw σ v]
      · split_ifs <;> simp [hw σ v]
    have le : ∀ v, (if v ∈ S then 0 else normSq ((a v).sum - (b v).sum) * W σ v)
        ≤ N ^ 2 * (if v ∈ S then 0 else (if (a v).sum = (b v).sum then 0 else 1 : ℝ) * W σ v) := by
      intro v
      by_cases hv : v ∈ S
      · simp [hv]
      · simp only [hv, if_false]
        by_cases hxy : (a v).sum = (b v).sum
        · simp [hxy]
        · simp only [hxy, if_false, one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hw σ v)
          rw [Complex.normSq_eq_norm_sq]
          have : ‖(a v).sum - (b v).sum‖ ≤ N := (norm_sub_le _ _).trans (add_le_add (xa v hv) (xb v hv))
          exact pow_le_pow_left₀ (norm_nonneg _) this 2
    refine Summable.tsum_le_tsum le (Summable.of_nonneg_of_le (fun v => ?_) le sR) sR
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (normSq_nonneg _) (hw σ v)
  have h3 := mul_le_mul_of_nonneg_left key (sub_nonneg.2 hσ.le)
  have hN2 : 0 < N ^ 2 := by positivity
  rw [div_sub' hN2.ne', div_le_iff₀ hN2]
  nlinarith [h1, h3]

end GeneralLinearForms.Proofs₂.RefinedMultiplicityOne₂
