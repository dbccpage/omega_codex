import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.FourierCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.WhittakerRays (act)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ}
namespace Line


theorem lastRow_eq_of_index_succ_eq {R : Type} [CommRing R] (g : GL (Fin m) R) (i : Fin m) (hi : i.val + 1 = m) : lastRow₄ g = g.val i :=
  (Finset.sum_eq_single (s := Finset.univ) (f := fun a : Fin m => if a.val + 1 = m then (g.val a : Fin m → R) else 0) i (fun a _ e => ite_eq_right fun c => e (Fin.ext (by omega))) (by simp)).trans (ite_eq_left hi)

theorem co_congr {φ φ' : G k m → ℂ} {g : G k m} (c : k) (h : ∀ y, IsUnipotentTrivialColumns₂ (n + 1) y → φ (y * g) = φ' (y * g)) : co c n φ g = co c n φ' g := by
  have N := reductionTheory_matrix_holds (Ad k) m
  have (j : ℕ) (hj : j ≤ m - 1 - n) : ∀ y, IsUnipotentTrivialColumns₂ (n + 1) y → coF c φ j (y * g) = coF c φ' j (y * g) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      intro y hy
      simp only [coF, step, ← mul_assoc]
      exact congrArg avg (funext fun x => by rw [ih (by omega) _ ((N.zs _).2.1 _ _ (PoincareSeriesCoefficients.partialUnipotent_anti (by omega) (N.col _ x 0).1) hy)])
  simpa only [one_mul, co] using this _ le_rfl 1 (N.zs _).1

theorem memScalarMulPartialMirabolic_of_lastRow {γ : GL (Fin m) k} (hm : 0 < m) (h : ∀ b : Fin m, b.val + 1 < m → lastRow₄ γ b = 0) : MemScalarMulPartialMirabolic (m - 1) γ := by
  let i : Fin m := ⟨m - 1, by omega⟩
  have hi : i.val + 1 = m := by simp [i]; omega
  rw [lastRow_eq_of_index_succ_eq γ i hi] at h
  have z (b) (e : b ≠ i) : γ.val i b = 0 := h b (by have := b.2; have := mt Fin.ext e; omega)
  have e : γ.val i i * γ.inv i i = 1 := by
    have := congrFun (congrFun γ.val_inv i) i
    rwa [mul_apply, Finset.sum_eq_single i (fun b _ e => by rw [z b e, zero_mul]) (by simp), one_apply_eq] at this
  refine ⟨(Units.mk0 _ (left_ne_zero_of_mul_eq_one e))⁻¹, fun a b ha _ => ?_⟩
  obtain rfl : a = i := Fin.ext (by have := a.2; omega)
  split_ifs with c
  · subst c; simp [Base.scalarMatrix_val₃, left_ne_zero_of_mul_eq_one e]
  · simp [Base.scalarMatrix_val₃, z b (Ne.symm c)]

theorem key (H : St_ht k) (h : n + 1 < m) {u : Pl k} {τ : u.adicCompletion k} {Δ r : ℝ} (hr : r ≤ 1) (hΔ : Δ * ‖τ‖ < r) {g : G k (n + 1)} (hg : Thick g r)
    {y w : G k m} (hy : IsUnipotentTrivialColumns₂ (n + 1) y) {γ} (hw : w = rat γ * (y * up h.le g))
    (h1 : ht (lastRow₄ w) ≤ Δ) (h2 : ∀ b : Fin m, b.val + 1 < m → ‖lastRow₄ (gv u w) b‖ ≤ ‖τ‖ * ‖lastRow₄ (gv u w)‖) : MemScalarMulPartialMirabolic (m - 1) γ := by
  have N := reductionTheory_matrix_holds (Ad k) m
  refine memScalarMulPartialMirabolic_of_lastRow (by omega) fun b hb => by_contra fun h0 => ?_
  have sub (a) (x : Fin a → Ad k) (hx : Prim x) (e : ∀ i, ∃ b : Fin m, b.val + 1 < m ∧ x i = lastRow₄ w b) : ht x < r := by
    rw [gv, ((N.map _ (pv u)).2.2.2 w).1] at h2
    have := H.mono a m x (lastRow₄ w) 1 {u} (fun _ => ‖τ‖) hx ((H.prim m w).2 (by omega)) zero_le_one (fun _ => norm_nonneg _) (fun v => ?_) fun v => ?_
    · simp only [one_pow, Finset.prod_singleton, one_mul] at this
      exact (this.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))).trans_lt (by rwa [mul_comm])
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      obtain ⟨b, -, e⟩ := e i
      rw [one_mul, e]; exact norm_le_pi_norm (fun i => (lastRow₄ w i).1 v) b
    · refine (pi_norm_le_iff_of_nonneg (by split_ifs <;> positivity)).2 fun i => ?_
      obtain ⟨b, hb, e⟩ := e i
      rw [e]
      split_ifs with c
      · obtain rfl := Finset.mem_singleton.1 c
        exact h2 b hb
      · rw [one_mul]; exact norm_le_pi_norm (fun i => pv v (lastRow₄ w i)) b
  have e : lastRow₄ w = (ra (lastRow₄ γ) ᵥ* y.val) ᵥ* (up h.le g).val := by
    rw [hw, N.lrow, rat, (((reductionTheory_matrix_holds k m).map _ (algebraMap k (Ad k))).2.2.2 γ).1, Units.val_mul, vecMul_vecMul]; rfl
  have U := (N.up _ h.le g).2.2.2.2
  obtain ⟨j, hj, mn⟩ := Finset.exists_min_image (Finset.univ.filter fun a => lastRow₄ γ a ≠ 0) id ⟨b, by simpa using h0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hj mn
  have Y (a : Fin m) (ha : a.val < n + 1 ∨ a = j) : (ra (lastRow₄ γ) ᵥ* y.val) a = ra (lastRow₄ γ) a := by
    rw [vecMul, dotProduct, Finset.sum_eq_single a (fun c _ e => ?_) (by simp), hy.1 a a le_rfl, ite_eq_left rfl, mul_one]
    rcases ha with ha | rfl
    · rw [hy.2 c a ha e, mul_zero]
    · by_cases z : lastRow₄ γ c = 0
      · simp [ra, z]
      · rw [hy.1 c a (mn c z), ite_eq_right e, mul_zero]
  by_cases c : j.val < n + 1
  · have z : (fun i => lastRow₄ γ (Fin.castLE h.le i)) ≠ 0 := fun z => hj (congrFun z ⟨j, c⟩)
    refine (hg ⟨_, z⟩).not_gt (sub _ _ ((H.prim _ g).1 _ z).1 fun i => ⟨Fin.castLE h.le i, by have := i.2; simp; omega, ?_⟩)
    rw [e, vecMul, vecMul, dotProduct, dotProduct]
    refine Fintype.sum_of_injective _ (Fin.castLE_injective h.le) _ _ (fun a ha => ?_) fun a => ?_
    · have : ¬ a.val < n + 1 := fun c => ha ⟨⟨a, c⟩, rfl⟩
      rw [U, dite_eq_right (fun c => this c.1), ite_eq_right (fun c => ha ⟨i, c.symm⟩), mul_zero]
    · rw [U, dite_eq_left ⟨a.2, i.2⟩, Y _ (.inl a.2)]; rfl
  · have S := (H.smul (Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 _ hj))).1
    have := sub _ _ S.1 fun _ => ⟨j, by have := mn b h0; omega, ?_⟩
    · rw [S.2, (adelic_analysis_logarithm_statement k).rat, Real.exp_zero] at this
      exact hr.not_gt this
    · rw [e, vecMul, dotProduct, Finset.sum_eq_single j (fun a _ z => by rw [U, dite_eq_right (fun d => c d.2), ite_eq_right z, mul_zero]) (by simp),
        U, dite_eq_right (fun d => c d.2), ite_eq_left rfl, mul_one, Y j (.inr rfl)]; rfl

end Line
theorem s_line (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (H : St_ht k) : St_line k := by
  intro n m h u τ Δ r Ω A p hp D hA hr hΔ g hg
  rw [← PoincareSeriesCoefficients.co_ser D hp (by omega)]
  refine Line.co_congr 1 fun y hy => finsum_congr fun c => ?_
  by_cases z : A (rat c.out * (y * up h.le g)) = 0
  · simp [z]
  · rw [ite_eq_left PoincareSeriesCoefficients.memScalarMulPartialMirabolic_top, ite_eq_left (Line.key H h hr hΔ hg hy rfl (hA _ z).1 (hA _ z).2)]

end GeneralLinearForms.Steinberg
