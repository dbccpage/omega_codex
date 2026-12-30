import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Descent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.BinomialBounds
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.MatrixNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.FixedRing

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem h1_sub {A : Type*} [SeminormedAddGroup A] [IsUltrametricDist A] (a b : A) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)
section
variable {p : ℕ} [Fact p.Prime] {G A : Type} [Group G] [NormedCommRing A] [MulSemiringAction G A] [NormedAlgebra ℚ_[p] A]
  {κ : G → ℤ_[p]} {χ k H 𝒩} (h : TateSenConditions p (⊤ : Subring A) κ χ k 0 H 𝒩) {u : G → A} (hu : ∀ s t, u (s * t) = u s + s • u t)
include hu in
theorem h1_one : u 1 = 0 := by simpa using hu 1 1
include h hu
theorem h1_lin (hc : IsContinuousAtOne 𝒩 u) (hH : ∀ s ∈ H, u s = 0) {t : G} (t1 : κ t = p ^ k) (t2 : χ t = 1) (f : t • u t = u t) (s : G) :
    u s = (κ s : ℚ_[p]) • ((p : ℚ_[p]) ^ k)⁻¹ • u t := by
  have p0 : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have pw : ∀ i : ℕ, u (t ^ i) = (i : ℚ_[p]) • u t := fun i => by
    induction i with
    | zero => simp [h1_one hu]
    | succ i ih => rw [pow_succ', hu, ih, act_smul h.iso, f, Nat.cast_succ, add_smul, one_smul, add_comm]
  have k1 := (h.ker 1).1 (one_mem _)
  set β := ((p : ℚ_[p]) ^ k)⁻¹ • u t
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  have e0 : 0 < ε / (1 + ‖β‖) := by positivity
  obtain ⟨N, hN, b⟩ := hc _ e0
  obtain ⟨i, j, a, ha, n, hn, e, -, -, b1, -⟩ := (dn_holds₂ p G A _ κ χ k 0 H 𝒩 h).2.2.2 t 1 s t1 t2 k1.1 (by simp) N hN _ e0
  have : u s - (κ s : ℚ_[p]) • β = (t ^ i * a) • u n - ((κ s - i * p ^ k : ℤ_[p]) : ℚ_[p]) • β := by
    conv_lhs => rw [show u s = u (t ^ i * a * n) by rw [e]; simp, hu, hu, hH a ha, pw]
    push_cast
    rw [sub_smul, mul_smul (i : ℚ_[p]), smul_inv_smul₀ p0, smul_zero]; abel
  rw [this]
  have b2 : ‖(t ^ i * a) • u n‖ ≤ ε / (1 + ‖β‖) := by rw [h.iso]; simpa [h1_one hu] using b n hn
  refine (norm_sub_le _ _).trans ((add_le_add b2 ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (show ‖((κ s - i * p ^ k : ℤ_[p]) : ℚ_[p])‖ ≤ _ from b1) (norm_nonneg _)))).trans (le_of_eq ?_))
  field_simp; ring
theorem h1_desc [IsUltrametricDist A] [CompleteSpace A] (hc : IsContinuousAtOne 𝒩 u) {δ : ℝ} (b : ∀ s, ‖u s‖ ≤ δ) : ∃ a, ‖a‖ ≤ p ^ 2 * δ ∧ ∀ s ∈ H, u s = s • a - a := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have d0 : 0 ≤ δ := (norm_nonneg _).trans (b 1)
  obtain ⟨l, l0, hl⟩ := NormedField.exists_norm_lt ℚ_[p] (r := (p ^ 2 * δ + 1)⁻¹) (by positivity)
  have sm : (p : ℝ) ^ 2 * (‖l‖ * δ) < 1 := by
    rw [lt_inv_comm₀ l0 (by positivity), ← one_div, lt_div_iff₀ l0] at hl; nlinarith
  let U : G → Mx (Fin 2) A := fun s => (!![1, l • u s; 0, 1] : Matrix (Fin 2) (Fin 2) A)
  have m := Mx.ts (n := Fin 2) h
  obtain ⟨d, nd, hd⟩ := ds_holds₂ G (Mx (Fin 2) A) m.one m.iso H 𝒩 (p ^ 2) (‖l‖ * δ) U h.bas m.con (fun N hN => (m.tr N hN).imp fun x hx => hx.2) (one_le_pow₀ p1.le) sm
    (fun s t => by
      show (!![1, l • u (s * t); 0, 1] : Matrix (Fin 2) (Fin 2) A) = !![1, l • u s; 0, 1] * (!![1, l • u t; 0, 1] : Matrix (Fin 2) (Fin 2) A).map (s • ·)
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hu, act_smul h.iso, add_comm])
    (Mx.cn h.bas fun i j ε hε => by
      obtain ⟨N, hN, q⟩ := hc (ε / ‖l‖) (by positivity)
      refine ⟨N, hN, fun s hs => ?_⟩
      have := q s hs
      rw [le_div_iff₀' l0] at this
      fin_cases i <;> fin_cases j <;> simp [U, hε.le, ← smul_sub, norm_smul, this])
    fun s => (Mx.le_iff _ (by positivity)).2 fun i j => by
      show ‖((!![1, l • u s; 0, 1] : Matrix (Fin 2) (Fin 2) A) - 1) i j‖ ≤ _
      have := mul_le_mul_of_nonneg_left (b s) l0.le
      fin_cases i <;> fin_cases j <;> simp [norm_smul, this] <;> positivity
  have n1 : ‖d 0 1‖ ≤ p ^ 2 * (‖l‖ * δ) := by
    have := (Mx.ent _ 0 1).trans nd
    rwa [show (d - 1) 0 1 = d 0 1 from (Matrix.sub_apply d 1 0 1).trans (by simp)] at this
  have n2 : ‖1 - d 1 1‖ < 1 := by
    have := ((Mx.ent _ 1 1).trans nd).trans_lt sm
    rwa [show (d - 1) 1 1 = d 1 1 - 1 from (Matrix.sub_apply d 1 1 1).trans (by simp), norm_sub_rev] at this
  obtain ⟨v, hv⟩ : ∃ v, d 1 1 * v = 1 := IsUnit.exists_right_inv (by simpa using (Units.oneSub _ n2).isUnit)
  have nv : ‖v‖ ≤ 1 := by
    by_contra q
    have e : v = 1 + (1 - d 1 1) * v := by rw [sub_mul, hv]; ring
    have := (congrArg norm e).le.trans (IsUltrametricDist.norm_add_le_max _ _)
    have := norm_mul_le (1 - d 1 1) v
    have := h.one
    rcases le_max_iff.1 ‹_ ≤ max _ _› with r | r <;> nlinarith
  refine ⟨-(l⁻¹ • (d 0 1 * v)), ?_, fun s hs => ?_⟩
  · rw [norm_neg, norm_smul, norm_inv, inv_mul_le_iff₀ l0]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) nv).trans (n1.trans_eq (by ring)))
  have q : (!![1, l • u s; 0, 1] : Matrix (Fin 2) (Fin 2) A) * Matrix.of (fun i j => s • d i j) = d := hd s hs
  have q1 : s • d 1 1 = d 1 1 := by simpa [Matrix.mul_apply] using congrFun (congrFun q 1) 1
  have q0 : s • d 0 1 + l • (u s * d 1 1) = d 0 1 := by simpa [Matrix.mul_apply, q1] using congrFun (congrFun q 0) 1
  have q2 : s • v = v := by
    have := congrArg (s • ·) hv
    simp only [smul_mul', q1, smul_one] at this
    rw [← one_mul (s • v), ← hv, mul_right_comm, this, one_mul]
  rw [smul_neg, act_smul h.iso, smul_mul', q2, neg_sub_neg, ← smul_sub, ← sub_mul, eq_inv_smul_iff₀ (norm_pos_iff.1 l0), sub_eq_of_eq_add' q0.symm, smul_mul_assoc, mul_assoc, hv, mul_one]
end
theorem h1_holds : H1 := by
  intro p _ G A _ _ _ _ _ _ κ χ k H 𝒩 hp h
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have p0 : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨nH, ⟨t, t1, t2⟩, -⟩ := dn_holds₂ p G A _ κ χ k 0 H 𝒩 h
  have sl := h.s1 t t1 t2
  have db : ∀ (a : A) (s t : G), (s * t) • a - a = s • a - a + s • (t • a - a) := fun a s t => by rw [mul_smul, smul_sub]; abel
  have cb : ∀ {u : G → A}, IsContinuousAtOne 𝒩 u → ∀ a, IsContinuousAtOne 𝒩 fun s => u s - (s • a - a) := fun hc a ε hε => by
    obtain ⟨N, hN, b⟩ := hc ε hε
    obtain ⟨N', hN', b'⟩ := h.con a ε hε
    obtain ⟨K, hK, le⟩ := h.bas.2.2 N hN N' hN'
    refine ⟨K, hK, fun s hs => ?_⟩
    rw [sub_sub_sub_comm, sub_sub_sub_cancel_right]
    exact (h1_sub _ _).trans (max_le (b s (le hs).1) (b' s (le hs).2))
  refine ⟨fun a β q => ?_, fun u δ hu hc b => ?_⟩
  · have := sl.2 a ⟨trivial, fun s hs => by simpa [((h.ker s).1 hs).1, sub_eq_zero] using (q s).2⟩ (by rw [(q t).2, act_smul h.iso, (q t).1])
    have e := (q t).2
    rw [this, sub_self, t1] at e
    simpa [p0] using congrArg (((p : ℚ_[p]) ^ k)⁻¹ • ·) e.symm
  have d0 : 0 ≤ δ := (norm_nonneg _).trans (b 1)
  obtain ⟨a, na, ha⟩ := h1_desc h hu hc b
  have co : ∀ (a : A) s t, u (s * t) - ((s * t) • a - a) = u s - (s • a - a) + s • (u t - (t • a - a)) := fun a s t => by rw [hu, db, smul_sub s (u t)]; abel
  have mo : ∀ {i j : ℕ}, i ≤ j → (p : ℝ) ^ i * δ ≤ p ^ j * δ := fun l => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p1.le l) d0
  obtain ⟨x, hx, y, hy, fx, e, nx, ny⟩ := sl.1 (u t - (t • a - a)) ⟨trivial, fun s hs => by
    have := co a s t
    rw [show s * t = t * (t⁻¹ * s * t) by group, co, ← ha s hs, ← ha (t⁻¹ * s * t) (by simpa using nH.conj_mem s hs t⁻¹)] at this
    simpa using this.symm⟩ (p ^ 2 * δ) ((h1_sub _ _).trans (max_le ((b t).trans (by simpa using mo (Nat.zero_le 2)))
      ((h1_sub _ _).trans (by rw [h.iso, max_self]; exact na))))
  have e' : u t - (t • (a + y) - (a + y)) = x := by rw [smul_add, add_sub_add_comm, ← sub_sub, e]; abel
  rw [nb, ← mul_assoc, ← pow_add] at nx ny
  refine ⟨a + y, ((p : ℚ_[p]) ^ k)⁻¹ • x, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (na.trans (mo (by omega))) (ny.trans (mo (by omega)))), ?_, fun s => ⟨?_, ?_⟩⟩
  · rw [norm_smul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (nx.trans (mo (by omega))) (by positivity)
  · have := h1_lin h (u := fun s => s • x - x) (db x) (fun ε hε => by simpa using h.con x ε hε) (fun s hs => sub_eq_zero.2 (hx.2 s hs)) t1 t2 (by simp [fx]) s
    rw [act_smul h.iso, show s • x = x by simpa [fx, sub_eq_zero] using this]
  · have := h1_lin h (u := fun s => u s - (s • (a + y) - (a + y))) (co _) (cb hc _) (fun s hs => by rw [smul_add, hy.2 s hs, ha s hs]; abel) t1 t2 (by rw [e', fx]) s
    rw [e'] at this
    exact sub_eq_iff_eq_add'.1 this
theorem lp_h1 : W0 → H1 := fun _ => h1_holds
end ProPGrothendieck.PadicSimpsonCocycles
