import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part05

noncomputable section
namespace ProPGrothendieck.SO.P
open Filter Topology Module ProPGrothendieck.SO.C
variable {p : ℕ} [hp : Fact p.Prime] {M : Type} [NormedRing M] [NormedAlgebra ℂ_[p] M] {u v A B : M} {β γ a : ℂ_[p]} {n : ℕ}
variable (p u A) in
def IsLogarithmLimit : Prop := Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (u ^ p ^ k - 1)) atTop (𝓝 A)
theorem IsLogarithmLimit.one (h : IsLogarithmLimit p u A) : Tendsto (fun k : ℕ => u ^ p ^ k) atTop (𝓝 1) := by
  simpa [smul_inv_smul₀ (pow_ne_zero _ (norm_pos_iff.1 (norm_p_padicComplex (p := p)).1))] using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p_padicComplex (p := p)).2.1).smul h).add_const 1
theorem IsLogarithmLimit.pr {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ_[p] Z] (φ : M →L[ℂ_[p]] M →L[ℂ_[p]] Z) (h : IsLogarithmLimit p u A) (k : IsLogarithmLimit p v B) :
    Tendsto (fun j : ℕ => ((p : ℂ_[p]) ^ j)⁻¹ • (φ (u ^ p ^ j) (v ^ p ^ j) - φ 1 1)) atTop (𝓝 (φ A 1 + φ 1 B)) :=
  (((φ.continuous₂.tendsto (A, 1)).comp (Tendsto.prodMk_nhds h k.one)).add (((φ 1).continuous.tendsto B).comp k)).congr fun j => by simp [smul_sub]
theorem IsLogarithmLimit.pow (h : IsLogarithmLimit p u A) (n : ℕ) : IsLogarithmLimit p (u ^ n) (n • A) := n.rec (by simp [IsLogarithmLimit]) fun n q => by
  simpa [IsLogarithmLimit, pow_succ, ((Commute.refl u).pow_left n).mul_pow, add_mul] using q.pr (.mul _ _) h
variable (p u A) in
def IsLogarithmOfPower : Prop := ∃ n ≠ 0, IsLogarithmLimit p (u ^ (n : ℕ)) (n • A)
theorem IsLogarithmOfPower.ll (h : IsLogarithmOfPower p u A) (n0 : n ≠ 0) (k : IsLogarithmLimit p (u ^ n) B) : B = n • A := by
  obtain ⟨m, m0, h⟩ := h
  have := tendsto_nhds_unique (k.pow m) (pow_right_comm u m n ▸ h.pow n)
  rw [smul_comm n, ← Nat.cast_smul_eq_nsmul ℂ_[p], ← Nat.cast_smul_eq_nsmul ℂ_[p] m] at this
  exact smul_right_injective M (Nat.cast_ne_zero.2 m0) this
theorem IsLogarithmOfPower.uq (h : IsLogarithmOfPower p u A) (k : IsLogarithmOfPower p u B) : B = A := k.elim fun n k => smul_right_injective M (Nat.cast_ne_zero (R := ℂ_[p]).2 k.1) (by simpa only [Nat.cast_smul_eq_nsmul] using h.ll k.1 k.2)
theorem IsLogarithmOfPower.two {N : Type} [NormedRing N] [NormedAlgebra ℂ_[p] N] {v B : N} (h : IsLogarithmOfPower p u A) (k : IsLogarithmOfPower p v B) : ∃ n ≠ 0, IsLogarithmLimit p (u ^ (n : ℕ)) ((n : ℂ_[p]) • A) ∧ IsLogarithmLimit p (v ^ n) ((n : ℂ_[p]) • B) := by
  obtain ⟨m, a, h⟩ := h
  obtain ⟨n, b, k⟩ := k
  exact ⟨m * n, mul_ne_zero a b, by simpa only [Nat.cast_smul_eq_nsmul, ← pow_mul, smul_smul, mul_comm n] using And.intro (h.pow n) (k.pow m)⟩
theorem IsLogarithmOfPower.pow (h : IsLogarithmOfPower p u A) (n : ℕ) : IsLogarithmOfPower p (u ^ n) (n • A) := h.imp fun m => And.imp_right fun k => by rw [pow_right_comm, smul_comm]; exact k.pow n
theorem IsLogarithmOfPower.one : IsLogarithmOfPower p (1 : M) 0 := ⟨1, one_ne_zero, by simp [IsLogarithmLimit]⟩
theorem IsLogarithmOfPower.ne (h : IsLogarithmOfPower p β a) : β ≠ 0 := fun o => h.elim fun n k => zero_ne_one (tendsto_nhds_unique tendsto_const_nhds (k.2.one.congr fun j => by simp [o, k.1, hp.1.ne_zero]))
theorem IsLogarithmOfPower.zp (h : IsLogarithmOfPower p β a) (z : ℤ) : IsLogarithmOfPower p (β ^ z) (z * a) := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · simpa using h.pow n
  have b := h.ne
  refine (h.pow n).imp fun m => And.imp_right fun k => ?_
  refine (((k.one.inv₀ one_ne_zero).neg.mul k).congr fun j => ?_).trans_eq (congrArg _ (by simp))
  simp only [zpow_neg, zpow_natCast, inv_pow, smul_eq_mul]; field_simp; ring
theorem IsLogarithmOfPower.inj (h : IsLogarithmOfPower p β a) (k : IsLogarithmOfPower p γ a) : ∃ n ≠ 0, β ^ (n : ℕ) = γ ^ n := by
  obtain ⟨n, n0, b, c⟩ := h.two (k.zp (-1))
  have d : IsLogarithmLimit p ((β / γ) ^ n) 0 := by simpa [IsLogarithmLimit, div_eq_mul_inv, mul_pow] using b.pr (.mul _ _) c
  obtain ⟨j, e⟩ := ((d.one.sub_const 1).norm.eventually_lt_const (lt_of_eq_of_lt (by simp) (norm_p_padicComplex (p := p)).1)).exists
  refine ⟨n * p ^ j, mul_ne_zero n0 (pow_ne_zero _ hp.1.ne_zero), (div_eq_one_iff_eq (pow_ne_zero _ k.ne)).1 ?_⟩
  rw [← div_pow, pow_mul, ← sub_eq_zero, ← norm_eq_zero]
  exact (tendsto_nhds_unique tendsto_const_nhds ((d.pow (p ^ j)).norm.congr fun i => by rw [norm_smul, norm_pow_pPow_sub_one e, norm_inv, norm_pow, inv_mul_cancel_left₀ (pow_ne_zero _ norm_p_padicComplex.1.ne')])).trans (by simp)
def ChosenLogarithm (β : ℂ_[p]) : ℂ_[p] := Classical.epsilon (IsLogarithmOfPower p β)
theorem logarithm_eq_mul_iff_weight {q : ℤ_[p]ˣ} {e} (h : IsLogarithmOfPower p β a) (k : IsLogarithmOfPower p (zC p q) e) (w : ℚ) : a = w * e ↔ HasRationalWeight q β w := by
  have d : (w.den : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 w.den_nz
  rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff d]
  refine ⟨fun o => ((h.pow w.den).inj (by rw [nsmul_eq_mul', o]; exact k.zp _)).imp fun n => And.imp_right fun y => by rw [pow_mul', y, mul_comm, zpow_mul, zpow_natCast], fun ⟨n, n0, o⟩ => mul_left_cancel₀ (Nat.cast_ne_zero.2 n0) ?_⟩
  have := (k.zp _).uq (o ▸ h.pow (n * w.den))
  rw [nsmul_eq_mul] at this
  push_cast at this
  linear_combination this
theorem isLogarithmOfPower_eigenvalue_bilinear {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ_[p] Z] [FiniteDimensional ℂ_[p] Z] (φ : M →L[ℂ_[p]] M →L[ℂ_[p]] Z) (h : IsLogarithmOfPower p u A) (k : IsLogarithmOfPower p v B) (e : ∀ m : ℕ, φ (u ^ m) (v ^ m) = γ ^ m • φ 1 1) :
    (φ 1 1 ≠ 0 → IsLogarithmOfPower p γ (ChosenLogarithm γ)) ∧ φ A 1 + φ 1 B = ChosenLogarithm γ • φ 1 1 := by
  obtain ⟨n, n0, b, c⟩ := h.two k
  have t := (b.pr φ c).congr (f₂ := fun j => (((p : ℂ_[p]) ^ j)⁻¹ • ((γ ^ n) ^ p ^ j - 1)) • φ 1 1) fun j => by rw [← pow_mul, ← pow_mul, e, pow_mul, smul_assoc, sub_smul, one_smul]
  have n1 := Nat.cast_ne_zero (R := ℂ_[p]).2 n0
  rw [map_smul, map_smul, smul_apply, ← smul_add] at t
  rcases eq_or_ne (φ 1 1) 0 with o | o
  · exact ⟨(· o |>.elim), smul_right_injective Z n1 (by simpa [o, eq_comm, -smul_add] using t)⟩
  obtain ⟨f, w⟩ := Module.Projective.exists_dual_eq_one ℂ_[p] o
  have l : IsLogarithmLimit p (γ ^ n) (n • f (φ A 1 + φ 1 B)) := by simpa only [Function.comp_def, map_smul, w, smul_eq_mul, mul_one, IsLogarithmLimit, nsmul_eq_mul] using (f.continuous_of_finiteDimensional.tendsto _).comp t
  have s : IsLogarithmOfPower p γ (ChosenLogarithm γ) := Classical.epsilon_spec ⟨_, n, n0, l⟩
  exact ⟨fun _ => s, smul_right_injective Z n1 ((tendsto_nhds_unique t (Tendsto.smul_const l _)).trans (by rw [s.ll n0 l, nsmul_eq_mul, mul_smul]))⟩
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ_[p] W] [FiniteDimensional ℂ_[p] W] {K L : W →L[ℂ_[p]] W} (h : IsLogarithmOfPower p K L) {x : W}
include h
theorem isLogarithmOfPower_generalized_eigenvalue {m : ℕ} (x0 : x ≠ 0) (e : ((K - β • 1) ^ m) x = 0) : IsLogarithmOfPower p β (ChosenLogarithm β) ∧ ((L - ChosenLogarithm β • 1) ^ m) x = 0 := by
  obtain ⟨j, y, z⟩ := exists_pow_apply_ne_zero_mem_ker (A := (K - β • 1).toLinearMap) (m := m) (by rwa [← ContinuousLinearMap.toLinearMap_pow]) x0
  generalize (_ ^ j : End ℂ_[p] W) x = w at y z
  have s := (isLogarithmOfPower_eigenvalue_bilinear (γ := β) ((ContinuousLinearMap.compL _ _ _ _ (ContinuousLinearMap.apply ℂ_[p] W w)).comp (.mul _ _)) h .one fun m => by
    simpa [End.pow_apply] using End.HasEigenvector.pow_apply (f := K.toLinearMap) ⟨End.mem_eigenspace_iff.2 (sub_eq_zero.1 z), y⟩ m).1 (by simpa)
  obtain ⟨n, n0, b, c⟩ := h.two s
  refine ⟨s, (smul_eq_zero_iff_right (pow_ne_zero m (Nat.cast_ne_zero (R := ℂ_[p]).2 n0))).1 (Eq.trans ?_ (tendsto_nhds_unique (((ContinuousLinearMap.apply ℂ_[p] W x).continuous.tendsto _).comp ((b.sub (Tendsto.smul_const c 1)).pow m)) (tendsto_const_nhds.congr fun j => ?_)))⟩
  · rw [smul_assoc, ← smul_sub, smul_pow]; rfl
  have g : Commute K (β • 1) := (Commute.one_right K).smul_right β
  rw [Function.comp, smul_assoc, ← smul_sub, sub_smul, one_smul, sub_sub_sub_cancel_right, ← pow_mul, ← pow_mul, ← one_pow (n * p ^ j) (M := W →L[ℂ_[p]] W), ← smul_pow, ← g.geom_sum₂_mul, smul_pow,
    (show Commute _ (K - β • 1) from (g.geom_sum₂_mul _).trans (g.mul_geom_sum₂ _).symm).mul_pow]
  simp [e]
theorem apply_eq_smul_of_isSemisimple (s : End.IsSemisimple L.toLinearMap) {m : ℕ} (e : ((K - β • 1) ^ m) x = 0) : K x = β • x := by
  refine sub_eq_zero.1 (by_contra fun o => ?_)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = K - β • 1 := ⟨_, rfl⟩
  obtain ⟨j, y, z⟩ := exists_pow_apply_ne_zero_mem_ker (A := ν.toLinearMap) (m := m) (u := ν x) (by rw [← ContinuousLinearMap.toLinearMap_pow]; exact (DFunLike.congr_fun (Commute.pow_self ν m).eq x).trans (by simp [hν, e])) (hν ▸ o)
  rw [← ContinuousLinearMap.toLinearMap_pow, show (ν ^ j).toLinearMap (ν x) = ν ((ν ^ j) x) from DFunLike.congr_fun (Commute.pow_self ν j).eq x] at y z
  generalize (ν ^ j) x = w at y z
  obtain ⟨l, g⟩ := isLogarithmOfPower_generalized_eigenvalue h (β := β) (m := 2) (x := w) (fun i => y (by simp [i])) (by rw [← hν, sq]; exact z)
  replace g : L w = ChosenLogarithm β • w := End.mem_eigenspace_iff.1 (s.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace _ ▸ (End.mem_maxGenEigenspace _ _ _).2 ⟨2, by simpa [sq] using g⟩)
  have k : ∀ v, K v = ν v + β • v := fun v => by simp [hν]
  have f : ∀ i : ℕ, β • (K ^ i) w = β ^ i • (β • w + (i : ℂ_[p]) • ν w) := fun i => i.rec (by simp) fun i q => by
    rw [pow_succ', ContinuousLinearMap.mul_apply, ← map_smul, q, map_smul, map_add, map_smul, map_smul, k, k (ν w), show ν (ν w) = 0 from z, Nat.succ_eq_add_one]; push_cast; module
  obtain ⟨n, n0, b, c⟩ := h.two l
  have := tendsto_nhds_unique ((((ContinuousLinearMap.apply ℂ_[p] W w).continuous.tendsto _).comp b).const_smul β) (((Tendsto.smul_const c (β • w)).add (c.one.smul_const ((n : ℂ_[p]) • ν w))).congr fun j => by
    have := pow_ne_zero j (norm_pos_iff.1 (norm_p_padicComplex (p := p)).1)
    simp only [Function.comp, ContinuousLinearMap.apply_apply, smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, smul_comm β, smul_sub β, ← pow_mul, f, smul_eq_mul]
    push_cast; match_scalars <;> field_simp)
  simp only [ContinuousLinearMap.apply_apply, smul_apply, g, smul_comm β, smul_assoc, one_smul, left_eq_add, smul_eq_zero, Nat.cast_eq_zero] at this
  exact this.elim n0 y
end ProPGrothendieck.SO.P
