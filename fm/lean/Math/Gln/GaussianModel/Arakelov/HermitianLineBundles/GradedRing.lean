import Gln.GaussianModel.Arakelov.HermitianLineBundles.Basic
import Gln.GaussianModel.Arakelov.HermitianLineBundles.StrictInclusions.HomogeneousLifting
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

noncomputable section
namespace Arakelov.Locus
open MvPolynomial hiding funext
open Filter Finset Real Analysis
variable {σ ι A κ : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℂ A] {Y : Locus σ ι A} {D : MetrisedLineBundle σ ι} {a : ι → ℚ} {f : A} {e ε : ℝ}

theorem reduce_part {p} (h : Y.reduce p = 0) (g) : Y.reduce (part Y.block g p) = 0 :=
  Y.reduce_eq_zero.2 fun _ m => eval_part_eq_zero (fun _ n => Y.reduce_eq_zero.1 h _ (Y.smul_mem m n)) g

theorem eq_zero_of_ev (h : f ∈ Y.deg a) (z : ∀ v, Y.ev v f = 0) : f = 0 := by
  obtain ⟨p, h, rfl⟩ := h
  obtain rfl | n := eq_or_ne p 0
  · simp
  obtain ⟨α, n⟩ := ne_zero_iff.1 n
  rw [← h n, funext (weight_apply _ α)] at h
  exact Y.reduce_eq_zero.2 fun v m => (exists_sphere m).elim fun w e => by rw [e, eval_mul h]; simpa using .inr (by simpa using z w)

theorem aeval_mem {G : Type} [AddCommMonoid G] {w : κ → G} (φ : G →+ ι → ℚ) {y : κ → A} (mem : ∀ k, y k ∈ Y.deg (φ (w k))) {p : MvPolynomial κ ℂ} {g}
    (h : p.IsWeightedHomogeneous w g) : aeval y p ∈ Y.deg (φ g) := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ a b => simpa using add_mem a b
  | monomial α c e =>
    rw [aeval_monomial, ← Algebra.smul_def, ← e, Finsupp.weight_apply, map_finsuppSum]
    exact Submodule.smul_mem _ _ (SetLike.prod_mem_graded _ _ _ fun k _ => by simpa only [map_nsmul] using SetLike.pow_mem_graded _ (mem k))

theorem deg_le {M : Submodule ℂ A} (h : ∀ α : σ →₀ ℕ, (∀ i, (∑ s with Y.block s = i, α s : ℕ) = a i) → Y.reduce (monomial α 1) ∈ M) : Y.deg a ≤ M := by
  rintro _ ⟨p, k : IsWeightedHomogeneous .., rfl⟩
  induction k using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ a b => simpa using add_mem a b
  | monomial α c e => simpa [← map_smul, smul_monomial] using M.smul_mem c (h α fun i => by rw [← e, weight_apply])

theorem monomial_mem {α : σ →₀ ℕ} (h : ∀ i, (∑ s with Y.block s = i, α s : ℕ) = a i) : monomial α 1 ∈ Y.forms a :=
  isWeightedHomogeneous_monomial _ _ _ (funext fun i => by rw [weight_apply, h])

variable (Y) in
theorem deg_add_le (m n : ι → ℕ) : Y.deg (fun i => m i + n i) ≤ Y.deg (m ·) * Y.deg (n ·) := deg_le fun α h => by
  have h i : ∑ s with Y.block s = i, α s = m i + n i := mod_cast h i
  choose β le e using fun i => (α.filter (Y.block · = i)).exists_le_degree_eq (m i) (by simp [Finsupp.degree_eq_sum, Finsupp.filter_apply, ← sum_filter, h])
  let γ := Finsupp.equivFunOnFinite.symm fun s => β (Y.block s) s
  have k i : ∑ s with Y.block s = i, γ s = m i := by
    rw [← e, Finsupp.degree_eq_sum, sum_filter]
    exact sum_congr rfl fun s _ => by have := le i s; split_ifs <;> simp_all [γ]
  obtain ⟨δ, e⟩ := exists_add_of_le (a := γ) (b := α) fun s => by simpa [γ] using le (Y.block s) s
  rw [e, ← one_mul (1 : ℂ), ← monomial_mul_monomial, map_mul]
  exact Submodule.mul_mem_mul ⟨_, monomial_mem fun i => by rw [k], rfl⟩ ⟨_, monomial_mem fun i => congrArg _ (by simpa [e, sum_add_distrib, k] using h i), rfl⟩

variable (Y) in
theorem deg_fg (a) : (Y.deg a).FG := .of_le (Submodule.fg_span ((Finsupp.finite_of_degree_le (∑ i, ⌊a i⌋₊)).image (Y.reduce <| monomial · 1))) <|
  deg_le fun α h => Submodule.subset_span ⟨α, by simp only [← h, Nat.floor_natCast, sum_fiberwise]; exact α.degree_eq_sum.le, rfl⟩

theorem exists_span [Fintype κ] {u : κ → A} {a : κ → ι → ℚ} (mem : ∀ k, u k ∈ Y.deg (a k)) (h : ∀ v, ∃ k, Y.ev v (u k) ≠ 0) :
    ∃ K : ℕ, ∀ g : ι → ℚ, (∀ i, K < g i) → ∀ M : Submodule ℂ A, (∀ k, ∀ c ∈ Y.deg (g - a k), u k * c ∈ M) → Y.deg g ≤ M := by
  choose p hom e using mem
  refine (exists_monomial_mem Y.block (J := .span (.range p) ⊔ RingHom.ker Y.reduce) fun v z => ?_).imp fun K hK g l M mem => deg_le fun α k => ?_
  · by_contra! n
    have m := Y.mem_points.2 ⟨n, fun f k => z f (Ideal.mem_sup_right k)⟩
    obtain ⟨w, hw⟩ := exists_sphere m
    obtain ⟨k, h⟩ := h w
    rw [← e, AlgHom.toLinearMap_apply, ev_reduce] at h
    obtain ⟨α, c⟩ := (ne_zero_iff (p := p k)).1 (by rintro e; simp [e] at h)
    have d := hom k
    rw [← hom k c, funext (weight_apply _ α)] at d
    have := z _ (Ideal.mem_sup_left (Ideal.subset_span ⟨k, rfl⟩))
    rw [hw, eval_mul d] at this
    simp [h, prod_eq_zero_iff, (sqrt_pos.2 (square_pos.2 (n _))).ne'] at this
  obtain ⟨_, m, z, zero, sum⟩ := Submodule.mem_sup.1 (hK α fun i => Nat.cast_lt.1 ((l i).trans_eq (k i).symm))
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  rw [← IsWeightedHomogeneous.weightedHomogeneousComponent_same (monomial_mem k), ← sum, map_add, map_add, reduce_part zero, add_zero, map_sum, map_sum]
  exact sum_mem fun k _ => by
    rw [mul_comm, part_mul (hom k), map_mul]; exact (e k ▸ mem k) _ ⟨_, weightedHomogeneousComponent_mem .., rfl⟩

theorem IsBase.fewer {n} {s : Fin (n + 1) → A} (h : Y.IsBase D e s) (deg : D.1 ≠ 0) {δ : MvPolynomial _ ℂ} (ne : δ ≠ 0) (z : aeval s δ = 0) (p : 0 < ε) :
    ∃ m > 0, ∃ t : Fin n → A, (∀ j, t j ∈ Algebra.adjoin ℂ (.range s)) ∧ Y.IsBase (m • D) ((m : ℕ) * (e + ε)) t := by
  classical
  rw [← sum_homogeneousComponent δ] at ne z
  obtain ⟨k, i, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
  choose q hom e using fun k => aeval_mem (multiplesHom _ D.1) (w := 1) (fun j => by simpa using (h.sec j).mem) (homogeneousComponent_isHomogeneous k δ)
  simp only [AlgHom.toLinearMap_apply] at e
  have z : aeval s (homogeneousComponent k δ) = 0 := by
    have := reduce_part (Y := Y) (p := ∑ k ∈ range (δ.totalDegree + 1), q k) (by simpa [e] using z) (k • D.1)
    simp only [map_sum (part ..), part_of (hom _), multiplesHom_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_left_inj deg, Nat.cast_inj, sum_ite_eq, i] at this
    simpa [e] using this
  obtain ⟨m, ⟨c, one, le⟩, two, pos⟩ := ((exists_fewer ne (homogeneousComponent_isHomogeneous ..) (half_pos p)).and
    ((eventually_le_exp 2 0 (half_pos p)).and (eventually_gt_atTop 0))).exists
  refine ⟨m, pos, fun j => (exp (-(ε / 2 * m)) : ℂ) • (s j.succ ^ m - c j • s 0 ^ m), fun j => by aesop, fun j => ?_, fun v => ?_⟩
  · rw [sub_eq_add_neg]
    exact ((((h.sec _).pow m).add (((h.sec 0).pow m).smul (z := c j) (e := 0) (by simp [one])).neg.cast (by simpa using two)).smul
      (Complex.norm_of_nonneg (exp_nonneg _)).le).cast
  obtain ⟨i, l⟩ := (h.pow m).large v
  have := le (Y.ev v <| s ·) ((comp_aeval_apply ..).symm.trans ((congrArg (Y.ev v) z).trans (map_zero _))) i
  grw [← norm_pow, ← map_pow, ← l, ← div_le_iff₀' (exp_pos _), ← not_lt, pi_norm_lt_iff (by positivity), not_forall] at this
  refine this.imp fun j l => ?_
  rw [map_smul, norm_smul, Complex.norm_of_nonneg (exp_nonneg _)]
  simp only [map_sub, map_smul, map_pow, smul_eq_mul]
  grw [← not_lt.1 l, ← exp_sub, ← exp_add, exp_le_exp]; linarith

theorem IsBase.exists_fin [Finite κ] {ρ : Type} [Fintype ρ] (ψ : MvPolynomial ρ ℂ →ₐ[ℂ] A) {s : κ → A} (h : Y.IsBase D e s) (deg : D.1 ≠ 0) (mem : ∀ k, s k ∈ ψ.range)
    {r} (l : Fintype.card ρ ≤ r) (p : 0 < ε) : ∃ m > 0, ∃ t : Fin r → A, Y.IsBase (m • D) ((m : ℕ) * (e + ε)) t := by
  obtain ⟨n, s, h, mem⟩ : ∃ (n : ℕ) (s : Fin n → A), Y.IsBase D e s ∧ ∀ k, s k ∈ ψ.range := let ⟨n, ⟨i⟩⟩ := Finite.exists_equiv_fin κ
    ⟨n, s ∘ i.symm, ⟨fun _ => h.sec _, fun v => i.symm.surjective.exists.1 (h.large v)⟩, fun _ => mem _⟩
  clear * - h mem deg l p
  induction n using Nat.strong_induction_on generalizing D e ε with | _ n ih =>
  obtain k | k := le_or_gt n r
  · refine ⟨1, one_pos, fun j => if l : j < n then s ⟨j, l⟩ else 0, IsBase.mono (D := D) (e := e) ⟨fun j => ?_, fun v => ?_⟩ (by simp [p.le])⟩
    · split_ifs; exacts [h.sec _, .zero]
    · exact (h.large v).imp' (Fin.castLE k) (by simp)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 k.bot_lt
  choose q hq using mem
  obtain ⟨δ, z, ne⟩ : ∃ δ : MvPolynomial _ ℂ, aeval q δ = 0 ∧ δ ≠ 0 := by
    by_contra! i
    have := (algebraicIndependent_iff.2 i).cardinalMk_le_trdeg
    simp at this; norm_cast at this; omega
  obtain ⟨m, a, t, mem, h⟩ := h.fewer deg ne (by simpa [comp_aeval_apply, -aeval_eq_bind₁, ← funext hq] using congr(ψ $z)) (half_pos p)
  obtain ⟨m', b, u, h⟩ := ih n n.lt_succ_self (ε := m * (ε / 2)) (smul_ne_zero a.ne' deg) (by positivity) t h
    fun j => Algebra.adjoin_le (S := ψ.range) (Set.range_subset_iff.2 fun j => ⟨_, hq j⟩) (mem j)
  exact ⟨m' * m, by positivity, u, h.mono (by push_cast; linarith)⟩

theorem Positive.exists_fin (h : Y.Positive D) (deg : D.1 ≠ 0) {r} (l : Fintype.card σ ≤ r) (p : 0 < ε) : ∃ m > 0, ∃ t : Fin r → A, Y.IsBase (m • D) ((m : ℕ) * ε) t :=
  let ⟨m, a, _, _, _, h⟩ := h.base _ (half_pos p)
  let ⟨n, b, t, h⟩ := h.exists_fin (ε := m * (ε / 2)) Y.reduce (smul_ne_zero a.ne' deg) (fun _ => Y.surjective _) l (by positivity)
  ⟨n * m, by positivity, t, h.mono (by push_cast; linarith)⟩

end Arakelov.Locus
