import Gln.GaussianModel.ArthurParameters.Ramified.Tempered.WeakContainment

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified.Tempered
open Change Filter Topology Polynomial
open scoped InnerProductSpace ComplexConjugate Pointwise
open Classical
variable {Γ A H H' : Type} [Group Γ] [CommGroup A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  [CompleteSpace H'] {π : Γ →* H ≃ₗᵢ[ℂ] H} {ρ : Γ →* H' ≃ₗᵢ[ℂ] H'} {N : Subgroup Γ} {f : H} {δ : H'} {c : Γ →* A}

theorem poly_small (P : ℝ[X]) {r : ℝ} (h : 1 < r) : (fun n : ℕ => P.eval (n : ℝ)) =o[atTop] (r ^ ·) := by
  induction P using Polynomial.induction_on' with
  | add _ _ p q => simpa using p.add q
  | monomial k a => simpa using (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k h).const_mul_left a

theorem le_one_of_poly {P : ℝ[X]} {r a : ℝ} (pos : 0 < a) (h : ∀ n : ℕ, a * r ^ n ≤ P.eval (n : ℝ)) : r ≤ 1 := not_lt.1 fun lt => by
  obtain ⟨n, le⟩ := ((poly_small P lt).def (half_pos pos)).exists
  have p := pow_pos (one_pos.trans lt) n
  rw [Real.norm_of_nonneg p.le] at le
  nlinarith [h n, Real.le_norm_self (P.eval (n : ℝ))]

theorem norm_le_of_poly {B : H →L[ℂ] H} (s : IsSelfAdjoint B) {P : ℝ[X]} (h : ∀ n : ℕ, ‖(B ^ n) f‖ ^ 2 ≤ P.eval (n : ℝ)) : ‖B f‖ ≤ ‖f‖ := by
  obtain rfl | ne := eq_or_ne f 0
  · simp
  have pos := norm_pos_iff.2 ne
  by_contra! lt
  obtain ⟨r, big, e⟩ : ∃ r, 1 < r ∧ ‖B f‖ = r * ‖f‖ := ⟨_, (one_lt_div pos).2 lt, by simp [ne]⟩
  have (n : ℕ) : ‖f‖ * r ^ n ≤ ‖(B ^ n) f‖ ∧ r * ‖(B ^ n) f‖ ≤ ‖B ((B ^ n) f)‖ := by
    induction n with
    | zero => simp [e]
    | succ n ih =>
      rw [pow_succ' B, pow_succ r]; change _ ≤ ‖B ((B ^ n) f)‖ ∧ r * ‖B ((B ^ n) f)‖ ≤ ‖B (B ((B ^ n) f))‖
      generalize (B ^ n) f = y at ih
      have := norm_inner_le_norm (𝕜 := ℂ) y (B (B y))
      rw [show ⟪y, B (B y)⟫_ℂ = ⟪B y, B y⟫_ℂ from (s.isSymmetric ..).symm] at this
      simp at this
      exact ⟨by nlinarith, le_of_mul_le_mul_left (a := ‖y‖) (by nlinarith [norm_nonneg (B y)]) (lt_of_lt_of_le (by positivity) ih.1)⟩
  have := le_one_of_poly (r := r ^ 2) (pow_pos pos 2) fun n => le_trans (by grw [← (this n).1]; exact le_of_eq (by ring)) (h n)
  nlinarith

theorem card_pow_le (T : Finset A) (n : ℕ) : (T ^ n).card ≤ (n + 1) ^ T.card := by
  have : ∀ x ∈ T ^ n, ∃ e : T → ℕ, (∀ t, e t ≤ n) ∧ ∏ t, t.1 ^ e t = x := by
    induction n with
    | zero => exact fun x m => ⟨0, by simpa [eq_comm] using m⟩
    | succ n ih =>
      rw [pow_succ]; intro x m
      obtain ⟨x, p, t, q, rfl⟩ := Finset.mem_mul.1 m
      obtain ⟨e, le, rfl⟩ := ih x p
      exact ⟨fun s => e s + if s = ⟨t, q⟩ then 1 else 0, fun s => by have := le s; dsimp only; split <;> omega, by simp only [pow_add, Finset.prod_mul_distrib]; simp⟩
  exact (Finset.card_le_card_of_surjOn (s := Fintype.piFinset fun _ : T => .Iic n) (fun e => ∏ t, t.1 ^ e t)
    fun x m => by simpa [Pi.le_def] using this x m).trans (by simp)

variable (π) in
def ringRep : MonoidAlgebra ℂ Γ →ₐ[ℂ] H →L[ℂ] H := MonoidAlgebra.lift ℂ _ Γ (op π)

theorem ringRep_apply (a f) : ringRep π a f = ∑ g ∈ a.coeff.support, a.coeff g • π g f := by simp [ringRep, MonoidAlgebra.lift_apply, Finsupp.sum]

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

variable (ρ δ) in
def Grows (φ : Γ → ℂ) : Prop := ∀ S : Set Γ, IsCompact S → ∃ P : ℝ[X], ∀ n : ℕ, ∃ Φ, ‖Φ‖ ≤ P.eval (n : ℝ) ∧ ∀ g ∈ S ^ n, ⟪Φ, ρ g δ⟫_ℂ = φ g

variable (compact : IsCompact (N : Set Γ)) (fix : f ∈ fixed π N) (ker : N ≤ c.ker) (h : Grows ρ δ fun g => if c g = 1 then cf π f g else 0)
include compact fix ker h

theorem exists_poly {a} (le : ∀ n : ℕ, ∀ y ∈ fixed ρ N, ‖ringRep ρ (a ^ n) y‖ ≤ ‖y‖) (d : δ ∈ fixed ρ N) :
    ∃ P : ℝ[X], ∀ n : ℕ, ‖ringRep π (a ^ n) f‖ ^ 2 ≤ P.eval (n : ℝ) := by
  let T := a.coeff.support
  obtain ⟨P, h⟩ := h (N ∪ (T ∪ (↑T)⁻¹)) (compact.union (T.finite_toSet.union T.finite_toSet.inv).isCompact)
  refine ⟨(X + 1) ^ (T.image c).card * (P.comp (X + X + 1) * C ‖δ‖), fun n => ?_⟩
  obtain ⟨Φ, small, eq⟩ := h (n + n + 1)
  have sub (n : ℕ) : (a ^ n).coeff.support ⊆ T ^ n := by
    induction n with
    | zero => exact Finsupp.support_single_subset
    | succ n ih => rw [pow_succ, pow_succ]; exact (MonoidAlgebra.support_coeff_mul_subset ..).trans (Finset.mul_subset_mul_right ih)
  specialize sub n; specialize le n
  generalize a ^ n = x at sub le
  have eq {g g'} (p : g ∈ T ^ n) (q : g' ∈ T ^ n) : ⟪ρ g (proj ρ N Φ), ρ g' δ⟫_ℂ = if c g' = c g then ⟪π g f, π g' f⟫_ℂ else 0 := by
    simp only [inner_rep, rep_mul, inner_proj]
    refine (sub_eq_zero.1 ?_).symm
    simpa only [norm_le_zero_iff, Fintype.sum_unique] using near_proj (π := ρ) (I := N) (ε := 0) (a := fun _ : Unit => Φ) (y := fun _ => ρ (g⁻¹ * g') δ)
      (z := if c g' = c g then ⟪f, π (g⁻¹ * g') f⟫_ℂ else 0) fun k m => by
        rw [Fintype.sum_unique, rep_mul, eq]
        · dsimp only [cf]; rw [← rep_mul k, show ∀ y, ⟪f, π k y⟫_ℂ = ⟪f, y⟫_ℂ by simpa only [fix k m] using (π k).inner_map_map f]
          simp [show c k = 1 from ker m, inv_mul_eq_one, eq_comm (a := c g)]
        rw [pow_succ', pow_add]
        exact Set.mul_mem_mul (.inl m) (Set.mul_mem_mul (Set.pow_subset_pow_left (s := (↑T)⁻¹) (fun _ m => .inr (.inr m)) (by rw [inv_pow, ← Finset.coe_pow]; exact Set.inv_mem_inv.2 p))
          (Set.pow_subset_pow_left (s := T) (fun _ m => .inr (.inl m)) (by rwa [← Finset.coe_pow])))
  let y (t) := ∑ g ∈ x.coeff.support with c g = t, x.coeff g • π g f
  let S := x.coeff.support.image c
  have sum : ∑ t ∈ S, ⟪y t, y t⟫_ℂ = ⟪ringRep ρ x (proj ρ N Φ), ringRep ρ x δ⟫_ℂ := by
    rw [ringRep_apply, sum_inner, ← Finset.sum_fiberwise_of_maps_to (t := S) fun _ => Finset.mem_image_of_mem c]
    refine Finset.sum_congr rfl fun t _ => (sum_inner ..).trans (Finset.sum_congr rfl fun g m => ?_)
    obtain ⟨mem, rfl⟩ := Finset.mem_filter.1 m
    simp only [y, ringRep_apply, inner_sum, inner_smul_left, inner_smul_right]; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun g' m' => by rw [eq (sub mem) (sub m')]; simp
  have bound : ∑ t ∈ S, ‖y t‖ ^ 2 ≤ ‖Φ‖ * ‖δ‖ := by
    simp only [← inner_self_eq_norm_sq (𝕜 := ℂ), ← map_sum, sum]
    grw [re_inner_le_norm, le _ d, le _ (proj_mem ρ N Φ), norm_proj_le]
  have card : S.card ≤ (n + 1) ^ (T.image c).card := (Finset.card_le_card ((Finset.image_subset_image sub).trans (Finset.image_pow ..).le)).trans (card_pow_le ..)
  rw [ringRep_apply, ← Finset.sum_fiberwise_of_maps_to (t := S) fun _ => Finset.mem_image_of_mem c]
  change ‖∑ t ∈ S, y t‖ ^ 2 ≤ _
  grw [norm_sum_le, sq_sum_le_card_mul_sum_sq, bound, card, small]; simp

theorem weak_of_grows (o : IsOpen (N : Set Γ)) (d : δ ∈ fixed ρ N) : Weak ρ (cf π f) := fun Q k ε pos => by
  have := QuotientGroup.discreteTopology o
  have := KatoIdentity.finitary_of_compact N N compact le_rfl o
  obtain ⟨F, e⟩ := (k.image (QuotientGroup.continuous_mk (N := N))).finite_of_discrete.exists_finset_coe
  let S := (fun y (g : F) => cf ρ y g.1.out) '' fixed ρ N
  have scale (y g) {r : ℝ} (p : 0 ≤ r) : cf ρ ((√r : ℂ) • y) g = r * cf ρ y g := by
    simp only [cf, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt p]
  suffices (fun g : F => cf π f g.1.out) ∈ closure (convexHull ℝ S) by
    obtain ⟨_, m, near⟩ := Metric.mem_closure_iff.1 this ε pos
    obtain ⟨J, _, r, z, p, -, mem, rfl⟩ := mem_convexHull_iff_exists_fintype.1 m
    choose y m eq using mem
    refine ⟨J, ‹_›, fun j => (√(r j) : ℂ) • y j, fun g q => ?_⟩
    simp only [scale _ _ (p _)]
    simpa [← eq, cf, KatoIdentity.rep_out fix, KatoIdentity.rep_out (m _), dist_eq_norm] using (dist_pi_le_iff pos.le).1 near.le ⟨g, e.ge ⟨g, q, rfl⟩⟩
  by_contra out
  obtain ⟨ℓ, u, lt, gt⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ) (convex_convexHull ℝ S).closure isClosed_closure out
  replace gt (y m) := gt _ (subset_closure (subset_convexHull ℝ S ⟨y, m, rfl⟩))
  obtain ⟨z, eq⟩ : ∃ z : F → ℂ, ∀ x, ℓ x = ∑ g, x g * z g := ⟨_, ℓ.1.pi_apply_eq_sum_univ⟩
  simp only [eq] at lt gt
  have neg : u < 0 := by simpa [cf] using gt 0 (zero_mem _)
  let T {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Γ →* H ≃ₗᵢ[ℂ] H) :=
    ∑ g, (z g • coset σ N g.1.out + conj (z g) • coset σ N g.1.out⁻¹)
  let m (g : Γ) : MonoidAlgebra ℂ Γ := KatoIdentity.mean N (g : Γ ⧸ N) fun p => .of ℂ Γ p.out
  have key {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Γ →* H ≃ₗᵢ[ℂ] H) : IsSelfAdjoint (T σ) ∧
      (∀ y, ⟪y, T σ y⟫_ℂ = (2 * RCLike.re (∑ g : F, cf σ (proj σ N y) g.1.out * z g) : ℝ)) ∧ ∀ (r : ℂ) (n : ℕ), ∀ y ∈ fixed σ N,
        ringRep σ ((1 - r • ∑ g, (z g • m g.1.out + conj (z g) • m g.1.out⁻¹)) ^ n) y = ((1 - r • T σ) ^ n) y := by
    have adj (g) : star (coset σ N g) = coset σ N g⁻¹ := ((ContinuousLinearMap.eq_adjoint_iff ..).2 (by simp [inner_coset])).symm
    refine ⟨by simp [T, IsSelfAdjoint, adj, add_comm], fun y => ?_, fun r n => ?_⟩
    · have this (g : Γ) : cf σ (proj σ N y) g = ⟪y, coset σ N g y⟫_ℂ := inner_proj ..
      rw [RCLike.re_to_complex, ← Complex.add_conj]
      simp [T, inner_sum, inner_add_right, inner_smul_right, this, inner_coset, Finset.sum_add_distrib, mul_comm]
    induction n with
    | zero => simp
    | succ n ih =>
      intro y p
      have this (g : Γ) : ringRep σ (m g) y = coset σ N g y := by
        rw [coset_apply, proj_eq_self.2 p, KatoIdentity.proj_eq_avg p, KatoIdentity.avg_apply]; simp [m, KatoIdentity.mean_apply, ringRep]
      rw [pow_succ, pow_succ, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
      refine .trans (congrArg _ ?_) (ih ((1 - r • T σ) y) (proj_eq_self.1 ?_)) <;> simp [T, this, coset_apply, proj_eq_self.2 p]
  have positive : 0 ≤ T ρ := ContinuousLinearMap.nonneg_iff_isPositive.2 ⟨(key ρ).1.isSymmetric, fun y => by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm, (key ρ).2.1]
    refine mul_nonneg two_pos.le (not_lt.1 fun lt => ?_)
    have p := (div_pos_of_neg_of_neg neg lt).le
    have := gt _ (Submodule.smul_mem _ (√(u / RCLike.re (∑ g : F, cf ρ (proj ρ N y) g.1.out * z g)) : ℂ) (proj_mem ρ N y))
    simp only [scale _ _ p, mul_assoc, ← Finset.mul_sum] at this
    exact this.ne' ((Complex.re_ofReal_mul ..).trans (div_mul_cancel₀ _ lt.ne))⟩
  obtain ⟨r, p, small⟩ := exists_pos_mul_lt one_pos ‖T ρ‖
  have nonneg : 0 ≤ (r : ℂ) • T ρ := smul_nonneg (a := r) p.le positive
  have le : ‖1 - (r : ℂ) • T ρ‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.2 ((CStarAlgebra.norm_le_one_iff_of_nonneg _ nonneg).1 (by
    simpa [norm_smul, abs_of_pos p, mul_comm] using small.le)))).2 (sub_le_self _ nonneg)
  obtain ⟨P, le⟩ := exists_poly compact fix ker h (fun n y m => (congrArg _ ((key ρ).2.2 r n y m)).trans_le <| by
    obtain rfl | pos := n.eq_zero_or_pos
    · simp
    grw [ContinuousLinearMap.le_opNorm, norm_pow_le' _ pos, le]; simp) d
  simp only [(key π).2.2 _ _ _ fix] at le
  have := (re_inner_le_norm (𝕜 := ℂ) f _).trans (mul_le_mul_of_nonneg_left
    (norm_le_of_poly ((IsSelfAdjoint.one _).sub (.smul (Complex.conj_ofReal r) (key π).1)) le) (norm_nonneg _))
  change RCLike.re ⟪f, f - (r : ℂ) • T π f⟫_ℂ ≤ _ at this
  rw [inner_sub_right, inner_smul_right, (key π).2.1, proj_eq_self.2 fix, map_sub, inner_self_eq_norm_mul_norm, ← Complex.ofReal_mul, RCLike.re_to_complex,
    Complex.ofReal_re] at this
  nlinarith

end ArthurParameters.Ramified.Tempered
