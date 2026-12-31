import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.FrobeniusEigenfunctions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.CharacterCover
noncomputable section
namespace ArtinSoluble.C.Rec.FrobeniusEigenfunction
open Filter Topology Tower₄
open P.Phase (frobeniusZPow frobenius_pow_prime_pow frobeniusIterate_natCast)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {U : Unif p K} {s : ℝ} {j : ℕ} {ι κ X : Type} [Fintype ι] [Fintype κ] {D : Disc p κ X} {x y : TiltCp p}

theorem add_lt (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
theorem mul_lt (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hx (norm_nonneg _) hy

section
variable [DecidableEq ι] (G : Cover p K ι) (i : ι)

def axis (y : TiltCp p) : G.X := Function.invFun (co G.D) fun k => if k = i then y else 0

variable {G i}

theorem co_axis (h : ‖y‖ < 1) : co G.D (axis G i y) = fun k => if k = i then y else 0 :=
  Function.invFun_eq (co_surj _ fun _ => by split_ifs <;> simp [h])

theorem axis_mem {t : X → TiltCp p} (h : Hol K D t) (lt : ∀ x, ‖t x‖ < 1) : (fun x => axis G i (t x)) ∈ discToCoverMaps D G :=
  isMor_iff.2 fun k => by simp only [co_axis (lt _)]; split_ifs; exacts [h, .const (zero_mem _)]

theorem holomorphic_on_standard_disc : Hol K (std p Unit) cv := .coord ()

theorem analytic_comp_axis {f} (hf : f ∈ G.D.hol) (i) : IsHolomorphicOnCover₂ fun y => f (axis G i y) :=
  (Disc.IsMor.mono (axis_mem holomorphic_on_standard_disc norm_cv_lt) le_top).comp_mem hf

end

theorem exists_digit (U : Unif p K) {r : ℕ} (r0 : r ≠ 0) (h : r < U.f) : ∃ t : K, t ^ p ^ U.f = t ∧ t ^ p ^ r ≠ t := by
  by_contra! n
  have ne := FiniteField.X_pow_card_pow_sub_X_ne_zero K r0 hp.out.one_lt
  have := (Set.ncard_le_ncard (s := {t : K | t ^ p ^ U.f = t}) (fun t ht => Polynomial.mem_rootSet.2 ⟨ne, by simp [n t ht]⟩)
    (Polynomial.rootSet_finite _ K)).trans (Polynomial.ncard_rootSet_le _ K)
  rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq K r0 hp.out.one_lt] at this
  exact (Nat.pow_lt_pow_right hp.out.one_lt h).not_ge ((LF.card_digits U).ge.trans this)

section
variable [NeZero j] {G : Cover p K (Fin j)} (h : Slope U j s) (hG : G.IsStd U)
include h hG

theorem q_axis (τ) (hy : ‖y‖ < 1) : G.q τ (axis G 0 y) = lam U (U.π ^ j) τ y := by
  rw [h.isStd_iff.1 hG, co_axis hy, LL, Fintype.sum_eq_single 0] <;> simp +contextual

theorem axis_smul {t : TiltCp p → TiltCp p} (ht : Hol K (std p Unit) fun x => t (cv x)) (lt : ∀ y, ‖y‖ < 1 → ‖t y‖ < 1) (a : K)
    (e : ∀ τ y, lam U (U.π ^ j) τ (t y) = τ a * lam U (U.π ^ j) τ y) (hy : ‖y‖ < 1) : axis G 0 (t y) = a • axis G 0 y := by
  obtain ⟨x, rfl⟩ := exists_preimage_of_norm_lt_one hy
  exact Rigid.ext (h.rigid hG) (axis_mem ht fun x => lt _ (norm_cv_lt x)) (Submodule.smul_mem _ a (axis_mem (i := 0) holomorphic_on_standard_disc norm_cv_lt))
    (fun τ x => by rw [Pi.smul_apply, G.q_smul, q_axis h hG _ (norm_cv_lt x), q_axis h hG _ (lt _ (norm_cv_lt x)), e]) x

theorem axis_span (x : G.X) : x = ∑ c, U.π ^ c.1 • axis G 0 (co G.D x c) := by
  simpa using Rigid.ext (h.rigid hG) (D := G.D) Disc.isMor_id
    (Submodule.sum_mem _ (t := .univ) fun (c : Fin j) _ => Submodule.smul_mem _ (U.π ^ c.1) (axis_mem (i := 0) (.coord c) (co_lt _ · c)))
    (fun τ x => by
      rw [Finset.sum_apply]
      refine .trans ?_ (map_sum (AddMonoidHom.mk' _ (G.q_add τ)) _ _).symm
      simp only [AddMonoidHom.mk'_apply, Pi.smul_apply, G.q_smul, q_axis h hG _ (co_lt _ _ _)]
      exact h.isStd_iff.1 hG τ x) x

theorem axis_add (τ : Emb p K) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : Tendsto (fun N => co G.D (axis G 0 x + axis G 0 y +
    ∑ k ∈ .Ioo 0 (p ^ N), (p ^ N).choose k • axis G 0 (mono N k x y))) atTop (𝓝 (co G.D (axis G 0 (x + y)))) := by
  obtain ⟨z, rfl, rfl⟩ : ∃ z, co (std p Bool) z true = x ∧ co (std p Bool) z false = y :=
    (co_surj (std p Bool) (u := (cond · x y)) (by simp [hx, hy])).imp fun z e => by simp [e]
  generalize std p Bool = D
  have lt := fun z => add_lt (co_lt D z true) (co_lt D z false)
  have lt' := fun {N k} (hk : k ∈ Finset.Ioo 0 (p ^ N)) z => mono_lt hk (co_lt D z true).le (co_lt D z false)
  have ax := fun b => axis_mem (G := G) (i := 0) (.coord b) (co_lt D · b)
  refine tendsto_pi_nhds.2 fun c => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
  obtain ⟨C, C0, hC⟩ := h.isometry (D := D) (F := G.D) τ c
  obtain ⟨ρ, ρ0, ρ1⟩ := exists_between (D.rad_lt z)
  filter_upwards [lam_add U h.b0 h.b1 ((norm_nonneg _).trans ρ0.le) ρ1 (mul_pos C0 hε) τ] with N hN
  have := hC _ _ (axis_mem (i := 0) ((Hol.coord true).add (.coord false)) lt)
    ((discToCoverMaps D G).add_mem (add_mem (ax true) (ax false)) ((discToCoverMaps D G).sum_mem (t := .Ioo 0 (p ^ N)) fun k hk =>
      nsmul_mem (axis_mem (i := 0) (t := fun z => mono N k (co D z true) (co D z false))
        ((((Hol.coord false).frob _).pow _).mul (((Hol.coord true).frob _).pow _)) (lt' hk)) ((p ^ N).choose k)))
    ρ (C * ε) (fun z hz => le_of_eq_of_le (congrArg norm ?_) (hN _ _ ((co_le z true).trans hz) ((co_le z false).trans hz))) z ρ0
  · simpa only [mem_closedBall_iff_norm', Pi.add_apply, Finset.sum_apply, Pi.smul_apply] using le_of_mul_le_mul_left this C0
  simp only [← h.isStd_iff.1 hG, Pi.add_apply, G.q_add, q_axis h hG _ (co_lt _ _ _), q_axis h hG _ (lt _), sub_sub, Finset.sum_apply]
  congr 2
  refine (map_sum (AddMonoidHom.mk' _ (G.q_add τ)) _ _).trans (Finset.sum_congr rfl fun k hk => ?_)
  rw [Pi.smul_apply, map_nsmul, nsmul_eq_mul, AddMonoidHom.mk'_apply, q_axis h hG _ (lt' hk z)]

variable (τ : Emb p K) (f : G.X →+ ℂ_[p]) (hf : ⇑f ∈ G.D.hol) (sm : ∀ (a : K) x, f (a • x) = τ a * f x)
include hf sm

theorem std_zero (z : cf (fun y => f (axis G 0 y)) (ex p 1 (U.d τ)) = 0) (x) : f x = 0 := by
  suffices ∀ y, ‖y‖ < 1 → f (axis G 0 y) = 0 by rw [axis_span h hG x]; simp [sm, this _ (co_lt _ _ _)]
  refine fun y => (analytic_comp_axis hf 0).eq_zero (β := τ (U.π ^ j)) h.pos (LF.f_pos U).ne' (by rw [LF.norm_emb, h.eq]) (fun y hy => ?_)
    (Real.rpow_pos_of_pos Ser.norm_p_pos _) h.θ_lt (U.d τ) (fun r hr => ?_) fun C C0 hC x y hx hy => ⟨y, rfl, ?_⟩
  · rw [← sm, ← frobeniusIterate_natCast, axis_smul h hG (holomorphic_on_standard_disc.frob _) (fun _ h => norm_frobenius_lt_one h _) _ (fun τ y => ?_) hy]
    simpa using lam_frobenius_mul U h.b0 τ 1 y
  · rcases eq_or_ne r 0 with rfl | r0; · simpa
    obtain ⟨t, ht, ne⟩ := exists_digit U r0 hr
    obtain ⟨ω, hω, e⟩ := exists_omega U ht
    have := (analytic_comp_axis hf 0).rel (β := τ t) (norm_le_one_of_mem_algClosurePrimeField hω) one_ne_zero (fun y hy => by
      rw [pow_one, ← sm]
      refine congrArg f (axis_smul h hG (t := (ω * ·)) ((Hol.const hω).mul holomorphic_on_standard_disc) (fun _ => mul_lt (norm_le_one_of_mem_algClosurePrimeField hω)) t (fun τ y => ?_) hy)
      simp only [lam, term, map_mul, e, mul_left_comm _ (τ t), tsum_mul_left]) 1 (r + U.d τ)
    refine (mul_eq_mul_right_iff.1 this).resolve_left fun eq => ne (τ.injective (Eq.trans ?_ eq.symm))
    simp [← frobenius_pow_prime_pow, ← e τ 0]
  · refine le_of_tendsto' (((tendsto_of_co hf (axis_add h hG τ hx hy)).sub_const _).sub_const _).norm fun N => ?_
    rw [map_add, map_add, sub_sub, add_sub_cancel_left, map_sum]
    have := sz_nonneg (s := s) (norm_nonneg _) hy
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
    rw [map_nsmul, nsmul_eq_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_left (hC _ (mono_lt hk hx.le hy)) (norm_nonneg _)).trans ?_
    linarith [mul_le_mul_of_nonneg_left (choose_sz h.pos h.lt hk hx.le hy) C0]

theorem std_rank : ∃ c, ∀ x, f x = c * G.q τ x := by
  let q := AddMonoidHom.mk' _ (G.q_add τ)
  have hq : ⇑q ∈ G.D.hol := Disc.mem_hol (G.q_mem τ)
  by_cases z : cf (fun y => q (axis G 0 y)) (ex p 1 (U.d τ)) = 0
  · have z : ∀ x, G.q τ x = 0 := std_zero h hG τ q hq (G.q_smul τ) z
    refine ⟨0, fun x => ?_⟩
    obtain rfl : x = 0 := co_inj (D := G.D) (funext fun c => by
      obtain ⟨C, C0, hC⟩ := h.isometry (D := G.D) (F := G.D) τ c
      exact eq_of_norm_sub_le_zero (nonpos_of_mul_nonpos_right
        (hC _ _ Disc.isMor_id (discToCoverMaps G.D G).zero_mem 1 0 (by simp [← h.isStd_iff.1 hG, z]) x (G.D.rad_lt x)) C0))
    simp
  obtain ⟨c, hc⟩ := mul_right_surjective₀ z (cf (fun y => f (axis G 0 y)) (ex p 1 (U.d τ)))
  refine ⟨c, fun x => ?_⟩
  have : f x + -c * G.q τ x = 0 := std_zero h hG τ (f + -c • q) (add_mem hf (mul_mem (Disc.const_mem (c := -c) trivial) hq))
    (fun a x => by simp [sm, q, G.q_smul]; ring) ((((analytic_comp_axis hf 0).comb (analytic_comp_axis hq 0) (-c)).2 _).trans (by simp [← hc])) x
  linear_combination this

end

theorem mult_zero {g : TiltCp p → ℂ_[p]} (h : IsHolomorphicOnCover₂ g) (add : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → g (x + y + x * y) = g x + g y)
    (z : cf g (ex p 1 0) = 0) (hy : ‖y‖ < 1) : g y = 0 := by
  refine h.eq_zero (β := p) one_pos one_ne_zero (by simp [LF.norm_p p ℂ_[p]]) (fun y hy => ?_) one_half_pos one_half_lt_one 0
    (by simpa) (fun C C0 _ x y hx hy => ?_) hy
  · have : ∀ n : ℕ, ‖(1 + y) ^ n - 1‖ < 1 ∧ g ((1 + y) ^ n - 1) = n * g y := fun n => by
      induction n with
      | zero => simpa using add 0 0
      | succ n ih =>
        rw [show (1 + y) ^ (n + 1) - 1 = (1 + y) ^ n - 1 + y + ((1 + y) ^ n - 1) * y by ring]
        exact ⟨add_lt (add_lt ih.1 hy) (mul_lt ih.1.le hy), by simp [add _ _ ih.1 hy, ih.2, add_mul]⟩
    simpa [add_pow_char] using (this p).2
  have n : ‖1 + x‖ = 1 := by rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm] <;> simp [hx.le, hx.ne']
  have : 1 + x ≠ 0 := norm_pos_iff.1 (n ▸ one_pos)
  have := sz_nonneg (s := 1) (norm_nonneg _) hy
  refine ⟨y / (1 + x), by simp [n], ?_⟩
  rw [show x + y = x + y / (1 + x) + x * (y / (1 + x)) by field_simp; ring, add _ _ hx (by simpa [n]), sub_sub, sub_self, norm_zero]
  positivity

theorem mult_rank {G : Cover p K ι} {w c} (h : G.IsMult w c) (τ : Emb p K) (f : G.X →+ ℂ_[p]) (hf : ⇑f ∈ G.D.hol)
    (sm : ∀ (a : K) x, f (a • x) = τ a * f x) : ∃ c, ∀ x, f x = c * G.q τ x := by
  classical
  obtain ⟨b, H⟩ := MultiplicativeGroup.pre h
  have W : ∀ x i (n : ℕ), sharp (frobeniusZPow p (-n) (co G.D x i + 1)) = w ((b i / p ^ n) • x) := fun x i => by
    obtain ⟨u, hu⟩ := exists_roots (u := fun n => w ((b i / p ^ n) • x)) fun n => by
      have := LF.p_ne p K
      rw [← w.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul K, smul_smul]; congr 2; field_simp; ring
    have cg : ∀ n : ℕ, CongruentModP (frobeniusZPow p (-n) (co G.D x i + 1)) (sharp (frobeniusZPow p (-n) u)) := fun n => by
      have := (H.tilts x i).near n
      rw [T_eq] at this
      simpa [hu] using CongruentModP.add ⟨norm_frobenius_le_one (co_lt _ _ _).le _, this⟩ CongruentModP.one
    rwa [tilt_ext cg fun n => CongruentModP.self (by simpa using (cg n).le)]
  have A : ∀ x y i, co G.D (x + y) i = co G.D x i + co G.D y i + co G.D x i * co G.D y i := fun x y i => by
    linear_combination (sharp_ext fun n => by rw [map_mul, map_mul, W, W, W, smul_add, w.map_add_eq_mul] :
      co G.D (x + y) i + 1 = (co G.D x i + 1) * (co G.D y i + 1))
  have W0 : ∀ x i, w (b i • x) = sharp (co G.D x i + 1) := fun x i => by simpa using (W x i 0).symm
  have key : ∀ i, ∃ k, ∀ x, f (axis G i (co G.D x i)) = k * P.padicLogarithm (w (b i • x)) := fun i => by
    have add : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → axis G i (x + y + x * y) = axis G i x + axis G i y := fun x y hx hy =>
      co_inj (D := G.D) (funext fun k => by
        simp only [A, co_axis hx, co_axis hy, co_axis (add_lt (add_lt hx hy) (mul_lt hx.le hy))]; split_ifs <;> simp)
    let l := AddMonoidHom.mk' (fun x => P.padicLogarithm (w (b i • x))) fun x y => by simp only [smul_add, H.log_add]
    have hl : ⇑l ∈ G.D.hol := by
      convert G.D.hol.sum_mem (t := .univ) fun σ _ => mul_mem (Disc.const_mem (c := c σ * σ (b i)) trivial) (Disc.mem_hol (G.q_mem σ))
      ext x; simp [l, h.log, G.q_smul, mul_assoc]
    have la : ∀ x, l (axis G i (co G.D x i)) = P.padicLogarithm (w (b i • x)) := by simp [l, W0, co_axis (co_lt _ _ _)]
    have z : cf (fun y => l (axis G i y)) (ex p 1 0) ≠ 0 := fun z => by
      have z := fun x => (la x).symm.trans (mult_zero (analytic_comp_axis hl i) (by simp +contextual [add]) z (co_lt _ _ _))
      obtain ⟨u, hu⟩ := sharp_surj ((p + 1 : ℕ) : ℂ_[p])
      have lt : ‖u - 1‖ < 1 := ((((CongruentModP.self (x := u) (by rw [← norm_sharp, hu]; exact IsUltrametricDist.norm_natCast_le_one _ _)).sub
        CongruentModP.one).le_iff le_rfl).2 (by simp [hu])).trans_lt Ser.norm_p_lt
      obtain ⟨N, hN⟩ := ((MultiplicativeGroup.tendsto_mul p (b i)).eventually (H.norm_log (G.D.rad_lt (axis G i (u - 1))))).exists
      have := (hN _ le_rfl).symm
      rw [mul_smul, smul_comm, z, smul_comm, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, w.map_nsmul_eq_pow, W0, co_axis lt] at this
      simp only [if_true, sub_add_cancel, hu, norm_zero, norm_eq_zero, sub_eq_zero] at this
      norm_cast at this; simp [hp.out.ne_zero] at this
    obtain ⟨k, hk⟩ := mul_right_surjective₀ z (cf (fun y => f (axis G i y)) (ex p 1 0))
    have C := (analytic_comp_axis hf i).comb (analytic_comp_axis hl i) (-k)
    refine ⟨k, fun x => ?_⟩
    linear_combination mult_zero C.1 (fun x y hx hy => by simp only [add x y hx hy, map_add]; ring)
      ((C.2 _).trans (by simp [← hk])) (co_lt G.D x i) + k * la x
  choose k hk using key
  obtain ⟨k, hk⟩ : ∃ k : _ → ℂ_[p], ∀ x, f x = ∑ σ, k σ * G.q σ x := ⟨fun σ => ∑ i, k i * c σ * σ (b i), fun x => by
    have S : ∀ (t : Finset ι) k, co G.D (∑ i ∈ t, axis G i (co G.D x i)) k = if k ∈ t then co G.D x k else 0 := fun t k => by
      induction t using Finset.induction_on with
      | empty => simp [co_zero]
      | insert a t n ih => rw [Finset.sum_insert n, A, ih, co_axis (co_lt _ _ _)]; by_cases e : k = a <;> simp [e, n]
    conv_lhs => rw [← co_inj (funext fun k => (S .univ k).trans (if_pos (Finset.mem_univ k)))]
    simp only [map_sum, hk, h.log, G.q_smul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm⟩
  refine ⟨k τ, fun x => ?_⟩
  simpa using (linearIndependent_algHom_toLinearMap ℚ_[p] K ℂ_[p]).eq_coords_of_eq
    (f := fun σ => if σ = τ then f x else 0) (g := fun σ => k σ * G.q σ x)
    (LinearMap.ext fun a => by simpa [sm, G.q_smul, mul_comm, mul_left_comm, mul_assoc] using hk (a • x)) τ

end ArtinSoluble.C.Rec.FrobeniusEigenfunction
