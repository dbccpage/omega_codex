import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part13
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.R
open IntermediateField Polynomial ProPGrothendieck.AbsoluteGenusZero IsUltrametricDist
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)}

theorem padicElementCondition_of_pow_eq_one {ω : Qb p} {N : ℕ} (hN : ¬ p ∣ N) (h : ω ^ N = 1) : PadicElementCondition ω := by
  refine ⟨N.totient, by rw [Ne, Nat.totient_eq_zero]; rintro rfl; simp at hN, ?_⟩
  rw [pow_eq_pow_mod _ h, Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hN), ← pow_eq_pow_mod _ h, pow_one]

theorem c2_res (hK : ∀ a, PadicElementCondition a → a ∈ K) (σ : Qb p ≃ₐ[K] Qb p) {x : Qb p} (h : ‖x‖ ≤ 1) : ‖σ x - x‖ < 1 := by
  rcases h.eq_or_lt with h | h
  · obtain ⟨N, ω, a, b, c⟩ := exists_teichmuller_rootOfUnity_near h
    have := norm_sub_lt_of_lt_of_lt₂ ((norm_algEquiv_apply_padicAlgCl σ _).trans_lt c) c
    rwa [map_sub, show σ ω = ω from σ.commutes ⟨ω, hK _ (padicElementCondition_of_pow_eq_one a b)⟩, sub_sub_sub_cancel_right] at this
  · exact norm_sub_lt_of_lt_of_lt₂ ((norm_algEquiv_apply_padicAlgCl σ _).trans_lt h) h

theorem c2_eq {x y : Qb p} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  simpa [h.le] using norm_add_eq_max_of_norm_ne_norm h.ne

theorem c2_le {c Y : Qb p} (hc : ‖c‖ ≤ 1) (h : ‖c ^ p * (Y ^ p - Y)‖ ≤ 1) : ‖c * Y‖ ≤ 1 := by
  by_contra! l
  have := r2_add (h.trans l.le) (r2_mul (a := c * Y) (b := c ^ (p - 1)) le_rfl (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc))
  rw [mul_right_comm, mul_pow_sub_one hp.out.ne_zero, ← mul_add, sub_add_cancel, ← mul_pow, norm_pow] at this
  exact this.not_gt (lt_self_pow₀ l hp.out.one_lt)

theorem c2_fr {c x y : Qb p} (hc : ‖(p : Qb p)‖ ≤ ‖c ^ p‖) (hx : ‖c * x‖ ≤ 1) (hy : ‖c * y‖ ≤ 1) : ‖(x + y) ^ p - x ^ p - y ^ p‖ ≤ 1 := by
  obtain ⟨r, hr, e⟩ := r2_frob hx hy 1
  have c0 : 0 < ‖c ^ p‖ := (norm_pos_iff.2 (by exact_mod_cast hp.out.ne_zero)).trans_le hc
  have := r2_mul (r2_mul (r2_mul hc hx) hy) hr
  rwa [show p * (c * x) * (c * y) * r = c ^ p * ((x + y) ^ p - x ^ p - y ^ p) by
    rw [pow_one, ← mul_add, mul_pow, mul_pow, mul_pow] at e; linear_combination -e, norm_mul, mul_le_iff_le_one_right c0] at this

theorem c2_as (hK : ∀ a, PadicElementCondition a → a ∈ K) {Z : Subgroup (Qb p ≃ₐ[K] Qb p)} (hZ : Z.Normal) {τ g : Qb p ≃ₐ[K] Qb p} (hτ : τ ∈ Z) {F : IntermediateField K (Qb p)}
    (st : ∀ a ∈ F, τ a ∈ F) (hg : ∀ a ∈ F, g a = a) {A Y U e : Qb p} (hA : A ∈ F) (hY : Y ^ p - Y = A) (hU : U ^ p - U = τ A - A) (e1 : ‖e‖ ≤ 1) (e2 : ‖(p : Qb p)‖ ≤ ‖e‖)
    (e3 : ‖e * A‖ ≤ 1) (h : ‖g U - U‖ = 1) : ∃ σ ∈ Z, (∀ a ∈ F, σ a = a) ∧ ‖σ Y - Y‖ = 1 := by
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq e hp.out.pos
  have c1 : ‖c‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 (by rwa [← norm_pow])
  have iv : ∀ a, τ⁻¹ (τ a) = a := τ.symm_apply_apply
  have y1 := c2_le c1 (hY ▸ e3)
  have y2 : ∀ σ : Qb p ≃ₐ[K] Qb p, ‖c * (σ Y - Y)‖ ≤ 1 ∧ ‖(σ Y - Y) ^ p - (σ Y - Y) - (σ A - A)‖ ≤ 1 := fun σ => by
    have a : ‖c * (σ Y - Y)‖ ≤ 1 := by rw [mul_sub]; exact r2_sub (by rwa [norm_mul, norm_algEquiv_apply_padicAlgCl, ← norm_mul]) y1
    refine ⟨a, ?_⟩
    rw [← norm_neg]
    refine (c2_fr e2 a y1).trans_eq' (congrArg _ ?_)
    rw [← hY, map_sub, map_pow, sub_add_cancel]; ring
  have u1 := c2_le c1 (Y := U) (by rw [hU, mul_sub]; exact r2_sub (by rwa [norm_mul, norm_algEquiv_apply_padicAlgCl, ← norm_mul]) e3)
  have x1 : ‖(τ⁻¹ * g * τ) Y - Y‖ ≤ 1 := by
    have := (y2 (τ⁻¹ * g * τ)).2
    rw [show (τ⁻¹ * g * τ) A = A by simp only [AlgEquiv.mul_apply, hg _ (st A hA), iv], sub_self, sub_zero] at this
    simpa only [one_mul] using c2_le (c := 1) (by simp) (by rwa [one_pow, one_mul])
  have x2 : ‖τ Y - Y - U‖ ≤ 1 := by
    have := r2_sub (y2 τ).2 (c2_fr e2 (x := τ Y - Y - U) (by rw [mul_sub]; exact r2_sub (y2 τ).1 u1) u1)
    rw [← one_mul (τ Y - Y - U)]
    refine c2_le (c := 1) (by simp) (this.trans_eq' (congrArg _ ?_))
    rw [sub_add_cancel, ← hU]; ring
  refine ⟨g⁻¹ * τ⁻¹ * g * τ, Z.mul_mem (hZ.conj_mem' _ (Z.inv_mem hτ) g) hτ, fun a ha => ?_, ?_⟩
  · simp only [AlgEquiv.mul_apply, hg _ (st a ha), iv]
    exact g.symm_apply_eq.2 (hg a ha).symm
  · rw [← norm_algEquiv_apply_padicAlgCl g, ← h]
    refine c2_eq (((norm_sub_lt_of_lt_of_lt₂ (c2_res hK g x2) (c2_res hK τ x1)).trans_eq h.symm).trans_eq' (congrArg _ ?_))
    have a : ∀ (σ : Qb p ≃ₐ[K] Qb p) a, σ (σ⁻¹ a) = a := fun σ => σ.apply_symm_apply
    simp only [AlgEquiv.mul_apply, map_sub, a]
    ring

def c2P (τ : Qb p ≃ₐ[K] Qb p) (ω : Qb p) (d j : ℕ) : Qb p →+ Qb p :=
  AddMonoidHom.mk' (fun x => (d : Qb p)⁻¹ * ∑ i ∈ Finset.range d, ω⁻¹ ^ (j * i) * (τ ^ i) x) fun x y => by simp only [map_add, mul_add, Finset.sum_add_distrib]

section
variable {τ : Qb p ≃ₐ[K] Qb p} {ω : Qb p} {d : ℕ} (hω : IsPrimitiveRoot ω d) (hd : ¬ p ∣ d) (ωK : ω ∈ K)
include hω hd

theorem norm_eigenprojection_le_one (j : ℕ) {x : Qb p} (h : ‖x‖ ≤ 1) : ‖c2P τ ω d j x‖ ≤ 1 := by
  have := r2_n1 (by rintro rfl; simp at hd) hω.1
  exact r2_mul (by simp [padicAlgCl_norm_natCast_eq_one hd]) (norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => r2_mul (by simp [this]) ((norm_algEquiv_apply_padicAlgCl _ _).trans_le h))

include ωK
theorem eigenprojection_apply_eigenvector (j m : ℕ) {x : Qb p} (h : τ x = ω ^ m * x) : c2P τ ω d j x = if m ≡ j [MOD d] then x else 0 := by
  have d0 : d ≠ 0 := by rintro rfl; simp at hd
  have ω0 := hω.ne_zero d0
  have k : ∀ i, (τ ^ i) x = (ω ^ m) ^ i * x := fun i => by
    induction i with
    | zero => simp
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, map_pow, show τ ω = ω from τ.commutes ⟨ω, ωK⟩, h, pow_succ, mul_assoc]
  have e : c2P τ ω d j x = (d : Qb p)⁻¹ * ((∑ i ∈ Finset.range d, (ω ^ m / ω ^ j) ^ i) * x) := by
    rw [Finset.sum_mul, c2P, AddMonoidHom.mk'_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [k, pow_mul, inv_pow, div_eq_inv_mul, mul_pow, mul_assoc]
  rw [e]
  split_ifs with c
  · rw [pow_eq_pow_mod m hω.1, c, ← pow_eq_pow_mod j hω.1, div_self (pow_ne_zero _ ω0)]
    simp [d0]
  · rw [geom_sum_eq, div_pow, ← pow_mul, ← pow_mul, mul_comm m, mul_comm j, pow_mul, pow_mul, hω.1]
    · simp
    · intro a
      rw [div_eq_one_iff_eq (pow_ne_zero _ ω0), pow_eq_pow_mod m hω.1, pow_eq_pow_mod j hω.1] at a
      exact c (hω.pow_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) a)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem c2_fix {F₁ F₂ : IntermediateField K (Qb p)} (l : F₁ ≤ F₂) (f0 : Module.finrank K F₁ ≠ 0) (hf : Module.finrank K F₂ = Module.finrank K F₁ * d) (h1 : ∀ a ∈ F₁, τ a = a)
    {D : Qb p} (hD : D ∈ F₂) (D0 : D ≠ 0) (e : τ D = ω * D) (a : Qb p) (ha : a ∈ F₂) : τ a ∈ F₂ ∧ (τ a = a ↔ a ∈ F₁) := by
  have d0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  have r : Module.finrank F₁ (extendScalars l) = d := mul_left_cancel₀ f0 ((Module.finrank_mul_finrank K F₁ (extendScalars l)).trans hf)
  have := Module.finite_of_finrank_pos (r ▸ d0)
  have t : ∀ (b : F₁) (i : ℕ), τ (b.1 * D ^ i) = ω ^ i * (b.1 * D ^ i) := fun b i => by rw [map_mul, map_pow, e, h1 _ b.2]; ring
  have key : ∀ (b : Fin d → F₁) (k : Fin d), c2P τ ω d k (∑ i, (b i).1 * D ^ i.1) = (b k).1 * D ^ k.1 := fun b k => by
    rw [map_sum, Finset.sum_eq_single k (fun i _ n => by
      rw [eigenprojection_apply_eigenvector hω hd ωK _ _ (t _ _), if_neg fun c => n (Fin.ext (c.eq_of_lt_of_lt i.2 k.2))]) (by simp), eigenprojection_apply_eigenvector hω hd ωK _ _ (t _ _), if_pos (Nat.ModEq.refl _)]
  have li : LinearIndependent F₁ fun i : Fin d => (⟨D, hD⟩ : extendScalars l) ^ i.1 := by
    refine Fintype.linearIndependent_iff.mpr fun b hb k => ?_
    have e : ∑ i, (b i).1 * D ^ i.1 = 0 := by simpa [Algebra.smul_def] using congrArg Subtype.val hb
    have := key b k
    rw [e, map_zero] at this
    simpa [D0] using this
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun F₁).mp ((li.span_eq_top_of_card_eq_finrank' (by simp [r])).ge (Submodule.mem_top (x := ⟨a, ha⟩)))
  have e : a = ∑ i, (b i).1 * D ^ i.1 := by simpa [Algebra.smul_def] using congrArg Subtype.val hb.symm
  refine ⟨?_, fun c => ?_, h1 a⟩
  · rw [e, map_sum]
    exact sum_mem fun i _ => t _ _ ▸ mul_mem (pow_mem (F₂.algebraMap_mem ⟨ω, ωK⟩) _) (mul_mem (l (b i).2) (pow_mem hD _))
  · have := key b ⟨0, d0⟩
    rw [← e, eigenprojection_apply_eigenvector hω hd ωK _ 0 (by simpa using c), if_pos (Nat.ModEq.refl _), pow_zero, mul_one] at this
    exact this ▸ (b _).2

theorem c2_exp {T : Subring (Qb p)} (hT : ∀ x ∈ T, τ x = x ∧ ‖x‖ ≤ 1) {e w w' D : Qb p} {a A : (Qb p)[X]} (eT : e ∈ T) (e0 : e ≠ 0) (ha : ∀ i, e * a.coeff i ∈ T) (hA : ∀ i, A.coeff i ∈ T)
    (hw : w ∈ T) (w1 : ‖w'‖ ≤ 1) (D1 : ‖D‖ ≤ 1) (hD : τ D = ω * D) (h : ‖w' - w - D - D ^ 2 * A.eval D‖ ≤ ‖e‖) {c : ℕ} (hc : ∀ m, d < m * p ^ c → ‖D‖ ^ m ≤ ‖e‖)
    {j k : ℕ} (kc : k ≤ c) (jk : j * p ^ k ≡ 1 [MOD d]) : ‖c2P τ ω d j (a.eval w' - a.eval w - (derivative a).eval w * D)‖ ≤ 1 := by
  have e1 := norm_pos_iff.2 e0
  have ha' : ∀ i, (C e * a).coeff i ∈ T := by simpa using ha
  obtain ⟨Q, hQ, eQ⟩ := r2_tay ha' hw
  let B := (aeval (R := T) D).range.toSubring
  have TB : ∀ x ∈ T, x ∈ B := fun x hx => ⟨C ⟨x, hx⟩, aeval_C _ _⟩
  have DB : D ∈ B := ⟨X, aeval_X _⟩
  have AB := eval_mem_subring_of_coeff_mem (fun i => TB _ (hA i)) DB
  have xB := add_mem DB (mul_mem (pow_mem DB 2) AB)
  obtain ⟨H, hH⟩ := add_mem (mul_mem (TB _ (eval_mem_subring_of_coeff_mem (P := derivative (C e * a)) (fun i => by
    rw [coeff_derivative]; exact mul_mem (ha' _) (add_mem (natCast_mem _ _) (one_mem _))) hw)) AB)
    (mul_mem (pow_mem (add_mem (one_mem B) (mul_mem DB AB)) 2) (eval_mem_subring_of_coeff_mem (fun i => TB _ (hQ i)) xB))
  have A1 : ‖A.eval D‖ ≤ 1 := ((r2_Gev (fun i => ⟨hA i, (hT _ (hA i)).2⟩) (r2_Gid T)).2 D D D1 D1).1
  have l := ((r2_Gev (fun i => ⟨ha' i, (hT _ (ha' i)).2⟩) (r2_Gid T)).2 w' (D + D ^ 2 * A.eval D + w) w1
    (r2_add (r2_add D1 (r2_mul (by rw [sq]; exact r2_mul D1 D1) A1)) (hT w hw).2)).2.trans (h.trans_eq' (congrArg _ (by ring)))
  have s : a.eval w' - a.eval w - (derivative a).eval w * D = e⁻¹ * ((C e * a).eval w' - (C e * a).eval (D + D ^ 2 * A.eval D + w)) +
      ∑ m ∈ Finset.range (H.natDegree + 1), e⁻¹ * D ^ (m + 2) * (H.coeff m).1 := by
    have : ∑ m ∈ Finset.range (H.natDegree + 1), e⁻¹ * D ^ (m + 2) * (H.coeff m).1 = e⁻¹ * D ^ 2 * aeval D H := by
      rw [aeval_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [Subring.smul_def, smul_eq_mul]; ring
    rw [this, show aeval D H = _ from hH, eQ]
    simp only [derivative_C_mul, eval_mul, eval_C]
    field_simp
    ring
  rw [s, map_add, map_sum]
  refine r2_add (norm_eigenprojection_le_one hω hd j (by rwa [norm_mul, norm_inv, inv_mul_le_one₀ e1])) (norm_sum_le_of_forall_le_of_nonneg zero_le_one fun m _ => ?_)
  rw [eigenprojection_apply_eigenvector hω hd ωK j (m + 2) (by rw [map_mul, map_mul, map_pow, hD, map_inv₀, (hT e eT).1, (hT _ (H.coeff m).2).1]; ring)]
  split_ifs with t
  · refine r2_mul ?_ (hT _ (H.coeff m).2).2
    rw [norm_mul, norm_inv, inv_mul_le_one₀ e1, norm_pow]
    have a1 : 0 < p ^ k := pow_pos hp.out.pos k
    have a2 : 1 < (m + 2) * p ^ k := by nlinarith
    have a3 := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' a2.le).1 ((t.mul_right _).trans jk).symm)
    exact hc _ (lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos kc)))
  · simp
end

def approximatePowersSubring (F : IntermediateField K (Qb p)) (n : ℕ) {ε : ℝ} (h : ‖(p : Qb p)‖ ≤ ε ∧ ε < 1) : Subring (Qb p) where
  carrier := {x | ‖x‖ ≤ 1 ∧ ∃ y ∈ F, ‖y‖ ≤ 1 ∧ ‖x - y ^ p ^ n‖ ≤ ε}
  mul_mem' := fun {a b} ⟨a1, x, x1, x2, x3⟩ ⟨b1, y, y1, y2, y3⟩ => ⟨r2_mul a1 b1, x * y, mul_mem x1 y1, r2_mul x2 y2,
    (r2_add (r2_mul x3 b1) (r2_mul y3 (r2_O.1 (pow_mem (r2_O.2 x2) (p ^ n))))).trans_eq' (congrArg _ (by ring))⟩
  one_mem' := ⟨by simp, 1, one_mem _, by simp, by simpa using (norm_nonneg _).trans h.1⟩
  add_mem' := fun {a b} ⟨a1, x, x1, x2, x3⟩ ⟨b1, y, y1, y2, y3⟩ => ⟨r2_add a1 b1, x + y, add_mem x1 y1, r2_add x2 y2, by
    obtain ⟨r, hr, e⟩ := r2_frob x2 y2 n
    exact (r2_sub (r2_add x3 y3) (r2_mul (r2_mul (r2_mul h.1 x2) y2) hr)).trans_eq' (congrArg _ (by rw [e]; ring))⟩
  zero_mem' := ⟨by simp, 0, zero_mem _, by simp, by simpa [hp.out.ne_zero] using (norm_nonneg _).trans h.1⟩
  neg_mem' := fun {a} ⟨a1, x, x1, x2, x3⟩ => ⟨by simpa, -x, neg_mem x1, by simpa, by
    obtain ⟨r, hr, e⟩ := r2_frob x2 (y := -x) (by simpa) n
    rw [add_neg_cancel, zero_pow (pow_ne_zero n hp.out.ne_zero)] at e
    exact (r2_sub (r2_mul (r2_mul (r2_mul h.1 x2) (b := -x) (by simpa)) hr) x3).trans_eq' (congrArg _ (by linear_combination -e))⟩

variable {F : IntermediateField K (Qb p)} {n : ℕ} {ε : ℝ} {h : ‖(p : Qb p)‖ ≤ ε ∧ ε < 1}

theorem c2_nr {x y : Qb p} (hy : y ∈ approximatePowersSubring F n h) (e : ‖x - y‖ ≤ ε) : x ∈ approximatePowersSubring F n h := by
  obtain ⟨a, z, b, c, d⟩ := hy
  exact ⟨by simpa using r2_add (e.trans h.2.le) a, z, b, c, by simpa using r2_add e d⟩

theorem pow_prime_pow_mem_approximatePowersSubring {y : Qb p} (hy : y ∈ F) {m : ℕ} (l : n ≤ m) (e : ‖y ^ p ^ m‖ ≤ 1) : y ^ p ^ m ∈ approximatePowersSubring F n h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' l
  rw [pow_add, pow_mul] at e ⊢
  exact ⟨e, _, pow_mem hy _, (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero n hp.out.ne_zero)).1 (by rwa [← norm_pow]), by simpa using (norm_nonneg _).trans h.1⟩

theorem c2_t1 {t : Qb p} (ht : PadicElementCondition t) : ‖t‖ ≤ 1 := by
  obtain ⟨k, k0, e⟩ := ht
  by_contra! l
  have := lt_self_pow₀ l (Nat.one_lt_pow k0 hp.out.one_lt)
  rw [← norm_pow, e] at this
  exact this.false

theorem c2_tw (hK : ∀ a, PadicElementCondition a → a ∈ K) {t : Qb p} (ht : PadicElementCondition t) : t ∈ approximatePowersSubring F n h := by
  have := c2_t1 ht
  obtain ⟨k, k0, e⟩ := id ht
  have a : ∀ m, t ^ p ^ (k * m) = t := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, e]
  rw [← a n] at this ⊢
  exact pow_prime_pow_mem_approximatePowersSubring (F.algebraMap_mem ⟨t, hK t ht⟩) (Nat.le_mul_of_pos_left _ (by omega)) this

theorem inv_mem_approximatePowersSubring_of_norm_one {x : Qb p} (hx : x ∈ approximatePowersSubring F n h) (e : ‖x‖ = 1) : x⁻¹ ∈ approximatePowersSubring F n h ∧ ∃ y ∈ F, ‖x / y ^ p ^ n - 1‖ ≤ ε := by
  obtain ⟨-, y, a, -, c⟩ := hx
  have b : ‖y ^ p ^ n‖ = 1 := e ▸ c2_eq (by rw [norm_sub_rev, e]; exact c.trans_lt h.2)
  have x0 : x ≠ 0 := fun d => by simp [d] at e
  have y0 : y ^ p ^ n ≠ 0 := fun d => by simp [d] at b
  exact ⟨c2_nr (pow_prime_pow_mem_approximatePowersSubring (inv_mem a) le_rfl (by rw [inv_pow, norm_inv, b, inv_one])) (by
    rwa [inv_pow, inv_sub_inv x0 y0, norm_div, norm_mul, e, b, mul_one, div_one, norm_sub_rev]), y, a, by rwa [div_sub_one y0, norm_div, b, div_one]⟩

theorem coeff_derivative_mem_subring₂ {T : Subring (Qb p)} {P : (Qb p)[X]} (hP : ∀ i, P.coeff i ∈ T) (i : ℕ) : (derivative P).coeff i ∈ T := by
  rw [coeff_derivative]; exact mul_mem (hP _) (add_mem (natCast_mem _ _) (one_mem _))

theorem c2_d1 {P : (Qb p)[X]} (hP : ∀ i, ‖P.coeff i‖ ≤ 1) {w : Qb p} (hw : ‖w‖ < 1) : ‖(derivative P).eval w - P.coeff 1‖ < 1 := by
  have a := coeff_derivative_mem_subring₂ (T := (algebraicIntegerValuationSubring p).toSubring) fun i => r2_O.2 (hP i)
  have := ((r2_Gev (fun i => ⟨a i, r2_O.1 (a i)⟩) (r2_Gid _)).2 w 0 hw.le (by simp)).2
  simpa [← coeff_zero_eq_eval_zero, coeff_derivative] using this.trans_lt (by simpa using hw)

theorem c2_inv {P : (Qb p)[X]} (hP : ∀ i, P.coeff i ∈ approximatePowersSubring F n h) (e : ‖P.coeff 1‖ = 1) {w : Qb p} (hw : ‖w‖ < 1) (m : P.eval w ∈ approximatePowersSubring F n h) : w ∈ approximatePowersSubring F n h := by
  have k : ∀ j : ℕ, ∃ x ∈ approximatePowersSubring F n h, ‖w - x‖ ≤ ‖w‖ ^ (j + 1) := fun j => by
    induction j with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ j ih =>
      obtain ⟨x, xW, l⟩ := ih
      have l1 := l.trans (pow_le_of_le_one (norm_nonneg _) hw.le (by omega))
      have u : ‖(derivative P).eval x‖ = 1 := e ▸ c2_eq (e ▸ c2_d1 (fun i => (hP i).1) (by simpa using norm_sub_lt_of_lt_of_lt₂ hw (l1.trans_lt hw)))
      have u0 : (derivative P).eval x ≠ 0 := fun d => by simp [d] at u
      obtain ⟨Q, hQ, eQ⟩ := r2_tay hP xW
      refine ⟨_, add_mem xW (mul_mem (sub_mem m (eval_mem_subring_of_coeff_mem hP xW)) (inv_mem_approximatePowersSubring_of_norm_one (eval_mem_subring_of_coeff_mem (coeff_derivative_mem_subring₂ hP) xW) u).1), ?_⟩
      have := eQ (w - x)
      rw [sub_add_cancel] at this
      rw [norm_sub_rev, show x + (P.eval w - P.eval x) * ((derivative P).eval x)⁻¹ - w = (w - x) ^ 2 * Q.eval (w - x) * ((derivative P).eval x)⁻¹ by rw [this]; field_simp; ring]
      refine r2_mul (r2_mul ?_ ((r2_Gev (fun i => ⟨hQ i, (hQ i).1⟩) (r2_Gid _)).2 _ 0 (l1.trans hw.le) (by simp)).1) (by simp [u])
      rw [norm_pow, sq, pow_succ _ (j + 1)]
      gcongr
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one ((norm_pos_iff.2 (by exact_mod_cast hp.out.ne_zero)).trans_le h.1) hw
  obtain ⟨x, xW, l⟩ := k j
  exact c2_nr xW (l.trans ((pow_le_pow_of_le_one (norm_nonneg _) hw.le (by omega)).trans hj.le))
end ProPGrothendieck.CurveTowers.R
