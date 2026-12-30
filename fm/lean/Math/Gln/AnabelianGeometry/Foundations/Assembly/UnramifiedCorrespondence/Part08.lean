import Gln.AnabelianGeometry.Foundations.Algebra.SymmetricFunctions.Part03
import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.CompactGroupWithDegree
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.FunctionFieldLanglands
variable {K : Type} [Field K]
private theorem int_le {r : ℕ} [Fact r.Prime] (x : PadicAlgCl r) (h : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  let S : Subring (PadicAlgCl r) := (Valued.v (R := PadicAlgCl r)).integer
  have h1 : IsIntegral S x := h.tower_top
  exact (Valuation.integer.integers _).isIntegral_iff_v_le_one.1 h1
private theorem skolem_mahler_lech_algebraic [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι : Type} [Fintype ι] (c x : ι → K) (hx : ∀ i, x i ≠ 0) :
    ∃ d, 1 ≤ d ∧ ∀ a, {j | ∑ i, c i * x i ^ (a + d * j) = 0}.Infinite → ∀ j, ∑ i, c i * x i ^ (a + d * j) = 0 := by
  have : Algebra.IsAlgebraic ℤ K := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  obtain ⟨y, y0, hy⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image x ∪ Finset.univ.image fun i => (x i)⁻¹)
  obtain ⟨r, r1, r2⟩ := Nat.exists_infinite_primes (y.natAbs + 1)
  have : Fact r.Prime := ⟨r2⟩
  let φ : K →ₐ[ℚ] PadicAlgCl r := IsAlgClosed.lift
  have y1 : ‖(y : PadicAlgCl r)‖ = 1 := by
    rw [← map_intCast (algebraMap ℚ_[r] (PadicAlgCl r)), norm_algebraMap']
    refine le_antisymm (Padic.norm_int_le_one y) (not_lt.1 fun h => ?_)
    have := Nat.le_of_dvd (Int.natAbs_pos.2 y0) (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 h))
    omega
  have y2 : ∀ z : K, IsIntegral ℤ (y • z) → ‖φ z‖ ≤ 1 := fun z h => by
    simpa [y1] using int_le _ (h.map φ.toRingHom.toIntAlgHom)
  have y3 : ∀ i, ‖φ (x i)‖ = 1 := fun i => by
    have a := y2 _ (hy (x i) (by simp))
    have b := y2 _ (hy (x i)⁻¹ (by simp))
    rw [map_inv₀, norm_inv, inv_le_one₀ (by simpa using hx i)] at b
    exact le_antisymm a b
  let e := (Fintype.equivFin ι).symm
  obtain ⟨d, hd, H⟩ := SymmetricFunctionAlgebra.skolem_mahler_lech_padicUnitPowerSumProperty r _ (fun i => φ (c (e i))) (fun i => φ (x (e i))) fun i => y3 _
  have : ∀ n, ∑ i, φ (c (e i)) * φ (x (e i)) ^ n = 0 ↔ ∑ i, c i * x i ^ n = 0 := fun n => by
    rw [← map_eq_zero φ, map_sum, ← e.sum_comp]; simp
  simp only [this] at H
  exact ⟨d, hd, H⟩
private theorem fib {α β : Type} [Fintype α] [Fintype β] (u x : α → K) (v y : β → K) (h : ∀ j : ℕ, ∑ a, u a * x a ^ j = ∑ b, v b * y b ^ j) (z : K) :
    ∑ a with x a = z, u a = ∑ b with y b = z, v b := by
  have h1 : ∀ p : K[X], ∑ a, u a * p.eval (x a) = ∑ b, v b * p.eval (y b) := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [mul_add, Finset.sum_add_distrib, hp, hq]
    | monomial n c => simp only [eval_monomial, mul_left_comm _ c, ← Finset.mul_sum, h]
  set T := (Finset.univ.image x ∪ Finset.univ.image y).erase z
  have h2 := h1 (∏ w ∈ T, (X - C w))
  have h3 : ∀ w ∈ Finset.univ.image x ∪ Finset.univ.image y, (∏ w ∈ T, (X - C w)).eval w = if w = z then ∏ w ∈ T, (z - w) else 0 := fun w hw => by
    rw [eval_prod]
    split_ifs with e
    · simp [e]
    · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, hw⟩) (by simp)
  simp only [fun a => h3 (x a) (by simp), fun a => h3 (y a) (by simp), mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul] at h2
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun w hw => sub_ne_zero.2 (Finset.ne_of_mem_erase hw).symm) h2
private theorem one {β : Type} [Fintype β] (v y : β → K) (hy : Function.Injective y) (z : K) (h : ∑ b with y b = z, v b ≠ 0) : ∃ b, y b = z ∧ ∑ b with y b = z, v b = v b := by
  obtain ⟨b, hb, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have e := (Finset.mem_filter.1 hb).2
  exact ⟨b, e, Finset.sum_eq_single_of_mem b hb fun b' hb' n => absurd (hy ((Finset.mem_filter.1 hb').2.trans e.symm)) n⟩
private theorem cmp {α β : Type} [Fintype α] [Fintype β] (u x : α → K) (v y : β → K) (h : ∀ j : ℕ, ∑ a, u a * x a ^ j = ∑ b, v b * y b ^ j)
    (hx : Function.Injective x) (hy : Function.Injective y) (a : α) (hu : u a ≠ 0) : ∃ b, x a = y b ∧ u a = v b := by
  have := fib u x v y h (x a)
  rw [Finset.sum_eq_single_of_mem a (by simp) fun b hb n => absurd (hx (Finset.mem_filter.1 hb).2) n] at this
  obtain ⟨b, h1, h2⟩ := one v y hy (x a) (this ▸ hu)
  exact ⟨b, h1.symm, this.trans h2⟩
private theorem rel {P : Type} [Fintype P] (β : P → Kˣ) (h : ∀ u : P → ℤ, ∑ p, |u p| ≤ 4 → u ≠ 0 → ¬ IsOfFinOrder (∏ p, β p ^ u p)) {d : ℕ} (hd : 1 ≤ d) (a b a' b' : P)
    (e : (β a : K) ^ d * β b ^ d = β a' ^ d * β b' ^ d) : Pi.single a 1 + Pi.single b 1 - Pi.single a' 1 - Pi.single b' 1 = (0 : P → ℤ) := by
  by_contra n
  refine h _ ?_ n (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, ?_⟩)
  · calc _ ≤ ∑ p, ((Pi.single a 1 : P → ℤ) p + (Pi.single b 1 : P → ℤ) p + (Pi.single a' 1 : P → ℤ) p + (Pi.single b' 1 : P → ℤ) p) := Finset.sum_le_sum fun p _ => by
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]; split_ifs <;> norm_num
      _ = 4 := by simp [Finset.sum_add_distrib]
  · have s : ∀ a, ∏ p, β p ^ (Pi.single a 1 : P → ℤ) p = β a := fun a => by
      rw [Finset.prod_eq_single a (fun p _ n => by simp [n]) (by simp)]; simp
    simp only [Pi.add_apply, Pi.sub_apply, zpow_add, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, s]
    ext; simp [mul_pow, e]; field_simp
theorem cls4_holds : Cls4 := by
  intro K _ _ _ io N M D be B κ γ o m j₀ hD hκ hu H
  have κ0 : ∀ t, κ t ≠ 0 := fun t h => by simpa [h] using (hκ t).1
  obtain ⟨ι, _, b, b0, hb⟩ : ∃ (ι : Type) (_ : Fintype ι) (b : ι → K), (∀ x, b x ≠ 0) ∧ ∀ j, 1 ≤ j → (B.map (· ^ j)).sum = ∑ x, b x ^ j := by
    refine ⟨(B.filter (· ≠ 0)).ToType, inferInstance, fun x => x, fun x => (Multiset.mem_filter.1 (Multiset.coe_mem (x := x))).2, fun j hj => ?_⟩
    rw [Finset.sum_eq_multiset_sum, Multiset.map_univ _ (· ^ j)]
    clear H
    induction B using Multiset.induction_on with
    | empty => simp
    | cons a B ih =>
      by_cases h : a = 0
      · rw [Multiset.filter_cons_of_neg _ (by simpa using h), ← ih]; simp [h, show j ≠ 0 by omega]
      · rw [Multiset.filter_cons_of_pos _ (by simpa using h), Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih]
  choose d d1 d2 using fun q : Fin N × Fin M => skolem_mahler_lech_algebraic (Sum.elim (fun _ : ι => (1 : K)) fun _ : Fin (D q.1) => -κ q.2) (Sum.elim b fun a => γ q.2 * be q.1 a)
    (by rintro (x | a); exacts [b0 x, mul_ne_zero (hκ _).2 (Units.ne_zero _)])
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul, Finset.sum_neg_distrib, add_neg_eq_zero] at d2
  obtain ⟨e, e1, e2⟩ : ∃ e, 1 ≤ e ∧ ∀ q, d q ∣ e := ⟨∏ q, d q, Nat.succ_le_of_lt <| Finset.prod_pos fun q _ => d1 q, fun q => Finset.dvd_prod_of_mem d (Finset.mem_univ q)⟩
  let G : ℕ → Fin N → Fin M → Prop := fun r i t => ∀ j : ℕ, ∑ x, b x ^ r * (b x ^ e) ^ j = ∑ a, (κ t * (γ t * be i a) ^ r) * ((γ t * be i a) ^ e) ^ j
  have g1 : ∀ r, ∀ᶠ j in atTop, G r (o (r + e * j)) (m (r + e * j)) := by
    intro r
    have : ∀ᶠ j in atTop, ∀ q : Fin N × Fin M, ∑ x, b x ^ (r + e * j) = ∑ a, κ q.2 * (γ q.2 * be q.1 a) ^ (r + e * j) → G r q.1 q.2 := by
      refine eventually_all.2 fun q => ?_
      by_cases h : G r q.1 q.2
      · exact Eventually.of_forall fun _ _ => h
      obtain ⟨k, hk⟩ := e2 q
      have k0 : k ≠ 0 := by rintro rfl; omega
      have f := Set.not_infinite.1 fun x => h fun j => by simpa only [hk, pow_add, pow_mul, mul_assoc] using d2 q r x (k * j)
      rw [← Nat.cofinite_eq_atTop]
      refine (f.preimage (mul_right_injective₀ k0).injOn).subset fun j hj => ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hj
      simpa only [hk, mul_assoc, Set.mem_preimage, Set.mem_ofPred_eq] using hj.1
    filter_upwards [this, eventually_ge_atTop (j₀ + 1)] with j h hj
    have : j ≤ e * j := Nat.le_mul_of_pos_left _ e1
    refine h (_, _) ?_
    rw [← hb _ (by omega), H _ (by omega), Finset.mul_sum]; simp only [mul_pow, mul_assoc]
  have R := fun a b a' b' => rel (P := Σ i, Fin (D i)) (fun p => be p.1 p.2) (fun u h1 h2 => by
    rw [Fintype.sum_sigma] at h1
    rw [Fintype.prod_sigma]
    exact hu (fun i a => u ⟨i, a⟩) h1 fun h => h2 (funext fun p => congrFun (congrFun h p.1) p.2)) e1 a b a' b'
  have inj : ∀ i t, Function.Injective fun a => (γ t * be i a) ^ e := by
    intro i t a a' h
    simp only [mul_pow] at h
    have := congrFun (R ⟨i, a⟩ ⟨i, a⟩ ⟨i, a'⟩ ⟨i, a⟩ (by simp only; rw [mul_left_cancel₀ (pow_ne_zero _ (hκ t).2) h])) ⟨i, a⟩
    by_contra n
    simp [Pi.single_apply, n] at this
  obtain ⟨i₀, t₀, G0⟩ : ∃ i t, G 0 i t := (g1 0).exists.elim fun _ h => ⟨_, _, h⟩
  have injb : Function.Injective fun x => b x ^ e := by
    intro x x' h
    have h1 := fib _ _ _ _ G0 (b x ^ e)
    have h2 : ∑ y with b y ^ e = b x ^ e, b y ^ 0 = ((Finset.univ.filter fun y => b y ^ e = b x ^ e).card : K) := by simp
    rw [h2] at h1
    obtain ⟨a, -, h3⟩ := one _ _ (inj i₀ t₀) _ (h1 ▸ Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨x, by simp⟩))
    have h4 := (hκ t₀).1
    rw [h3, pow_zero, mul_one] at h1
    rw [← h1, map_natCast, Complex.norm_natCast, Nat.cast_eq_one] at h4
    exact Finset.card_le_one.1 h4.le x (by simp) x' (by simpa using h.symm)
  choose f hf _ using fun a => cmp _ _ _ _ (fun j => (G0 j).symm) (inj i₀ t₀) injb a (by simpa using κ0 t₀)
  let a₀ : Fin (D i₀) := ⟨0, by have := hD i₀; omega⟩
  let a₁ : Fin (D i₀) := ⟨1, by have := hD i₀; omega⟩
  have key : ∀ r i t, G r i t → i = i₀ ∧ (b (f a₀) / be i₀ a₀) ^ e = γ t ^ e ∧ (b (f a₀) / be i₀ a₀) ^ r = κ t * γ t ^ r := by
    intro r i t h
    obtain ⟨c₀, x1, x2⟩ := cmp _ _ _ _ h injb (inj i t) (f a₀) (pow_ne_zero _ (b0 _))
    obtain ⟨c₁, y1, -⟩ := cmp _ _ _ _ h injb (inj i t) (f a₁) (pow_ne_zero _ (b0 _))
    have z0 := (hf a₀).trans x1
    have z1 := (hf a₁).trans y1
    simp only [mul_pow] at z0 z1 x1 x2
    have := congrFun (R ⟨i₀, a₀⟩ ⟨i, c₁⟩ ⟨i₀, a₁⟩ ⟨i, c₀⟩ (mul_left_cancel₀ (pow_ne_zero e (hκ t₀).2) (by
      simp only; linear_combination ((be i c₁ : K) ^ e) * z0 - ((be i c₀ : K) ^ e) * z1))) ⟨i₀, a₀⟩
    have n : (⟨i₀, a₀⟩ : Σ i, Fin (D i)) ≠ ⟨i₀, a₁⟩ := by simp [a₀, a₁]
    have w : (⟨i₀, a₀⟩ : Σ i, Fin (D i)) = ⟨i, c₀⟩ := by
      by_contra w
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, n, w, if_true, if_false, Pi.zero_apply] at this
      split_ifs at this <;> omega
    have w2 : be i₀ a₀ = be i c₀ := congrArg (fun p : Σ i, Fin (D i) => be p.1 p.2) w
    refine ⟨(congrArg Sigma.fst w).symm, ?_, ?_⟩
    · rw [div_pow, x1, w2]; simp
    · rw [div_pow, x2, w2, ← mul_assoc]; simp
  obtain ⟨i₁, t, G1⟩ : ∃ i t, G 1 i t := (g1 1).exists.elim fun _ h => ⟨_, _, h⟩
  obtain ⟨-, k1, k2⟩ := key _ _ _ G1
  rw [pow_one, pow_one] at k2
  rw [k2] at key k1
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((eventually_all_finset (Finset.range e)).2 fun r _ => g1 r)
  refine ⟨i₀, t, J * e, isOfFinOrder_iff_pow_eq_one.2 ⟨e, e1, mul_right_cancel₀ (pow_ne_zero e (hκ t).2) (by rw [← mul_pow, k1, one_mul])⟩, fun j hj => ?_⟩
  have := hJ (j / e) ((Nat.le_div_iff_mul_le e1).2 hj) (j % e) (Finset.mem_range.2 (Nat.mod_lt _ e1))
  rw [Nat.mod_add_div] at this
  obtain ⟨x1, x2, x3⟩ := key _ _ _ this
  refine ⟨x1, ?_⟩
  have p : ∀ y : K, y ^ j = y ^ (j % e) * (y ^ e) ^ (j / e) := fun y => by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [p, p (κ t * γ t), x2, x3, mul_assoc]
end PadicSections.G.FunctionFieldLanglands
