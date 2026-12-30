import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.GaussNorm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open IntermediateField Filter Topology Finset
open scoped Nat

section taylor
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {D : Derivation k Ω Ω} {v : AbsoluteValue Ω ℝ} {ρ : ℝ}

theorem iterate_leibniz (n : ℕ) (x y : Ω) :
    D^[n] (x * y) = ∑ i ∈ antidiagonal n, n.choose i.1 • (D^[i.1] x * D^[i.2] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => D^[i] x * D^[j] y), ← sum_add_distrib]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, D.leibniz, smul_eq_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hi).symm]
    ring

theorem apply_iterate_le {s : Set Ω} (hs : Set.MapsTo D s s) (hρ : 0 ≤ ρ) (h : ∀ x ∈ s, v (D x) ≤ ρ * v x)
    {x : Ω} (hx : x ∈ s) (n : ℕ) : v (D^[n] x) ≤ v x * ρ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => grw [Function.iterate_succ_apply', h _ (hs.iterate n hx), ih]; exact le_of_eq (by ring)

theorem exists_last_max {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (h : 0 < a 0) :
    ∃ i, (∀ j, a j ≤ a i) ∧ ∀ j > i, a j < a i := by
  have fin : {j | ¬a j < a 0}.Finite := eventually_cofinite.1 (Nat.cofinite_eq_atTop ▸ ha.eventually_lt_const h)
  obtain ⟨i, hi, hmax⟩ := Set.exists_max_image _ (fun j => toLex (a j, j)) fin ⟨0, lt_irrefl _⟩
  simp only [Prod.Lex.toLex_le_toLex] at hmax
  exact ⟨i, fun j => by have := hmax j; grind, fun j _ => by have := hmax j; grind⟩

variable (hv : IsNonarchimedean v)
include hv

theorem apply_sum_le_of_le {ι : Type} {s : Finset ι} {f : ι → Ω} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i ∈ s, v (f i) ≤ K) : v (∑ i ∈ s, f i) ≤ K :=
  sum_induction _ (v · ≤ K) (fun a b ha hb => (hv a b).trans (max_le ha hb)) (by simpa) h

theorem apply_iterate_mul_le {x y : Ω} {K K' : ℝ} {n : ℕ} (hx : ∀ i ≤ n, v (D^[i] x) ≤ K * ρ ^ i)
    (hy : ∀ i ≤ n, v (D^[i] y) ≤ K' * ρ ^ i) : v (D^[n] (x * y)) ≤ K * K' * ρ ^ n := by
  have (i j) (h : i + j = n) : v (D^[i] x * D^[j] y) ≤ K * K' * ρ ^ n := by
    rw [map_mul, ← h, pow_add, mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg (hx i (by omega)) (hy j (by omega)) (v.nonneg _)
      ((v.nonneg _).trans (hy j (by omega)))
  have hK := (v.nonneg _).trans (this n 0 rfl)
  rw [iterate_leibniz]
  refine apply_sum_le_of_le hv hK fun i hi => ?_
  simpa using apply_sum_le_of_le hv (s := range (n.choose i.1)) hK fun _ _ => this _ _ (mem_antidiagonal.1 hi)

variable (D) in
def growthRing (hρ : 0 ≤ ρ) : Subsemiring Ω where
  carrier := {x | ∃ K, ∀ n, v (D^[n] x) ≤ K * ρ ^ n}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by rintro (_ | n) <;> simp [hρ]⟩
  add_mem' := fun ⟨K, h⟩ ⟨K', h'⟩ => ⟨K + K', fun n => by grw [iterate_map_add, v.add_le, h, h', add_mul]⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, fun _ => apply_iterate_mul_le hv (fun i _ => h i) fun i _ => h' i⟩

theorem mem_growthRing (hρ : 0 ≤ ρ) {ι : Type} [Fintype ι] {e : ι → Ω} (a : ι → ι → Ω)
    (he : ∀ i, D (e i) = ∑ j, a i j * e j) (ha : ∀ i j n, v (D^[n] (a i j)) ≤ ρ * ρ ^ n) (i : ι) :
    e i ∈ growthRing D hv hρ := by
  refine ⟨∑ j, v (e j), fun n => ?_⟩
  induction n using Nat.case_strong_induction_on generalizing i with
  | hz => simpa using single_le_sum (fun j _ => v.nonneg (e j)) (mem_univ i)
  | hi n ih =>
    rw [Function.iterate_succ_apply, he, ← D.coeFn_coe, ← Module.End.coe_pow, map_sum, Module.End.coe_pow]
    exact apply_sum_le_of_le hv (by positivity) fun j _ =>
      (apply_iterate_mul_le hv (fun m _ => ha i j m) fun m hm => ih m hm j).trans_eq (by ring)

theorem apply_derivation_le [CharZero Ω] {c : ℝ} (hc : 0 < c) (hfac : ∀ n : ℕ, c ^ n ≤ v n !) (hρ : 0 < ρ)
    {x : Ω} (hx : x ∈ growthRing D hv hρ.le) (hx' : x⁻¹ ∈ growthRing D hv hρ.le) :
    v (D x) ≤ 2 * ρ / c * v x := by
  obtain rfl | h0 := eq_or_ne x 0
  · simp
  let a (y : Ω) (n : ℕ) := v (D^[n] y / n !) * (c / (2 * ρ)) ^ n
  have last {y} (hy : y ∈ growthRing D hv hρ.le) (h0 : y ≠ 0) := exists_last_max (a := a y) (by
    obtain ⟨K, hK⟩ := hy
    refine squeeze_zero (g := fun n => K * 2⁻¹ ^ n) (fun n => by positivity) (fun n => ?_)
      (mul_zero K ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul K)
    simp only [a, map_div₀]
    grw [← hfac, hK]
    simp only [div_pow, mul_pow, inv_pow]
    exact le_of_eq (by field_simp)) (by simpa [a])
  obtain ⟨i, hi, hi'⟩ := last hx h0
  obtain ⟨j, hj, hj'⟩ := last hx' (inv_ne_zero h0)
  obtain rfl | hpos := i.eq_zero_or_pos
  · have : v (D x) * (c / (2 * ρ)) ≤ v x := by simpa [a] using hi 1
    field_simp at this ⊢
    linarith
  have posi : 0 < a x i := lt_of_lt_of_le (by simpa [a]) (hi 0)
  have posj : 0 < a x⁻¹ j := lt_of_lt_of_le (by simpa [a]) (hj 0)
  let f (m : ℕ × ℕ) := D^[m.1] x / m.1 ! * (D^[m.2] x⁻¹ / m.2 !)
  have hf (m n) (h : m + n = i + j) : v (f (m, n)) = a x m * a x⁻¹ n / (c / (2 * ρ)) ^ (i + j) := by
    simp only [a, f, map_mul, ← h, pow_add]
    field_simp
  have zero : ∑ m ∈ antidiagonal (i + j), f m = 0 := by
    have : D^[i + j] (x * x⁻¹) / (i + j)! = 0 := by
      rw [mul_inv_cancel₀ h0, show i + j = i + j - 1 + 1 by omega]
      simp
    rw [← this, iterate_leibniz, sum_div]
    refine sum_congr rfl fun m hm => ?_
    rw [← mem_antidiagonal.1 hm, nsmul_eq_mul, Nat.cast_add_choose]
    have (n : ℕ) : (n ! : Ω) ≠ 0 := mod_cast n.factorial_ne_zero
    simp only [f]
    field_simp [this]
  rw [← sum_erase_add _ _ (a := (i, j)) (by simp), add_eq_zero_iff_eq_neg] at zero
  refine absurd ((congrArg v zero).trans (v.map_neg _)) (ne_of_lt ?_)
  refine sum_induction _ (v · < _) (fun a b ha hb => (hv a b).trans_lt (max_lt ha hb))
    (by rw [hf i j rfl, map_zero]; positivity) fun ⟨m, n⟩ hm => ?_
  obtain ⟨hne, hm⟩ : ¬(m = i ∧ n = j) ∧ m + n = i + j := by simpa using hm
  rw [hf m n hm, hf i j rfl]
  gcongr ?_ / _
  obtain h | h : i < m ∨ j < n := by omega
  · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hi' m h) (hj n) (by positivity) posj
  · exact mul_lt_mul' (hi m) (hj' n h) (by positivity) posi

end taylor

section derivative
variable {k F Ω : Type} [Field k] [CharZero k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω]

open Polynomial KaehlerDifferential algebraAdjoinAdjoin in
theorem derivative_parameter (t : Ω) [ht : IsParameter k t] : derivative k t t = 1 := by
  have := ht.isAlgebraic
  let A := Algebra.adjoin k {t}
  have : Algebra.FormallyEtale k⟮t⟯ Ω := .of_isSeparable _ _
  have : Algebra.FormallyEtale A k⟮t⟯ := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallyEtale A Ω := .comp A k⟮t⟯ Ω
  let e := algEquivOfTranscendental k t ht.transcendental
  let : Algebra k[X] Ω := (aeval t).toRingHom.toAlgebra
  let : Algebra k[X] A := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k k[X] Ω := .of_algHom (aeval t)
  have : IsScalarTower k[X] A Ω := .of_algebraMap_eq fun f => by simp [RingHom.algebraMap_toAlgebra, e]
  have : Algebra.FormallyEtale k[X] A := .of_equiv (.ofBijective (Algebra.ofId _ _) e.bijective)
  have : Algebra.FormallyEtale k[X] Ω := .comp k[X] A Ω
  have h := tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k k[X] Ω X
  rw [show algebraMap k[X] Ω X = t from aeval_X t] at h
  let e := (tensorKaehlerEquivOfFormallyEtale k k[X] Ω).symm ≪≫ₗ
    (polynomialEquiv k).baseChange _ Ω _ _ ≪≫ₗ TensorProduct.AlgebraTensorModule.rid _ _ _
  have h : ∃ D : Derivation k Ω Ω, D t = 1 := ⟨e.toLinearMap.compDer (D k Ω), by simp [e, h]⟩
  simpa only [Rigidity.derivative, h, ↓reduceDIte] using h.choose_spec

theorem algebraMap_derivative [IsFunctionField k F] [Algebra F Ω] [IsScalarTower k F Ω]
    [Algebra.IsAlgebraic F Ω] (t : F) [ht : IsParameter k t] (f : F) :
    algebraMap F Ω (derivative k t f) = derivative k (algebraMap F Ω t) (algebraMap F Ω f) := by
  simpa [derivative_parameter, Algebra.smul_def] using
    (derivation_apply ((derivative k (algebraMap F Ω t)).compAlgebraMap F) ht.transcendental f).symm

end derivative

variable {k F Ω : Type} [NormedField k] [IsUltrametricDist k] {p : ℕ} [Fact p.Prime] (hp : ‖(p : k)‖ < 1)
include hp

theorem pow_le_norm_factorial (n : ℕ) : ‖(p : k)‖ ^ n ≤ ‖(n ! : k)‖ := by
  have prime : p.Prime := Fact.out
  obtain ⟨a, b, h⟩ := Nat.isCoprime_iff_coprime.2 (Nat.coprime_ordCompl prime n.factorial_ne_zero)
  rw [← Nat.ordProj_mul_ordCompl_eq_self n ! p]
  generalize ordCompl[p] n ! = m at h
  have := IsUltrametricDist.norm_add_le_max (a * p : k) (b * m)
  rw [show (a * p + b * m : k) = 1 by simpa using congrArg (Int.cast (R := k)) h, norm_one] at this
  grw [norm_mul, norm_mul, IsUltrametricDist.norm_intCast_le_one, IsUltrametricDist.norm_intCast_le_one] at this
  have : 1 ≤ ‖(m : k)‖ := by simpa [hp.not_ge] using this
  grw [Nat.cast_mul, norm_mul, ← this, mul_one, Nat.cast_pow, norm_pow, Nat.factorization_def _ prime]
  exact pow_le_pow_of_le_one (norm_nonneg _) hp.le (padicValNat_factorial_le p n)

variable [CharZero k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω]

theorem IsGaussValuation.apply_derivative_le {t x : Ω} {v : AbsoluteValue Ω ℝ} (hv : IsGaussValuation k t v)
    {ρ : ℝ} (hρ : 0 < ρ) (hx : x ∈ growthRing (derivative k t) hv.1 hρ.le)
    (hx' : x⁻¹ ∈ growthRing (derivative k t) hv.1 hρ.le) : v (derivative k t x) ≤ 2 * ρ / ‖(p : k)‖ * v x := by
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine apply_derivation_le hv.1 (by simp [NeZero.ne p]) (fun n => ?_) hρ hx hx'
  rw [← map_natCast (algebraMap k Ω), hv.map_algebraMap]
  exact pow_le_norm_factorial hp n

variable [IsAlgClosed k] [IsFunctionField k F] (t : F) [IsParameter k t]

theorem exists_apply_derivative_le :
    ∃ K > 0, ∀ v, IsGaussValuation k t v → ∀ f : F, v (derivative k t f) ≤ K * v f := by
  have := IsFunctionField.finiteDimensional_adjoin (IsParameter.transcendental (k := k) (t := t))
  have pos : 0 < ‖(p : k)‖ := by simp [NeZero.ne p]
  let e := Module.finBasis k⟮t⟯ F
  let a i j : F := e.repr (derivative k t (e i)) j
  obtain ⟨ρ, hρ, ha⟩ := ((eventually_ge_atTop (1 : ℝ)).and (eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_ge_atTop (gaussNorm k t (a i j)))).exists
  have ρpos : 0 < ρ := by linarith
  refine ⟨2 * ρ / ‖(p : k)‖, by positivity, fun v hv => ?_⟩
  have mul {x y : F} (hx : v (derivative k t x) ≤ v x) (hy : v (derivative k t y) ≤ v y) :
      v (derivative k t (x * y)) ≤ v (x * y) := by
    grw [Derivation.leibniz, hv.1 _ _, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hx, hy]
    simp [mul_comm]
  have poly (f : Polynomial k) : v (derivative k t (f.aeval t)) ≤ v (f.aeval t) := by
    rw [(IsAlgClosed.splits f).eq_prod_roots, map_mul, map_multiset_prod]
    refine mul (by simp) (Multiset.prod_induction (fun x => v (derivative k t x) ≤ v x) _ (fun _ _ => mul) (by simp) ?_)
    simp only [Multiset.map_map, Multiset.forall_mem_map_iff]
    simp [derivative_parameter, hv.map_sub]
  have base (x : k⟮t⟯) := apply_iterate_le (D := derivative k t) (v := v) (s := k⟮t⟯) (fun x hx => by
    induction hx using adjoin_induction with
    | mem x hx => simp [Set.eq_of_mem_singleton hx, derivative_parameter]
    | algebraMap => simp
    | add _ _ _ _ h h' => simpa using add_mem h h'
    | inv _ hx h => simpa [Derivation.leibniz_inv] using mul_mem (inv_mem (pow_mem hx 2)) h
    | mul _ _ hx hy h h' => simpa using add_mem (mul_mem hx h') (mul_mem hy h)) ρpos.le (fun x hx => by
    obtain ⟨f, g, rfl⟩ := (mem_adjoin_simple_iff k x).1 hx
    grw [← hρ, one_mul, div_eq_mul_inv]
    refine mul (poly f) ?_
    grw [Derivation.leibniz_inv, smul_eq_mul, map_mul, poly g]
    by_cases h : v (g.aeval t) = 0 <;> simp [sq, h]) x.2
  have mem (f : F) : f ∈ growthRing (derivative k t) hv.1 ρpos.le := by
    rw [← e.sum_repr f]
    refine sum_mem fun i _ => Subsemiring.mul_mem _ ⟨_, base _⟩
      (mem_growthRing hv.1 _ a (fun i => (e.sum_repr _).symm) (fun i j n => (base _ n).trans ?_) i)
    gcongr
    exact (hv.le_gaussNorm _).trans (ha i j)
  exact fun f => hv.apply_derivative_le hp ρpos (mem _) (mem _)

theorem exists_logDerivative_le : ∃ K > 0, ∀ f : F, gaussNorm k t (derivative k t f / f) ≤ K := by
  obtain ⟨K, hK, h⟩ := exists_apply_derivative_le hp t
  refine ⟨K, hK, fun f => ?_⟩
  obtain ⟨v, hv, e⟩ := exists_eq_gaussNorm k t (derivative k t f / f)
  exact e ▸ (map_div₀ v _ _).trans_le (div_le_of_le_mul₀ (v.nonneg _) hK.le (h v hv f))

variable (Ω) [Algebra F Ω] [IsScalarTower k F Ω] [Algebra.IsAlgebraic F Ω]

theorem exists_apply_iterate_le : ∃ K > 0, ∀ ρ ≥ K, ∀ v, IsGaussValuation k (algebraMap F Ω t) v → ∀ f n,
    v ((derivative k (algebraMap F Ω t))^[n] (algebraMap F Ω f)) ≤ v (algebraMap F Ω f) * ρ ^ n := by
  obtain ⟨K, hK, h⟩ := exists_apply_derivative_le hp t
  refine ⟨K, hK, fun ρ hρ v hv f => apply_iterate_le (s := Set.range (algebraMap F Ω)) ?_ (by linarith) ?_ ⟨f, rfl⟩⟩
  all_goals rintro _ ⟨f, rfl⟩; rw [← algebraMap_derivative]
  · exact ⟨_, rfl⟩
  grw [hρ]
  refine h (v.comp (algebraMap F Ω).injective) ⟨fun a b => ?_, fun c => ?_, fun c => ?_⟩ f
  all_goals simp only [show ∀ x, v.comp (algebraMap F Ω).injective x = v (algebraMap F Ω x) from fun _ => rfl]
  · simpa using hv.1 (algebraMap F Ω a) (algebraMap F Ω b)
  · simpa [← IsScalarTower.algebraMap_apply] using hv.map_algebraMap c
  · simpa [← IsScalarTower.algebraMap_apply] using hv.map_sub c

theorem exists_logDerivative_le_of_roots : ∃ K > 0, ∀ L : IntermediateField F Ω, FiniteDimensional F L →
    ∃ n : ℕ, ∀ f ∈ adjoin F (↑L ∪ {y : Ω | y ^ p ^ n ∈ Set.range (algebraMap F Ω)}),
      gaussNorm k (algebraMap F Ω t) (derivative k (algebraMap F Ω t) f / f) ≤ K / ‖(p : k)‖ ^ n := by
  obtain ⟨K, hK, hF⟩ := exists_apply_iterate_le Ω hp t
  have pos : 0 < ‖(p : k)‖ := by simp [NeZero.ne p]
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine ⟨2 * K / ‖(p : k)‖, by positivity, fun L _ => ?_⟩
  have := IsFunctionField.of_finite k F L
  have := IsScalarTower.to₁₃₄ k F L Ω
  obtain ⟨K', hK', hL⟩ := exists_apply_iterate_le Ω hp (algebraMap F L t)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hK hK') hp
  refine ⟨n, fun f hf => ?_⟩
  obtain ⟨v, hv, e⟩ := exists_eq_gaussNorm k (algebraMap F Ω t) (derivative k (algebraMap F Ω t) f / f)
  have hρ : 0 < K / ‖(p : k)‖ ^ n := by positivity
  have base := hF _ (le_div_self hK.le (pow_pos pos n) (pow_le_one₀ pos.le hp.le)) v hv
  let A : Subalgebra F Ω := ⟨growthRing (derivative k (algebraMap F Ω t)) hv.1 hρ.le, fun x => ⟨_, base x⟩⟩
  have mem : (adjoin F (↑L ∪ {y : Ω | y ^ p ^ n ∈ Set.range (algebraMap F Ω)})).toSubalgebra ≤ A := by
    rw [adjoin_toSubalgebra, Algebra.adjoin_le_iff]
    rintro y (hy | ⟨x, hx⟩)
    · exact ⟨_, hL _ (by rw [lt_div_iff₀' hK'] at hn; exact (le_div_iff₀ (by positivity)).2 hn.le) v hv ⟨y, hy⟩⟩
    refine mem_growthRing hv.1 hρ.le (e := fun _ : Unit => y)
      (fun _ _ => algebraMap F Ω (derivative k t x / x / (p ^ n : ℕ))) (fun _ => ?_) (fun _ _ m => ?_) ()
    · obtain rfl | hy := eq_or_ne y 0
      · simp
      simp only [map_div₀, algebraMap_derivative, hx, map_natCast, Derivation.leibniz_pow, Fintype.sum_unique,
        nsmul_eq_mul, smul_eq_mul]
      rw [← pow_sub_one_mul (NeZero.ne (p ^ n)) y]
      have : ((p ^ n : ℕ) : Ω) ≠ 0 := NeZero.ne _
      field_simp
    grw [base]
    simp only [map_div₀, algebraMap_derivative, map_natCast]
    rw [← map_natCast (algebraMap k Ω), hv.map_algebraMap, Nat.cast_pow, norm_pow]
    gcongr
    exact div_le_of_le_mul₀ (v.nonneg _) hK.le (by simpa [mul_comm] using hF K le_rfl v hv x 1)
  rw [← e, map_div₀]
  exact div_le_of_le_mul₀ (v.nonneg _) (by positivity)
    ((hv.apply_derivative_le hp hρ (mem hf) (mem (IntermediateField.inv_mem _ hf))).trans_eq (by ring))

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
