import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.NoInertia
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.CanonicalGenerators

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
variable {k k' Z Z' : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Z] [Algebra (RatFunc k) Z] [FiniteDimensional (RatFunc k) Z] [Algebra k Z] [IsScalarTower k (RatFunc k) Z]
  [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] [Field Z'] [Algebra (RatFunc k') Z'] [FiniteDimensional (RatFunc k') Z'] [Algebra k' Z'] [IsScalarTower k' (RatFunc k') Z']
  {ι : Z →+* Z'} (ce : IsConstExt k k' ι) {X : ValuationSubring k'} (h1 : ∀ c ∈ X, ∃ a, X.valuation (c - algebraMap k k' a) < 1)
  (h2 : ∀ a z, X.valuation a < 1 → z ≠ 0 → ∃ n : ℕ, X.valuation a ^ n < X.valuation z) {w : ValuationSubring Z'} (o : Gd ι X w) {y : Place k Z}
theorem place_exists_pow_div_mem (V : Place k Z) {a z : Z} (h : V.1.valuation a < 1) (n : z ≠ 0) : ∃ m : ℕ, a ^ (m + 1) / z ∈ V.1 := by
  obtain rfl | a0 := eq_or_ne a 0
  · exact ⟨0, by simp⟩
  have := ((val_lt_one_iff V a).1 h).resolve_left a0
  exact ⟨(ord V z).toNat, by rw [mem_iff_ord, ord_div V (pow_ne_zero _ a0) n, ord_pow]; push_cast; nlinarith [Int.self_le_toNat (ord V z), Int.natCast_nonneg (ord V z).toNat]⟩
theorem place_eq_of_le₂ {V W : Place k Z} (h : V.1 ≤ W.1) : V = W := Subtype.ext (h.antisymm fun g m => by_contra fun n => W.2.2 (top_unique fun s _ => by
  obtain rfl | s0 := eq_or_ne s 0
  · exact zero_mem _
  have g0 : g ≠ 0 := fun e => n (e ▸ zero_mem _)
  obtain ⟨j, e⟩ := place_exists_pow_div_mem V (a := g⁻¹) (V.1.mem_nonunits_iff.1 (V.1.mem_nonunits_iff_or.2 (.inr (by rwa [inv_inv])))) (inv_ne_zero s0)
  convert mul_mem (h e) (pow_mem m (j + 1)) using 1
  rw [inv_pow]; field_simp))
theorem place_exists_valuation_sub_algebraMap_lt_one (V : Place k Z) {g} (m : g ∈ V.1) : ∃ c, V.1.valuation (g - algebraMap k Z c) < 1 :=
  (ord_value V one_ne_zero (ord_one V) (.inr ((mem_iff_ord V g).1 m))).imp fun c e => (val_lt_one_iff V _).2 (Algebra.algebraMap_eq_smul_one (A := Z) c ▸ e)
variable (ι X y) in
def ReducesToPlace (u : Place k' Z') : Prop := u.1.comap ι = y.1 ∨ ∃ φ : Z →ₐ[k] k', IsVal ι u φ ∧ ∀ g ∈ y.1, φ g ∈ X
variable (k' ι w) in
def IsReductionUpToConstant (f : Z') (g : Z) : Prop := g ≠ 0 ∧ ∃ c, algebraMap k' Z' c * f / ι g ∈ valuationPrincipalUnits w
theorem Rd_mul_zpow {k' Z Z' : Type} [Field k'] [Field Z] [Field Z'] [Algebra k' Z'] {ι : Z →+* Z'} {w} {f f' g g'} (a : IsReductionUpToConstant k' ι w f g) (b : IsReductionUpToConstant k' ι w f' g') (n : ℤ) :
    f ≠ 0 ∧ IsReductionUpToConstant k' ι w (f * f' ^ n) (g * g' ^ n) := let ⟨x, c, u⟩ := a; let ⟨y, d, v⟩ := b
  ⟨fun e => by simpa [e] using valuation_eq_one_of_mem_principalUnits u, mul_ne_zero x (zpow_ne_zero _ y), c * d ^ n, by
    convert mul_mem u (zpow_mem_valuationPrincipalUnits v n) using 1; simp only [map_mul, map_zpow₀, div_zpow, mul_zpow]; ring⟩
include ce h1 o
omit [CharZero k'] [IsAlgClosed k'] [FiniteDimensional (RatFunc k') Z'] [IsScalarTower k' (RatFunc k') Z'] in
theorem Rd_ord_eq {f g g'} (a : IsReductionUpToConstant k' ι w f g) (b : IsReductionUpToConstant k' ι w f g') : ord y g = ord y g' := by
  obtain ⟨f0, g0, c, u⟩ := Rd_mul_zpow a b (-1)
  rw [zpow_neg_one, mul_inv_cancel₀ f0, mul_one, div_mem_valuationPrincipalUnits_iff (valuation_map_eq_one_of_ne_zero ι o.2 g0)] at u
  obtain ⟨d, e⟩ := h1 c ((o.1 c).2 (sub_add_cancel (algebraMap k' Z' c) (ι _) ▸ add_mem (w.mem_of_valuation_le_one _ u.le) (o.2 _)))
  rw [← valuation_map_lt_one_iff₆ _ o.1, map_sub, ← ce.const] at e
  have := congrArg (ord y) (eq_of_valuation_map_sub_lt_one ι o.2 (sub_sub_sub_cancel_left _ _ (algebraMap k' Z' c) ▸ w.valuation.map_sub_lt u e))
  rw [ord_const, ord_mul y a.1 (zpow_ne_zero _ b.1), ord_zpow] at this
  omega
theorem ord_reduction_nonneg (S : Finset (Place k' Z')) {f g} (r : IsReductionUpToConstant k' ι w f g) (h : ∀ u, ReducesToPlace ι X y u → 0 ≤ ord u f) (s : ∀ u (φ : Z →ₐ[k] k'), IsVal ι u φ → u ∉ S → 0 ≤ ord u f) : 0 ≤ ord y g := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨c, g', m, g0, e⟩ := exists_mul_div_mem_principalUnits_of_mem_span ce.const h1 { carrier := y.1, add_mem' := add_mem, zero_mem' := zero_mem _, smul_mem' := fun c _ m => Algebra.smul_def (A := Z) c _ ▸ mul_mem (y.2.1 c) m }
      (Submodule.span_mono (Set.image_mono fun z m => m.elim (· ▸ zero_mem y.1) fun m => (mem_iff_ord y z).2 (le_trans (by simpa [principal_divisor_apply_eq_ord] using h _ (.inl (pt_up_over ce y))) (m y)))
        (((ext k' Z' ι ce).2 ((-dv k' f).comapDomain _ (pt_up_inj ce).injOn) (ex_up ce _) (fun _ V e => pt_up_eq ce e ▸ ex_up_apply_up ce _ V) fun _ => ex_up_apply_not ce _).2.2.2.1.ge (.inr fun u => by
          by_cases e : ∃ V : Place k Z, Over ι u V
          · obtain ⟨V, e⟩ := e
            simp [pt_up_eq ce e, ex_up_apply_up, principal_divisor_apply_eq_ord]
          · rw [ex_up_apply_not ce _ (not_exists.1 e)]
            exact let ⟨φ, e⟩ := (ex_pts ce (not_exists.1 e)).1; s u φ e (by simp)))) (Rd_mul_zpow r r 0).1
    exact Rd_ord_eq ce h1 o r ⟨g0, c, e w o⟩ ▸ (mem_iff_ord y _).1 m
  | insert v S _ i =>
    by_cases d : ReducesToPlace ι X y v ∨ ∀ φ : Z →ₐ[k] k', ¬ IsVal ι v φ
    · exact i r h fun u φ a b => (em (u = v)).elim (fun e => h u (e ▸ d.resolve_right fun n => n φ (e ▸ a))) fun n => s u φ a (by simp [n, b])
    push Not at d
    obtain ⟨d, φ, a⟩ := d
    obtain ⟨z, z1, z2⟩ : ∃ z ∈ y.1, φ z ∉ X := by by_contra! n; exact d (.inr ⟨φ, a, n⟩)
    have z0 : φ z ≠ 0 := fun e => z2 (e ▸ zero_mem _)
    have e : IsReductionUpToConstant k' ι w (ι z - algebraMap k' Z' (φ z)) 1 := ⟨one_ne_zero, -(φ z)⁻¹, by
      show w.valuation _ < 1
      rw [map_one, div_one, mul_sub, ← map_mul, neg_mul, inv_mul_cancel₀ z0, map_neg _ 1, map_one, sub_neg_eq_add, add_sub_cancel_right, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le ((valuation_map_lt_one_iff₆ _ o.1 _).2 (by
        rw [Valuation.map_neg]; exact X.mem_nonunits_iff.1 (X.mem_nonunits_iff_or.2 (.inr (by rwa [inv_inv]))))) (w.valuation_le_one ⟨_, o.2 z⟩)⟩
    have e0 := (Rd_mul_zpow e e 0).1
    obtain ⟨f0, r'⟩ := Rd_mul_zpow r e (-ord v f).toNat
    have t : ∀ u : Place k' Z', ι z ∈ u.1 → 0 ≤ ord u f → 0 ≤ ord u (f * (ι z - algebraMap k' Z' (φ z)) ^ ((-ord v f).toNat : ℤ)) := fun u m n => by
      rw [ord_mul u f0 (zpow_ne_zero _ e0), ord_zpow]
      exact add_nonneg n (mul_nonneg (by positivity) ((mem_iff_ord u _).1 (sub_mem m (u.2.1 _))))
    have t' : ∀ u (ψ : Z →ₐ[k] k'), IsVal ι u ψ → ι z ∈ u.1 := fun u ψ b => sub_add_cancel (ι z) (algebraMap k' Z' (ψ z)) ▸ add_mem (u.1.mem_of_valuation_le_one _ (b z).le) (u.2.1 _)
    rw [one_zpow, mul_one] at r'
    refine i r' (fun u b => t u (b.elim (fun e => e.ge z1) fun ⟨ψ, b, _⟩ => t' u ψ b) (h u b)) fun u ψ b c => ?_
    obtain rfl | n := eq_or_ne u v
    · have := ((val_lt_one_iff u _).1 (a z)).resolve_left e0
      rw [ord_mul u f0 (zpow_ne_zero _ e0), ord_zpow]
      nlinarith [Int.self_le_toNat (-ord u f), Int.natCast_nonneg (-ord u f).toNat]
    exact t u (t' u ψ b) (s u ψ b (by simp [n, c]))
include h2 in
theorem exists_reduction_ord_eq_one_of_reducesToPlace {u} (d : ReducesToPlace ι X y u) : ∃ f g, IsReductionUpToConstant k' ι w f g ∧ ord y g = 1 ∧ ord u f = 1 ∧ ∀ v ≠ u, ReducesToPlace ι X y v → ord v f = 0 := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm y
  have t1 := ord_unif y ht
  have tm := (mem_iff_ord y t).2 (by omega)
  have no : ∀ {v} {φ : Z →ₐ[k] k'}, IsVal ι v φ → ∀ V : Place k Z, ¬ Over ι v V := fun {v φ} a => ((pts k' Z' ι ce).2 v).1.2 ⟨φ, a⟩
  rcases d with d | ⟨φ, a, b⟩
  · exact ⟨ι t, t, ⟨ht.1, 1, by simp [ht.1, one_mem]⟩, t1, (pt_ord ce d t).trans t1, fun v n e => e.elim (fun e => (n ((pt_up_eq ce e).trans (pt_up_eq ce d).symm)).elim)
      fun ⟨_, e, _⟩ => ex_ord_not ce (no e) ht.1⟩
  have s : X.valuation (φ t) < 1 := by
    obtain ⟨c, e⟩ := h1 _ (b t tm)
    obtain rfl | c0 := eq_or_ne c 0
    · simpa using e
    have := y.1.valuation.map_sub_eq_of_lt_right (ht.2.1.trans_eq (valuation_map_eq_one_of_ne_zero _ y.2.1 c0).symm)
    rw [valuation_map_eq_one_of_ne_zero _ y.2.1 c0] at this
    rw [← φ.commutes, ← map_sub, ← X.mem_nonunits_iff, X.mem_nonunits_iff_or, ← map_inv₀, map_eq_zero] at e
    exact (e.elim (fun e => by simp [e] at this) (· (b _ (y.1.mem_of_valuation_le_one _ (by rw [map_inv₀, this, inv_one]))))).elim
  have r : IsReductionUpToConstant k' ι w (ι t - algebraMap k' Z' (φ t)) t := ⟨ht.1, 1, (div_mem_valuationPrincipalUnits_iff (valuation_map_eq_one_of_ne_zero ι o.2 ht.1)).2 (by simpa using (valuation_map_lt_one_iff₆ _ o.1 _).2 s)⟩
  have un : ∀ (v : Place k' Z') c, c ≠ φ t → v.1.valuation (ι t - algebraMap k' Z' c) < 1 → ord v (ι t - algebraMap k' Z' (φ t)) = 0 := fun v c n e => le_antisymm (not_lt.1 fun l =>
    n (eq_of_valuation_map_sub_lt_one _ v.2.1 (sub_sub_sub_cancel_left _ _ (ι t) ▸ v.1.valuation.map_sub_lt ((val_lt_one_iff v _).2 (.inr l)) e))) ((mem_iff_ord v _).1 (sub_mem
      (sub_add_cancel (ι t) (algebraMap k' Z' c) ▸ add_mem (v.1.mem_of_valuation_le_one _ e.le) (v.2.1 c)) (v.2.1 _)))
  refine ⟨_, t, r, t1, ?_, fun v n e => e.elim (fun e => un v 0 ((map_ne_zero φ).2 ht.1).symm (by simpa using (isUnif_over_thm ce e ht).2.1)) fun ⟨ψ, e, m⟩ => un v _ (fun q => n ?_) (e t)⟩
  · have := ((val_lt_one_iff u _).1 (a t)).resolve_left (Rd_mul_zpow r r 0).1
    have x := (ordw_dx_eq_ord_sub_one u (f := ι t - algebraMap k' Z' (φ t)) (by omega)).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero, dx_constExt_comm ce, ordw_constExt_eq_zero_of_not_over ce (no a) (ordw_dx_eq_ord_sub_one y (by omega)).1] at x
    omega
  have x : ∀ n : ℕ, ∀ g ∈ y.1, X.valuation (ψ g - φ g) ≤ X.valuation (φ t) ^ n := fun n => by
    induction n with
    | zero => exact fun g z => pow_zero (X.valuation _) ▸ X.valuation_le_one ⟨_, sub_mem (m g z) (b g z)⟩
    | succ n i =>
      intro g z
      obtain ⟨c, z⟩ := place_exists_valuation_sub_algebraMap_lt_one y z
      rw [show g = (g - algebraMap k Z c) / t * t + algebraMap k Z c by simp [ht.1], map_add, map_add, ψ.commutes, φ.commutes, add_sub_add_right_eq_sub, map_mul, map_mul, q, ← sub_mul,
        map_mul, pow_succ]
      exact mul_le_mul_left (i _ (y.1.mem_of_valuation_le_one _ (by rw [map_div₀]; exact div_le_one_of_le₀ (ht.2.2 _ z) zero_le))) _
  replace x : ∀ g ∈ y.1, ψ g = φ g := fun g z => by_contra fun n => let ⟨j, l⟩ := h2 _ _ s (sub_ne_zero.2 n); l.not_ge (x j g z)
  obtain rfl : ψ = φ := AlgHom.ext fun g => (y.1.mem_or_inv_mem g).elim (x g) fun z => by simpa using x _ z
  exact ((pts k' Z' ι ce).1 ψ).unique e a
include h2 in
theorem dvd_ord_reduction_sub_ord {N : ℤ} {u} (d : ReducesToPlace ι X y u) {f g} (r : IsReductionUpToConstant k' ι w f g) (h : ∀ v ≠ u, ReducesToPlace ι X y v → N ∣ ord v f) : N ∣ ord y g - ord u f := by
  classical
  have key : ∀ (S : Finset (Place k' Z')) f g, IsReductionUpToConstant k' ι w f g → (∀ v ∈ S, ReducesToPlace ι X y v) → (∀ v ∉ S, ReducesToPlace ι X y v → ord v f = 0) → ord y g = ∑ v ∈ S, ord v f := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      intro f g r _ z
      have t := fun f g (r : IsReductionUpToConstant k' ι w f g) h => ord_reduction_nonneg ce h1 o (y := y) (ord_finite f).toFinset r h fun u _ _ n => by simp_all
      have := t _ _ (Rd_mul_zpow (f := 1) (g := 1) ⟨one_ne_zero, 1, by simp⟩ r (-1)).2 fun v e => by simp [ord_inv, z v (by simp) e]
      exact le_antisymm (by simpa [ord_inv] using this) (t f g r fun v e => (z v (by simp) e).ge)
    | insert a S n i =>
      intro f g r s z
      obtain ⟨f', g', r', a1, a2, a3⟩ := exists_reduction_ord_eq_one_of_reducesToPlace ce h1 h2 o (s a (by simp))
      obtain ⟨f0, q⟩ := Rd_mul_zpow r r' (-ord a f)
      have := i _ _ q (fun v m => s v (by simp [m])) fun v m e => by
        rw [ord_mul v f0 (zpow_ne_zero _ (Rd_mul_zpow r' r' 0).1), ord_zpow]
        obtain rfl | x := eq_or_ne v a
        exacts [by simp [a2], by simp [a3 v x e, z v (by simp [x, m]) e]]
      rw [ord_mul y r.1 (zpow_ne_zero _ r'.1), ord_zpow, a1, Finset.sum_congr rfl (g := fun v => ord v f) fun v m => by
        rw [ord_mul v f0 (zpow_ne_zero _ (Rd_mul_zpow r' r' 0).1), ord_zpow, a3 v (fun e => n (e ▸ m)) (s v (by simp [m])), mul_zero, add_zero]] at this
      rw [Finset.sum_insert n]; omega
  rw [key (insert u ((ord_finite f).toFinset.filter fun v => v ≠ u ∧ ReducesToPlace ι X y v)) f g r (by simp +contextual [d]) (fun v n e => by_contra fun z => n (by by_cases x : v = u <;> simp [x, z, e])), Finset.sum_insert (by simp),
    add_sub_cancel_left]
  exact Finset.dvd_sum fun v m => let ⟨a, b⟩ := (Finset.mem_filter.1 m).2; h v a b
end ProPGrothendieck.CuspidalExtension
end
noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup Multiplicative
variable {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] [Algebra k Ω] [IsScalarTower k M Ω]
theorem apply_root_eq_zpow_mul_of_dvd_ord_sub {V : Place k M} {O} {δ : Ω ≃ₐ[M] Ω} (h : Ine V O δ) {t f : M} (ht : IsUnif V t) (f0 : f ≠ 0) {N : ℕ} (n : 0 < N) {τ ζ r : Ω} (a : τ ^ N = algebraMap M Ω t) (b : δ τ = ζ * τ)
    (c : r ^ N = algebraMap M Ω f) {m : ℤ} (d : (N : ℤ) ∣ ord V f - m) : δ r = ζ ^ m * r := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  obtain ⟨j, d⟩ := d
  have t0 := (map_ne_zero (algebraMap M Ω)).2 ht.1
  have τ0 : τ ≠ 0 := fun e => t0 (by rw [← a, e, zero_pow n.ne'])
  have e : (r / (τ ^ m * algebraMap M Ω t ^ j)) ^ N = algebraMap M Ω (f / t ^ ord V f) := by
    rw [div_pow, c, mul_pow, ← zpow_natCast, ← zpow_natCast (_ ^ j), ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast, a, ← zpow_mul, ← zpow_add₀ t0, map_div₀, map_zpow₀]
    congr 2; linear_combination -d
  have u : V.1.valuation (f / t ^ ord V f) = 1 := by rw [map_div₀, map_zpow₀, ← ord_spec V ht f0, div_self (by simpa using f0)]
  have := stabiliser_fixes_root_of_unit h.1 n (δ := δ) ((pow_eq_one_iff_of_nonneg zero_le n.ne').1 (by
    rw [← map_pow, e]
    exact (O.valuation_le_one ⟨_, h.1.ge (V.1.mem_of_valuation_le_one _ u.le)⟩).eq_of_not_lt fun l => u.not_lt ((valuation_map_lt_one_iff₆ _ (fun _ => h.1 ▸ .rfl) _).1 l))) h.2 (e ▸ δ.commutes _)
  have ζ0 : ζ ≠ 0 := fun z => τ0 (by simpa [z] using b)
  rw [map_div₀, map_mul, map_zpow₀, map_zpow₀, b, δ.commutes, mul_zpow] at this
  field_simp at this
  rw [this, mul_comm]
theorem pow_dvd_ord_of_Ine_fixes_root {q : ℕ} [Fact q.Prime] {V : Place k M} {O : ValuationSubring Ω} (h : O.comap (algebraMap M Ω) = V.1) {f : M} (f0 : f ≠ 0) {e : ℕ} {r : Ω} (c : r ^ q ^ e = algebraMap M Ω f)
    (a : ∀ δ, Ine V O δ → δ r = r) : ((q ^ e : ℕ) : ℤ) ∣ ord V f := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed M
  have n := pow_pos (Fact.out : q.Prime).pos e
  obtain ⟨ε, u⟩ := (curveGroupExists_of_kummer q k M Ω ∅).1
  obtain ⟨γ, x, y⟩ := exists_canonicalGenerator q u h
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  obtain ⟨τ, z⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) n
  have := apply_root_eq_zpow_mul_of_dvd_ord_sub x ht f0 n z (y t e τ ht z) c (m := ord V f) (by simp)
  rw [a γ x, eq_comm, mul_eq_right₀ fun z => f0 (by simpa [z, zero_pow n.ne'] using c.symm)] at this
  exact ((((u e).1.map_of_injective (algebraMap k M).injective).map_of_injective (algebraMap M Ω).injective).zpow_eq_one_iff_dvd _).1 this
omit [CharZero k] [IsAlgClosed k] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [IsScalarTower k (RatFunc k) M] in
theorem exists_place_eq_comap {O : ValuationSubring Ω} (a : ∀ c, algebraMap k Ω c ∈ O) (b : O ≠ ⊤) : ∃ V : Place k M, O.comap (algebraMap M Ω) = V.1 :=
  ⟨⟨_, fun c => show algebraMap M Ω _ ∈ O from IsScalarTower.algebraMap_apply k M Ω c ▸ a c, fun e => b (top_unique fun z _ =>
    map_mem_valuationSubring_of_isAlgebraic (M := M) (.id Ω) (fun z => e.ge (ValuationSubring.mem_top z)) z)⟩, rfl⟩
omit [CharZero k] [IsAlgClosed k] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [IsScalarTower k (RatFunc k) M] [IsAlgClosure M Ω] in
theorem algebraMap_mem_and_ne_top_of_comap_eq_place {O : ValuationSubring Ω} {V : Place k M} (h : O.comap (algebraMap M Ω) = V.1) : (∀ c, algebraMap k Ω c ∈ O) ∧ O ≠ ⊤ :=
  ⟨fun c => IsScalarTower.algebraMap_apply k M Ω c ▸ h.ge (V.2.1 c), fun e => V.2.2 (by rw [← h, e]; rfl)⟩
variable (k) in
theorem exists_layer_isUniformiser_of_inertia_le (U : Subgroup (Ω ≃ₐ[M] Ω)) (o : IsOpen U.carrier) : ∃ (Z : Type) (_ : Field Z) (_ : Algebra (RatFunc k) Z) (_ : FiniteDimensional (RatFunc k) Z) (_ : Algebra k Z)
    (_ : IsScalarTower k (RatFunc k) Z) (_ : Algebra Z Ω) (_ : IsAlgClosure Z Ω) (_ : IsScalarTower k Z Ω) (_ : Algebra M Z) (_ : IsScalarTower M Z Ω) (_ : IsScalarTower (RatFunc k) M Z),
    Module.finrank M Z = U.index ∧ (∀ δ, δ ∈ U ↔ ∃ γ : Ω ≃ₐ[Z] Ω, γ.restrictScalars M = δ) ∧ (∀ z, (∀ δ ∈ U, δ z = z) → ∃ y, algebraMap Z Ω y = z) ∧
    ∀ (V : Place k M) (y : Place k Z) (O : ValuationSubring Ω) t, O.comap (algebraMap M Ω) = V.1 → O.comap (algebraMap Z Ω) = y.1 → (∀ δ, Ine V O δ → δ ∈ U) → IsUnif V t →
      IsUnif y (algebraMap M Z t) := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed M
  obtain ⟨Z, rfl⟩ : ∃ Z : IntermediateField M Ω, Z.fixingSubgroup = U := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen o⟩⟩
  have := (InfiniteGalois.isOpen_iff_finite Z).1 o
  let := ((algebraMap M Z).comp (algebraMap (RatFunc k) M)).toAlgebra
  have : IsScalarTower (RatFunc k) M Z := .of_algebraMap_eq fun _ => rfl
  have := Module.Finite.trans (R := RatFunc k) M Z
  have : IsScalarTower k (RatFunc k) Z := .of_algebraMap_eq fun c => by rw [IsScalarTower.algebraMap_apply k M Z, IsScalarTower.algebraMap_apply k (RatFunc k) M]; rfl
  have : IsAlgClosure Z Ω := ⟨inferInstance, inferInstance⟩
  have : IsScalarTower k Z Ω := .of_algebraMap_eq fun c => rfl
  have h : ∀ δ, δ ∈ Z.fixingSubgroup ↔ ∃ γ : Ω ≃ₐ[Z] Ω, γ.restrictScalars M = δ := fun δ => ⟨fun m => ⟨{ δ with commutes' := m }, rfl⟩, fun ⟨γ, e⟩ => e ▸ γ.commutes⟩
  refine ⟨Z, _, _, ‹_›, _, ‹_›, _, ‹_›, inferInstance, _, inferInstance, ‹_›, Z.finrank_eq_fixingSubgroup_index, h, fun z m =>
    ⟨⟨z, (InfiniteGalois.fixedField_fixingSubgroup Z).le fun δ => m δ δ.2⟩, rfl⟩, fun V y O t a b c ht => isUnif_of_ord y (by_contra fun n => ?_)⟩
  have t0 := (map_ne_zero (algebraMap M Z)).2 ht.1
  have t1 := ((val_lt_one_iff y _).1 ((valuation_map_lt_one_iff₆ (algebraMap M Z) (fun z => by rw [← a, ← b]; rfl) t).2 ht.2.1)).resolve_left t0
  obtain ⟨q, u, d⟩ := Nat.exists_prime_and_dvd (n := (ord y (algebraMap M Z t)).natAbs) (by omega)
  have := Fact.mk u
  obtain ⟨s, hs⟩ := exists_isUnif_thm y
  obtain ⟨σ, x⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap Z Ω s) u.pos
  obtain ⟨τ, z⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) u.pos
  have := pow_dvd_ord_of_Ine_fixes_root (q := q) (e := 1) a ht.1 ((pow_one q).symm ▸ z) fun δ i => by
    obtain ⟨γ, rfl⟩ := (h δ).1 (c δ i)
    simpa using apply_root_eq_zpow_mul_of_dvd_ord_sub (δ := γ) ⟨b, i.2⟩ hs t0 u.pos x (div_mul_cancel₀ _ fun e => hs.1 (by simpa [e, u.ne_zero, eq_comm] using x)).symm z (m := 0) (by simpa using Int.natCast_dvd.2 d)
  rw [ord_unif V ht, pow_one] at this
  exact u.not_dvd_one (by exact_mod_cast this)
theorem exists_valuation_pow_lt₂ {O : ValuationSubring Ω} {V : Place k M} (h : O.comap (algebraMap M Ω) = V.1) (a z : Ω) (l : O.valuation a < 1) (n : z ≠ 0) : ∃ m : ℕ, O.valuation a ^ m < O.valuation z := by
  obtain ⟨Z, _, _, _, _, _, _, _, _, _, _, _, -, -, e, -⟩ := exists_layer_isUniformiser_of_inertia_le k (MulAction.stabilizer (Ω ≃ₐ[M] Ω) a ⊓ MulAction.stabilizer _ z)
    ((stabilizer_isOpen_of_isIntegral a).inter (stabilizer_isOpen_of_isIntegral z))
  obtain ⟨a, rfl⟩ := e a fun _ m => m.1
  obtain ⟨z, rfl⟩ := e z fun _ m => m.2
  obtain ⟨y, e⟩ := exists_place_eq_comap (M := Z) (algebraMap_mem_and_ne_top_of_comap_eq_place h).1 (algebraMap_mem_and_ne_top_of_comap_eq_place h).2
  obtain ⟨m, u⟩ := place_exists_pow_div_mem y ((valuation_map_lt_one_iff₆ _ (fun _ => e ▸ .rfl) _).1 l) ((map_ne_zero _).1 n)
  have z0 : 0 < O.valuation (algebraMap Z Ω z) := zero_lt_iff.2 (by simpa using n)
  have := (O.valuation_le_one_iff _).2 (e.ge u)
  rw [map_div₀, map_div₀, map_pow, map_pow, div_le_one₀ z0] at this
  exact ⟨m + 2, (pow_succ _ (m + 1)).trans_lt ((mul_le_mul_left this _).trans_lt (mul_lt_of_lt_one_right z0 l))⟩
end ProPGrothendieck.CuspidalExtension
