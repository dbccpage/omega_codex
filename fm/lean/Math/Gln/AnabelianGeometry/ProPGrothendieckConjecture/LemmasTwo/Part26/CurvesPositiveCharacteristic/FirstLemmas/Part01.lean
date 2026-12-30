import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Finset Polynomial
section
variable {p : ℕ} [Fact p.Prime] {k M : Type} [Field k] [IsAlgClosed k] [AddCommGroup M] [Module k M] (φ : M →+ M) (hφ : ∀ (a : k) v, φ (a ^ p • v) = a • φ v)
include hφ
theorem exists_fixed_vector_mod_submodule [Module.Finite k M] (W : Submodule k M) (hW : ∀ v, φ v ∈ W → v ∈ W) {v : M} (hv : v ∉ W) : ∃ y ∉ W, φ y - y ∈ W := by
  classical
  have hp : p.Prime := Fact.out
  have ex : ∃ n, ∃ a : ℕ → k, φ^[n] v - ∑ j ∈ range n, a j • φ^[j] v ∈ W := by
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian k M)
      ⟨fun n => Submodule.span k ((fun j => φ^[j] v) '' (range n : Set ℕ)), fun a b h => Submodule.span_mono (Set.image_mono (coe_subset.2 (range_subset_range.2 h)))⟩
    have : φ^[n] v ∈ Submodule.span k ((fun j => φ^[j] v) '' (range n : Set ℕ)) :=
      (hn (n + 1) n.le_succ).ge (Submodule.subset_span ⟨n, by simp, rfl⟩)
    obtain ⟨a, e⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' k).1 this
    exact ⟨n, a, by rw [e, sub_self]; exact zero_mem _⟩
  obtain ⟨a, ha⟩ := Nat.find_spec ex
  have mn := @Nat.find_min _ _ ex
  generalize Nat.find ex = n at ha mn
  obtain rfl | m := n
  · exact absurd (by simpa using ha) hv
  have mn := mn m.lt_succ_self
  have a0 : a 0 ≠ 0 := fun z => mn ⟨fun j => a (j + 1) ^ p, hW _ (by
    rw [sum_range_succ', z, zero_smul, add_zero] at ha
    simpa only [map_sub, map_sum, hφ, Function.iterate_succ_apply'] using ha)⟩
  let R : ℕ → k[X] := fun i => Nat.rec 1 (fun i r => X ^ (p - 1) * r ^ p - C (a (m - i))) i
  have Rs : ∀ i, R (i + 1) = X ^ (p - 1) * R i ^ p - C (a (m - i)) := fun _ => rfl
  have R1 : ∀ i, R i ≠ 0 → (R (i + 1)).natDegree ≠ 0 := fun i h => by
    rw [Rs, natDegree_sub_C, natDegree_mul (by simp) (pow_ne_zero _ h), natDegree_X_pow]
    have := hp.two_le
    omega
  have R0 : ∀ i, R i ≠ 0 := fun i => by
    induction i with
    | zero => exact one_ne_zero
    | succ i ih => exact fun z => R1 i ih (by rw [z, natDegree_zero])
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root (R (m + 1)) fun z => R1 m (R0 m) (natDegree_eq_of_degree_eq_some z)
  have t0 : τ ≠ 0 := by
    rintro rfl
    have := hp.two_le
    simp [Rs, a0, show p - 1 ≠ 0 by omega] at hτ
  let t : ℕ → k := fun i => τ * (R i).eval τ
  have ts : ∀ j ∈ range (m + 1), t (m - j) ^ p = t (m + 1 - j) + τ * a j := fun j h => by
    have := mem_range.1 h
    rw [show m + 1 - j = m - j + 1 by omega]
    simp only [t, Rs, show m - (m - j) = j by omega, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    rw [mul_pow, ← mul_pow_sub_one hp.ne_zero τ]; ring
  have t1 : t 0 = τ := by simp [t, R]
  refine ⟨∑ j ∈ range (m + 1), t (m - j) ^ p • φ^[j] v, fun h => mn ⟨fun j => -((τ ^ p)⁻¹ * t (m - j) ^ p), ?_⟩, ?_⟩
  · convert W.smul_mem (τ ^ p)⁻¹ h using 1
    rw [sum_range_succ, Nat.sub_self, t1, smul_add, inv_smul_smul₀ (pow_ne_zero _ t0), smul_sum]
    simp only [neg_smul, sum_neg_distrib, mul_smul, sub_neg_eq_add, add_comm]
  · convert W.smul_mem τ ha using 1
    have e := (sum_range_succ (fun j => t (m + 1 - j) • φ^[j] v) (m + 1)).symm.trans (sum_range_succ' _ _)
    simp only [Nat.sub_self, t1, Nat.sub_zero, show t (m + 1) = 0 from mul_eq_zero_of_right _ hτ, zero_smul, add_zero, Nat.add_sub_add_right] at e
    simp only [map_sum, hφ, ← Function.iterate_succ_apply' φ, Nat.succ_eq_add_one]
    rw [← e, sum_congr rfl fun j h => congrArg (· • φ^[j] v) (ts j h)]
    simp only [add_smul, sum_add_distrib, smul_sub, smul_sum, mul_smul]
    abel
theorem mem_span_fixed_vectors [Module.Finite k M] (i : ∀ v, φ v = 0 → v = 0) (v : M) : v ∈ Submodule.span k {h | φ h = h} := by
  have hp : p.Prime := Fact.out
  by_contra n
  have s : ∀ w ∈ Submodule.span k {h | φ h = h}, ∀ b : k, (∃ y ∈ Submodule.span k {h | φ h = h}, φ y = b • w) ∧ ∃ y ∈ Submodule.span k {h | φ h = h}, φ y - y = b • w := fun w m => by
    induction m using Submodule.span_induction with
    | mem x h =>
      intro b
      have h' : φ x = x := h
      obtain ⟨r, e⟩ := IsAlgClosed.exists_root (X ^ p - X + C b) fun z => hp.ne_zero (by
        rw [← FiniteField.X_pow_card_sub_X_natDegree_eq k hp.one_lt, ← natDegree_add_C (a := b)]; exact natDegree_eq_of_degree_eq_some z)
      refine ⟨⟨b ^ p • x, Submodule.smul_mem _ _ (Submodule.subset_span h), by rw [hφ, h']⟩, r ^ p • x, Submodule.smul_mem _ _ (Submodule.subset_span h), ?_⟩
      rw [hφ, h', ← sub_smul]
      congr 1
      simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_C] at e
      linear_combination -e
    | zero => exact fun b => ⟨⟨0, zero_mem _, by simp⟩, 0, zero_mem _, by simp⟩
    | add x y _ _ u w =>
      intro b
      obtain ⟨⟨c, c1, c2⟩, e, e1, e2⟩ := u b
      obtain ⟨⟨f, f1, f2⟩, g, g1, g2⟩ := w b
      exact ⟨⟨c + f, add_mem c1 f1, by rw [map_add, c2, f2, smul_add]⟩, e + g, add_mem e1 g1, by rw [map_add, smul_add, ← e2, ← g2]; abel⟩
    | smul a x _ u => exact fun b => by simpa only [mul_smul] using u (b * a)
  obtain ⟨y, y1, y2⟩ := exists_fixed_vector_mod_submodule φ hφ _ (fun v m => by
    obtain ⟨y, y1, y2⟩ := (s _ m 1).1
    rwa [sub_eq_zero.1 (i (v - y) (by rw [map_sub, y2, one_smul, sub_self]))]) n
  obtain ⟨z, z1, z2⟩ := (s _ y2 1).2
  have : φ (y - z) = y - z := by rw [map_sub, sub_eq_sub_iff_sub_eq_sub, z2, one_smul]
  exact y1 (by simpa using add_mem z1 (Submodule.subset_span this))
theorem finite_fixed_vectors (U : Submodule k M) [Module.Finite k U] : {h ∈ U | φ h = h}.Finite := by
  have hp : p.Prime := Fact.out
  obtain ⟨b, b1, b2, b3⟩ := exists_linearIndependent k {h ∈ U | φ h = h}
  have : Finite b := (LinearIndependent.of_comp U.subtype (v := fun x : b => (⟨x, (b1 x.2).1⟩ : U)) (by exact b3)).finite
  have := Fintype.ofFinite b
  have f : {r : k | r ^ p = r}.Finite := ((X ^ p - X : k[X]).rootSet_finite k).subset fun r h => by
    rw [mem_rootSet]
    exact ⟨FiniteField.X_pow_card_sub_X_ne_zero k hp.one_lt, by simp [show r ^ p = r from h]⟩
  refine ((Set.Finite.pi' fun _ : b => f).image fun c => ∑ x, c x • x.1).subset fun h m => ?_
  have := Submodule.subset_span (R := k) m
  rw [← b2, ← Subtype.range_coe (s := b)] at this
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 this
  choose r hr using fun x => IsAlgClosed.exists_pow_nat_eq (c x) hp.pos
  have e := m.2
  simp only [← hr, map_sum, hφ, fun x : b => (b1 x.2).2] at e
  have := Fintype.linearIndependent_iffₛ.1 b3 _ _ e
  exact ⟨c, fun x => by change _ = _; rw [← hr, ← this, ← this], rfl⟩
theorem le_span_fixed_vectors (U : Submodule k M) [Module.Finite k U] (h : ∀ h ∈ U, φ h ∈ U ∧ (φ h = 0 → h = 0)) : U ≤ Submodule.span k {h ∈ U | φ h = h} := fun v m => by
  have := mem_span_fixed_vectors (p := p) (k := k) (AddMonoidHom.mk' (fun u : U => (⟨φ u, (h _ u.2).1⟩ : U)) fun a b => Subtype.ext (φ.map_add _ _)) (fun a u => Subtype.ext (hφ a u))
    (fun u z => Subtype.ext ((h _ u.2).2 (congrArg Subtype.val z))) ⟨v, m⟩
  exact (Submodule.span_le (p := (Submodule.span k {h ∈ U | φ h = h}).comap U.subtype)).2 (fun u z => Submodule.subset_span ⟨u.2, congrArg Subtype.val z⟩) this
end
section
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C ProPGrothendieck.CurveTowers.S
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord LL)
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
theorem exists_integral_expansion_in_uniformizer (Y : Fn k) (V : Place k Y.F) {u : Y.F} (hu : IsUnif V u) (a : Y.F) : ∃ b : Fin p → Y.F, a = ∑ i, b i ^ p * u ^ i.1 ∧ (a ∈ V.1 → ∀ i, b i ∈ V.1) := by
  have o := ord_unif V hu
  have n : u⁻¹ ∉ V.1 := by rw [mem_iff_ord, ord_inv, o]; omega
  obtain ⟨r, r0, r1, r2⟩ := p2_ex V.2.1 n
  have l : p2L V.1 u r := ⟨V.2.1, n, fun a m => by
      have a0 : a ≠ 0 := fun z => m (z ▸ zero_mem _)
      rw [mem_iff_ord] at m ⊢
      rw [ord_inv, ord_mul V a0 hu.1, o]; omega, fun a m => by
      obtain ⟨c, e⟩ := exists_value_thm V m
      refine ⟨c, (V.1.valuation_le_one_iff _).1 ?_⟩
      rw [map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ (hu.2.2 _ e) zero_le, r0, r1, r2⟩
  have : Algebra.EssFiniteType k[X] (RatFunc k) := .of_isLocalization _ (nonZeroDivisors k[X])
  have : Algebra.EssFiniteType k (RatFunc k) := .comp _ k[X] _
  have : Algebra.EssFiniteType k Y.F := .comp _ (RatFunc k) _
  have td : Algebra.trdeg k Y.F = 1 := by
    have := IsLocalization.isAlgebraic (RatFunc k) (nonZeroDivisors k[X])
    rw [← trdeg_add_eq k (RatFunc k), trdeg_eq_zero (A := Y.F), add_zero, ← trdeg_add_eq k k[X], trdeg_eq_zero (R := k[X])]
    simp
  obtain ⟨b, e⟩ := ((exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) (E := Y.F) Y.F td).2 V.1 u r l a).2
  exact ⟨b, e, fun m => l.bas (e ▸ m)⟩
variable {F : Type} [Field F] [Algebra k F] (d : Derivation k F F)
omit [IsAlgClosed k] [Fact p.Prime] in
theorem iterate_derivation_pow_char_mul (a h : F) (n : ℕ) : d^[n] (a ^ p * h) = a ^ p * d^[n] h := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih, Derivation.leibniz_pow]
omit [IsAlgClosed k] [CharP k p] [Fact p.Prime] in
theorem iterate_derivation_pow_eq_descFactorial {s : F} (hs : d s = 1) (i n : ℕ) : d^[n] (s ^ i) = i.descFactorial n * s ^ (i - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← nsmul_eq_mul, map_nsmul, d.leibniz_pow, hs, Nat.descFactorial_succ, Nat.sub_sub]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_mul]; ring
omit [IsAlgClosed k] [Fact p.Prime] in
theorem exists_mul_derivation_eq_exact_add_top_term (b : Fin p → F) (u : F) (q : Fin p) (hq : q.1 + 1 = p) : ∃ f, (∑ i, b i ^ p * u ^ i.1) * d u = d f + b q ^ p * (u ^ q.1 * d u) := by
  classical
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  refine ⟨∑ i ∈ univ.erase q, ((i.1 + 1 : ℕ) : k)⁻¹ • (b i ^ p * u ^ (i.1 + 1)), ?_⟩
  rw [← sum_erase_add _ _ (mem_univ q), add_mul, mul_assoc, map_sum, sum_mul]
  congr 1
  refine sum_congr rfl fun i m => ?_
  have n : ((i.1 + 1 : ℕ) : F) ≠ 0 := fun z => by
    have := Nat.le_of_dvd i.1.succ_pos ((CharP.cast_eq_zero_iff F p _).1 z)
    exact ne_of_mem_erase m (Fin.ext (by omega))
  rw [d.map_smul, show d _ = _ from iterate_derivation_pow_char_mul d (b i) _ 1, Algebra.smul_def, map_inv₀, map_natCast]
  simp only [Function.iterate_one, d.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
  field_simp
end
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C in
theorem operatorOnForms_of_connectionPower (hs : HS) (jc : ConnectionPthPower) : OperatorOnForms := by
  intro p _ k _ _ _ Y d x dx g t K _ _ hK
  have hp : p.Prime := Fact.out
  have : CharP Y.F p := charP_of_injective_algebraMap (algebraMap k Y.F).injective p
  have := infinite_places (k := k) (F := Y.F)
  obtain ⟨V, -, hV⟩ := Set.infinite_univ.exists_notMem_finite (hs p k Y d x dx).2.2.1
  obtain ⟨e, hu⟩ := not_not.1 hV
  have ds : d (x - algebraMap k _ e) = 1 := by simp [dx]
  generalize x - algebraMap k _ e = s at hu ds
  let q : Fin p := ⟨p - 1, Nat.sub_one_lt hp.ne_zero⟩
  have hq : q.1 + 1 = p := Nat.sub_one_add_one hp.ne_zero
  have fi : ∀ {a b : Y.F}, a ^ p = b ^ p → a = b := fun h => (frobenius Y.F p).injective h
  have ad : ∀ n a b, d^[n] (a + b) = d^[n] a + d^[n] b := iterate_map_add d
  choose b b1 _ using exists_integral_expansion_in_uniformizer (p := p) Y V hu
  have c1 : ∀ h, b h q ^ p = -d^[p - 1] h := fun h => by
    have e : d^[p - 1] h = ∑ i, d^[p - 1] (b h i ^ p * s ^ i.1) := by
      conv_lhs => rw [b1 h]
      exact map_sum (AddMonoidHom.mk' _ (ad (p - 1))) _ _
    have w : ((p - 1).factorial : Y.F) = -1 := by
      rw [← map_natCast (ZMod.castHom (dvd_refl p) Y.F), ZMod.wilsons_lemma, map_neg, map_one]
    rw [e, sum_eq_single q (fun i _ n => ?_) (by simp), iterate_derivation_pow_char_mul, iterate_derivation_pow_eq_descFactorial d ds, Nat.descFactorial_self, w]
    · simp [q]
    · rw [iterate_derivation_pow_char_mul, iterate_derivation_pow_eq_descFactorial d ds, Nat.descFactorial_of_lt (by have := Fin.val_ne_of_ne n; omega)]; simp
  have dp : ∀ h, d^[p] h = 0 := fun h => by
    rw [← hq, Function.iterate_succ_apply', show d^[q.1] h = -b h q ^ p by rw [c1, neg_neg]]
    simp [Derivation.leibniz_pow]
  let c : Y.F →+ Y.F := .mk' (b · q) fun u v => fi (by rw [add_pow_char, c1, c1, c1, ad, neg_add])
  have c1 : ∀ h, c h ^ p = -d^[p - 1] h := c1
  have c2 : ∀ h a, c (a ^ p * h) = a * c h := fun h a => fi (by rw [mul_pow, c1, c1, iterate_derivation_pow_char_mul, mul_neg])
  have c3 : ∀ f, c (d f) = 0 := fun f => fi (by rw [c1, ← Function.iterate_succ_apply d, zero_pow hp.ne_zero, neg_eq_zero]; exact (congrArg (d^[·] f) hq).trans (dp f))
  have J : ∀ h a, (fun b => d b + -h * b)^[p] a = (c h ^ p - h ^ p) * a := fun h a => by
    refine (jc p Y.F (d.restrictScalars ℤ) hp (CharP.cast_eq_zero _ p) dp (-h) a).trans ?_
    rw [c1, neg_pow h, neg_one_pow_char, show (d.restrictScalars ℤ)^[p - 1] (-h) = -d^[p - 1] h from iterate_map_neg d _ _]
    ring
  have c4 : ∀ f, c (d f / f) = d f / f := fun f => by
    by_cases f0 : f = 0
    · simp [f0]
    have := J (d f / f) f
    rw [← congrArg ((fun b => d b + -(d f / f) * b)^[·] f) hq, Function.iterate_succ_apply, neg_mul, div_mul_cancel₀ _ f0, add_neg_cancel, Function.iterate_fixed (by simp)] at this
    exact fi (sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_right f0))
  have ck : ∀ (a : k) v, c (a ^ p • v) = a • c v := fun a v => by simp only [Algebra.smul_def, map_pow, c2]
  refine ⟨c, fun h => ⟨c1 h, c2 h, ⟨fun z => ?_, by rintro ⟨f, rfl⟩; exact c3 f⟩, ⟨fun z => ?_, by rintro ⟨f, rfl⟩; exact c4 f⟩, fun E m => ?_⟩, fun U _ => ⟨finite_fixed_vectors c ck U, le_span_fixed_vectors c ck U⟩⟩
  · obtain ⟨f, e⟩ := exists_mul_derivation_eq_exact_add_top_term d (b h) s q hq
    exact ⟨f, by rwa [← b1, show b h q = 0 from z, zero_pow hp.ne_zero, zero_mul, add_zero, ds, mul_one] at e⟩
  · by_contra n
    have : ∀ j, (fun b => d b + -h * b)^[j] 1 ≠ 0 := fun j => by
      induction j with
      | zero => exact one_ne_zero
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact fun e => n ⟨_, (eq_div_iff ih).2 (by linear_combination -e)⟩
    exact this p (by rw [J, z, sub_self, zero_mul])
  · refine or_iff_not_imp_left.2 fun n W => ?_
    have h0 : h ≠ 0 := fun z => n (by rw [z, map_zero])
    obtain ⟨u, hu⟩ := exists_isUnif_thm W
    obtain ⟨d0, e⟩ := hK W u hu
    have u0 := hu.1
    have z0 := zpow_ne_zero (E W) u0
    have m := m.resolve_left h0 W
    simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, e] at m ⊢
    obtain ⟨a, a1, a2⟩ := exists_integral_expansion_in_uniformizer (p := p) Y W hu ((u ^ E W) ^ p * h / d u)
    have a3 := (mem_iff_ord W _).1 (a2 (by
      rw [mem_iff_ord, ord_div W (mul_ne_zero (pow_ne_zero _ z0) h0) d0, ord_mul W (pow_ne_zero _ z0) h0, ord_pow, ord_zpow, ord_unif W hu]
      linarith) q)
    obtain ⟨f, e⟩ := exists_mul_derivation_eq_exact_add_top_term d a u q hq
    have e := congrArg c e
    rw [← a1, div_mul_cancel₀ _ d0, map_add, c3, zero_add, c2, c2, show u ^ q.1 * d u = u ^ p * (d u / u) by
      rw [← congrArg (u ^ ·) hq]; field_simp; ring, c2, c4, mul_div_cancel₀ _ u0] at e
    have a0 := left_ne_zero_of_mul (e ▸ mul_ne_zero z0 n)
    have := congrArg (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord W) e
    rw [ord_mul W z0 n, ord_mul W a0 d0, ord_zpow, ord_unif W hu] at this
    linarith
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
