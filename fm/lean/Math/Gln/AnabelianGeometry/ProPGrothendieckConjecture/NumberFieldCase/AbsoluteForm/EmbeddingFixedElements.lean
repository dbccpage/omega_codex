import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.AbsoluteFormStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂.W
open NumberField Polynomial
open scoped Pointwise
theorem em_int {B Ω : Type} [CommRing B] [Field Ω] [Algebra B Ω] (V : ValuationSubring Ω) (hB : ∀ b, algebraMap B Ω b ∈ V) {a : Ω} (ha : IsIntegral B a) : a ∈ V := by
  obtain ⟨f, fm, fa⟩ := ha
  have : IsIntegral V a := ⟨f.map ((algebraMap B Ω).codRestrict V hB), fm.map _, by rw [eval₂_map]; exact fa⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral this
  exact y.2

theorem fixed_of_valuation_aeval_derivative_eq_one {B Ω : Type} [CommRing B] [IsDomain B] [WfDvdMonoid B] [Field Ω] [Algebra B Ω] (V : ValuationSubring Ω) (s : Ω →ₐ[B] Ω) (π : B) (hπ : Irreducible π)
    (h0 : algebraMap B Ω π ≠ 0) (hB : ∀ b, algebraMap B Ω b ∈ V) (hv : ∀ b, V.valuation (algebraMap B Ω b) < 1 ↔ π ∣ b) (S : Set Ω)
    (hS : ∀ a ∈ S, IsAlgebraic B a ∧ a ∈ V ∧ V.valuation (s a - a) < 1 ∧ ∃ g : B[X], ∃ c ∈ S, aeval a g = algebraMap B Ω π * c ∧ V.valuation (aeval a (derivative g)) = 1) :
    ∀ a ∈ S, s a = a := by
  have k1 : ∀ n : ℕ, ∀ a ∈ S, V.valuation (s a - a) ≤ V.valuation (algebraMap B Ω π) ^ n := by
    intro n
    induction n with
    | zero => intro a ha; simpa using (hS a ha).2.2.1.le
    | succ n ih =>
      intro a ha
      obtain ⟨-, aV, lt, g, c, hc, e, d1⟩ := hS a ha
      let i : B →+* V := (algebraMap B Ω).codRestrict V hB
      have ev : ∀ (f : B[X]) (x : V), ((eval x (f.map i) : V) : Ω) = aeval (x : Ω) f := fun f x => by
        rw [eval_map, aeval_def]; exact hom_eval₂ f i V.subtype x
      obtain ⟨k, hk⟩ := binomExpansion (g.map i) ⟨a, aV⟩ ⟨s a - a, (V.valuation_le_one_iff _).1 lt.le⟩
      have hk' := congrArg (fun x : V => (x : Ω)) hk
      simp only [derivative_map, MulMemClass.coe_mul, AddMemClass.coe_add, SubmonoidClass.coe_pow, ev, add_sub_cancel] at hk'
      rw [aeval_algHom_apply, e, map_mul, s.commutes] at hk'
      have e2 : algebraMap B Ω π * (s c - c) = (s a - a) * (aeval a (derivative g) + k * (s a - a)) := by linear_combination hk'
      have e3 : V.valuation (aeval a (derivative g) + k * (s a - a)) = 1 := by
        rw [Valuation.map_add_eq_of_lt_left, d1]
        rw [d1, map_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_right (V.valuation_le_one k) zero_le lt
      have e4 := congrArg V.valuation e2
      rw [map_mul, map_mul, e3, mul_one] at e4
      rw [← e4, pow_succ']
      exact mul_le_mul_right (ih c hc) _
  intro a ha
  by_contra ne
  have d0 : s a - a ≠ 0 := sub_ne_zero.2 ne
  obtain ⟨y, y0, hy⟩ := (((hS a ha).1.algHom s).sub (hS a ha).1).inv.exists_integral_multiple
  obtain ⟨n, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor y0 hπ
  have l := (V.valuation_le_one_iff _).2 (em_int V hB hy)
  have b1 : V.valuation (algebraMap B Ω b) = 1 := le_antisymm ((V.valuation_le_one_iff _).2 (hB b)) (not_lt.1 fun h => hb ((hv b).1 h))
  rw [Algebra.smul_def, map_mul, map_mul, map_mul, map_pow, map_pow, b1, mul_one, map_inv₀, mul_inv_le_iff₀ ((Valuation.pos_iff _).2 d0), one_mul] at l
  have := l.trans (k1 (n + 1) a ha)
  exact absurd this (not_le.2 (pow_lt_pow_right_of_lt_one₀ ((Valuation.pos_iff _).2 h0) ((hv π).2 dvd_rfl) n.lt_succ_self))

theorem em_lift {k Ω E O : Type} [Field k] [Field Ω] [Field E] [CommRing O] [Algebra k Ω] [Algebra k E] [Algebra.IsAlgebraic k Ω] [IsAlgClosed E] (j : O →+* E) (a : Ω)
    (h : ∀ θ : Ω →ₐ[k] E, θ a ∈ j.range) : ∃ m : Multiset O, ((m.map (X - C ·)).prod).map j = (minpoly k a).map (algebraMap k E) ∧ ∀ θ : Ω →ₐ[k] E, ∃ x ∈ m, j x = θ a := by
  have r := Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := k) E a
  have mo := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := k) a)).map (algebraMap k E)
  have q : ∀ x, x ∈ ((minpoly k a).map (algebraMap k E)).roots ↔ ∃ θ : Ω →ₐ[k] E, θ a = x := fun x => by
    classical
    rw [← Set.mem_range, r, rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, aroots_def]
  have u : ∀ x ∈ ((minpoly k a).map (algebraMap k E)).roots, j (Function.invFun j x) = x := fun x hx => by
    obtain ⟨θ, rfl⟩ := (q x).1 hx
    exact Function.invFun_eq (h θ)
  refine ⟨((minpoly k a).map (algebraMap k E)).roots.map (Function.invFun j), ?_, fun θ => ⟨_, Multiset.mem_map_of_mem _ ((q _).2 ⟨θ, rfl⟩), u _ ((q _).2 ⟨θ, rfl⟩)⟩⟩
  rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine Eq.trans ?_ ((IsAlgClosed.splits _).eq_prod_roots_of_monic mo).symm
  congr 1
  exact Multiset.map_congr rfl fun x hx => by simp [u x hx]

theorem mem_valuationSubring_of_forall_algHom_mem_range {k Ω E O : Type} [Field k] [Field Ω] [Field E] [CommRing O] [Algebra k Ω] [Algebra k E] [Algebra.IsAlgebraic k Ω] [IsAlgClosed E] (j : O →+* E) (V : ValuationSubring Ω)
    (hV : ∀ r, algebraMap k E r ∈ j.range → algebraMap k Ω r ∈ V) (a : Ω) (h : ∀ θ : Ω →ₐ[k] E, θ a ∈ j.range) : a ∈ V := by
  obtain ⟨m, hm, -⟩ := em_lift j a h
  have mo := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := k) a)).map (algebraMap k Ω)
  have l : (minpoly k a).map (algebraMap k Ω) ∈ lifts (algebraMap V Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    refine ⟨⟨_, hV _ ⟨((m.map (X - C ·)).prod).coeff n, ?_⟩⟩, rfl⟩
    rw [← coeff_map, hm, coeff_map]
  obtain ⟨f, e, -, fm⟩ := lifts_and_natDegree_eq_and_monic l mo
  refine em_int (B := V) V (fun b => b.2) ⟨f, fm, ?_⟩
  rw [← eval_map, e, eval_map, ← aeval_def, minpoly.aeval]

theorem isIntegral_int_of_forall_mem_valuationSubring {Ω : Type} [Field Ω] {a : Ω} (h : ∀ V : ValuationSubring Ω, a ∈ V) : IsIntegral ℤ a := by
  have m : a ∈ (integralClosure (Subring.closure (∅ : Set Ω)) Ω).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]; exact fun V => h V
  have : Algebra.IsIntegral ℤ (Subring.closure (∅ : Set Ω)) := ⟨fun ⟨x, hx⟩ => by
    rw [Subring.closure_empty, Subring.mem_bot] at hx
    obtain ⟨n, rfl⟩ := hx
    exact isIntegral_algebraMap (x := n)⟩
  exact isIntegral_trans (A := Subring.closure (∅ : Set Ω)) a m

theorem valuation_intCast_lt_one_iff_dvd {Ω : Type} [Field Ω] {q : ℕ} (hq : q.Prime) (V : ValuationSubring Ω) (h : V.valuation q < 1) (n : ℤ) : V.valuation n < 1 ↔ (q : ℤ) ∣ n := by
  have l : ∀ (m : ℤ) (x : Ω), V.valuation x < 1 → V.valuation (m * x) < 1 := fun m x hx => by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (intCast_mem V m)) zero_le hx
  refine ⟨fun a => by_contra fun b => ?_, fun ⟨m, e⟩ => by rw [e, mul_comm]; push_cast; exact l m _ h⟩
  obtain ⟨x, y, e⟩ := ((Nat.prime_iff_prime_int.1 hq).irreducible.coprime_iff_not_dvd).2 b
  have := Valuation.map_add_lt _ (l x _ h) (l y _ a)
  rw [show (x : Ω) * q + y * n = 1 by exact_mod_cast congrArg (Int.cast : ℤ → Ω) e, map_one] at this
  exact lt_irrefl _ this

theorem ratCast_mem_valuationSubring_of_padicInt {Ω : Type} [Field Ω] [CharZero Ω] {q : ℕ} [hq : Fact q.Prime] (V : ValuationSubring Ω) (h : V.valuation q < 1) (r : ℚ) (x : ℤ_[q]) (e : (x : ℚ_[q]) = r) : (r : Ω) ∈ V := by
  have n : ¬ (q : ℤ) ∣ r.den := fun d => by
    have e2 : x * ((r.den : ℤ) : ℤ_[q]) = (r.num : ℤ_[q]) := Subtype.ext (by
      push_cast; rw [e]; exact_mod_cast r.mul_den_eq_num)
    have : (q : ℤ) ∣ r.num := by
      rw [← PadicInt.norm_int_lt_one_iff_dvd, ← e2, norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right x.2 (norm_nonneg _) ((PadicInt.norm_int_lt_one_iff_dvd _).2 d)
    exact hq.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes r.reduced (Int.natCast_dvd.1 this) (Int.natCast_dvd_natCast.1 d))
  have d1 : V.valuation ((r.den : ℤ) : Ω) = 1 := le_antisymm ((V.valuation_le_one_iff _).2 (intCast_mem V _)) (not_lt.1 fun a => n ((valuation_intCast_lt_one_iff_dvd hq.out V h _).1 a))
  rw [← V.valuation_le_one_iff, Rat.cast_def, map_div₀, ← Int.cast_natCast, d1, div_one]
  exact (V.valuation_le_one_iff _).2 (intCast_mem V _)

theorem em_q {Ω : Type} [Field Ω] [CharZero Ω] (q : ℕ) [hq : Fact q.Prime] (w : Ideal (𝓞 Ω)) (hw : w.IsMaximal) (qw : (q : 𝓞 Ω) ∈ w) (s : Ω ≃ₐ[ℚ] Ω) (hs : s • w = w)
    (g : ℚ[X]) (g0 : g ≠ 0) (gs : (g.map (algebraMap ℚ ℚ_[q])).Splits) (c : Ω) (hc : aeval c g = 0) : s c = c := by
  let E := AlgebraicClosure ℚ_[q]
  let A := algebraicClosure ℚ Ω
  have : Algebra.IsAlgebraic ℚ A := algebraicClosure.isAlgebraic ℚ Ω
  let j := algebraMap ℤ_[q] E
  obtain ⟨W, -, hW⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (integralClosure ℤ Ω).toSubring) w hw.ne_top
  have wl : ∀ x ∈ w, W.valuation (x : Ω) < 1 := fun x hx => W.mem_nonunits_iff.1 (hW ⟨x, hx, rfl⟩)
  have q1 : W.valuation (q : Ω) < 1 := by simpa using wl _ qw
  have q0 : (q : Ω) ≠ 0 := Nat.cast_ne_zero.2 hq.out.ne_zero
  have key := fixed_of_valuation_aeval_derivative_eq_one W (s.toAlgHom.restrictScalars ℤ) (q : ℤ) (Nat.prime_iff_prime_int.1 hq.out).irreducible (by simpa using q0) (fun b => intCast_mem W b) (valuation_intCast_lt_one_iff_dvd hq.out W q1)
    {a | IsIntegral ℤ a ∧ ∃ x : A, x.1 = a ∧ ∀ θ : A →ₐ[ℚ] E, θ x ∈ j.range} (by
      rintro _ ⟨hi, x, rfl, hx⟩
      have h1 : ∀ θ : A →ₐ[ℚ] E, θ ((x ^ q - x) / q) ∈ j.range := fun θ => by
        obtain ⟨y, hy⟩ := hx θ
        have : y ^ q - y ∈ RingHom.ker PadicInt.toZMod := by simp [RingHom.mem_ker]
        rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at this
        obtain ⟨t, ht⟩ := this
        refine ⟨t, ?_⟩
        rw [map_div₀, map_sub, map_pow, ← hy, ← map_pow, ← map_sub, ← ht, map_mul, map_natCast, map_natCast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq.out.ne_zero)]
      have h2 : IsIntegral ℤ (((x ^ q - x) / q : A) : Ω) := isIntegral_int_of_forall_mem_valuationSubring fun V => by
        by_cases a : V.valuation q < 1
        · exact mem_valuationSubring_of_forall_algHom_mem_range j (V.comap (algebraMap A Ω)) (fun r ⟨y, hy⟩ => by
            have := ratCast_mem_valuationSubring_of_padicInt V a r y ((algebraMap ℚ_[q] E).injective (by rw [map_ratCast]; exact hy))
            simpa using this) _ h1
        · have b : V.valuation q = 1 := le_antisymm ((V.valuation_le_one_iff _).2 (natCast_mem V _)) (not_lt.1 a)
          rw [← V.valuation_le_one_iff]
          push_cast
          rw [map_div₀, b, div_one, V.valuation_le_one_iff]
          exact em_int V (fun b => intCast_mem V b) ((hi.pow q).sub hi)
      have xW := em_int W (fun b => intCast_mem W b) hi
      refine ⟨hi.isAlgebraic, xW, ?_, X ^ q - X, _, ⟨h2, _, rfl, h1⟩, by simp [mul_div_cancel₀ _ q0], ?_⟩
      · let x' : 𝓞 Ω := ⟨x, hi⟩
        have m : x' ^ q - x' ∈ w := by
          let y' : 𝓞 Ω := ⟨_, h2⟩
          have : x' ^ q - x' = q * y' := RingOfIntegers.ext (by
            change (x : Ω) ^ q - x = q * ((x ^ q - x) / q)
            rw [mul_div_cancel₀ _ q0])
          rw [this]; exact w.mul_mem_right _ qw
        let _ := Ideal.Quotient.field w
        have : CharP (𝓞 Ω ⧸ w) q := (CharP.charP_iff_prime_eq_zero hq.out).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 qw)
        obtain ⟨n, hn⟩ := (mem_bot_iff_intCast q _).1 ((Subfield.mem_bot_iff_pow_eq_self (𝓞 Ω ⧸ w) q (x := Ideal.Quotient.mk w x')).2 (by rw [← map_pow]; exact Ideal.Quotient.eq.2 m))
        have m1 : x' - n ∈ w := Ideal.Quotient.eq.1 (by simpa using hn.symm)
        have m2 : s • (x' - n) ∈ w := hs ▸ Ideal.smul_mem_pointwise_smul s _ w m1
        have := wl _ (w.sub_mem m2 m1)
        have e : ((s • (x' - n) - (x' - n) : 𝓞 Ω) : Ω) = s x - x := by
          change s (x - n) - (x - n) = _
          simp
        rwa [e] at this
      · have : W.valuation ((q : Ω) * x ^ (q - 1)) < W.valuation 1 := by
          rw [map_mul, map_one]
          exact mul_lt_one_of_nonneg_of_lt_one_left zero_le q1 ((W.valuation_le_one_iff _).2 (pow_mem xW _))
        simpa [derivative_X_pow] using Valuation.map_sub_eq_of_lt_right _ this)
  have ca : IsAlgebraic ℚ c := ⟨g, g0, hc⟩
  obtain ⟨N, N0, hN⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Ω).2 ca).exists_integral_multiple
  let x : A := ⟨c, mem_algebraicClosure_iff.2 ca⟩
  have := key _ ⟨hN, N • x, rfl, fun θ => by
    have r : aeval (θ x) (g.map (algebraMap ℚ ℚ_[q])) = 0 := by
      rw [aeval_map_algebraMap, aeval_algHom_apply, _root_.map_eq_zero, ← map_eq_zero_iff _ (algebraMap A Ω).injective, ← aeval_algebraMap_apply]; exact hc
    obtain ⟨y, hy⟩ := gs.mem_range_of_isRoot (i := algebraMap ℚ_[q] E) (Polynomial.map_ne_zero g0) (by rw [IsRoot, eval_map]; exact r)
    have i1 : IsIntegral ℤ (N • x) := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap A Ω).injective).1 hN
    have i2 : IsIntegral ℤ (N • y) := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ_[q] E).injective).1 (by rw [map_zsmul, hy, ← map_zsmul]; exact i1.map θ)
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (i2.tower_top (A := ℤ_[q]))
    exact ⟨t, by rw [IsScalarTower.algebraMap_apply ℤ_[q] ℚ_[q] E, ht, map_zsmul, map_zsmul, hy]⟩⟩
  simpa [N0] using this

theorem em_V {k Ω E O D : Type} [Field k] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field E] [IsAlgClosed E] [CommRing O] [Field D] [CharZero D] [Algebra ℚ[X] k] [IsFractionRing ℚ[X] k]
    [Algebra k Ω] [Algebra ℚ[X] Ω] [IsScalarTower ℚ[X] k Ω] [Algebra.IsAlgebraic k Ω] [Algebra k E] (i : ℚ[X] →+* O) (j : O →+* E) (ji : Function.Injective j)
    (ij : ∀ b, j (i b) = algebraMap k E (algebraMap _ k b)) (ev : O →+* D) (τ : ℚ) (he : ∀ b, ev (i b) = algebraMap ℚ D (b.eval τ)) (ke : ∀ x, ev x = 0 → i (X - C τ) ∣ x)
    (V : ValuationSubring Ω) (hQ : ∀ c, algebraMap ℚ Ω c ∈ V) (hu : V.valuation (algebraMap ℚ[X] Ω (X - C τ)) < 1) (s : Ω →ₐ[k] Ω) (hs : ∀ x, V.valuation x < 1 → V.valuation (s x) < 1)
    (hc : ∀ g : ℚ[X], g ≠ 0 → (g.map (algebraMap ℚ D)).Splits → ∀ c, aeval c g = 0 → s c = c) (a : Ω) (ha : ∀ θ : Ω →ₐ[k] E, θ a ∈ j.range) : s a = a := by
  have : IsScalarTower ℚ ℚ[X] Ω := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have aC : ∀ c, algebraMap ℚ[X] Ω (C c) = algebraMap ℚ Ω c := fun c => (IsScalarTower.algebraMap_apply ℚ ℚ[X] Ω c).symm
  have aV : ∀ x ∈ V, ∀ g : ℚ[X], aeval x g ∈ V := fun x hx g => by
    rw [aeval_eq_sum_range]
    exact sum_mem fun n _ => by rw [Algebra.smul_def]; exact mul_mem (hQ _) (pow_mem hx _)
  have v1 : ∀ c : ℚ, c ≠ 0 → V.valuation (algebraMap ℚ Ω c) = 1 := fun c c0 => le_antisymm ((V.valuation_le_one_iff _).2 (hQ c)) (by
    have := (V.valuation_le_one_iff _).2 (hQ c⁻¹)
    rwa [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (by simpa using c0))] at this)
  have ml : ∀ x ∈ V, ∀ y, V.valuation y < 1 → V.valuation (y * x) < 1 := fun x hx y hy => by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hy ((V.valuation_le_one_iff _).2 hx)
  have hB : ∀ b, algebraMap ℚ[X] Ω b ∈ V := fun b => by
    have : algebraMap ℚ[X] Ω X ∈ V := by
      have := add_mem ((V.valuation_le_one_iff _).1 hu.le) (hQ τ)
      rwa [map_sub, aC, sub_add_cancel] at this
    have := aV _ this b
    rwa [aeval_algebraMap_apply, aeval_X_left_apply] at this
  have b1 : ∀ b : ℚ[X], b.eval τ ≠ 0 → V.valuation (algebraMap ℚ[X] Ω b) = 1 := fun b h => by
    obtain ⟨c, e⟩ := X_sub_C_dvd_sub_C_eval (p := b) (a := τ)
    rw [sub_eq_iff_eq_add.1 e, map_add, map_mul, aC, Valuation.map_add_eq_of_lt_right, v1 _ h]
    rw [v1 _ h]; exact ml _ (hB _) _ hu
  have hv : ∀ b, V.valuation (algebraMap ℚ[X] Ω b) < 1 ↔ X - C τ ∣ b := fun b =>
    ⟨fun h => dvd_iff_isRoot.2 (by_contra fun n => (b1 b n).not_lt h), fun ⟨c, e⟩ => by rw [e, map_mul]; exact ml _ (hB _) _ hu⟩
  have H : ∀ r x, j x = algebraMap k E r → algebraMap k Ω r ∈ V ∧ ev x ∈ Set.range (algebraMap ℚ D) := fun r x e => by
    obtain ⟨A, B, co, rfl⟩ := IsFractionRing.exists_reduced_fraction ℚ[X] r
    have e1 : x * i B = i A := ji (by rw [map_mul, e, ij, ij, ← map_mul, IsLocalization.mk'_spec])
    have e2 := congrArg ev e1
    rw [map_mul, he, he] at e2
    have B0 : B.1.eval τ ≠ 0 := fun z => not_isUnit_X_sub_C τ (co (dvd_iff_isRoot.2 (by simpa [z] using e2.symm)) (dvd_iff_isRoot.2 z))
    refine ⟨?_, A.eval τ / B.1.eval τ, by rw [map_div₀, ← e2, mul_div_cancel_right₀ _ (by simpa using B0)]⟩
    rw [IsFractionRing.mk'_eq_div, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← V.valuation_le_one_iff, map_div₀, b1 _ B0, div_one, V.valuation_le_one_iff]
    exact hB _
  have inV := mem_valuationSubring_of_forall_algHom_mem_range j V fun r ⟨x, e⟩ => (H r x e).1
  have k0 : algebraMap ℚ[X] k (X - C τ) ≠ 0 := by simpa only [ne_eq, FaithfulSMul.algebraMap_eq_zero_iff] using X_sub_C_ne_zero τ
  have h0 : algebraMap ℚ[X] Ω (X - C τ) ≠ 0 := by rw [IsScalarTower.algebraMap_apply ℚ[X] k Ω]; exact (_root_.map_ne_zero _).2 k0
  refine fixed_of_valuation_aeval_derivative_eq_one V (s.restrictScalars ℚ[X]) (X - C τ) (irreducible_X_sub_C τ) h0 hB hv {a | ∀ θ : Ω →ₐ[k] E, θ a ∈ j.range} (fun a ha => ?_) a ha
  obtain ⟨m, hm, hr⟩ := em_lift j a ha
  have mo : (((m.map (X - C ·)).prod).map ev).Monic := (monic_multiset_prod_of_monic _ _ fun x _ => monic_X_sub_C x).map _
  have l : ((m.map (X - C ·)).prod).map ev ∈ lifts (algebraMap ℚ D) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact (H ((minpoly k a).coeff n) _ (by rw [← coeff_map, hm, coeff_map])).2
  obtain ⟨f, e, -, fm⟩ := lifts_and_natDegree_eq_and_monic l mo
  obtain ⟨g, n, sq, gf, fg⟩ := exists_squarefree_dvd_pow_of_ne_zero fm.ne_zero
  have gs : (g.map (algebraMap ℚ D)).Splits := by
    refine Splits.of_dvd ?_ (fm.map _).ne_zero (Polynomial.map_dvd _ gf)
    rw [e]
    exact (Splits.multisetProd fun x hx => by obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx; exact Splits.X_sub_C y).map _
  have h1 : ∀ θ : Ω →ₐ[k] E, θ (aeval a g / algebraMap ℚ[X] Ω (X - C τ)) ∈ j.range := fun θ => by
    obtain ⟨x, xm, hx⟩ := hr θ
    have r1 : aeval (ev x) f = 0 := by
      rw [aeval_def, ← eval_map, e, eval_map, eval₂_at_apply, eval_multiset_prod, Multiset.prod_eq_zero, map_zero]
      rw [Multiset.map_map]
      exact Multiset.mem_map.2 ⟨x, xm, by simp⟩
    have r2 : aeval (ev x) g = 0 := by
      have := aeval_eq_zero_of_dvd_aeval_eq_zero fg r1
      rw [map_pow] at this
      exact eq_zero_of_pow_eq_zero this
    obtain ⟨y, hy⟩ := ke (eval₂ (i.comp C) x g) (by rw [hom_eval₂, ← r2, aeval_def]; congr 1; exact Subsingleton.elim _ _)
    refine ⟨y, ?_⟩
    have := congrArg j hy
    rw [hom_eval₂, map_mul, ij, hx] at this
    rw [map_div₀, IsScalarTower.algebraMap_apply ℚ[X] k Ω, θ.commutes, eq_div_iff ((_root_.map_ne_zero _).2 k0), mul_comm, ← this, aeval_def]
    refine Eq.trans ?_ (hom_eval₂ g _ (θ : Ω →+* E) a).symm
    congr 1
    exact Subsingleton.elim _ _
  have e1 : aeval a g = algebraMap ℚ[X] Ω (X - C τ) * (aeval a g / algebraMap ℚ[X] Ω (X - C τ)) := (mul_div_cancel₀ _ h0).symm
  have gl : V.valuation (aeval a g) < 1 := by rw [e1]; exact ml _ (inV _ h1) _ hu
  refine ⟨(IsFractionRing.isAlgebraic_iff ℚ[X] k Ω).2 (Algebra.IsAlgebraic.isAlgebraic a), inV a ha, ?_, g.map (algebraMap ℚ ℚ[X]), _, h1, by rw [aeval_map_algebraMap]; exact e1, ?_⟩
  · obtain ⟨c, cr, cl⟩ : ∃ c, aeval c g = 0 ∧ V.valuation (a - c) < 1 := by
      by_contra! n
      refine gl.not_ge ?_
      rw [(IsAlgClosed.splits _).aeval_eq_prod_aroots, map_mul, v1 _ (leadingCoeff_ne_zero.2 sq.ne_zero), one_mul, map_multiset_prod, Multiset.map_map]
      refine Multiset.one_le_prod_of_one_le fun x hx => ?_
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
      exact n c (mem_aroots.1 hc).2
    have := Valuation.map_sub_lt _ (hs _ cl) cl
    rwa [map_sub s, hc g sq.ne_zero gs c cr, sub_sub_sub_cancel_right] at this
  · obtain ⟨A, B, e⟩ := PerfectField.separable_iff_squarefree.2 sq
    rw [derivative_map, aeval_map_algebraMap]
    refine le_antisymm ((V.valuation_le_one_iff _).2 (aV _ (inV a ha) _)) (not_lt.1 fun h => ?_)
    have := Valuation.map_add_lt _ (ml _ (aV _ (inV a ha) A) _ gl) (ml _ (aV _ (inV a ha) B) _ h)
    rw [← map_mul (aeval a), ← map_mul (aeval a), ← map_add (aeval a), mul_comm g, mul_comm _ B, e, map_one, map_one] at this
    exact lt_irrefl _ this
end ProPGrothendieck.NumberFieldCase₂.W
