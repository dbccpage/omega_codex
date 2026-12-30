import Gln.AnabelianGeometry.SectionConjecture.Statement.ConstantReduction

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.GenusInequality₂
open scoped IntermediateField Classical
open Filter Module

section sends
variable {L L' : Type} [Field L] [Field L'] {R : Red L L'} {x y : L} {x' y' : L'}

theorem s_ex (h : x ∈ R.W) : ∃ x', R.Sends x x' := ⟨_, h, rfl⟩

theorem s_uniq (h : R.Sends x x') (h' : R.Sends x y') : x' = y' := h.2.symm.trans h'.2

theorem s_one : R.Sends 1 1 := ⟨R.W.one_mem, R.r.map_one⟩

theorem s_zero : R.Sends 0 0 := ⟨R.W.zero_mem, R.r.map_zero⟩

theorem s_add (h : R.Sends x x') (h' : R.Sends y y') : R.Sends (x + y) (x' + y') := by
  obtain ⟨h, rfl⟩ := h; obtain ⟨h', rfl⟩ := h'
  exact ⟨add_mem h h', R.r.map_add ⟨x, h⟩ ⟨y, h'⟩⟩

theorem s_mul (h : R.Sends x x') (h' : R.Sends y y') : R.Sends (x * y) (x' * y') := by
  obtain ⟨h, rfl⟩ := h; obtain ⟨h', rfl⟩ := h'
  exact ⟨mul_mem h h', R.r.map_mul ⟨x, h⟩ ⟨y, h'⟩⟩

theorem s_neg (h : R.Sends x x') : R.Sends (-x) (-x') := by
  obtain ⟨h, rfl⟩ := h
  exact ⟨neg_mem h, R.r.map_neg ⟨x, h⟩⟩

theorem s_sub (h : R.Sends x x') (h' : R.Sends y y') : R.Sends (x - y) (x' - y') := by
  simpa only [sub_eq_add_neg] using s_add h (s_neg h')

theorem s_pow (h : R.Sends x x') (n : ℕ) : R.Sends (x ^ n) (x' ^ n) := by
  induction n with
  | zero => simpa using s_one
  | succ n ih => simpa only [pow_succ] using s_mul ih h

theorem s_sum {ι : Type} (s : Finset ι) {f : ι → L} {f' : ι → L'} (h : ∀ i, R.Sends (f i) (f' i)) :
    R.Sends (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := by
  induction s using Finset.induction_on with
  | empty => simpa using s_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact s_add (h a) ih

theorem s_zero_iff : R.Sends x 0 ↔ x ∈ R.W.nonunits :=
  ⟨fun ⟨h, e⟩ => (R.ker ⟨x, h⟩).1 e, fun h => ⟨ValuationSubring.nonunits_subset h, (R.ker _).2 h⟩⟩

theorem s_inv (h : R.Sends x x') (h0 : x' ≠ 0) : R.Sends x⁻¹ x'⁻¹ := by
  have hn : x ∉ R.W.nonunits := fun hn => h0 (s_uniq h (s_zero_iff.2 hn))
  rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at hn
  obtain ⟨z, hz⟩ := s_ex hn.2
  have h1 := s_mul h hz
  rw [mul_inv_cancel₀ hn.1] at h1
  rwa [eq_inv_of_mul_eq_one_right (s_uniq h1 s_one)] at hz

variable (R) in
def compose (T : ValuationSubring L') : ValuationSubring L where
  carrier := {x | ∃ x' ∈ T, R.Sends x x'}
  mul_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, s_mul b d⟩
  one_mem' := ⟨1, T.one_mem, s_one⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, s_add b d⟩
  zero_mem' := ⟨0, T.zero_mem, s_zero⟩
  neg_mem' := fun ⟨_, a, b⟩ => ⟨_, neg_mem a, s_neg b⟩
  mem_or_inv_mem' x := by
    by_cases hx : x ∈ R.W
    · obtain ⟨z, hz⟩ := s_ex hx
      by_cases hT : z ∈ T
      · exact .inl ⟨z, hT, hz⟩
      · exact .inr ⟨z⁻¹, (T.mem_or_inv_mem z).resolve_left hT, s_inv hz fun h => hT (h ▸ T.zero_mem)⟩
    · exact .inr ⟨0, T.zero_mem, s_zero_iff.2 ((ValuationSubring.inv_mem_nonunits_iff _).2 (.inr hx))⟩

theorem integral_closure_iff (s : Set L) (y : L) :
    IsIntegral (Subring.closure s) y ↔ ∀ w : ValuationSubring L, s ⊆ w → y ∈ w := by
  have h := SetLike.ext_iff.1 (iInf_valuationSubring_superset (s := s)) y
  rw [Subring.mem_iInf] at h
  exact h.symm.trans ⟨fun h w hw => h ⟨w, hw⟩, fun h w => h w.1 w.2⟩

theorem s_integral {s : Set L} (hy : IsIntegral (Subring.closure s) y) (T : ValuationSubring L')
    (hs : ∀ x ∈ s, ∃ x' ∈ T, R.Sends x x') (h : R.Sends y y') : y' ∈ T := by
  obtain ⟨z, hz, e⟩ := (integral_closure_iff s y).1 hy (compose R T) hs
  exact s_uniq e h ▸ hz
end sends

section places
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem integral_iff (t y : F) : IsIntegral (Algebra.adjoin k {t}) y ↔ ∀ w : Place k F, t ∈ w.1 → y ∈ w.1 := by
  have h := integral_closure_iff (Set.range (algebraMap k F) ∪ {t}) y
  rw [← Algebra.adjoin_eq_ring_closure] at h
  refine Iff.trans h ⟨fun h w hw => h w.1 ?_, fun h w hw => ?_⟩
  · rintro _ (⟨a, rfl⟩ | rfl)
    exacts [w.2.mem a, hw]
  · by_cases e : w = ⊤
    · subst e; trivial
    · exact h ⟨w, e, fun a => hw (.inl ⟨a, rfl⟩)⟩ (hw (.inr rfl))

theorem algebraic_of_places {y : F} (h : ∀ w : Place k F, y ∈ w.1) : IsAlgebraic k y := by
  have h1 := (integral_iff (k := k) 0 y).2 fun w _ => h w
  have : Algebra.IsIntegral k (Algebra.adjoin k {(0 : F)}) :=
    Algebra.IsIntegral.adjoin (by rintro _ rfl; exact isIntegral_zero)
  exact (isIntegral_trans (R := k) y h1).isAlgebraic

theorem mem_V (t y : F) (m : ℕ) : y ∈ V k t m ↔
    IsIntegral (Algebra.adjoin k {t}) y ∧ IsIntegral (Algebra.adjoin k {t⁻¹}) (y / t ^ m) := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x h => exact h
  | zero => rw [zero_div]; exact ⟨isIntegral_zero, isIntegral_zero⟩
  | add x y _ _ a b => rw [add_div]; exact ⟨a.1.add b.1, a.2.add b.2⟩
  | smul c x _ a =>
    simp only [integral_iff, Algebra.smul_def, mul_div_assoc] at a ⊢
    exact ⟨fun w h => mul_mem (w.2.mem c) (a.1 w h), fun w h => mul_mem (w.2.mem c) (a.2 w h)⟩

theorem const_nonunit (w : Place k F) {a : k} (h : algebraMap k F a ∈ w.1.nonunits) : a = 0 := by
  rw [ValuationSubring.mem_nonunits_iff_or, ← map_inv₀] at h
  exact (map_eq_zero _).1 (h.resolve_right fun h => h (w.2.mem _))

theorem mul_nonunit {w : ValuationSubring F} {x y : F} (hx : x ∈ w) (hy : y ∈ w.nonunits) : x * y ∈ w.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hy ⊢
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((w.valuation_le_one_iff x).2 hx)).trans_lt hy

theorem exists_eval (w : Place k F) (hv : ∀ x ∈ w.1, ∃ a : k, x - algebraMap k F a ∈ w.1.nonunits) :
    ∃ E : Red F k, E.W = w.1 ∧ ∀ x a, E.Sends x a ↔ x - algebraMap k F a ∈ w.1.nonunits := by
  let i : k →+* w.1 := (algebraMap k F).codRestrict w.1 w.2.mem
  let j := (IsLocalRing.residue w.1).comp i
  have key : ∀ (x : w.1) (a : k), IsLocalRing.residue w.1 x = j a ↔ x.1 - algebraMap k F a ∈ w.1.nonunits := by
    intro x a
    rw [← sub_eq_zero, RingHom.comp_apply, ← map_sub, IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
    rfl
  have hj : Function.Bijective j := ⟨j.injective, fun z => by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨a, ha⟩ := hv x.1 x.2
    exact ⟨a, ((key x a).2 ha).symm⟩⟩
  let e := RingEquiv.ofBijective j hj
  have key' : ∀ (x : w.1) (a : k), (e.symm.toRingHom.comp (IsLocalRing.residue w.1)) x = a ↔ x.1 - algebraMap k F a ∈ w.1.nonunits :=
    fun x a => e.symm_apply_eq.trans (key x a)
  refine ⟨⟨w.1, e.symm.toRingHom.comp (IsLocalRing.residue w.1), fun x => by simpa using key' x 0⟩, rfl, fun x a => ?_⟩
  refine ⟨fun ⟨h, e⟩ => (key' ⟨x, h⟩ a).1 e, fun h => ⟨?_, (key' _ a).2 h⟩⟩
  simpa using add_mem (ValuationSubring.nonunits_subset h : _ ∈ w.1) (w.2.mem a)

variable {w : ValuationSubring F} (hw : IsDiscreteValuationRing w)
include hw

theorem mem_iff_ord (f : F) : f ∈ w ↔ 0 ≤ ord w f := by
  by_cases h0 : f = 0
  · subst h0; simp [ord]
  rw [ord, dite_eq_left hw, neg_nonneg, WithZero.log_le_iff_le_exp ((Valuation.ne_zero_iff _).2 h0), WithZero.exp_zero]
  refine ⟨fun h => IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ (⟨f, h⟩ : w), fun h => ?_⟩
  obtain ⟨a, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h
  exact a.2

theorem ord_mul {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : ord w (f * g) = ord w f + ord w g := by
  simp only [ord, dite_eq_left hw]
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hf) ((Valuation.ne_zero_iff _).2 hg), neg_add]

theorem ord_inv (f : F) : ord w f⁻¹ = -ord w f := by
  simp only [ord, dite_eq_left hw]
  rw [map_inv₀, WithZero.log_inv]

theorem ord_pow (f : F) (n : ℕ) : ord w (f ^ n) = n * ord w f := by
  simp only [ord, dite_eq_left hw]
  rw [map_pow, WithZero.log_pow]; simp

theorem nonunit_iff_ord (f : F) : f ∈ w.nonunits ↔ f = 0 ∨ 0 < ord w f := by
  rw [ValuationSubring.mem_nonunits_iff_or, mem_iff_ord hw, ord_inv hw]; simp

theorem arch_of_discreteValuationRing : Arch w := by
  intro a ha b hb
  by_cases h0 : a = 0
  · exact ⟨1, by simp [h0]⟩
  have h1 := ((nonunit_iff_ord hw a).1 ha).resolve_left h0
  refine ⟨(ord w b).toNat, ?_⟩
  rw [mem_iff_ord hw, div_eq_mul_inv, ord_mul hw (pow_ne_zero _ h0) (inv_ne_zero hb), ord_inv hw, ord_pow hw]
  have := Int.self_le_toNat (ord w b)
  have h2 : (0 : ℤ) ≤ ((ord w b).toNat : ℤ) := Int.natCast_nonneg _
  nlinarith

omit hw in
theorem arch_ev (h : Arch w) {a : F} (ha : a ∈ w.nonunits) (b : F) : ∀ᶠ M : ℕ in atTop, a ^ M * b ∈ w := by
  by_cases h0 : b = 0
  · simp [h0]
  obtain ⟨M, hM⟩ := h a ha b⁻¹ (inv_ne_zero h0)
  rw [div_inv_eq_mul] at hM
  filter_upwards [eventually_ge_atTop M] with n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_add, mul_assoc]
  exact mul_mem (pow_mem (ValuationSubring.nonunits_subset ha : a ∈ w) d) hM
end places

end SectionsAndComplements.FunctionField₂.GenusInequality₂
