import Gln.AnabelianGeometry.ReciprocityLaw.Prym.MotiveAction

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Motive
open Subgroup Module Polynomial

variable {C : Type} [Field C]

section linear
variable {H W : Type} [AddCommGroup H] [Module C H] [AddCommGroup W] [Module C W] {T : End C H}
  {n : ℕ}

theorem trace_mul_projection [FiniteDimensional C H] {i : W →ₗ[C] H} (hi : Function.Injective i)
    {Q g : End C H} {f : End C W} (range : ∀ l, ∃ w, i w = Q l) (fixes : ∀ w, Q (i w) = i w)
    (h : ∀ w, i (f w) = g (i w)) : (g * Q).trace C H = f.trace C W := by
  have := FiniteDimensional.of_injective i hi
  obtain ⟨q, hq⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  replace hq (w) : q (i w) = w := LinearMap.congr_fun hq w
  have : g * Q = i ∘ₗ f ∘ₗ q ∘ₗ Q :=
    LinearMap.ext fun l => (range l).elim fun w hw => by simp [← hw, hq, h]
  rw [this, LinearMap.trace_comp_comm']
  exact congrArg _ (LinearMap.ext fun w => by simp [fixes, hq])

theorem trace_eq_average [CharZero C] [FiniteDimensional C H] (hn : n ≠ 0) (hT : T ^ n = 1)
    {i : W →ₗ[C] H} (hi : Function.Injective i) (range : ∀ l, (∃ w, i w = l) ↔ T l = l)
    {g : End C H} {f : End C W} (h : ∀ w, i (f w) = g (i w)) :
    f.trace C W = ∑ k ∈ Finset.range n, (n : C)⁻¹ * (g * T ^ k).trace C H := by
  have hsum := mul_geom_sum T n
  rw [hT, sub_self, sub_mul, one_mul, sub_eq_zero] at hsum
  rw [← trace_mul_projection (Q := (n : C)⁻¹ • ∑ k ∈ Finset.range n, T ^ k) hi
    (fun l => (range _).2 (by rw [← End.mul_apply, mul_smul_comm, hsum])) (fun w => ?_) h]
  · simp [Finset.mul_sum]
  · simp [End.pow_apply, Function.iterate_fixed ((range _).1 ⟨w, rfl⟩),
      ← Nat.cast_smul_eq_nsmul C, hn]

theorem ker_aeval_prod_le {U : Submodule C H} (s : Finset C)
    (h : ∀ ζ ∈ s, ∀ l, T l = ζ • l → l ∈ U) :
    (aeval T (∏ ζ ∈ s, (X - Polynomial.C ζ))).ker ≤ U := by
  induction s using Finset.cons_induction with
  | empty => simp [End.one_eq_id]
  | cons ζ s hζ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.prod_cons, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime]
    · exact sup_le (fun l hl => h.1 l (by simpa [sub_eq_zero] using hl)) (ih h.2)
    · exact .prod_right fun ξ hξ =>
        pairwise_coprime_X_sub_C Function.injective_id (ne_of_mem_of_not_mem hξ hζ).symm

theorem exists_primitive_projection [CharZero C] (hn : n ≠ 0) (hT : T ^ n = 1) {ξ : C}
    (hξ : IsPrimitiveRoot ξ n) : ∃ (m : ℕ) (c : ℕ → ℚ) (ε : End C H),
      ε = ∑ k ∈ Finset.range m, (c k : C) • T ^ k ∧
      (∀ ζ : C, IsPrimitiveRoot ζ n → ∀ l, T l = ζ • l → ε l = l) ∧
      ∀ g : End C H, (∀ ζ : C, IsPrimitiveRoot ζ n → ∀ l, T l = ζ • l → g l = l) → g * ε = ε := by
  obtain ⟨Ψ, hΨ⟩ := cyclotomic.dvd_X_pow_sub_one n ℚ
  obtain ⟨a, b, hab⟩ := (hΨ ▸ X_pow_sub_one_separable_iff.2 (Nat.cast_ne_zero.2 hn)).isCoprime
  let F := (b * Ψ).map (Rat.castHom C)
  refine ⟨F.natDegree + 1, (b * Ψ).coeff, aeval T F, ?_, fun ζ hζ l hl => ?_,
    fun g hg => LinearMap.ext fun l => ?_⟩
  · simp only [aeval_eq_sum_range, F, coeff_map, Rat.coe_castHom]
  · rw [End.aeval_apply_of_mem_apply_eq_smul hl]
    simp only [F, eq_sub_of_add_eq' hab]
    simp [(hζ.isRoot_cyclotomic hn.bot_lt).eq_zero]
  · refine ker_aeval_prod_le (T := T) (U := LinearMap.eqLocus g .id) (primitiveRoots n C)
      (fun ζ hζ => hg ζ (isPrimitiveRoot_of_mem_primitiveRoots hζ)) ?_
    rw [← cyclotomic_eq_prod_X_sub_primitiveRoots hξ, LinearMap.mem_ker, ← End.mul_apply, ← map_mul,
      ← map_cyclotomic n (Rat.castHom C), ← Polynomial.map_mul, mul_left_comm, ← hΨ]
    simp [hT]

end linear

variable {G : Type} [Group G] [TopologicalSpace G]

structure IsCyclicCover (θ : G → C) (O N : Subgroup G) (d : G) (n : ℕ) : Prop where
  isCharacter : IsCharacter O θ
  mem_iff : ∀ x, x ∈ N ↔ θ x = 1
  ne_zero : n ≠ 0
  isPrimitiveRoot : IsPrimitiveRoot (θ d) n
  pow_eq_one : ∀ x ∈ O, θ x ^ n = 1

theorem exists_isCyclicCover {K : Type} [Field K] {X : Extension K} {O : Subgroup X.E} {θ : X.E → C}
    (h : IsCharacter O θ) (hO : X.IsCover O) : ∃ N d n, X.IsCover N ∧ IsCyclicCover θ O N d n := by
  obtain ⟨m, hm, hpow⟩ := h.exists_pow_eq_one hO
  let A := MonoidHom.mrange h.toMonoidHom
  have hA : Monoid.ExponentExists A :=
    ⟨m, hm.bot_lt, by rintro ⟨_, x, rfl⟩; exact Subtype.ext (hpow x x.2)⟩
  obtain ⟨⟨_, d, rfl⟩, hd⟩ := Monoid.exists_orderOf_eq_exponent hA
  refine ⟨h.ker, d, Monoid.exponent A, h.isCover_ker hO, h, fun _ => .rfl, hA.exponent_ne_zero, ?_,
    fun x hx => congrArg Subtype.val (Monoid.pow_exponent_eq_one (G := A) ⟨θ x, ⟨x, hx⟩, rfl⟩)⟩
  rw [← hd, ← orderOf_submonoid]
  exact .orderOf _

namespace IsCyclicCover
variable {θ : G → C} {O N : Subgroup G} {d e x : G} {n : ℕ} (h : IsCyclicCover θ O N d n)
include h

theorem generator_mem : d ∈ O :=
  (h.isCharacter.ne_zero_iff d).1 (h.isPrimitiveRoot.ne_zero h.ne_zero)

theorem conj_eq (hx : x ∈ O) : conj x θ = θ := conj_eq_self_iff.2 (h.isCharacter.map_conj hx)

theorem mem_normalizer (he : conj e θ = θ) : e ∈ normalizer N :=
  mem_normalizer_iff.2 fun x => by rw [h.mem_iff, h.mem_iff, conj_eq_self_iff.1 he]

theorem le_normalizer : O ≤ normalizer N := fun _ hx => h.mem_normalizer (h.conj_eq hx)

theorem comp {D : Type} [Field D] (i : C →+* D) : IsCyclicCover (i ∘ θ) O N d n where
  isCharacter := h.isCharacter.comp i
  mem_iff x := (h.mem_iff x).trans (map_eq_one_iff i i.injective).symm
  ne_zero := h.ne_zero
  isPrimitiveRoot := h.isPrimitiveRoot.map_of_injective i.injective
  pow_eq_one x hx := by rw [Function.comp_apply, ← map_pow, h.pow_eq_one x hx, map_one]

theorem pow {k : ℕ} (hk : k ≠ 0) (hkn : k.Coprime n) : IsCyclicCover (θ ^ k) O N d n where
  isCharacter := h.isCharacter.pow hk
  mem_iff x := (h.mem_iff x).trans ⟨fun hx => by simp [hx], fun hx =>
    (pow_eq_one_iff_of_coprime hkn).1 ⟨hx, h.pow_eq_one x ((h.isCharacter.pow hk).mem_of_eq_one hx)⟩⟩
  ne_zero := h.ne_zero
  isPrimitiveRoot := h.isPrimitiveRoot.pow_of_coprime k hkn
  pow_eq_one x hx := by rw [Pi.pow_apply, pow_right_comm, h.pow_eq_one x hx, one_pow]

variable [TopologicalSpace C] [IsTopologicalRing C]

theorem part_le : part θ ≤ cohomology C N := fun _ hl =>
  ⟨fun x hx => hl.1 x (mt (h.mem_iff x).2 hx), hl.2.1.mono fun x => (h.mem_iff x).1⟩

variable [ContinuousMul G]

theorem commute_action (hx : x ∈ O) (he : conj e θ = θ) :
    Commute (action C N x) (action C N e) := by
  have hx' := h.le_normalizer hx
  have he' := h.mem_normalizer he
  rw [commute_iff_eq, ← action_mul hx' he', ← action_mul he' hx']
  refine action_congr (mul_mem he' hx') ((h.mem_iff _).2 ?_)
  rw [mul_inv_rev, mul_assoc, h.isCharacter.map_mul_left (inv_mem hx), ← mul_assoc,
    ← conj_apply e θ, he, h.isCharacter.map_inv, inv_mul_cancel₀ (h.isCharacter.ne_zero hx)]

theorem action_pow_eq_one : action C N d ^ n = 1 := by
  rw [← action_pow (h.le_normalizer h.generator_mem), action_of_mem]
  rw [h.mem_iff, h.isCharacter.map_pow h.generator_mem, h.isPrimitiveRoot.pow_eq_one]

theorem mem_part_iff (l : cohomology C N) : l.1 ∈ part θ ↔ θ d • action C N d l = l := by
  have key (x) (hx : x ∈ O) : θ x • action C N x l = l ↔ ∀ y, l.1 (x * y * x⁻¹) = θ x * l.1 y := by
    rw [eq_comm, Subtype.ext_iff, Submodule.coe_smul, coe_action (h.le_normalizer hx), funext_iff,
      (MulAut.conj x).surjective.forall]
    simp [mul_assoc]
  have hd := h.generator_mem
  refine ⟨fun hl => (key d hd).2 fun y => hl.2.2 d y (h.isCharacter.ne_zero hd), fun hl =>
    ⟨fun x hx => l.2.1 x (mt (h.mem_iff x).1 hx), l.2.2.mono fun x => (h.mem_iff x).2,
      fun x y hx => ?_⟩⟩
  have hxO := (h.isCharacter.ne_zero_iff x).1 hx
  have : NeZero n := ⟨h.ne_zero⟩
  obtain ⟨k, -, hk⟩ := h.isPrimitiveRoot.eq_pow_of_pow_eq_one (h.pow_eq_one x hxO)
  have hN : (d ^ k)⁻¹ * x ∈ N := by
    rw [h.mem_iff, h.isCharacter.map_mul_right _ hxO, h.isCharacter.map_inv, h.isCharacter.map_pow hd,
      hk, inv_mul_cancel₀ hx]
  refine (key x hxO).1 ?_ y
  rw [action_congr (h.le_normalizer (pow_mem hd k)) hN, action_pow (h.le_normalizer hd), ← hk,
    ← LinearMap.smul_apply, ← _root_.smul_pow, End.pow_apply]
  exact Function.iterate_fixed hl k

variable [CharZero C]

theorem trace_eq_sum [FiniteDimensional C (cohomology C N)] {f : End C (part θ)}
    {g : End C (cohomology C N)} (hfg : ∀ l, (f l).1 = (g ⟨l, h.part_le l.2⟩).1) :
    f.trace _ _ = ∑ k ∈ Finset.range n, θ d ^ k / n * (g * action C N (d ^ k)).trace _ _ := by
  refine (trace_eq_average (T := θ d • action C N d) (g := g) h.ne_zero ?_
    (Submodule.inclusion_injective h.part_le) (fun l => .trans ?_ (h.mem_part_iff l))
    fun l => Subtype.ext (hfg l)).trans (Finset.sum_congr rfl fun k _ => ?_)
  · rw [_root_.smul_pow, h.action_pow_eq_one, h.isPrimitiveRoot.pow_eq_one, one_smul]
  · exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hl => ⟨⟨l, hl⟩, rfl⟩⟩
  · rw [_root_.smul_pow, mul_smul_comm, map_smul, action_pow (h.le_normalizer h.generator_mem),
      smul_eq_mul, ← mul_assoc, inv_mul_eq_div]

theorem exists_idempotent : ∃ (m : ℕ) (c : ℕ → ℚ) (ε : End C (cohomology C N)) (s : Set (G → C)),
    ε = ∑ k ∈ Finset.range m, (c k : C) • action C N (d ^ k) ∧ ε * ε = ε ∧
    (∀ l, l.1 ∈ part θ → ε l = l) ∧ s.Finite ∧ (∀ θ' ∈ s, IsCyclicCover θ' O N d n) ∧
    ∀ e ∈ normalizer N, (∀ θ' ∈ s, Fixes θ' e) → action C N e * ε = ε := by
  have : NeZero n := ⟨h.ne_zero⟩
  obtain ⟨m, c, ε, hε, fixes, range⟩ :=
    exists_primitive_projection h.ne_zero h.action_pow_eq_one h.isPrimitiveRoot
  have pow (k : ℕ) (hk : k.Coprime n) : IsCyclicCover (θ ^ (k + n)) O N d n :=
    h.pow (by simp [h.ne_zero]) (by simpa using hk)
  refine ⟨m, c, ε, (fun k => θ ^ (k + n)) '' {k | k < n ∧ k.Coprime n}, ?_, range ε fixes,
    fun l hl => fixes _ h.isPrimitiveRoot.inv l ?_, ((Set.finite_Iio n).subset fun _ => And.left).image _,
    Set.forall_mem_image.2 fun k hk => pow k hk.2, fun e he hs => range _ fun ζ hζ l hl => ?_⟩
  · simpa only [action_pow (h.le_normalizer h.generator_mem)] using hε
  · exact (eq_inv_smul_iff₀ (h.isPrimitiveRoot.ne_zero h.ne_zero)).2 ((h.mem_part_iff l).1 hl)
  · obtain ⟨k, hlt, hk, hkζ⟩ := h.isPrimitiveRoot.isPrimitiveRoot_iff.1 hζ.inv
    refine Subtype.ext ((coe_action he l).trans (hs _ ⟨k, ⟨hlt, hk⟩, rfl⟩ _ ?_))
    rw [(pow k hk).mem_part_iff, hl, Pi.pow_apply, pow_add, h.isPrimitiveRoot.pow_eq_one, mul_one, hkζ,
      inv_smul_smul₀ (hζ.ne_zero h.ne_zero)]

end IsCyclicCover
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Motive
