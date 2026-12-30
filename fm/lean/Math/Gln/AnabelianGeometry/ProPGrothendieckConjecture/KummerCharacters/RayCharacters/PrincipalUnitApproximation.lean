import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Statements

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open ProPGrothendieck.MeasureValuedCocycles

section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
def normalConj (N : Subgroup G) [hN : N.Normal] (y : G) (g : N) : N := ⟨y⁻¹ * g * y, hN.conj_mem' _ g.2 y⟩
def twistedConjOp (N : Subgroup G) [N.Normal] (c : ℂ_[p]) (y : G) : Module.End ℂ_[p] (N → ℂ_[p]) := c • LinearMap.funLeft _ _ (normalConj N y)
omit [TopologicalSpace G] in
theorem twistedConjOp_pow_apply (N : Subgroup G) [N.Normal] (c : ℂ_[p]) (y : G) (n : ℕ) (f : N → ℂ_[p]) (g : N) :
    (twistedConjOp N c y ^ n) f g = c ^ n * f (normalConj N (y ^ n) g) := by
  induction n generalizing g with
  | zero => simp [normalConj]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change c * (twistedConjOp N c y ^ n) f (normalConj N y g) = _
    rw [ih, pow_succ', mul_assoc]
    congr 3
    ext
    simp [normalConj, pow_succ', mul_assoc]
def finiteRankAdditiveVanishing (X : Type) [Group X] [TopologicalSpace X] (L : X → Prop) : Submodule ℂ_[p] (X → ℂ_[p]) where
  carrier := {f | IsFiniteRankAdditiveMap ⊤ f ∧ ∀ g, L g → f g = 0}
  zero_mem' := ⟨⟨by simp, continuousOn_const, by simp, ⊥, inferInstance, by simp⟩, by simp⟩
  add_mem' := by
    rintro f f' ⟨⟨a, b, c, S, hS, d⟩, e⟩ ⟨⟨-, b', c', S', hS', d'⟩, e'⟩
    refine ⟨⟨a, b.add b', fun g hg h hh => ?_, S ⊔ S', inferInstance, fun g hg => Submodule.add_mem_sup (d g hg) (d' g hg)⟩,
      fun g hg => by simp [e g hg, e' g hg]⟩
    simp only [Pi.add_apply, c g hg h hh, c' g hg h hh]; ring
  smul_mem' := by
    rintro x f ⟨⟨a, b, c, S, hS, d⟩, e⟩
    refine ⟨⟨a, continuousOn_const.mul b, fun g hg h hh => ?_, S.map (LinearMap.mulLeft ℚ_[p] x), inferInstance,
      fun g hg => ⟨_, d g hg, rfl⟩⟩, fun g hg => by simp [e g hg]⟩
    simp only [Pi.smul_apply, c g hg h hh, smul_add]
theorem finiteRankAdditiveVanishing_stable [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] (c : ℂ_[p]) (y : G) (L : G → Prop) (hL : ∀ g, L g → L (y⁻¹ * g * y)) :
    ∀ f ∈ finiteRankAdditiveVanishing (p := p) N (fun g => L g.1), twistedConjOp N c y f ∈ finiteRankAdditiveVanishing (p := p) N (fun g => L g.1) := by
  rintro f ⟨⟨a, b, c', S, hS, d⟩, e⟩
  refine Submodule.smul_mem _ c (x := fun g => f (normalConj N y g)) ⟨⟨a, ?_, fun g _ h _ => ?_, S, hS, fun g _ => d _ trivial⟩, fun g hg => e _ (hL _ hg)⟩
  · have hc : Continuous (normalConj N y) := Continuous.subtype_mk (by fun_prop) _
    exact ((continuousOn_univ.1 b).comp hc).continuousOn
  · rw [← c' _ trivial _ trivial]
    refine congrArg f ?_
    ext
    simp [normalConj, mul_assoc]
end
theorem exists_pow_eq_of_pow_orderOf_eq_one {A : Type*} [Group A] [Finite A] [IsCyclic A] (u v : A) (h : u ^ orderOf v = 1) : ∃ k : ℕ, v ^ k = u := by
  classical
  have := Fintype.ofFinite A
  have h1 : (Finset.range (orderOf v)).image (v ^ ·) = Finset.univ.filter (· ^ orderOf v = 1) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]⟩
    · rw [Finset.card_image_of_injOn (by simpa using pow_injOn_Iio_orderOf), Finset.card_range]
      exact IsCyclic.card_pow_eq_one_le (orderOf_pos v)
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (h1 ▸ (by simpa using h : u ∈ Finset.univ.filter (· ^ orderOf v = 1)))
  exact ⟨i, hi⟩
theorem principal_unit_eq_pow_mod_succ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (v : ℤ_[p]ˣ) (h : ¬ IsOfFinOrder v) :
    ∃ r₀, ∀ r ≥ r₀, ∀ u : ℤ_[p]ˣ, PadicInt.toZModPow r (u : ℤ_[p]) = 1 →
      ∃ k : ℕ, Units.map (PadicInt.toZModPow (r + 1)).toMonoidHom (v ^ k) = Units.map (PadicInt.toZModPow (r + 1)).toMonoidHom u := by
  have hp : p.Prime := Fact.out
  obtain ⟨r₀, h0⟩ : ∃ r₀, PadicInt.toZModPow r₀ ((v : ℤ_[p]) ^ (p - 1)) ≠ 1 := by
    by_contra! H
    refine h (isOfFinOrder_iff_pow_eq_one.2 ⟨p - 1, by have := hp.two_le; omega, Units.ext ?_⟩)
    exact PadicInt.ext_of_toZModPow.1 fun n => by simpa using H n
  refine ⟨r₀ + 1, fun r hr u hu => ?_⟩
  have : NeZero (p ^ (r + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have := ZMod.isCyclic_units_of_prime_pow p hp hp2 (r + 1)
  simp only [map_pow]
  refine exists_pow_eq_of_pow_orderOf_eq_one _ _ ?_
  set w := Units.map (PadicInt.toZModPow (r + 1)).toMonoidHom v with hw
  have h1 : p ∣ orderOf w := by
    by_contra H
    have h2 : orderOf w ∣ p ^ r * (p - 1) := by
      have := orderOf_dvd_card (x := w)
      rwa [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp] at this
    have h3 := orderOf_dvd_iff_pow_eq_one.1 (((hp.coprime_iff_not_dvd.2 H).symm.pow_right r).dvd_of_dvd_mul_left h2)
    have h4 : PadicInt.toZModPow (r + 1) ((v : ℤ_[p]) ^ (p - 1)) = 1 := by simpa [hw] using congrArg Units.val h3
    have hr' : r₀ ≤ r + 1 := by omega
    exact h0 (by rw [← PadicInt.cast_toZModPow r₀ (r + 1) hr', h4]; exact ZMod.cast_one (pow_dvd_pow p hr'))
  obtain ⟨c, hc⟩ := h1
  rw [hc, pow_mul]
  have h5 : (p : ℤ_[p]) ^ r ∣ (u : ℤ_[p]) - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hu, map_one, sub_self]
  have h6 : (p : ℤ_[p]) ^ (r + 1) ∣ (u : ℤ_[p]) ^ p - 1 := by
    have := dvd_geom_sum₂_self ((dvd_pow_self _ (by omega)).trans h5)
    rw [← geom_sum_mul, pow_succ']
    exact mul_dvd_mul (by simpa using this) h5
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h6
  rw [show Units.map (PadicInt.toZModPow (r + 1)).toMonoidHom u ^ p = 1 from Units.ext (by simpa using h6), one_pow]
end ProPGrothendieck.KummerCharacters₂.E
