import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.CyclotomicStatements

namespace PadicSections
namespace G

theorem CyclotomicCharacterLemmas.iter_pow {R : Type*} [Monoid R] (x : R) (a : ℕ) (h : x ^ a = x) :
    ∀ k : ℕ, x ^ (a ^ k) = x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, h]

theorem CyclotomicCharacterLemmas.delta_iff {ka K : Type} [Finite ka] [Field K] {l : ℕ} (g : Gal ka K l) :
    ActsAs ka K l g 0 ↔ g ∈ Delta ka K l := by
  simp only [ActsAs, pow_zero, pow_one]
  rfl

theorem CyclotomicCharacterLemmas.mem_const {ka K : Type} [Finite ka] [Field K] {l : ℕ} (x : M ka K l) (m : ℕ)
    (hm : 1 ≤ m) (hx : x ^ (Nat.card ka ^ m) = x) :
    (x : AlgebraicClosure K) ∈ constSet ka (AlgebraicClosure K) :=
  ⟨m, hm, by rw [← IntermediateField.coe_pow, hx]⟩

theorem CyclotomicCharacterLemmas.frob_pow {ka K : Type} [Finite ka] [Field K] {l : ℕ} (φ : Gal ka K l)
    (hφ : ActsAs ka K l φ 1) (j : ℕ) :
    ∀ x : M ka K l, (x : AlgebraicClosure K) ∈ constSet ka (AlgebraicClosure K) →
      (φ ^ j) x = x ^ (Nat.card ka ^ j) := by
  induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x hx
    have h1 : φ x = x ^ Nat.card ka := by simpa using hφ x hx
    have hx' : ((x ^ Nat.card ka : M ka K l) : AlgebraicClosure K) ∈
        constSet ka (AlgebraicClosure K) := by
      obtain ⟨n, hn, hxn⟩ := hx
      refine ⟨n, hn, ?_⟩
      rw [IntermediateField.coe_pow, ← pow_mul, mul_comm, pow_mul, hxn]
    rw [pow_succ, AlgEquiv.mul_apply, h1, ih _ hx', ← pow_mul, ← pow_succ']


theorem CyclotomicCharacterLemmas.core (hP : ConstantActionIsFrobeniusPower) (hF : TowerFrobeniusLiftExists) (hO : OpenOverDeltaContainsConstantLevel) (hN : ConstantLevelSubgroupOpen)
    {l : ℕ} {ka₁ ka₂ K₁ K₂ : Type} [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (hH : ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al)
    (hG₂ : IsGalois K₂ (M ka₂ K₂ l)) (m : ℕ) (hm : 1 ≤ m) (g : Gal ka₂ K₂ l) :
    ∃ j : ℕ, (∀ x : M ka₂ K₂ l, x ^ (Nat.card ka₂ ^ m) = x → g x = x ^ (Nat.card ka₂ ^ j)) ∧
      (∀ x : M ka₁ K₁ l, x ^ (Nat.card ka₂ ^ m) = x → al g x = x ^ (Nat.card ka₂ ^ j)) := by
  have hq : Nat.card ka₁ = Nat.card ka₂ := hH.2.2.2.1
  let U : Subgroup (Gal ka₂ K₂ l) := (ConstantLevelSubgroup ka₁ K₁ l m).comap al.toMulEquiv.toMonoidHom
  have hUo : IsOpen (U : Set (Gal ka₂ K₂ l)) := (hN l ka₁ K₁ m hm).preimage al.continuous
  have hDU : Delta ka₂ K₂ l ≤ U := by
    intro d hd
    show al d ∈ ConstantLevelSubgroup ka₁ K₁ l m
    have h0 := (hH.2.2.2.2.2.2 d 0 (by omega)).1 ((CyclotomicCharacterLemmas.delta_iff d).2 hd)
    rw [CyclotomicCharacterLemmas.delta_iff] at h0
    intro x hx
    exact h0 x (CyclotomicCharacterLemmas.mem_const x m hm hx)
  obtain ⟨m', hm', hNU⟩ := hO l ka₂ K₂ hG₂ U hUo hDU
  obtain ⟨j, hj⟩ := hP l ka₂ K₂ (m * m') (Nat.one_le_iff_ne_zero.2 (by positivity)) g
  obtain ⟨φ, hφ⟩ := hF l ka₂ K₂ hG₂ hH.2.2.2.2.2.1
  have hS : ∀ x : M ka₂ K₂ l, x ^ (Nat.card ka₂ ^ m') = x → x ^ (Nat.card ka₂ ^ (m * m')) = x := by
    intro x h
    rw [mul_comm, pow_mul]
    exact CyclotomicCharacterLemmas.iter_pow x _ h m
  have hS2 : ∀ x : M ka₂ K₂ l, x ^ (Nat.card ka₂ ^ m) = x → x ^ (Nat.card ka₂ ^ (m * m')) = x := by
    intro x h
    rw [pow_mul]
    exact CyclotomicCharacterLemmas.iter_pow x _ h m'
  have hh : (φ ^ j)⁻¹ * g ∈ ConstantLevelSubgroup ka₂ K₂ l m' := by
    intro x hx
    rw [AlgEquiv.mul_apply, hj x (hS x hx), ← CyclotomicCharacterLemmas.frob_pow φ hφ j x (CyclotomicCharacterLemmas.mem_const x m' hm' hx),
      ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hal : al ((φ ^ j)⁻¹ * g) ∈ ConstantLevelSubgroup ka₁ K₁ l m := hNU hh
  have hφ1 : ActsAs ka₁ K₁ l (al φ) 1 := (hH.2.2.2.2.2.2 φ 1 le_rfl).1 hφ
  refine ⟨j, fun x hx => hj x (hS2 x hx), fun x hx => ?_⟩
  have hx' : x ^ (Nat.card ka₁ ^ m) = x := by rwa [hq]
  have e1 : g = φ ^ j * ((φ ^ j)⁻¹ * g) := by rw [mul_inv_cancel_left]
  rw [e1, map_mul, map_pow, AlgEquiv.mul_apply, hal x hx',
    CyclotomicCharacterLemmas.frob_pow (al φ) hφ1 j x (CyclotomicCharacterLemmas.mem_const x m hm hx'), hq]



theorem CyclotomicCharacterLemmas.pow_red {F : Type*} [CommMonoid F] {z : F} {n₀ : ℕ} (hp : IsPrimitiveRoot z n₀)
    (a : ℕ) : z ^ a = z ^ (a % n₀) := by
  conv_lhs => rw [← Nat.div_add_mod a n₀, pow_add, pow_mul, hp.pow_eq_one, one_pow, one_mul]

theorem CyclotomicCharacterLemmas.monoid_primitiveRoot_pow_eq_iff_modEq {F : Type*} [CommMonoid F] {z : F} {n₀ : ℕ} (hp : IsPrimitiveRoot z n₀)
    (hn : 0 < n₀) (a b : ℕ) : z ^ a = z ^ b ↔ a ≡ b [MOD n₀] := by
  rw [CyclotomicCharacterLemmas.pow_red hp a, CyclotomicCharacterLemmas.pow_red hp b]
  constructor
  · intro h
    exact hp.pow_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h
  · intro h
    rw [show a % n₀ = b % n₀ from h]

theorem CyclotomicCharacterLemmas.side {ka K : Type} [Finite ka] [Field K] {l : ℕ} (σ : Gal ka K l)
    (z₀ : M ka K l) (n₀ n : ℕ) (hp : IsPrimitiveRoot z₀ n₀)
    (hgen : ∀ z : M ka K l, z ^ n = 1 → ∃ i : ℕ, z = z₀ ^ i) (hdvd : n₀ ∣ n) (hn0 : 0 < n₀) (Q e : ℕ)
    (hσ : σ z₀ = z₀ ^ Q) :
    (∀ z : M ka K l, z ^ n = 1 → σ z = z ^ e) ↔ Q ≡ e [MOD n₀] := by
  constructor
  · intro h
    have h1 : z₀ ^ n = 1 := by
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, pow_mul, hp.pow_eq_one, one_pow]
    have := h z₀ h1
    rw [hσ] at this
    exact (CyclotomicCharacterLemmas.monoid_primitiveRoot_pow_eq_iff_modEq hp hn0 _ _).1 this
  · intro h z hz
    obtain ⟨i, rfl⟩ := hgen z hz
    have hQ : z₀ ^ Q = z₀ ^ e := (CyclotomicCharacterLemmas.monoid_primitiveRoot_pow_eq_iff_modEq hp hn0 _ _).2 h
    rw [map_pow, hσ, hQ, ← pow_mul, ← pow_mul, mul_comm]

theorem CyclotomicCharacterLemmas.card_eq (ka : Type) [Field ka] [Finite ka] :
    (ringChar ka).Prime ∧ ∃ k : ℕ, 1 ≤ k ∧ Nat.card ka = ringChar ka ^ k := by
  have := Fintype.ofFinite ka
  obtain ⟨k, hp, hk⟩ := FiniteField.card ka (ringChar ka)
  exact ⟨hp, k, k.pos, by rw [Nat.card_eq_fintype_card, hk]⟩

theorem CyclotomicCharacterLemmas.char_eq (ka₁ ka₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    (h : Nat.card ka₁ = Nat.card ka₂) : ringChar ka₁ = ringChar ka₂ := by
  obtain ⟨hp₁, k₁, hk₁, e₁⟩ := CyclotomicCharacterLemmas.card_eq ka₁
  obtain ⟨hp₂, k₂, hk₂, e₂⟩ := CyclotomicCharacterLemmas.card_eq ka₂
  have a := hp₁.pow_minFac (by omega : k₁ ≠ 0)
  have b := hp₂.pow_minFac (by omega : k₂ ≠ 0)
  rw [← a, ← b, ← e₁, ← e₂, h]

theorem CyclotomicCharacterLemmas.fix_z {ka K : Type} [Field ka] [Finite ka] [Field K] {l : ℕ} (n : ℕ) (hn : 1 ≤ n)
    (p : ℕ) (hp' : p = ringChar ka) (z₀ : M ka K l) (hz : IsPrimitiveRoot z₀ (ordCompl[p] n)) :
    z₀ ^ (Nat.card ka ^ Nat.totient (ordCompl[p] n)) = z₀ := by
  obtain ⟨hp, k, _, hk⟩ := CyclotomicCharacterLemmas.card_eq ka
  rw [← hp'] at hp hk
  have hco : (Nat.card ka).Coprime (ordCompl[p] n) := by
    rw [hk]
    exact Nat.Coprime.pow_left k (Nat.coprime_ordCompl hp (by omega))
  have := Nat.ModEq.pow_totient hco
  conv_rhs => rw [← pow_one z₀]
  exact (CyclotomicCharacterLemmas.monoid_primitiveRoot_pow_eq_iff_modEq hz (Nat.ordCompl_pos _ (by omega)) _ _).2 this

theorem cyclotomicCharacterPreserved_of_parts (hP : ConstantActionIsFrobeniusPower) (hF : TowerFrobeniusLiftExists) (hO : OpenOverDeltaContainsConstantLevel) (hN : ConstantLevelSubgroupOpen)
    (hR : TowerRootsOfUnityCyclic) (hG : MaxProLIsGalois) : CyclotomicCharacterPreserved := by
  intro l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ al hH n hn g e
  have hq : Nat.card ka₁ = Nat.card ka₂ := hH.2.2.2.1
  have hc : ringChar ka₁ = ringChar ka₂ := CyclotomicCharacterLemmas.char_eq ka₁ ka₂ hq
  obtain ⟨z₂, hz₂, hg₂⟩ := hR l ka₂ K₂ n hn
  obtain ⟨z₁, hz₁, hg₁⟩ := hR l ka₁ K₁ n hn
  rw [hc] at hz₁
  have hn0 : 0 < ordCompl[ringChar ka₂] n := Nat.ordCompl_pos _ (by omega)
  have hm : 1 ≤ Nat.totient (ordCompl[ringChar ka₂] n) := Nat.totient_pos.2 hn0
  obtain ⟨j, h2, h1⟩ := CyclotomicCharacterLemmas.core hP hF hO hN al hH (hG l ka₂ K₂) _ hm g
  have f2 := CyclotomicCharacterLemmas.fix_z n hn _ rfl z₂ hz₂
  have f1 := CyclotomicCharacterLemmas.fix_z n hn _ hc.symm z₁ hz₁
  rw [hq] at f1
  rw [CyclotomicCharacterLemmas.side g z₂ _ n hz₂ hg₂ (Nat.ordCompl_dvd n _) hn0 _ e (h2 z₂ f2),
    CyclotomicCharacterLemmas.side (al g) z₁ _ n hz₁ hg₁ (Nat.ordCompl_dvd n _) hn0 _ e (h1 z₁ f1)]

end G
end PadicSections
