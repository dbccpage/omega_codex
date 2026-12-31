import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.ActiveCaseStatement
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.InactiveCaseLemmas

noncomputable section

namespace PadicSections
namespace G
namespace InertiaFrobeniusRelation

open HE

theorem top_one {C : Type} [Field C] (g : GK C) (h : InertAt g ⊤) : g = 1 := by
  ext a
  by_contra hne
  have hz : g a - a ≠ 0 := sub_ne_zero.2 hne
  have hu : IsUnit (⟨g a - a, trivial⟩ : (⊤ : ValuationSubring (Cl C))) :=
    isUnit_iff_exists_inv.2 ⟨⟨(g a - a)⁻¹, trivial⟩, Subtype.ext (mul_inv_cancel₀ hz)⟩
  have h1 := ((⊤ : ValuationSubring (Cl C)).valuation_eq_one_iff _).1 hu
  have h2 := h.2 a trivial
  simp only at h1
  rw [h1] at h2
  exact lt_irrefl _ h2

theorem conj_pow_closure {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (ph t0 t : G) (q : ℕ) (h0 : ph * t0 * ph⁻¹ = t0 ^ q)
    (ht : t ∈ closure (Subgroup.zpowers t0 : Set G)) : ph * t * ph⁻¹ = t ^ q := by
  have hcl : IsClosed {g : G | ph * g * ph⁻¹ = g ^ q} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hsub : (Subgroup.zpowers t0 : Set G) ⊆ {g | ph * g * ph⁻¹ = g ^ q} := by
    rintro _ ⟨k, rfl⟩
    show ph * t0 ^ k * ph⁻¹ = (t0 ^ k) ^ q
    rw [← conj_zpow, h0, ← zpow_natCast, ← zpow_mul, ← zpow_natCast (t0 ^ k), ← zpow_mul, mul_comm]
  exact closure_minimal hsub hcl ht

theorem GLa_zero_eq_fixingSubgroup {K : Type} [Field K] (l : ℕ) (D : Datum K) (m : ℕ) :
    GLa l D m 0 = (D.Km m).fixingSubgroup := by
  unfold GLa
  have : adjRoots (K := K) l 0 = ⊥ := by unfold adjRoots; simp
  rw [this, sup_bot_eq]

theorem cc0_class {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] (D : Datum K) io ch t m e1 MD
    (hC : IsCorrespondenceDatum p l D io ch t m e1 MD) (g : GK K) (hg0 : g ∈ (D.Km m).fixingSubgroup)
    (hg : IsProLElement l g) (hgc : ∀ c ∈ kSet (K := K) p, g c = c) (x x' : RatFuncZModGaloisGroup p)
    (hx : x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) g) (hx' : x' ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) g) :
    ∃ c : RatFuncZModGaloisGroup p, x' = c * x * c⁻¹ := by
  obtain ⟨-, -, -, hCj, -, -, hC3, -⟩ := hC
  have hgL : g ∈ GLa l D m 0 := by rw [GLa_zero_eq_fixingSubgroup]; exact hg0
  obtain ⟨c, y, hy, rfl⟩ := (hCj m 0 le_rfl g hgL x).1 hx
  obtain ⟨c', y', hy', rfl⟩ := (hCj m 0 le_rfl g hgL x').1 hx'
  obtain ⟨γ, -, hγ⟩ := hC3 m 0 le_rfl g hgL (Or.inl ⟨hg, hgL, hgc⟩) y hy y' hy'
  refine ⟨c' * γ * c⁻¹, ?_⟩
  rw [hγ]
  group

theorem fix_pow {E : Type} [Field E] (z : GK E) (b : Cl E) (hb : z b = b) : ∀ d : ℕ, (z ^ d) b = b := by
  intro d
  induction d with
  | zero => simp
  | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, hb, ih]

theorem pow_mod_apply {E : Type} [Field E] (x : GK E) (b : Cl E) (M k : ℕ) (hb : (x ^ M) b = b) :
    (x ^ k) b = (x ^ (k % M)) b := by
  conv_lhs => rw [← Nat.mod_add_div k M, pow_add, pow_mul, AlgEquiv.mul_apply, fix_pow _ b hb]

theorem powRel_of (r : ℕ) [Fact r.Prime] {E : Type} [Field E] (x y : GK E) (q : ℕ)
    (h : y * x * y⁻¹ = x ^ q) : IsConjugateAdicPower r x y (q : ℤ_[r]) := by
  intro N b hb _
  rw [h]
  have h1 : (q : ℤ_[r]) - ((PadicInt.appr (q : ℤ_[r]) N : ℕ) : ℤ_[r]) ∈
      RingHom.ker (PadicInt.toZModPow N) := by
    rw [PadicInt.ker_toZModPow]; exact PadicInt.appr_spec N _
  rw [RingHom.mem_ker, map_sub, map_natCast, map_natCast, sub_eq_zero,
    ZMod.natCast_eq_natCast_iff'] at h1
  rw [pow_mod_apply x b _ q hb, h1, ← pow_mod_apply x b _ _ hb]

theorem unit_pow (p r n : ℕ) [Fact r.Prime] (hp : p.Prime) (hpr : p ≠ r) :
    IsUnit ((p ^ n : ℕ) : ℤ_[r]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact Nat.Coprime.pow_right n ((Nat.coprime_primes (Fact.out) hp).2 (Ne.symm hpr))

theorem not_root (p r n : ℕ) [Fact r.Prime] (hp : p.Prime) (hn : 1 ≤ n) :
    ∀ k : ℕ, 1 ≤ k → ((p ^ n : ℕ) : ℤ_[r]) ^ k ≠ 1 := by
  intro k hk h
  rw [← Nat.cast_pow, Nat.cast_eq_one, ← pow_mul] at h
  have : p ^ 1 ≤ p ^ (n * k) := Nat.pow_le_pow_right hp.pos (by nlinarith)
  rw [h, pow_one] at this
  exact absurd hp.two_le (by omega)

end InertiaFrobeniusRelation
end G
end PadicSections

end
