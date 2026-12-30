import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.Iteration
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.SeparatingElement

namespace PadicSections
namespace G
namespace FixedPlaceAsymptotics

open B WeilBoundSetting

theorem constantAutPow_symm_apply {k M : Type} [Field k] [Field M] [Algebra k M] (s : ConstantPreservingAut₃ k M) (n : ℕ)
    (z : M) : (constantAutPow s n).σ.symm z = (⇑s.σ.symm)^[n] z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih]
    rfl

theorem iterate_algebraMap_eq_pow_pow {p : ℕ} {k M : Type} [Field k] [Field M] [Algebra k M] (d : ℕ)
    (s : ConstantPreservingAut₃ k M) (h : ∀ c : k, s.σ (algebraMap k M c) = algebraMap k M (c ^ (p ^ d)))
    (n : ℕ) (c : k) : (⇑s.σ)^[n] (algebraMap k M c) = algebraMap k M (c ^ ((p ^ d) ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, h, ← pow_mul, ← pow_succ]

theorem twistIsFrobenius_holds : TwistIsFrobenius := by
  intro p k K0 M _ _ _ _ _ _ _ _ g d φ hF hst γ j hj
  classical
  have hfw : ∀ (n : ℕ) (y : K0), ∃ y' : K0, (⇑φ.σ)^[n] (algebraMap K0 M y) = algebraMap K0 M y' := by
    intro n
    induction n with
    | zero => exact fun y => ⟨y, rfl⟩
    | succ n ih =>
      intro y
      obtain ⟨y1, h1⟩ := ih y
      obtain ⟨y2, h2⟩ := hst y1
      exact ⟨y2, by rw [Function.iterate_succ_apply', h1, h2]⟩
  have hbw : ∀ y : K0, ∃ y' : K0, φ.σ.symm (algebraMap K0 M y) = algebraMap K0 M y' := by
    intro y
    obtain ⟨b, hb, hby⟩ := exists_iterate_eq_self_of_finite_orbit₃ (⇑φ.σ) φ.σ.injective _ (hF.orb (algebraMap K0 M y))
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨y', hy'⟩ := hfw b' y
    refine ⟨y', ?_⟩
    rw [← hy']
    conv_lhs => rw [← hby]
    rw [Function.iterate_succ_apply', RingEquiv.symm_apply_apply]
  have hbwn : ∀ (n : ℕ) (y : K0), ∃ y' : K0,
      (⇑φ.σ.symm)^[n] (algebraMap K0 M y) = algebraMap K0 M y' := by
    intro n
    induction n with
    | zero => exact fun y => ⟨y, rfl⟩
    | succ n ih =>
      intro y
      obtain ⟨y1, h1⟩ := ih y
      obtain ⟨y2, h2⟩ := hbw y1
      exact ⟨y2, by rw [Function.iterate_succ_apply', h1, h2]⟩
  have hconj : ∀ δ : M ≃ₐ[K0] M, ∃ δ' : M ≃ₐ[K0] M,
      ∀ z, (constantAutPow φ j).σ (δ z) = δ' ((constantAutPow φ j).σ z) := by
    intro δ
    have hf : ∀ y : K0, (((constantAutPow φ j).σ.symm.trans δ.toRingEquiv).trans (constantAutPow φ j).σ)
        (algebraMap K0 M y) = algebraMap K0 M y := by
      intro y
      obtain ⟨y', hy'⟩ := hbwn j y
      have e : (constantAutPow φ j).σ.symm (algebraMap K0 M y) = algebraMap K0 M y' := by
        rw [constantAutPow_symm_apply]; exact hy'
      simp only [RingEquiv.trans_apply]
      rw [e]
      change (constantAutPow φ j).σ (δ (algebraMap K0 M y')) = _
      rw [δ.commutes, ← e, RingEquiv.apply_symm_apply]
    refine ⟨AlgEquiv.ofRingEquiv hf, fun z => ?_⟩
    change _ = (constantAutPow φ j).σ (δ ((constantAutPow φ j).σ.symm ((constantAutPow φ j).σ z)))
    rw [RingEquiv.symm_apply_apply]
  have hτ : ∀ y, (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j)).σ y = γ ((constantAutPow φ j).σ y) := fun y => rfl
  refine ⟨hF.prime, hF.closed, hF.char, hF.existsPowPrimePowEqSelf, hF.fun_field, hF.genus,
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := hF.d_pos; omega) (by omega)), ?_, ?_⟩
  · intro c
    rw [hτ, constantAutPow_apply, iterate_algebraMap_eq_pow_pow d φ hF.const, ← pow_mul]
    rw [IsScalarTower.algebraMap_apply k K0 M, γ.commutes, ← IsScalarTower.algebraMap_apply]
  · intro x
    let O := {y | ∃ m : ℕ, (⇑φ.σ)^[m] x = y}
    let S := ⋃ δ : M ≃ₐ[K0] M, (⇑δ) '' O
    have hS : S.Finite := Set.finite_iUnion fun δ => (hF.orb x).image _
    have hstab : ∀ y ∈ S, (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j)).σ y ∈ S := by
      intro y hy
      obtain ⟨_, ⟨δ, rfl⟩, z, ⟨m, rfl⟩, rfl⟩ := hy
      obtain ⟨δ', hδ'⟩ := hconj δ
      refine Set.mem_iUnion.2 ⟨δ'.trans γ, (⇑φ.σ)^[j + m] x, ⟨j + m, rfl⟩, ?_⟩
      rw [hτ, hδ', constantAutPow_apply, Function.iterate_add_apply]
      rfl
    have hx : x ∈ S := Set.mem_iUnion.2 ⟨AlgEquiv.refl, x, ⟨0, rfl⟩, rfl⟩
    have hall : ∀ m : ℕ, (⇑(constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j)).σ)^[m] x ∈ S := by
      intro m
      induction m with
      | zero => exact hx
      | succ m ih => rw [Function.iterate_succ_apply']; exact hstab _ ih
    exact hS.subset (by rintro _ ⟨m, rfl⟩; exact hall m)

end FixedPlaceAsymptotics
end G
end PadicSections
