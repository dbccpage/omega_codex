import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem surface_group_lemma_four : SurfaceGroupBasicProperties → PowerExponentMultiplicativity := by
  intro _ p _ g n F _ _ _ S σ u _ hE
  obtain ⟨h1, h2⟩ := hE
  choose f hf using h1
  have hs : ∀ i t, IsConj (S.c (f i) (ofAdd (u * t))) (σ (S.c i (ofAdd t))) := fun i t => by
    obtain ⟨q, hq⟩ := isConj_iff.1 (hf i)
    exact isConj_iff.2 ⟨q, (map_apply_ofAdd_eq_conj_of_one (S.c i) (S.c (f i)) (σ : F →* F) σ.continuous u q hq.symm t).symm⟩
  have hk : ∀ (k : ℕ) i, IsConj (S.c (f^[k] i) (ofAdd ((u ^ k : ℤ_[p]ˣ) : ℤ_[p]))) (σ^[k] (S.c i (ofAdd 1))) := by
    intro k i
    induction k with
    | zero => rw [pow_zero]; exact IsConj.refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', Units.val_mul]
      exact (hs _ _).trans ((σ : F →* F).map_isConj ih)
  have hl : ∀ l : F →ₜ* Multiplicative ℤ_[p], (∀ i t, l (S.c i t) = 1) → ∀ i t, l (σ (S.c i t)) = 1 := fun l h i t => by
    have := l.toMonoidHom.map_isConj (hs i (toAdd t))
    rw [isConj_iff_eq] at this
    exact this.symm.trans (h _ _)
  refine ⟨fun k => ⟨fun i => ⟨_, hk k i⟩, ?_⟩, ?_⟩
  · induction k with
    | zero => intro l m _ _; simp
    | succ k ih =>
      intro l m a b
      have := ih (l.comp (σ : F →ₜ* F)) (m.comp (σ : F →ₜ* F)) (hl l a) (hl m b)
      rw [Function.iterate_succ', pow_succ, Units.val_mul, mul_assoc, ← h2 l m a b]
      exact this
  · have hi : ∀ (k : ℕ) (x y : F), IsConj (σ^[k] x) (σ^[k] y) → IsConj x y := by
      intro k x y
      induction k with
      | zero => exact id
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        intro h
        have := (σ.symm : F →* F).map_isConj h
        exact ih (by simpa only [MonoidHom.coe_coe, ContinuousMulEquiv.symm_apply_apply] using this)
    have key : ∀ a b : ℕ, a < b → f^[a] = f^[b] → ∃ k : ℕ, 0 < k ∧
        ∀ i, IsConj (S.c i (ofAdd ((u ^ k : ℤ_[p]ˣ) : ℤ_[p]))) (σ^[k] (S.c i (ofAdd 1))) := by
      intro a b hab e
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab.le
      refine ⟨k, by omega, fun i => IsConj.trans ?_ (hk k i)⟩
      have c1 := hk a (f^[k] i)
      rw [← Function.iterate_add_apply, ← e] at c1
      obtain ⟨q, hq⟩ := isConj_iff.1 (hi a _ _ ((hk a i).symm.trans c1))
      refine isConj_iff.2 ⟨q, ?_⟩
      have := map_apply_ofAdd_eq_conj_of_one (S.c (f^[k] i)) (S.c i) (MonoidHom.id F) continuous_id 1 q hq.symm ((u ^ k : ℤ_[p]ˣ) : ℤ_[p])
      rw [one_mul] at this
      exact this.symm
    obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite fun a : ℕ => f^[a]
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a b h e
    · exact key b a h e.symm
end ProPGrothendieck.CuspidalExtension
