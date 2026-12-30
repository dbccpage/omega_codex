import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialDescent.Basic

namespace AbsoluteGrothendieck.HolonomyTower.Desc
open AbsoluteGrothendieck.HolonomyTower
noncomputable section
variable {F J : Type} [Field F]

def coordinateRestriction (W : Submodule F (J → F)) {n : ℕ} (e : Fin n → J) : W →ₗ[F] (Fin n → F) :=
  (LinearMap.funLeft F F e).comp W.subtype

theorem coordinateRestriction_apply (W : Submodule F (J → F)) {n : ℕ} (e : Fin n → J) (w : W) (i : Fin n) :
    coordinateRestriction W e w i = (w : J → F) (e i) := rfl

theorem restr_aux (W : Submodule F (J → F)) (N : ℕ)
    (hb : ∀ (n : ℕ) (e : Fin n → J), Function.Surjective (coordinateRestriction W e) → n ≤ N) :
    ∀ (m n : ℕ) (e : Fin n → J), N - n = m → Function.Injective e → Function.Surjective (coordinateRestriction W e) →
      ∃ (n' : ℕ) (e' : Fin n' → J), Function.Injective e' ∧ Function.Bijective (coordinateRestriction W e') := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n e hm he hs
    by_cases hi : Function.Injective (coordinateRestriction W e)
    · exact ⟨n, e, he, hi, hs⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hi
      push Not at hi
      obtain ⟨w, hw, hw0⟩ := hi
      rw [LinearMap.mem_ker] at hw
      have hw1 : (w : J → F) ≠ 0 := fun h => hw0 (Subtype.ext h)
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hw1
      have hj' : (w : J → F) j ≠ 0 := hj
      have hwe : ∀ i, (w : J → F) (e i) = 0 := fun i => congrFun hw i
      have hjr : j ∉ Set.range e := by
        rintro ⟨i, rfl⟩
        exact hj' (hwe i)
      have he' : Function.Injective (Fin.cons j e : Fin (n + 1) → J) := Fin.cons_injective_iff.mpr ⟨hjr, he⟩
      have hs' : Function.Surjective (coordinateRestriction W (Fin.cons j e : Fin (n + 1) → J)) := by
        intro x
        obtain ⟨u, hu⟩ := hs (fun i => x i.succ)
        refine ⟨u + ((x 0 - (u : J → F) j) / (w : J → F) j) • w, ?_⟩
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [coordinateRestriction_apply, Fin.cons_zero, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          field_simp
          ring
        · have h1 := congrFun hu i
          simp only [coordinateRestriction_apply] at h1
          simp only [coordinateRestriction_apply, Fin.cons_succ, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, hwe i, h1, mul_zero, add_zero]
      have hN := hb _ _ hs'
      exact ih (N - (n + 1)) (by omega) (n + 1) _ rfl he' hs'

theorem exists_bijective_coordinateRestriction (W : Submodule F (J → F)) (N : ℕ)
    (hb : ∀ (n : ℕ) (e : Fin n → J), Function.Surjective (coordinateRestriction W e) → n ≤ N) :
    ∃ (n : ℕ) (e : Fin n → J), Function.Injective e ∧ Function.Bijective (coordinateRestriction W e) := by
  refine restr_aux W N hb (N - 0) 0 Fin.elim0 rfl (fun i => i.elim0) ?_
  intro x
  exact ⟨0, funext fun i => i.elim0⟩

theorem le_finrank_of_surjective_coordinateRestriction (W : Submodule F (J → F)) [FiniteDimensional F W] (n : ℕ) (e : Fin n → J)
    (h : Function.Surjective (coordinateRestriction W e)) : n ≤ Module.finrank F W := by
  have h1 := LinearMap.finrank_range_le (coordinateRestriction W e)
  rw [LinearMap.range_eq_top.mpr h, finrank_top] at h1
  simpa using h1

theorem finrank_eq_of_bijective_coordinateRestriction (W : Submodule F (J → F)) [FiniteDimensional F W] (n : ℕ) (e : Fin n → J)
    (h : Function.Bijective (coordinateRestriction W e)) : Module.finrank F W = n := by
  have h1 := (LinearEquiv.ofBijective (coordinateRestriction W e) h).finrank_eq
  simpa using h1

end
end AbsoluteGrothendieck.HolonomyTower.Desc
