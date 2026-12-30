import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MobiusNormalization.LinearFormsPlaces

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.PuncturedLineInertia AbsoluteGrothendieck.PuncturedLineInertia.In
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lb_q (c : ℚ_[p]) : algebraMap ℚ_[p] (RatFuncAlgClosure p) c = cst p (algebraMap ℚ_[p] (Qb p) c) := rfl

def lb_Co (e : Option (Qb p)) (a b : ℚ_[p]) : Prop :=
  (b = 1 ∧ e = some (algebraMap ℚ_[p] (Qb p) a)) ∨ (b = 0 ∧ a = -1 ∧ e = none)

theorem lb_co_ex {e : Option (Qb p)} (h : ∀ a : Qb p, e = some a → ∃ q : ℚ_[p], algebraMap ℚ_[p] (Qb p) q = a) :
    ∃ a b : ℚ_[p], lb_Co e a b := by
  cases e with
  | none => exact ⟨-1, 0, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | some a =>
    obtain ⟨q, rfl⟩ := h a rfl
    exact ⟨q, 1, Or.inl ⟨rfl, rfl⟩⟩

theorem lb_co_L {e : Option (Qb p)} {a b : ℚ_[p]} (h : lb_Co e a b) :
    lb_L p e = algebraMap ℚ_[p] (RatFuncAlgClosure p) b * tt p - algebraMap ℚ_[p] (RatFuncAlgClosure p) a := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [map_one, one_mul]; rfl
  · rw [map_zero, zero_mul, map_neg, map_one, zero_sub, neg_neg]; rfl

theorem lb_co_det {e e' : Option (Qb p)} {a b a' b' : ℚ_[p]} (h : lb_Co e a b) (h' : lb_Co e' a' b') (hne : e ≠ e') :
    b * a' - a * b' ≠ 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [one_mul, mul_one, sub_ne_zero]
    rintro rfl
    exact hne rfl
  · simp
  · simp
  · exact absurd rfl hne

structure lb_Mob (d : Fin 3 → Option (Qb p)) (t : RatFuncAlgClosure p) : Prop where
  v0 : ∃ κ : Qb p, κ ≠ 0 ∧ t = cst p κ * (lb_L p (d 0) / lb_L p (d 2))
  v1 : ∃ κ : Qb p, κ ≠ 0 ∧ t - 1 = cst p κ * (lb_L p (d 1) / lb_L p (d 2))
  va : ∀ a : Qb p, t - cst p a = 0 ∨ ∃ (κ : Qb p) (e : Option (Qb p)), κ ≠ 0 ∧
    t - cst p a = cst p κ * (lb_L p e / lb_L p (d 2))
  fm : ∃ a b a' b' : ℚ_[p], (a' ≠ 0 ∨ b' ≠ 0) ∧
    algebraMap ℚ_[p] (RatFuncAlgClosure p) b' * tt p - algebraMap ℚ_[p] (RatFuncAlgClosure p) a' ≠ 0 ∧
    t = (algebraMap ℚ_[p] (RatFuncAlgClosure p) b * tt p - algebraMap ℚ_[p] (RatFuncAlgClosure p) a) /
      (algebraMap ℚ_[p] (RatFuncAlgClosure p) b' * tt p - algebraMap ℚ_[p] (RatFuncAlgClosure p) a')

theorem lb_lin (A B : Qb p) : cst p A * tt p - cst p B = 0 ∨ ∃ (κ : Qb p) (e : Option (Qb p)), κ ≠ 0 ∧
    cst p A * tt p - cst p B = cst p κ * lb_L p e := by
  by_cases hA : A = 0
  · by_cases hB : B = 0
    · left; rw [hA, hB, ← algebraMap_eq_const, map_zero, zero_mul, sub_zero]
    · refine Or.inr ⟨-B, none, neg_ne_zero.2 hB, ?_⟩
      rw [hA, ← algebraMap_eq_const, ← algebraMap_eq_const, ← algebraMap_eq_const, map_zero, map_neg, lb_L]; ring
  · refine Or.inr ⟨A, some (B / A), hA, ?_⟩
    have h : algebraMap (Qb p) (RatFuncAlgClosure p) A ≠ 0 := (map_ne_zero _).2 hA
    rw [lb_L, ← algebraMap_eq_const, ← algebraMap_eq_const, ← algebraMap_eq_const, map_div₀]; field_simp

theorem exists_mobiusCoord_of_rational {d : Fin 3 → Option (Qb p)} (hd : Function.Injective d)
    (h : ∀ (c : Fin 3) (a : Qb p), d c = some a → ∃ q : ℚ_[p], algebraMap ℚ_[p] (Qb p) q = a) :
    ∃ t : RatFuncAlgClosure p, lb_Mob d t := by
  choose a b hc using fun c : Fin 3 => lb_co_ex (h c)
  have D : ∀ i j : Fin 3, i ≠ j → b i * a j - a i * b j ≠ 0 := fun i j hij =>
    lb_co_det (hc i) (hc j) fun e => hij (hd e)
  have D01 := D 0 1 (by decide)
  have D12 := D 1 2 (by decide)
  have D20 := D 2 0 (by decide)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℚ_[p], κ = -(b 1 * a 2 - a 1 * b 2) / (b 0 * a 1 - a 0 * b 1) := ⟨_, rfl⟩
  obtain ⟨κ', hκ'⟩ : ∃ κ : ℚ_[p], κ = (b 2 * a 0 - a 2 * b 0) / (b 0 * a 1 - a 0 * b 1) := ⟨_, rfl⟩
  have k0 : κ ≠ 0 := hκ ▸ div_ne_zero (neg_ne_zero.2 D12) D01
  have k1 : κ' ≠ 0 := hκ' ▸ div_ne_zero D20 D01
  have e1 : κ * b 0 - b 2 = κ' * b 1 := by
    rw [hκ, hκ', div_mul_eq_mul_div, div_mul_eq_mul_div, div_sub' D01]; congr 1; ring
  have e2 : κ * a 0 - a 2 = κ' * a 1 := by
    rw [hκ, hκ', div_mul_eq_mul_div, div_mul_eq_mul_div, div_sub' D01]; congr 1; ring
  have f1 := congrArg (algebraMap ℚ_[p] (RatFuncAlgClosure p)) e1
  have f2 := congrArg (algebraMap ℚ_[p] (RatFuncAlgClosure p)) e2
  rw [map_sub, map_mul, map_mul] at f1 f2
  have L0 := lb_co_L (hc 0)
  have L1 := lb_co_L (hc 1)
  have L2 := lb_co_L (hc 2)
  have n2 := lb_L_ne (d 2)
  refine ⟨algebraMap ℚ_[p] (RatFuncAlgClosure p) κ * (lb_L p (d 0) / lb_L p (d 2)),
    ⟨algebraMap ℚ_[p] (Qb p) κ, (map_ne_zero _).2 k0, rfl⟩,
    ⟨algebraMap ℚ_[p] (Qb p) κ', (map_ne_zero _).2 k1, ?_⟩, fun s => ?_,
    ⟨κ * a 0, κ * b 0, a 2, b 2, ?_, L2 ▸ n2, ?_⟩⟩
  · rw [← lb_q, ← mul_div_assoc, ← mul_div_assoc, div_sub_one n2]
    congr 1
    rw [L0, L1, L2]
    linear_combination tt p * f1 - f2
  · have e : algebraMap ℚ_[p] (RatFuncAlgClosure p) κ * (lb_L p (d 0) / lb_L p (d 2)) - cst p s =
        (cst p (algebraMap ℚ_[p] (Qb p) (κ * b 0) - s * algebraMap ℚ_[p] (Qb p) (b 2)) * tt p -
          cst p (algebraMap ℚ_[p] (Qb p) (κ * a 0) - s * algebraMap ℚ_[p] (Qb p) (a 2))) / lb_L p (d 2) := by
      have m : ∀ u v : Qb p, cst p (u * v) = cst p u * cst p v := fun u v => by
        rw [← algebraMap_eq_const, ← algebraMap_eq_const, ← algebraMap_eq_const, map_mul]
      rw [← mul_div_assoc, div_sub' n2, cst_sub₂, cst_sub₂, m, m, ← lb_q, ← lb_q, ← lb_q, ← lb_q, map_mul, map_mul]
      congr 1
      rw [L0, L2]; ring
    rw [e]
    rcases lb_lin (algebraMap ℚ_[p] (Qb p) (κ * b 0) - s * algebraMap ℚ_[p] (Qb p) (b 2))
      (algebraMap ℚ_[p] (Qb p) (κ * a 0) - s * algebraMap ℚ_[p] (Qb p) (a 2)) with h0 | ⟨μ, e', hμ, h1⟩
    · left; rw [h0, zero_div]
    · exact Or.inr ⟨μ, e', hμ, by rw [h1, mul_div_assoc]⟩
  · by_contra hn
    rw [not_or, not_not, not_not] at hn
    exact D12 (by rw [hn.1, hn.2]; ring)
  · rw [← L2, ← mul_div_assoc, L0, map_mul, map_mul]
    congr 1; ring

end
end AbsoluteGrothendieck.ThricePuncturedLine
