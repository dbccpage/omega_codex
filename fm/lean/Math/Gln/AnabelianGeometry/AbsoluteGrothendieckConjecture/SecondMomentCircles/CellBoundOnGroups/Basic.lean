import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.GroupEigenforms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.PrincipalUnits

namespace AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem one_lt_prime_real₅ : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem Pn_pos₂ (n : ℕ) : 0 < InvPrimePow₂ p n := by
  have := one_lt_prime_real₅ p
  exact zpow_pos (by linarith) _

theorem Pn_le_Pn_of_le {m n : ℕ} (h : m ≤ n) : InvPrimePow₂ p n ≤ InvPrimePow₂ p m :=
  zpow_le_zpow_right₀ (one_lt_prime_real₅ p).le (neg_le_neg (by exact_mod_cast h))

theorem Pn_lt_Pn_of_lt {m n : ℕ} (h : m < n) : InvPrimePow₂ p n < InvPrimePow₂ p m :=
  zpow_lt_zpow_right₀ (one_lt_prime_real₅ p) (neg_lt_neg (by exact_mod_cast h))

theorem Pn_add (a b : ℕ) : InvPrimePow₂ p (a + b) = InvPrimePow₂ p a * InvPrimePow₂ p b := by
  have : (p : ℝ) ≠ 0 := by have := one_lt_prime_real₅ p; positivity
  simp only [InvPrimePow₂]
  push_cast
  rw [neg_add, zpow_add₀ this]

theorem norm_eq_invPrimePow_valuation (x : ℤ_[p]) (hx : x ≠ 0) : ‖x‖ = InvPrimePow₂ p x.valuation :=
  PadicInt.norm_eq_zpow_neg_valuation hx

theorem norm_prime_pow_eq_invPrimePow (n : ℕ) : ‖(p : ℤ_[p]) ^ n‖ = InvPrimePow₂ p n := PadicInt.norm_p_pow n

theorem norm_natCast_prime_pow_eq_invPrimePow (n : ℕ) : ‖((p ^ n : ℕ) : ℤ_[p])‖ = InvPrimePow₂ p n := by
  push_cast; exact PadicInt.norm_p_pow n

theorem U2_iff (u : ℤ_[p]) : u ∈ U2 p ↔ ‖u - 1‖ ≤ InvPrimePow₂ p 2 := by
  simp [U2, InvPrimePow₂]

theorem mem_cell_iff_of_norm_sub_le {ι : Type} (n : ℕ) (a x x' : Lat p ι) (h : ∀ i, ‖x' i - x i‖ ≤ InvPrimePow₂ p n) :
    x' ∈ cell p n a ↔ x ∈ cell p n a := by
  simp only [cell, Set.mem_setOf_eq]
  constructor
  · intro hx i
    have e : x i - a i = -(x' i - x i) + (x' i - a i) := by ring
    rw [e]
    refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ (hx i))
    rw [norm_neg]; exact h i
  · intro hx i
    have e : x' i - a i = (x' i - x i) + (x i - a i) := by ring
    rw [e]
    exact (PadicInt.nonarchimedean _ _).trans (max_le (h i) (hx i))

theorem cell_clopen {ι : Type} [Finite ι] (n : ℕ) (a : Lat p ι) : IsClopen (cell p n a) := by
  have e : cell p n a = ⋂ i, (fun x : Lat p ι => x i) ⁻¹' Metric.closedBall (a i) (InvPrimePow₂ p n) := by
    ext x
    simp [cell, Metric.mem_closedBall, dist_eq_norm, InvPrimePow₂]
  rw [e]
  apply isClopen_iInter_of_finite
  intro i
  exact (IsUltrametricDist.isClopen_closedBall (a i) (Pn_pos₂ p n).ne').preimage
    (continuous_apply i)

theorem indicator_unique {X : Type} [TopologicalSpace X] {f g : LocallyConstant X ℂ_[p]} {S : Set X}
    (hf : IsInd p f S) (hg : IsInd p g S) : f = g := by
  ext x
  by_cases hx : x ∈ S
  · rw [(hf x).1 hx, (hg x).1 hx]
  · rw [(hf x).2 hx, (hg x).2 hx]

theorem indicator_apply_eq_of_mem_iff {X : Type} [TopologicalSpace X] {f : LocallyConstant X ℂ_[p]} {S : Set X}
    (hf : IsInd p f S) {x y : X} (h : x ∈ S ↔ y ∈ S) : f x = f y := by
  by_cases hx : x ∈ S
  · rw [(hf x).1 hx, (hf y).1 (h.1 hx)]
  · rw [(hf x).2 hx, (hf y).2 (fun hy => hx (h.2 hy))]

theorem norm_indicator_apply_le_one {X : Type} [TopologicalSpace X] {f : LocallyConstant X ℂ_[p]} {S : Set X}
    (hf : IsInd p f S) (x : X) : ‖f x‖ ≤ 1 := by
  by_cases hx : x ∈ S
  · rw [(hf x).1 hx, norm_one]
  · rw [(hf x).2 hx, norm_zero]; exact zero_le_one

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem mulAut_pow_succ_apply (ψ : MulAut F) (m : ℕ) (x : F) :
    (ψ ^ (m + 1) : MulAut F) x = (ψ ^ m : MulAut F) (ψ x) := by
  rw [pow_succ, MulAut.mul_apply]

theorem continuous_and_invariant_mulAut_pow (Q : Dist p F) (φ : MulAut F) (hc : Continuous φ) (hQ : Inv p Q φ) :
    ∀ m : ℕ, Continuous (φ ^ m : MulAut F) ∧ Inv p Q (φ ^ m : MulAut F)
  | 0 => by
    have e : ((φ ^ 0 : MulAut F) : F → F) = id := by funext x; simp
    refine ⟨by rw [e]; exact continuous_id, ?_⟩
    intro f g hg
    have : g = f := LocallyConstant.ext fun x => by rw [hg x, e]; rfl
    rw [this]
  | m + 1 => by
    obtain ⟨hc', hQ'⟩ := continuous_and_invariant_mulAut_pow Q φ hc hQ m
    have e : ((φ ^ (m + 1) : MulAut F) : F → F) = (φ ^ m : MulAut F) ∘ φ :=
      funext fun x => mulAut_pow_succ_apply φ m x
    refine ⟨by rw [e]; exact hc'.comp hc, ?_⟩
    intro f g hg
    let h' : LocallyConstant F ℂ_[p] := f.comap ⟨(φ ^ m : MulAut F), hc'⟩
    have h1 : Q g = Q h' := hQ h' g (fun x => by rw [hg x, e]; rfl)
    rw [h1]
    exact hQ' f h' (fun x => rfl)

theorem keeps_mulAut_pow (ψ : MulAut F) (V : Subgroup F) (h : Keeps ψ V) :
    ∀ m : ℕ, Keeps (ψ ^ m : MulAut F) V
  | 0 => fun x => by simp
  | m + 1 => fun x => by rw [mulAut_pow_succ_apply, keeps_mulAut_pow ψ V h m (ψ x), h x]

theorem eigenform_mulAut_pow (ψ : MulAut F) (V : Subgroup F) (h : Keeps ψ V) (lam : F → ℤ_[p]) (u : ℤ_[p])
    (he : ∀ x ∈ V, lam (ψ x) = u * lam x) :
    ∀ m : ℕ, ∀ x ∈ V, lam ((ψ ^ m : MulAut F) x) = u ^ m * lam x
  | 0 => fun x _ => by simp
  | m + 1 => fun x hx => by
    rw [mulAut_pow_succ_apply, eigenform_mulAut_pow ψ V h lam u he m (ψ x) ((h x).2 hx), he x hx, pow_succ]
    ring

end Group

theorem U2_pow (hU1 : U1_Cut p) {u : ℤ_[p]} (hu : u ∈ U2 p) (t : ℕ) : u ^ t ∈ U2 p := by
  show ‖u ^ t - 1‖ ≤ _
  rw [hU1 u hu t]
  calc ‖(t : ℤ_[p])‖ * ‖u - 1‖ ≤ 1 * ‖u - 1‖ :=
        mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)
    _ = ‖u - 1‖ := one_mul _
    _ ≤ _ := hu

theorem U2_unit {u : ℤ_[p]} (hu : u ∈ U2 p) : ‖u‖ = 1 := by
  have h1 : ‖u - 1‖ < 1 := by
    have := (U2_iff p u).1 hu
    exact this.trans_lt (by
      have := Pn_lt_Pn_of_lt p (m := 0) (n := 2) (by norm_num)
      simpa [InvPrimePow₂] using this)
  apply le_antisymm (PadicInt.norm_le_one u)
  have e : (1 : ℤ_[p]) = u + -(u - 1) := by ring
  have := PadicInt.nonarchimedean u (-(u - 1))
  rw [← e, norm_one, norm_neg] at this
  rcases le_max_iff.1 this with h | h
  · exact h
  · exact absurd h (not_le.2 h1)

theorem norm_pow_prime_pow_sub_eq_invPrimePow (hU1 : U1_Cut p) {u u' : ℤ_[p]} (hu : u ∈ U2 p) (hu' : u' ∈ U2 p) {K : ℕ}
    (hK : ‖u - u'‖ = InvPrimePow₂ p K) (a : ℕ) : ‖u ^ (p ^ a) - u' ^ (p ^ a)‖ = InvPrimePow₂ p (K + a) := by
  have hu1 : ‖u'‖ = 1 := U2_unit p hu'
  have hinv : u' * u'.inv = 1 := PadicInt.mul_inv hu1
  have hinvn : ‖u'.inv‖ = 1 := by
    have := congrArg norm hinv
    rw [norm_mul, hu1, one_mul, norm_one] at this
    exact this
  set w := u * u'.inv with hw
  have hw1 : w - 1 = (u - u') * u'.inv := by rw [hw, ← hinv]; ring
  have hwn : ‖w - 1‖ = ‖u - u'‖ := by rw [hw1, norm_mul, hinvn, mul_one]
  have hwU : w ∈ U2 p := by
    show ‖w - 1‖ ≤ _
    rw [hwn]
    have e : u - u' = (u - 1) + -(u' - 1) := by ring
    rw [e]
    refine (PadicInt.nonarchimedean _ _).trans (max_le hu ?_)
    rw [norm_neg]; exact hu'
  have huw : u = w * u' := by rw [hw, mul_assoc, mul_comm u'.inv, hinv, mul_one]
  have e2 : u ^ (p ^ a) - u' ^ (p ^ a) = (w ^ (p ^ a) - 1) * u' ^ (p ^ a) := by
    rw [huw, mul_pow]; ring
  rw [e2, norm_mul, norm_pow, hu1, one_pow, mul_one, hU1 w hwU, hwn, hK, norm_natCast_prime_pow_eq_invPrimePow,
    Pn_add, mul_comm]

end
end AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
