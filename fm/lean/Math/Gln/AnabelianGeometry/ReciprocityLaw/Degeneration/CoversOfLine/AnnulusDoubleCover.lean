import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.DiscRiemannHurwitz

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Disc
open Pointwise MulAction IntermediateField

variable {q : ℕ} [Fact q.Prime] {Γ M : Type} [Field M] [Algebra (PadicAlgCl q) M] {t s : M}
  {a c : PadicAlgCl q} {V V₁ V₂ W : ValuationSubring M}

structure IsAnnulus (c : PadicAlgCl q) (t s : M) : Prop where
  ne_zero : c ≠ 0
  norm_lt : ‖c‖ < 1
  mul : t * s = algebraMap _ M c

namespace IsAnnulus
variable (A : IsAnnulus c t s)
include A

theorem symm : IsAnnulus c s t := ⟨A.1, A.2, (mul_comm s t).trans A.3⟩

theorem pos (V : ValuationSubring M) : 0 < V.valuation t :=
  V.valuation.pos_iff.2 (left_ne_zero_of_mul (A.mul.trans_ne (by simpa using A.ne_zero)))

theorem lt_iff : V.valuation (algebraMap _ M c) < V.valuation t ↔ V.valuation s < 1 := by
  rw [← A.mul, map_mul, mul_lt_iff_lt_one_right (A.pos V)]

theorem lt_one_or (hV : Extends q V) : V.valuation t < 1 ∨ V.valuation s < 1 := by
  by_contra! H
  exact (hV.lt_one.2 A.norm_lt).not_ge (by simpa [← A.mul] using one_le_mul H.1 H.2)

theorem lt_one (hV : Extends q V) (h : V.valuation (t + s) < 1) : V.valuation t < 1 :=
  (A.lt_one_or hV).elim id fun k => by simpa using V.valuation.map_sub_lt h k

theorem lt_of_isEnd (hV : IsEnd q t V) : V.valuation s < V.valuation t := by
  have := hV.lt_zpow A.norm_lt 2
  rw [← A.mul, map_mul, zpow_two] at this
  exact lt_of_mul_lt_mul_left' this

theorem isEnd (hV : IsEnd q t V) : IsEnd q (t + s) V :=
  have e := V.valuation.map_add_eq_of_lt_left (A.lt_of_isEnd hV)
  ⟨hV.1, e ▸ hV.2, e ▸ hV.3⟩

theorem isEnd' (hV : IsEnd q s V) : IsEnd q (t + s) V := add_comm s t ▸ A.symm.isEnd hV

theorem lt_one_iff (hW : HasValue q t a W) (le : V ≤ W) (hV : Extends q V) :
    V.valuation (t + s) < 1 ↔ ‖c‖ < ‖a‖ ∧ ‖a‖ < 1 := by
  have near := sub_lt_of_hasValue hW le A.ne_zero
  rw [← hV.lt_iff, ← hV.lt_one]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := A.lt_iff.2 (A.symm.lt_one hV (add_comm t s ▸ h))
    rw [V.valuation.map_eq_of_sub_lt ((V.valuation.map_sub_swap ..).trans_lt (near.trans this))]
    exact ⟨this, A.lt_one hV h⟩
  · rw [← V.valuation.map_eq_of_sub_lt (near.trans h.1)] at h
    exact V.valuation.map_add_lt h.2 (A.lt_iff.1 h.1)

theorem isBounded : IsBounded q (t + s) (t - s) := fun V hV h => V.mem_of_valuation_le_one _
  (V.valuation.map_sub_lt (A.lt_one hV h) (A.symm.lt_one hV (add_comm t s ▸ h))).le

variable [Group Γ] [MulSemiringAction Γ M] [TopologicalSpace Γ]

theorem smul_eq_or (h : IsCover (PadicAlgCl q) Γ (t + s)) (g : Γ) : g • t = t ∨ g • t = s := by
  have h₁ := h.smul_self g
  have h₂ := h.smul_constant g c
  rw [smul_add] at h₁
  rw [← A.mul, smul_mul'] at h₂
  rw [← sub_eq_zero, ← sub_eq_zero (b := s), ← mul_eq_zero]
  linear_combination g • t * h₁ - h₂

variable [IsTopologicalGroup Γ]

theorem exists_inner_end [CompactSpace Γ] [TotallyDisconnectedSpace Γ] (h : IsCover (PadicAlgCl q) Γ t)
    (hV : IsEnd q t V) : ∃ V', IsEnd q s V' ∧ SameCentre q (t + s) V V' := by
  have := h.smulCommClass
  have e : s = algebraMap _ M c / t := by rw [← A.mul, mul_div_cancel_left₀ _ h.ne_zero]
  have fixed (g : Γ) : g • s = s := by rw [e, smul_div₀', h.smul_self, h.smul_constant]
  obtain ⟨V', hV'⟩ := exists_end (q := q) (t := s) <| transcendental_iff_ne.2 fun b k =>
    h.sub_ne_zero (c / b) (by simp [← k, e, A.ne_zero])
  have o := A.isEnd hV
  have i := A.isEnd' hV'
  obtain ⟨g, hg⟩ := exists_sameCentre h.smooth (fun g => by rw [smul_add, fixed, h.smul_self])
    ⟨o.1, o.2⟩ ⟨i.1, i.2⟩ fun f hf inv => h.lt_one_iff hV i.1 (A.lt_one i.1 i.2)
      (fun b k => (isParameter_end hV').ne (c / b) (by simp [e, k])) inv (hf V o.1 o.2) (hf V' i.1 i.2)
      fun a W ha lt hW => by
        obtain ⟨V₀, le, h₀⟩ := exists_extends_le hW.1
        exact le (hf V₀ h₀ ((A.lt_one_iff hW le h₀).2 ⟨i.1.lt_iff.1 ((A.lt_iff.2 hV'.2).trans lt), ha⟩))
  exact ⟨_, isEnd_smul (fixed g) hV', hg⟩

variable [Fintype Γ] (h : IsCover (PadicAlgCl q) Γ (t + s))
  (unramified : ∀ a W, ‖a‖ < 1 → HasValue q (t + s) a W → ∀ g : Γ, g • t = t → g • W = W → g = 1)
include h unramified

theorem valuation_pow_le (ha : ‖a‖ < 1) (hW : HasValue q (t + s) a W) :
    W.valuation ((t - s) ^ Nat.card Γ) * W.valuation (t + s - algebraMap _ M a) ^ (stabilizer Γ W).index ≤
      W.valuation (t + s - algebraMap _ M a) ^ Nat.card Γ := by
  rcases (stabilizer Γ W).bot_or_exists_ne_one with e | ⟨g, hg, ne⟩
  · rw [e, Subgroup.index_bot]
    exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (pow_mem (mem_of_hasValue A.isBounded ha hW) _))
  have swap (k : Γ) (hk : k • W = W) (ne : k ≠ 1) : k • t = s :=
    (A.smul_eq_or h k).resolve_left fun e => ne (unramified a W ha hW k e hk)
  have two : Nat.card (stabilizer Γ W) = 2 := (Nat.card_eq_two_iff' 1).2 ⟨⟨g, hg⟩, by simpa using ne,
    fun k hk => Subtype.ext (inv_mul_eq_one.1 (unramified a W ha hW (g⁻¹ * k)
      (by rw [mul_smul, inv_smul_eq_iff, swap g hg ne, swap k k.2 (by simpa using hk)])
      (mem_stabilizer_iff.1 (mul_mem (inv_mem hg) k.2)))).symm⟩
  have lt := (h.sub a).smul_sub_lt_one (h.isParameter hW) ⟨g, hg⟩
    (mem_of_hasValue (fun V hV k => V.mem_of_valuation_le_one _ (A.lt_one hV k).le) ha hW)
  rw [Subgroup.mk_smul, swap g hg ne, Valuation.map_sub_swap] at lt
  have := (h.sub a).le_of_fixed (h.isParameter hW) (x := (t - s) ^ 2) (fun k => by
    rw [show (t - s) ^ 2 = (t + s) ^ 2 - algebraMap _ M (4 * c) by rw [map_mul, map_ofNat, ← A.mul]; ring,
      Subgroup.smul_def, smul_sub, smul_pow', h.smul_self, h.smul_constant])
    ((map_pow ..).trans_lt (pow_lt_one₀ zero_le lt two_ne_zero))
  rw [← (stabilizer Γ W).card_mul_index, two, pow_mul, map_pow, two_mul, pow_add]
  exact mul_le_mul' (pow_le_pow_left' this _) le_rfl

theorem eq_of_sameCentre [FaithfulSMul Γ M] (max : MaximumPrinciple)
    (tame : ∀ g : Γ, g • t = t → ¬ q ∣ orderOf g) (hV : IsEnd q t V) (h₁ : IsEnd q t V₁)
    (h₂ : IsEnd q s V₂) (same₁ : SameCentre q (t + s) V V₁) (same₂ : SameCentre q (t + s) V V₂) : V = V₁ := by
  have key := h.riemann_hurwitz max (fun R hR g hg => tame g <| (A.smul_eq_or h g).resolve_right fun e => by
      have e : R.valuation s = R.valuation t := e ▸ h.valuation_smul ⟨g, hg⟩ t
      have lt : R.valuation t < 1 := (A.lt_one_or hR.1).elim id e.ge.trans_lt
      exact (R.valuation.map_add_lt lt (e.trans_lt lt)).ne hR.eq_one)
    (A.isEnd hV) (fun R hR => pow_mem (mem_of_isGauss A.isBounded hR) _)
    fun a W => A.valuation_pow_le h unramified
  rw [map_pow, V.valuation.map_sub_eq_of_lt_left (A.lt_of_isEnd hV),
    V.valuation.map_add_eq_of_lt_left (A.lt_of_isEnd hV), ← pow_add,
    pow_le_pow_iff_right_of_lt_one₀ (A.pos V) hV.2, add_le_add_iff_left,
    ← Subgroup.relIndex_mul_index h.stabilizer_le_centreGroup] at key
  have two : (orbit (h.centreGroup V) V).ncard ≤ 2 := (index_stabilizer (h.centreGroup V) V).ge.trans <|
    Nat.le_of_mul_le_mul_right key (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
  have mem {V'} (hV' : IsEnd q (t + s) V') (same : SameCentre q (t + s) V V') :
      V' ∈ orbit (h.centreGroup V) V := by
    obtain ⟨g, rfl⟩ := h.exists_smul_end (A.isEnd hV) hV'
    exact ⟨⟨g, same⟩, rfl⟩
  have ne {V'} (hV' : IsEnd q t V') : V' ≠ V₂ := by
    rintro rfl
    exact (A.lt_of_isEnd hV').not_gt (A.symm.lt_of_isEnd h₂)
  by_contra k
  exact two.not_gt ((Set.two_lt_ncard (Set.finite_range _)).2
    ⟨V, mem_orbit_self V, V₁, mem (A.isEnd h₁) same₁, V₂, mem (A.isEnd' h₂) same₂, k, ne hV, ne h₁⟩)

end IsAnnulus
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Disc
