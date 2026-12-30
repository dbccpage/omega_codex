import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Window.Image
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.NumberFields.Window.AtFixedPlace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Topology Fintype NumberField

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Window

open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems TranscendenceDegreeOne TranscendenceDegreeOne.E ValLat PP

variable {b : PeriodBoundConeSystems.Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {p : ℕ}
  [Fact p.Prime] {W : BoundedHeightWordSystem dg b (cF K)} {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {m : LevelwiseModuleStructure W.L} {o : Pw io r}

structure Reduced (K O ι κ : Type) [Field K] (H₁ : ℝ) where
  H : ℕ
  rank : ℕ
  basis : Bool → Fin rank → O
  denominator : O
  boundary : Finset (Fin rank)
  matrix : Matrix (κ × Fin rank) (ι × Fin rank) (𝓞 K)
  le_H : H₁ ≤ H
  rank_pos : 0 < rank

structure Reduced.Valid {ι κ : Type} {j : ℕ} {H₁ : ℝ} (Q : Reduced K (o.O j) ι κ H₁)
    (t : Bool → Matrix κ ι (o.O j)) : Prop where
  rank_le : (Q.H : ℝ) ^ 10 * Q.rank ≤ r j
  card_boundary : (Q.H : ℝ) * Q.boundary.card ≤ Q.rank
  house : HasEntriesOfHouseLe Q.H Q.matrix
  denominator : NearlyUnit ((Q.H : ℝ) ^ 2)⁻¹ Q.denominator
  mul_basis : ∀ i k x, ∀ a ∉ Q.boundary, Q.denominator * t i k x * Q.basis i a =
    ∑ a', o.ρ₀ j (Q.matrix (k, a') (x, a)) * Q.basis i a'
  sum : ∀ i (c : Fin Q.rank → 𝓞 K), c ≠ 0 →
    (∀ a (σ : K →+* ℂ), ‖σ (c a)‖ ≤ Real.exp ((Q.H : ℝ) ^ 4)) →
    NearlyUnit ((Q.H : ℝ) ^ 2)⁻¹ (∑ a, o.ρ₀ j (c a) * Q.basis i a)

theorem exists_valid {ι κ : Type} {j H N ρ : ℕ} [Finite (o.O j)] {H₁ : ℝ}
    {t : Bool → Matrix κ ι (o.O j)} {ψ : Bool → κ × ι → TranscendenceDegreeOne.E.PadicFieldIntegerSubring (o.k j)} (one : 1 ≤ H₁)
    (hH : H₁ ≤ H) (hr : H ^ 10 * (N + ρ) ≤ r j) (ht : ∀ i y x, t i y x = o.π j (ψ i (y, x)))
    (P : Presentation io (TranscendenceDegreeOne.E.PadicFieldIntegerSubring (o.k j)) H N ρ fun i x => (ψ i x).1) :
    ∃ Q : Reduced K (o.O j) ι κ H₁, Q.Valid t := by
  have H₀ : 0 < H := Nat.one_le_cast.1 (one.trans hH)
  have hρ : (ρ / r j : ℝ) ≤ ((H : ℝ) ^ 2)⁻¹ := by
    rw [div_le_iff₀ (Nat.cast_pos.2 (o.fin j).2.1), le_inv_mul_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul (Nat.pow_le_pow_right H₀ (by simp)) le_add_self).trans hr
  refine ⟨⟨H, P.rank, fun i a => o.π j ⟨_, P.basis_mem i a⟩, o.π j ⟨_, P.denominator_mem⟩,
    P.boundary, fun y x => P.matrix (y.1, x.1) y.2 x.2, hH, P.rank_pos⟩, ?_, ?_,
    fun _ _ => P.house_le _ _ _, (nearlyUnit_of_le_norm P.le_norm_denominator).mono hρ,
    fun i k x a ha => ?_, fun i c c₀ hc => ?_⟩
  · exact_mod_cast (Nat.mul_le_mul_left _ (P.rank_le.trans le_self_add)).trans hr
  · exact_mod_cast P.card_boundary
  · simp only [ht, o.rho, ← map_mul, ← map_sum]
    exact congrArg _ (Subtype.ext (by simpa using P.mul_basis i (k, x) a ha))
  · simp only [o.rho, ← map_mul, ← map_sum]
    exact (nearlyUnit_of_le_norm (by simpa using P.le_norm_sum i c c₀ hc)).mono hρ

theorem exists_presents {w : FixedPlaceWindow m o} (laws : W.Laws) (wf : WindowLaws₂ w) {ι κ : ExponentialSizeIndexSets b}
    {t : Bool → PeriodBoundConeSystems.Mat o.O κ ι} {H₁ : ℕ → ℝ} {C : ℕ} (bud₁ : PeriodBoundConeSystems.Bud b H₁)
    (top₁ : Tendsto H₁ b.U atTop) (Q : ∀ j, Reduced K (o.O j) (ι.ι j) (κ.ι j) (H₁ j))
    (hQ : ∀ᶠ j in (b.U : Filter ℕ), (Q j).Valid fun i => t i j)
    (h : ∀ᶠ j in (b.U : Filter ℕ), card (ι.ι j) ≤ C * card (κ.ι j) ∧
      card (κ.ι j) ≤ C * card (ι.ι j) ∧ Real.log (r j) ≤ C * b.H₀ j ∧
      Real.log (Module.finrank ℚ_[p] (o.k j)) ≤ H₁ j) :
    ∃ F : Frame w, (∀ j, H₁ j ≤ F.H j) ∧ Nonempty (Presents F t) := by
  have bud : PeriodBoundConeSystems.Bud b fun j => (Q j).H := fun j => (bud₁ j).trans (Q j).le_H
  have top : Tendsto (fun j => ((Q j).H : ℝ)) b.U atTop :=
    tendsto_atTop_mono (fun j => (Q j).le_H) top₁
  have one : ∀ j, (1 : ℝ) ≤ (Q j).H := one_le_H bud
  have r₀ : ∀ j, (0 : ℝ) < r j := fun j => Nat.cast_pos.2 (o.fin j).2.1
  obtain ⟨hO, fine⟩ := small_index_reduction A dg b K W m laws p io r o w wf
  have size := fun j => have := (o.fin j).1
    log_pow_bounds (Fact.out : p.Prime).two_le (o.fin j).2.1
      (Module.finrank_pos (R := ℚ_[p]) (M := o.k j))
  simp only [← (hO _).2] at size
  let J : ExponentialSizeIndexSets b :=
    { ι := fun j => Fin (Q j).rank
      ne := fun j => ⟨0, (Q j).rank_pos⟩
      small := ⟨C, (hQ.and h).mono fun j ⟨hQ, h⟩ => by
        rw [Fintype.card_fin]
        exact (Real.log_le_log (Nat.cast_pos.2 (Q j).rank_pos) ((le_mul_of_one_le_left
          (Nat.cast_nonneg _) (one_le_pow₀ (one j))).trans hQ.rank_le)).trans h.2.2.1⟩ }
  have hJ : ∀ j, card (J.ι j) = (Q j).rank := fun j => Fintype.card_fin _
  have fine := fine _ (fun j => 2 * (Q j).H * card (J.ι j)) bud (fun j => by positivity) <|
    squeeze_zero' (.of_forall fun j => by positivity) (hQ.mono fun j hQ => by
      rw [div_le_div_iff₀ (r₀ j) (one_pos.trans_le (one j))]
      simp only [hJ]
      linarith [hQ.rank_le, mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (one j) (by simp : 4 ≤ 10)) (Q j).rank.cast_nonneg])
      (top.const_div_atTop 2)
  have length := fun i => eventually_val_evalRed wf (J := J) (C₀ := C + 1 + p) bud top
    (fun j => (Q j).basis i) <| (hQ.and h).mono fun j ⟨hQ, _, _, hr, hk⟩ =>
      ⟨by linarith [(size j).2, (Q j).le_H, le_mul_of_one_le_right p.cast_nonneg (one j),
        mul_le_mul_of_nonneg_left (GK.H_le bud j).1 C.cast_nonneg],
      by rw [hJ]; exact hQ.rank_le.trans (size j).1, hQ.sum i⟩
  refine ⟨⟨laws, wf, J, fun j => (Q j).H, fun i j => (Q j).basis i, bud, fine, length⟩,
    fun j => (Q j).le_H, ⟨fun j => (Q j).matrix, fun j => (Q j).boundary,
    fun j => (Q j).denominator, C, ?_, h.mono fun j h => mod_cast h.1,
    h.mono fun j h => mod_cast h.2.1, hQ.mono fun j hQ => by rw [one_mul]; exact hQ.house,
    fun ε hε => ?_, hQ.mono fun j hQ => hQ.mul_basis⟩⟩
  · obtain ⟨j, h, -⟩ := h.exists
    exact Nat.cast_pos.2 (Nat.pos_of_mul_pos_right (card_pos.trans_le h))
  filter_upwards [hQ, top.eventually_ge_atTop ε⁻¹] with j hQ hH
  refine ⟨?_, by linarith [(size j).1, r₀ j],
    hQ.denominator.mono (inv_le_of_inv_le₀ hε (hH.trans (le_self_pow₀ (one j) two_ne_zero)))⟩
  rw [hJ, ← inv_mul_le_iff₀ hε]
  exact (mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg _)).trans hQ.card_boundary

end Window

open Window in
theorem sameImagesOfPresentation : SameImagesOfPresentation := by
  intro A dg b K _ _ W m laws p _ io r o w wf ι κ t H₁ C bud top h
  have : ∀ j, Nonempty (Reduced K (o.O j) (ι.ι j) (κ.ι j) (H₁ j)) := fun j =>
    ⟨⟨_, 1, 0, 0, ∅, 0, Nat.le_ceil _, one_pos⟩⟩
  have valid : ∀ᶠ j in (b.U : Filter ℕ),
      ∃ Q : Reduced K (o.O j) (ι.ι j) (κ.ι j) (H₁ j), Q.Valid fun i => t i j := by
    filter_upwards [h] with j ⟨_, _, _, _, H, N, ρ, ψ, hH, hr, ht, ⟨P⟩⟩
    have := (wf.idx j).fin
    exact exists_valid (TranscendenceDegreeOne.E.one_le_H bud j) hH hr ht P
  obtain ⟨Q, hQ⟩ := Filter.skolem.1 valid
  obtain ⟨F, hF, ⟨P⟩⟩ := exists_presents laws wf bud top Q hQ
    (h.mono fun j h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  refine ⟨F.Related, F.keepsDistances hF, fun u hu y y' hy hy' => ?_⟩
  exact P.related (laws.mono H₁ F.H ι 1 bud F.bud (.of_forall fun j => by simpa using hF j) hu)
    (fun i => cond i y' y) (Bool.forall_bool.2 ⟨hy, hy'⟩)

end MainClauses.AnabelianReciprocity.ProP.Bound
