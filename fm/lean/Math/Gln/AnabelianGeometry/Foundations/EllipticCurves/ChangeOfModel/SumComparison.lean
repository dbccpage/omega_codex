import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChangeOfModel.PointComparison
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)

theorem finsupp_sum_zsmul_add {α A : Type} [AddCommGroup A] (g : α → A) (s t : α →₀ ℤ) :
    (s + t).sum (fun q m => m • g q) = s.sum (fun q m => m • g q) + t.sum (fun q m => m • g q) :=
  Finsupp.sum_add_index' (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _)

theorem finsupp_sum_zsmul_neg {α A : Type} [AddCommGroup A] (g : α → A) (s : α →₀ ℤ) :
    (-s).sum (fun q m => m • g q) = -(s.sum fun q m => m • g q) := by
  rw [eq_neg_iff_add_eq_zero, ← finsupp_sum_zsmul_add, neg_add_cancel, Finsupp.sum_zero_index]

theorem finsupp_sum_zsmul_sub {α A : Type} [AddCommGroup A] (g : α → A) (s t : α →₀ ℤ) :
    (s - t).sum (fun q m => m • g q) = s.sum (fun q m => m • g q) - t.sum (fun q m => m • g q) :=
  Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _)

theorem finsupp_sum_zsmul_single {α A : Type} [AddCommGroup A] (g : α → A) (q : α) (m : ℤ) :
    (Finsupp.single q m).sum (fun q m => m • g q) = m • g q :=
  Finsupp.sum_single_index (zero_smul ℤ _)

section CHLm
variable {l f f' r r' : ℕ} [Fact l.Prime] {k k' : FinitePadicSubfield l} {ρ ρ' : ℝ} {R R' Ω κ F : Type} [NormedCommRing R] [NormedCommRing R']
  [Field Ω] [Field κ] [Field F] [Algebra Ω F] {P : HeightTwoPeriodRing k ρ f R} {P' : HeightTwoPeriodRing k' ρ' f' R'} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
  {M M' : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {S' : Sv P' r'}

theorem exists_small_expansion_lift (hE1 : E1) (hM1 : M1) (hM3 : M3) (hL1 : L1) (E : El P b a ε) (E' : El P' b a ε)
    (X : ModelInDiscsAtInfinity M τ S.C) (X' : ModelInDiscsAtInfinity M' τ S'.C)
    (hm : ∀ s, ∃ s', M.V (X.w s).1 = M'.V (X'.w s').1 ∧ ∀ Q, M.PlaceReducesTo₂ Q (X.w s) ↔ M'.PlaceReducesTo₂ Q (X'.w s'))
    (i : Fin M.n) (i' : Fin M'.n) (hV : M.V i = M'.V i') (u : PtL a (M.Fb i)) (u' : PtL a (M'.Fb i'))
    {x₀ y₀ : F} (h0 : M.LiftsAffineCoordinates a i u x₀ y₀) (h0' : M'.LiftsAffineCoordinates a i' u' x₀ y₀) :
    ∃ (c : Pt a) (p : Fin (r + 1) → ℂ_[l] → Pt E.la.1) (δ : ℝ) (p' : Fin (r' + 1) → ℂ_[l] → Pt E'.la.1) (δ' : ℝ) (x y : F),
      x ∈ M.V i ∧ LiftsPointOnDiscs X E i (u + ct a c) p δ ∧ LiftsPointOnDiscs X' E' i' (u' + ct a c) p' δ' ∧
      (∀ j, (X.w j).1 = i → (∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0) ∧ ∀ z, ‖z‖ < 1 →
        ∃ x' y', HasAffineCoordinates₂ (p j z) x' y' ∧ ‖x' - S.C.ev (X.ex x) j z‖ ≤ δ ∧ ‖y' - S.C.ev (X.ex y) j z‖ ≤ δ) ∧
      (∀ j, (X'.w j).1 = i' → (∀ n < (0 : ℤ), S'.C.co (X'.ex x) j n = 0 ∧ S'.C.co (X'.ex y) j n = 0) ∧ ∀ z, ‖z‖ < 1 →
        ∃ x' y', HasAffineCoordinates₂ (p' j z) x' y' ∧ ‖x' - S'.C.ev (X'.ex x) j z‖ ≤ δ' ∧ ‖y' - S'.C.ev (X'.ex y) j z‖ ≤ δ') := by
  obtain ⟨c, p', δ', hN'⟩ := exists_translate_near_lift hE1 hM1 hM3 hL1 X' E' i' u'
  have hN'c := hN'
  obtain ⟨-, -, x, hx, y, hy, hco, hj'⟩ := hN'c
  have hxV : x ∈ M.V i := by rw [hV]; exact hx
  have hyV : y ∈ M.V i := by rw [hV]; exact hy
  have hco2 := co_add_ct_red_of_co i i' hV h0 h0' c hxV hyV hco
  have hL : M.LiftsAffineCoordinates a i (u + ct a c) x y := ⟨hxV, hyV, hco2⟩
  have hpx : ∀ j, (X.w j).1 = i → ∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0 := by
    intro j hji
    obtain ⟨s', hVs, hO⟩ := hm j
    have hs' : (X'.w s').1 = i' := by
      apply M'.ff.2.2.1
      rw [← hVs, hji, hV]
    have hreg := ((hj' s').2 hs').1
    have hPx : ∀ Q, M'.PlaceReducesTo₂ Q (X'.w s') → x ∈ Q.1 :=
      ((X'.xp.2.2 x).2.2.2 s').2.1.2 (fun n hn => (hreg n hn).1)
    have hPy : ∀ Q, M'.PlaceReducesTo₂ Q (X'.w s') → y ∈ Q.1 :=
      ((X'.xp.2.2 y).2.2.2 s').2.1.2 (fun n hn => (hreg n hn).2)
    intro n hn
    exact ⟨((X.xp.2.2 x).2.2.2 j).2.1.1 (fun Q hQ => hPx Q ((hO Q).1 hQ)) n hn,
      ((X.xp.2.2 y).2.2.2 j).2.1.1 (fun Q hQ => hPy Q ((hO Q).1 hQ)) n hn⟩
  obtain ⟨c₀, hc₀1, hc₀2⟩ := E.ok.2.2.2.2.1
  obtain ⟨p, δ, hN, hcl⟩ := exists_points_near_values_of_lifts hL1 X hc₀1.symm hc₀2 hL hpx
  refine ⟨c, p, δ, p', δ', x, y, hxV, hN, hN', fun j hj => ⟨hpx j hj, hcl j hj⟩, fun j hj => (hj' j).2 hj⟩

def DiscPointSum {m : ℕ} {c : ℂ_[l]} (p : Fin (m + 1) → ℂ_[l] → Pt c) (s : Fin (m + 1) × ℂ_[l] →₀ ℤ) : Pt c :=
  s.sum fun q m => m • (p q.1 q.2 - p q.1 0)

theorem pointComparison_ind (hG1 : G1) (E : El P b a ε) (E' : El P' b a ε) (X : ModelInDiscsAtInfinity M τ S.C) (X' : ModelInDiscsAtInfinity M' τ S'.C)
    (hm : ∀ s, ∃ s', M.V (X.w s).1 = M'.V (X'.w s').1 ∧ ∀ Q, M.PlaceReducesTo₂ Q (X.w s) ↔ M'.PlaceReducesTo₂ Q (X'.w s'))
    {i : Fin M.n} {i' : Fin M'.n} (hV : M.V i = M'.V i') {u : PtL a (M.Fb i)} {u' : PtL a (M'.Fb i')}
    {p : Fin (r + 1) → ℂ_[l] → Pt E.la.1} {p' : Fin (r' + 1) → ℂ_[l] → Pt E'.la.1}
    {δ δ' : ℝ} {x y : F} (hN : LiftsPointOnDiscs X E i u p δ) (hN' : LiftsPointOnDiscs X' E' i' u' p' δ')
    (hcl : ∀ j, (X.w j).1 = i → (∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0) ∧ ∀ z, ‖z‖ < 1 →
        ∃ x' y', HasAffineCoordinates₂ (p j z) x' y' ∧ ‖x' - S.C.ev (X.ex x) j z‖ ≤ δ ∧ ‖y' - S.C.ev (X.ex y) j z‖ ≤ δ)
    (hcl' : ∀ j, (X'.w j).1 = i' → (∀ n < (0 : ℤ), S'.C.co (X'.ex x) j n = 0 ∧ S'.C.co (X'.ex y) j n = 0) ∧ ∀ z, ‖z‖ < 1 →
        ∃ x' y', HasAffineCoordinates₂ (p' j z) x' y' ∧ ‖x' - S'.C.ev (X'.ex x) j z‖ ≤ δ' ∧ ‖y' - S'.C.ev (X'.ex y) j z‖ ≤ δ')
    (hx : x ∈ M.V i) (g : Pic Ω F) (hg : g ∈ M.SameDiscClasses) :
    ∃ s s', (∀ q ∈ s.support, ‖q.2‖ < 1) ∧ (∀ q ∈ s'.support, ‖q.2‖ < 1) ∧ (∀ h, X.io ⟨g, h⟩ = S.dv s) ∧
      (∀ h, X'.io ⟨g, h⟩ = S'.dv s') ∧ PointTransport₂ (supersingularLift_la_eq E E') (DiscPointSum p s) - DiscPointSum p' s' ∈ NearOriginSubgroup E'.la.1 (max δ δ') := by
  have hδ := nonneg_and_lt_one_of_nr hN
  have hδ' := nonneg_and_lt_one_of_nr hN'
  have hle := placeInDisc_le X X' hm
  have hg0 := hg
  rw [X.cls.2] at hg0
  induction hg0 using AddSubgroup.closure_induction with
  | mem g hgs =>
    obtain ⟨j, w, hw, rfl⟩ := hgs
    have h0 : ‖b.j 0‖ < 1 := by rw [map_zero, norm_zero]; exact zero_lt_one
    obtain ⟨s', hVs, hO⟩ := hm j
    obtain ⟨w₁, hw₁, hQ₁⟩ := exists_eq_chart_point_of_ov X' s' _ ((hO _).1 (ov_Q_of_norm_lt_one X j w hw))
    obtain ⟨w₂, hw₂, hQ₂⟩ := exists_eq_chart_point_of_ov X' s' _ ((hO _).1 (ov_Q_of_norm_lt_one X j 0 h0))
    have hd1 : df (X'.Q s' w₁) (X'.Q s' 0) ∈ M'.SameDiscClasses := AddSubgroup.subset_closure ⟨_, _, X'.w s',
      (X'.pl.2.2.2.2 s').1, ov_Q_of_norm_lt_one X' s' w₁ hw₁, ov_Q_of_norm_lt_one X' s' 0 h0, rfl⟩
    have hd2 : df (X'.Q s' w₂) (X'.Q s' 0) ∈ M'.SameDiscClasses := AddSubgroup.subset_closure ⟨_, _, X'.w s',
      (X'.pl.2.2.2.2 s').1, ov_Q_of_norm_lt_one X' s' w₂ hw₂, ov_Q_of_norm_lt_one X' s' 0 h0, rfl⟩
    have hdf : df (X.Q j w) (X.Q j 0) = df (X'.Q s' w₁) (X'.Q s' 0) - df (X'.Q s' w₂) (X'.Q s' 0) := by
      rw [hQ₁, hQ₂]; unfold df; rw [← QuotientAddGroup.mk_sub]; congr 1; abel
    refine ⟨Finsupp.single (j, b.j w) 1, Finsupp.single (s', b.j w₁) 1 - Finsupp.single (s', b.j w₂) 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      have := Finsupp.support_single_subset hq
      rw [Finset.mem_singleton] at this
      rw [this]; exact hw
    · intro q hq
      rcases Finset.mem_union.1 (Finsupp.support_sub hq) with hq | hq
      · have := Finsupp.support_single_subset hq
        rw [Finset.mem_singleton] at this
        rw [this]; exact hw₁
      · have := Finsupp.support_single_subset hq
        rw [Finset.mem_singleton] at this
        rw [this]; exact hw₂
    · intro h
      rw [(X.pt j w hw).2.2.2 h]
      unfold Sv.dv
      rw [finsupp_sum_zsmul_single, one_smul]
    · intro h
      have he : (⟨df (X.Q j w) (X.Q j 0), h⟩ : M'.SameDiscClasses) = ⟨_, hd1⟩ - ⟨_, hd2⟩ := Subtype.ext hdf
      rw [he, map_sub, (X'.pt s' w₁ hw₁).2.2.2 hd1, (X'.pt s' w₂ hw₂).2.2.2 hd2]
      unfold Sv.dv
      rw [finsupp_sum_zsmul_sub, finsupp_sum_zsmul_single, finsupp_sum_zsmul_single, one_smul, one_smul]
    · unfold DiscPointSum
      rw [finsupp_sum_zsmul_sub, finsupp_sum_zsmul_single, finsupp_sum_zsmul_single, finsupp_sum_zsmul_single, one_smul, one_smul, one_smul]
      by_cases hji : (X.w j).1 = i
      · have hs' : (X'.w s').1 = i' := by
          apply M'.ff.2.2.1
          rw [← hVs, hji, hV]
        have hA := pointTransport_sub_mem_Eb hG1 E E' X X' hδ hδ' hcl hcl' hx j s' hji hs' hw hw₁ hQ₁
        have hB := pointTransport_sub_mem_Eb hG1 E E' X X' hδ hδ' hcl hcl' hx j s' hji hs' h0 hw₂ hQ₂
        rw [map_zero] at hB
        dsimp only
        have e : PointTransport₂ (supersingularLift_la_eq E E') (p j (b.j w) - p j 0) -
            ((p' s' (b.j w₁) - p' s' 0) - (p' s' (b.j w₂) - p' s' 0)) =
            (PointTransport₂ (supersingularLift_la_eq E E') (p j (b.j w)) - p' s' (b.j w₁)) -
            (PointTransport₂ (supersingularLift_la_eq E E') (p j 0) - p' s' (b.j w₂)) := by
          rw [map_sub]; abel
        rw [e]
        exact AddSubgroup.sub_mem _ hA hB
      · have hs' : (X'.w s').1 ≠ i' := by
          intro hs
          apply hji
          apply M.ff.2.2.1
          rw [hVs, hs, hV]
        have hp0 := eq_zero_of_nr_of_part_ne hN j hji
        have hp0' := eq_zero_of_nr_of_part_ne hN' s' hs'
        dsimp only
        rw [hp0, hp0']
        simp only [Pi.zero_apply, sub_self, map_zero]
        exact AddSubgroup.zero_mem _
  | zero =>
    refine ⟨0, 0, by simp, by simp, fun h => ?_, fun h => ?_, ?_⟩
    · unfold Sv.dv; rw [Finsupp.sum_zero_index]
      exact (congrArg X.io (Subtype.ext rfl : (⟨0, h⟩ : M.SameDiscClasses) = 0)).trans (map_zero _)
    · unfold Sv.dv; rw [Finsupp.sum_zero_index]
      exact (congrArg X'.io (Subtype.ext rfl : (⟨0, h⟩ : M'.SameDiscClasses) = 0)).trans (map_zero _)
    · unfold DiscPointSum; rw [Finsupp.sum_zero_index, Finsupp.sum_zero_index, map_zero, sub_zero]
      exact AddSubgroup.zero_mem _
  | add g₁ g₂ h₁ h₂ ih₁ ih₂ =>
    have m₁ : g₁ ∈ M.SameDiscClasses := by rw [X.cls.2]; exact h₁
    have m₂ : g₂ ∈ M.SameDiscClasses := by rw [X.cls.2]; exact h₂
    obtain ⟨s₁, t₁, a₁, b₁, c₁, d₁, e₁⟩ := ih₁ m₁
    obtain ⟨s₂, t₂, a₂, b₂, c₂, d₂, e₂⟩ := ih₂ m₂
    refine ⟨s₁ + s₂, t₁ + t₂, ?_, ?_, fun h => ?_, fun h => ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_union.1 (Finsupp.support_add hq) with hq | hq
      exacts [a₁ q hq, a₂ q hq]
    · intro q hq
      rcases Finset.mem_union.1 (Finsupp.support_add hq) with hq | hq
      exacts [b₁ q hq, b₂ q hq]
    · have he : (⟨g₁ + g₂, h⟩ : M.SameDiscClasses) = ⟨g₁, m₁⟩ + ⟨g₂, m₂⟩ := Subtype.ext rfl
      rw [he, map_add, c₁ m₁, c₂ m₂]
      unfold Sv.dv; rw [finsupp_sum_zsmul_add]
    · have he : (⟨g₁ + g₂, h⟩ : M'.SameDiscClasses) = ⟨g₁, hle m₁⟩ + ⟨g₂, hle m₂⟩ := Subtype.ext rfl
      rw [he, map_add, d₁ (hle m₁), d₂ (hle m₂)]
      unfold Sv.dv; rw [finsupp_sum_zsmul_add]
    · unfold DiscPointSum at e₁ e₂ ⊢
      rw [finsupp_sum_zsmul_add, finsupp_sum_zsmul_add, map_add]
      have e : PointTransport₂ (supersingularLift_la_eq E E') (s₁.sum fun q m => m • (p q.1 q.2 - p q.1 0)) +
          PointTransport₂ (supersingularLift_la_eq E E') (s₂.sum fun q m => m • (p q.1 q.2 - p q.1 0)) -
          ((t₁.sum fun q m => m • (p' q.1 q.2 - p' q.1 0)) + (t₂.sum fun q m => m • (p' q.1 q.2 - p' q.1 0))) =
          (PointTransport₂ (supersingularLift_la_eq E E') (s₁.sum fun q m => m • (p q.1 q.2 - p q.1 0)) -
            (t₁.sum fun q m => m • (p' q.1 q.2 - p' q.1 0))) +
          (PointTransport₂ (supersingularLift_la_eq E E') (s₂.sum fun q m => m • (p q.1 q.2 - p q.1 0)) -
            (t₂.sum fun q m => m • (p' q.1 q.2 - p' q.1 0))) := by abel
      rw [e]
      exact AddSubgroup.add_mem _ e₁ e₂
  | neg g h₁ ih =>
    have m₁ : g ∈ M.SameDiscClasses := by rw [X.cls.2]; exact h₁
    obtain ⟨s₁, t₁, a₁, b₁, c₁, d₁, e₁⟩ := ih m₁
    refine ⟨-s₁, -t₁, ?_, ?_, fun h => ?_, fun h => ?_, ?_⟩
    · intro q hq; rw [Finsupp.support_neg] at hq; exact a₁ q hq
    · intro q hq; rw [Finsupp.support_neg] at hq; exact b₁ q hq
    · have he : (⟨-g, h⟩ : M.SameDiscClasses) = -⟨g, m₁⟩ := Subtype.ext rfl
      rw [he, map_neg, c₁ m₁]
      unfold Sv.dv; rw [finsupp_sum_zsmul_neg]
    · have he : (⟨-g, h⟩ : M'.SameDiscClasses) = -⟨g, hle m₁⟩ := Subtype.ext rfl
      rw [he, map_neg, d₁ (hle m₁)]
      unfold Sv.dv; rw [finsupp_sum_zsmul_neg]
    · unfold DiscPointSum at e₁ ⊢
      rw [finsupp_sum_zsmul_neg, finsupp_sum_zsmul_neg, map_neg, neg_sub_neg]
      have := AddSubgroup.neg_mem _ e₁
      rwa [neg_sub] at this
end CHLm
end PadicSections.G.LocalCurveModels
