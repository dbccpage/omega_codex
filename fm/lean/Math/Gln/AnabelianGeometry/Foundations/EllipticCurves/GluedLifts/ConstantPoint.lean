import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GluedLifts.FiniteHalving
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B WeierstrassCurve.Affine
open PadicSections.G.ArtinSchreierPicard (Val)

def ExistsConstantPointRegularLifts : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F)
    (a : κ) (ε : ℤˣ) (v : ∀ i, PtL a (M.Fb i)) (Xs : Set κ), IsSupersingularParameter l ε a → Xs.Finite → M.IsModelMapAvoiding a v Xs →
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) →
  ∃ (xc yc : κ) (hc : (LegendreAffineCurve a).Nonsingular xc yc), xc ∉ Xs ∧ yc ≠ 0 ∧ ∀ i, ∃ x ∈ M.V i, ∃ y ∈ M.V i,
    HasAffineCoordinates₂ (v i - ct a (Point.some xc yc hc)) (M.red i x) (M.red i y) ∧ M.red i x ≠ algebraMap κ (M.Fb i) xc ∧
    ∀ W : HPlace κ (M.Fb i), M.red i M.t ∉ W.1 → (∀ P, M.PlaceReducesTo₂ P ⟨i, W⟩ → x ∈ P.1 ∧ y ∈ P.1) ∧ M.red i x ∈ W.1 ∧
      M.red i y ∈ W.1 ∧ (∀ e ∈ Xs, ¬ Val W (M.red i x) e) ∧ ¬ Val W (M.red i y) 0

namespace SquareRootSign
theorem x_mem_roots_of_y_eq_zero {κ : Type} [Field κ] {a x y : κ} (h : (LegendreAffineCurve a).Nonsingular x y) (hy : y = 0) : x ∈ ({0, 1, a} : Set κ) := by
  have hc := ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff a x y).1 h).1
  rw [hy] at hc
  have h0 : x * (x - 1) * (x - a) = 0 := by rw [← hc]; ring
  rcases mul_eq_zero.1 h0 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · simp [h]
    · simp [sub_eq_zero.1 h]
  · simp [sub_eq_zero.1 h]

theorem eq_constPoint_or_eq_neg {κ L : Type} [Field κ] [Field L] [Algebra κ L] {a : κ} (ha : IsLegendreParameter a) {xc yc : κ} (hc : (LegendreAffineCurve a).Nonsingular xc yc)
    {Y : L} (h : (LegendreAffineCurve (algebraMap κ L a)).Nonsingular (algebraMap κ L xc) Y) :
    (Point.some _ Y h : PtL a L) = ct a (Point.some xc yc hc) ∨ (Point.some _ Y h : PtL a L) = -ct a (Point.some xc yc hc) := by
  obtain ⟨h', e⟩ := PadicSections.G.LegendreFunctionField.exists_ct_some (L := L) ha hc
  rw [e]
  have hY := ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).1 h).1
  have hyc := ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff a xc yc).1 hc).1
  have hsq : Y ^ 2 = (algebraMap κ L yc) ^ 2 := by
    rw [hY, ← map_pow, hyc]; simp only [map_mul, map_sub, map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
  · left; subst h1; rfl
  · right
    rw [Point.neg_some]
    subst h1
    congr 1
    simp [WeierstrassCurve.Affine.negY, LegendreAffineCurve]
end SquareRootSign

theorem existsConstantPointRegularLifts_holds (hM1 : M1) (hM3 : M3) : ExistsConstantPointRegularLifts := by
  intro l _ Ω κ F _ _ _ _ b M a ε v Xs hS hXs hMp hGd
  have ha : IsLegendreParameter a := hS.1
  haveI hκ : IsAlgClosed κ := b.ok.1.2.1
  haveI : Infinite (Pt a) := PadicSections.G.LtL_T0_A.pt_infinite ha
  have hF : ∀ i, IsFunField κ (M.Fb i) := fun i => (M.rd i).1
  obtain ⟨x0, -, y0, -, hMp'⟩ := hMp
  have hv0 : ∀ i, v i ≠ 0 := fun i => ne_zero_of_coords₂ (hMp' i).1.2.2
  have hWf : ∀ i, {W : HPlace κ (M.Fb i) | M.red i M.t ∉ W.1}.Finite := fun i => APEv.pole_fin (hF i) _
  choose W0 hW0 using fun i => PoleOfReducedParameter.pole_of_parameter (M := M) i
  have hctinj : ∀ i (d d' : Pt a), (ct a d : PtL a (M.Fb i)) = ct a d' → d = d' := fun i d d' h => by
    rw [← PadicSections.G.LegendreFunctionField.valueAtPlace_const ha (W0 i) d, h, PadicSections.G.LegendreFunctionField.valueAtPlace_const ha (W0 i) d']
  set Z : Set κ := Xs ∪ {0, 1, a} with hZdef
  have hZ : Z.Finite := hXs.union (Set.toFinite _)
  set B0 : Set (Pt a) := {0} ∪ {c | ∃ x y, HasAffineCoordinates₂ c x y ∧ x ∈ Z} with hyp87
  set B1 : Set (Pt a) := ⋃ i, ⋃ W ∈ {W : HPlace κ (M.Fb i) | M.red i M.t ∉ W.1}, (fun c => vp a (v i) W - c) ⁻¹' B0 with hyp89
  set B2 : Set (Pt a) := ⋃ i, {c | (ct a (2 • c) : PtL a (M.Fb i)) = v i} with hyp91
  have hB0 : B0.Finite := (Set.finite_singleton 0).union (FiniteHalving.finite_points_x_mem_finite Z hZ)
  have hB1 : B1.Finite := Set.finite_iUnion fun i => (hWf i).biUnion fun W _ =>
    hB0.preimage (fun c _ c' _ h => sub_right_injective h)
  have hB2 : B2.Finite := Set.finite_iUnion fun i => by
    by_cases hd : ∃ d : Pt a, (ct a d : PtL a (M.Fb i)) = v i
    · obtain ⟨d, hd⟩ := hd
      exact (FiniteHalving.finite_setOf_two_smul_eq ha d).subset fun c hc => hctinj i _ _ (hc.trans hd.symm)
    · exact Set.Finite.subset Set.finite_empty fun c hc => hd ⟨_, hc⟩
  obtain ⟨c, hc⟩ := Set.Finite.exists_notMem ((hB0.union hB1).union hB2)
  simp only [Set.mem_union, not_or] at hc
  obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
  obtain ⟨xc, yc, hcn, rfl⟩ : ∃ xc yc h, c = Point.some xc yc h := by
    rcases c with _ | ⟨xc, yc, h⟩
    · exact absurd (Or.inl rfl) hc0
    · exact ⟨xc, yc, h, rfl⟩
  have hxc : xc ∉ Xs := fun h => hc0 (Or.inr ⟨xc, yc, ⟨hcn, rfl⟩, Or.inl h⟩)
  have hyc : yc ≠ 0 := fun h => hc0 (Or.inr ⟨xc, yc, ⟨hcn, rfl⟩, Or.inr (SquareRootSign.x_mem_roots_of_y_eq_zero hcn h)⟩)
  refine ⟨xc, yc, hcn, hxc, hyc, fun i => ?_⟩
  set c : Pt a := Point.some xc yc hcn with hcdef
  have hinf : ∀ W : HPlace κ (M.Fb i), M.red i M.t ∉ W.1 → vp a (v i) W - c ∉ B0 := fun W hW h =>
    hc1 (Set.mem_iUnion.2 ⟨i, Set.mem_biUnion hW h⟩)
  have hQ0 : v i - ct a c ≠ 0 := by
    intro h
    have e : v i = ct a c := sub_eq_zero.1 h
    apply hinf (W0 i) (hW0 i)
    rw [e, PadicSections.G.LegendreFunctionField.valueAtPlace_const ha, sub_self]
    exact Or.inl rfl
  obtain ⟨X, Y, hns, hQe⟩ := exists_coords_of_ne_zero hQ0
  have hWp : ∀ W : HPlace κ (M.Fb i), M.red i M.t ∉ W.1 → ∃ x0 y0, x0 ∉ Z ∧ y0 ≠ 0 ∧ Val W X x0 ∧ Val W Y y0 := by
    intro W hW
    have hB := hinf W hW
    have hne : vp a (v i) W - c ≠ 0 := fun h => hB (Or.inl h)
    obtain ⟨x0, y0, h0, e0⟩ := exists_coords_of_ne_zero hne
    have hx0 : x0 ∉ Z := fun h => hB (Or.inr ⟨x0, y0, ⟨h0, e0⟩, h⟩)
    have hvp : vp a (Point.some X Y hns) W = Point.some x0 y0 h0 := by
      rw [← hQe, PadicSections.G.LegendreFunctionField.valueAtPlace_sub_const (hF i) ha, e0]
    obtain ⟨hvx, hvy⟩ := LtL_E3_C.val_of_vp_eq_some a hns h0 W hvp
    exact ⟨x0, y0, hx0, fun h => hx0 (Or.inr (SquareRootSign.x_mem_roots_of_y_eq_zero h0 h)), hvx, hvy⟩
  obtain ⟨x, hxV, hxr, hxP⟩ := exists_lift_regular_over_places hM1 hM3 i X (fun W hW => hGd ⟨i, W⟩ hW) (fun W hW => by
    obtain ⟨_, _, _, _, h1, _⟩ := hWp W hW; exact IntegralElementValues.mem_place_of_val₇ h1)
  obtain ⟨y, hyV, hyr, hyP⟩ := exists_lift_regular_over_places hM1 hM3 i Y (fun W hW => hGd ⟨i, W⟩ hW) (fun W hW => by
    obtain ⟨_, _, _, _, _, h1⟩ := hWp W hW; exact IntegralElementValues.mem_place_of_val₇ h1)
  refine ⟨x, hxV, y, hyV, ?_, ?_, fun W hW => ?_⟩
  · rw [hxr, hyr]; exact ⟨hns, hQe⟩
  · rw [hxr]
    intro hX
    subst hX
    rcases SquareRootSign.eq_constPoint_or_eq_neg ha hcn hns with h | h
    · apply hc2
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      show ct a (2 • c) = v i
      rw [two_nsmul, ct_add₂]
      exact (sub_eq_iff_eq_add.1 (hQe.trans h)).symm
    · have h' := hQe.trans h
      rw [sub_eq_iff_eq_add, neg_add_cancel] at h'
      exact hv0 i h'
  · obtain ⟨x0, y0, hx0, hy0, hvx, hvy⟩ := hWp W hW
    refine ⟨fun P hP => ⟨hxP W hW P hP, hyP W hW P hP⟩, ?_, ?_, ?_, ?_⟩
    · rw [hxr]; exact IntegralElementValues.mem_place_of_val₇ hvx
    · rw [hyr]; exact IntegralElementValues.mem_place_of_val₇ hvy
    · intro e he h
      rw [hxr] at h
      have e1 := APEv.val_unique hvx h
      apply hx0
      rw [e1]; exact Or.inl he
    · intro h
      rw [hyr] at h
      exact hy0 (APEv.val_unique hvy h)
end PadicSections.G.LocalCurveModels
