import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralFunctions.AddConstant
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B WeierstrassCurve.Affine
open PadicSections.G.ArtinSchreierPicard (Val)

theorem U6_of (h0 : M0) (h3 : M3) (h2 : E2) (hx : M3x) : U6 := by
  intro l _ Ω κ F _ _ _ _ b M a ε v X T hS hXf hT
  have hl : l.Prime := Fact.out
  have hκ : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨hch, hfb, -⟩ := (h0 l Ω F).2 κ b
  have := hch
  obtain ⟨m, hm⟩ := hx l Ω κ F b M
  have hbad := (h3 l Ω κ F b M).1
  have hF : ∀ i, IsFunField κ (M.Fb i) := fun i => (M.rd i).1
  have hchi : ∀ i, CharP (M.Fb i) l := fun i => charP_of_injective_algebraMap (algebraMap κ (M.Fb i)).injective l
  choose W0 hW0 using fun i => PoleOfReducedParameter.pole_of_parameter (M := M) i
  set S : Set M.SpecialFibrePlace := T ∪ {w | ¬ M.Gd w} ∪ Set.range (fun i => (⟨i, W0 i⟩ : M.SpecialFibrePlace)) with hSdef
  have hSf : S.Finite := (hT.union hbad).union (Set.finite_range _)
  choose n hn0 hn using fun w : M.SpecialFibrePlace => DualSystemBaseCase.torsion_exists_nsmul_eq_zero_of_supersingular hl hfb hS (vp a (v w.1) w.2)
  set N' : ℕ := ∏ w ∈ hSf.toFinset, n w with hN'def
  have hN'0 : 0 < N' := Finset.prod_pos fun w _ => hn0 w
  have hkill : ∀ w ∈ S, N' • vp a (v w.1) w.2 = 0 := by
    intro w hw
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n (hSf.mem_toFinset.2 hw)
    rw [hN'def, hk, mul_comm, mul_smul, hn w, smul_zero]
  obtain ⟨x', y', h', hy'0, hx'X⟩ := IntegralElementValues.exists_nonsingular_pow_notMem_finite hS.1 X hXf (2 * m)
  set c' : Pt a := Point.some x' y' h' with hc'def
  have hc'0 : c' ≠ 0 := by rw [hc'def]; intro e; cases e
  set Q : ∀ i, PtL a (M.Fb i) := fun i => N' • v i + ct a c' with hQdef
  have hQS : ∀ w ∈ S, vp a (Q w.1) w.2 = c' := by
    intro w hw
    simp only [Q]
    rw [LegendreFunctionField.valueAtPlace_add (hF w.1) hS.1, DualSystemBaseCase.vp_nsmul_point h2 (hF w.1) hS.1, hkill w hw, zero_add, LegendreFunctionField.valueAtPlace_const hS.1]
  have hWS : ∀ i, (⟨i, W0 i⟩ : M.SpecialFibrePlace) ∈ S := fun i => Or.inr ⟨i, rfl⟩
  have hQ0 : ∀ i, Q i ≠ 0 := by
    intro i e
    have h1 : vp a (Q i) (W0 i) = c' := hQS _ (hWS i)
    rw [e, LegendreFunctionField.valueAtPlace_zero] at h1
    exact hc'0 h1.symm
  choose X' Y' hXY using fun i => exists_coords_of_ne_zero (hQ0 i)
  have hValS : ∀ w ∈ S, Val w.2 (X' w.1) x' ∧ Val w.2 (Y' w.1) y' := by
    intro w hw
    obtain ⟨hns, e⟩ := hXY w.1
    have h1 := hQS w hw
    rw [e] at h1
    exact LtL_E3_C.val_of_vp_eq_some a hns h' w.2 h1
  have hY0 : ∀ i, Y' i ≠ 0 := by
    intro i e
    have h1 : Val (W0 i) (Y' i) y' := (hValS _ (hWS i)).2
    rw [e] at h1
    have h2 : Val (W0 i) (algebraMap κ (M.Fb i) 0) 0 := APEv.val_const _ 0
    rw [map_zero] at h2
    exact hy'0 (APEv.val_unique h1 h2)
  have hXc : ∀ i, ∀ e ∈ X, X' i ^ l ^ (2 * m) ≠ algebraMap κ (M.Fb i) e := by
    intro i e he h
    have := hchi i
    have h1 := ComponentReductionValues.val_pow_char_pow l (W0 i) (hValS _ (hWS i)).1 (2 * m)
    rw [h] at h1
    have h3 := APEv.val_unique (APEv.val_const _ e) h1
    rw [h3] at he
    exact hx'X he
  set T' : Set M.SpecialFibrePlace := {w | X' w.1 ∉ w.2.1 ∨ Y' w.1 ∉ w.2.1 ∨ ∃ e ∈ X, Val w.2 (X' w.1 ^ l ^ (2 * m)) e} with hT'def
  have hT'f : T'.Finite := by
    refine Set.Finite.subset (Set.finite_iUnion fun i => ((((APEv.pole_fin (hF i) (X' i)).union
      (APEv.pole_fin (hF i) (Y' i))).union (hXf.biUnion fun e he => finite_places_with_value (hF i) (X' i ^ l ^ (2 * m)) e (hXc i e he)))).image
        (Sigma.mk (β := fun j => HPlace κ (M.Fb j)) i)) ?_
    rintro ⟨i, W⟩ hw
    refine Set.mem_iUnion.2 ⟨i, ⟨W, ?_, rfl⟩⟩
    rcases hw with h | h | ⟨e, he, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Set.mem_biUnion he h)
  have hdisj : Disjoint T T' := by
    refine Set.disjoint_left.2 ?_
    rintro ⟨i, W⟩ hw hw'
    have hS' : (⟨i, W⟩ : M.SpecialFibrePlace) ∈ S := Or.inl (Or.inl hw)
    have hvx : Val W (X' i) x' := (hValS _ hS').1
    have hvy : Val W (Y' i) y' := (hValS _ hS').2
    rcases hw' with h | h | ⟨e, he, h⟩
    · exact h (IntegralElementValues.mem_place_of_val₇ hvx)
    · exact h (IntegralElementValues.mem_place_of_val₇ hvy)
    · have := hchi i
      have h1 := ComponentReductionValues.val_pow_char_pow l W hvx (2 * m)
      have h3 := APEv.val_unique h h1
      rw [h3] at he
      exact hx'X he
  refine ⟨((ε : ℤ) * l) ^ m * N', ?_, ((ε : ℤ) * l) ^ m • c', T', hT'f, hdisj, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Units.ne_zero ε) (by exact_mod_cast hl.ne_zero)))
      (by exact_mod_cast hN'0.ne')
  intro t h ht
  have hP : ∀ i, ((((ε : ℤ) * l) ^ m * N') • v i + ct a (((ε : ℤ) * l) ^ m • c') : PtL a (M.Fb i)) =
      (((ε : ℤ) * l) ^ m) • Q i := by
    intro i
    simp only [Q, smul_add, IntegralElementValues.constPoint_zsmul, mul_smul, natCast_zsmul]
  have hco : ∀ i, HasAffineCoordinates₂ ((((ε : ℤ) * l) ^ m) • Q i) (X' i ^ l ^ (2 * m)) (Y' i ^ l ^ (2 * m)) :=
    fun i => IntegralElementValues.coords_zsmul_pow_eq_frobenius_pow hS m (Q i) _ _ (hXY i)
  obtain ⟨cx, hcx⟩ := b.ok.2.1 (x' ^ l ^ (2 * m))
  obtain ⟨cy, hcy⟩ := b.ok.2.1 (y' ^ l ^ (2 * m))
  have hreg : ∀ w : M.SpecialFibrePlace, M.red w.1 t ∈ w.2.1 → w ∉ T' := fun w hw hw' => ht w hw' hw
  have lift : ∀ (Z : ∀ i, M.Fb i) (z : κ), (∀ w : M.SpecialFibrePlace, w ∉ T' → Z w.1 ∈ w.2.1) → (∀ w ∈ S, Val w.2 (Z w.1) z) →
      ∃ x0 ∈ IntegralOverChart b t, ∀ i, M.red i x0 = Z i ^ l ^ (2 * m) - algebraMap κ (M.Fb i) (z ^ l ^ (2 * m)) := by
    intro Z z hZ hZS
    apply hm t h.2.2.2
    intro w hw
    have := hchi w.1
    exact ⟨sub_mem (pow_mem (hZ w (hreg w hw)) _) (w.2.2.1 _),
      fun hg s hs => IntegralElementValues.valuation_pow_sub_le_unif_pow (hZS w (Or.inl (Or.inr hg))) s hs m⟩
  obtain ⟨x0, hx0, hrx⟩ := lift X' x' (fun w hw => by by_contra hc; exact hw (Or.inl hc)) (fun w hw => (hValS w hw).1)
  obtain ⟨y0, hy0, hry⟩ := lift Y' y' (fun w hw => by by_contra hc; exact hw (Or.inr (Or.inl hc))) (fun w hw => (hValS w hw).2)
  have hxr : ∀ i, x0 + algebraMap Ω F cx ∈ M.V i ∧ M.red i (x0 + algebraMap Ω F cx) = X' i ^ l ^ (2 * m) := by
    intro i
    have hV : x0 ∈ M.V i := mem_part_ring_of_integralOverChart ({M with t := t, ff := h} : GaussModel b F) i x0 hx0
    obtain ⟨hc, hrc⟩ := IntegralElementValues.gaussModel_red_const₂ M i cx
    refine ⟨add_mem hV hc, ?_⟩
    rw [IntegralElementValues.gaussModel_red_add₄ M i hV hc, hrx i, hrc, hcx, sub_add_cancel]
  have hyr : ∀ i, y0 + algebraMap Ω F cy ∈ M.V i ∧ M.red i (y0 + algebraMap Ω F cy) = Y' i ^ l ^ (2 * m) := by
    intro i
    have hV : y0 ∈ M.V i := mem_part_ring_of_integralOverChart ({M with t := t, ff := h} : GaussModel b F) i y0 hy0
    obtain ⟨hc, hrc⟩ := IntegralElementValues.gaussModel_red_const₂ M i cy
    refine ⟨add_mem hV hc, ?_⟩
    rw [IntegralElementValues.gaussModel_red_add₄ M i hV hc, hry i, hrc, hcy, sub_add_cancel]
  refine ⟨x0 + algebraMap Ω F cx, IntegralElementValues.add_const_mem_integralOverChart hx0 cx, y0 + algebraMap Ω F cy, IntegralElementValues.add_const_mem_integralOverChart hy0 cy,
    fun i => ⟨⟨(hxr i).1, (hyr i).1, ?_⟩, ?_, ?_⟩⟩
  · show HasAffineCoordinates₂ _ (M.red i _) (M.red i _)
    rw [(hxr i).2, (hyr i).2]; beta_reduce; rw [hP i]; exact hco i
  · show M.red i _ ≠ 0
    rw [(hyr i).2]; exact pow_ne_zero _ (hY0 i)
  · intro W e he hWt hv
    have hv' : Val W (X' i ^ l ^ (2 * m)) e := by rw [← (hxr i).2]; exact hv
    exact ht ⟨i, W⟩ (Or.inr (Or.inr ⟨e, he, hv'⟩)) hWt

theorem U6_holds (h0 : M0) (h3 : M3) (h2 : E2) (hx : M3x) : U6 := U6_of h0 h3 h2 hx
end PadicSections.G.LocalCurveModels
