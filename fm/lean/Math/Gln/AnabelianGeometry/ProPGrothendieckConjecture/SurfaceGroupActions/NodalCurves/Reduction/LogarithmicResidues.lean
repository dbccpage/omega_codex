import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem finsum_cond_eq_sum_filter {α R : Type} [AddCommMonoid R] (p : α → Prop) (h : α → R) (A : Finset α)
    (hA : ∀ a, p a → h a ≠ 0 → a ∈ A) : ∑ᶠ (a) (_ : p a), h a = ∑ a ∈ A with p a, h a := by
  refine finsum_mem_eq_sum_of_inter_support_eq (s := {a | p a}) h ?_
  ext a
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.coe_filter]
  exact ⟨fun e => ⟨⟨hA a e.1 e.2, e.1⟩, e.2⟩, fun e => ⟨e.1.2, e.2⟩⟩

theorem finsum_mem_eq_sum_of_fiber_sums {α β R : Type} [AddCommMonoid R] (φ : α → β) (S : β → Prop) (h : α → R) (A : Finset α) (H : β → R)
    (hS : ∀ a ∈ A, S (φ a)) (hH : ∀ x, S x → H x = ∑ a ∈ A with φ a = x, h a) :
    ∑ᶠ (x) (_ : S x), H x = ∑ a ∈ A, h a := by
  rw [finsum_cond_eq_sum_filter S H (A.image φ), Finset.filter_true_of_mem, ← Finset.sum_fiberwise_of_maps_to (t := A.image φ) (g := φ)
    fun a ha => Finset.mem_image_of_mem φ ha]
  · refine Finset.sum_congr rfl fun x hx => hH x ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact hS a ha
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact hS a ha
  · intro x hx h0
    rw [hH x hx] at h0
    obtain ⟨a, ha, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    rw [Finset.mem_filter] at ha
    exact Finset.mem_image.2 ⟨a, ha.1, ha.2⟩

theorem rs_finset_sum {k ι : Type} [Field k] [CharZero k] (s : Finset ι) (u : ι → RatFunc k) (x : Option k) :
    rs (∑ i ∈ s, u i) x = ∑ i ∈ s, rs (u i) x := by
  induction s using Finset.induction_on with
  | empty =>
    cases x with
    | none => simpa [rs] using principal_resInfty_zero
    | some x => simpa [rs] using principal_res_zero (Polynomial.monic_X_sub_C x) (Polynomial.irreducible_X_sub_C x)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    cases x with
    | none => exact principal_resInfty_add _ _
    | some x => exact principal_res_add (Polynomial.monic_X_sub_C x) (Polynomial.irreducible_X_sub_C x) _ _

theorem dlog_const_mul {K : Type} [Field K] {M : CoordinatisedFunctionField K} {a : K} {f : M.F} (h : M.κ a * f ≠ 0) :
    dx K _ (M.κ a * f) / (M.κ a * f) = dx K _ f / f := by
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  rw [Derivation.leibniz, dx_const_eq_zero, smul_zero, add_zero, smul_eq_mul]
  field_simp

theorem lrs_of_nrm_ga1_ga2_ga3_reg_chr : FunctionAndNormValues₂ → GaussValueGroupApproximation → GaussValuationsDefectless → GaussFamilySecondStatement → RegionValuesAndResidues → CharacterMultisetStatement → LocalDegreeStatement := by
  intro hN _ h2 h3 hR hC K _ _ _ k _ _ _ O π hπ T B M Φ hT hE f s δ hs
  have hρ : ∀ j, T.ρ j ≠ 0 := fun j => (hT.ne j).1
  obtain ⟨c1, c2, c3⟩ := hC K k O π hπ T B M Φ hT hE
  obtain ⟨⟨b, hb, hsep⟩, -⟩ := c3 δ
  obtain ⟨ru, r2⟩ := hR K k O π hπ T B hT
  have hn : ∀ v, M.κ (s v) * f ≠ 0 := fun v e => by simpa [e] using hs v
  have hf : f ≠ 0 := right_ne_zero_of_mul (hn δ.1)
  have hm : ∀ v, M.κ (s v) * f ∈ Φ.R v := fun v => ((Φ.R v).valuation_le_one_iff _).1 (hs v).le
  have hr : ∀ v, Φ.r v (M.κ (s v) * f) ≠ 0 := fun v => ((Φ.rs v).ne_zero_iff (hm v)).2 (hs v)
  set g := b * (dx K _ f / f) with hg
  have key : ∀ v, b ∈ Φ.R v → M.κ (T.ρ (Φ.i v)) * g ∈ Φ.R v ∧ Φ.r v (M.κ (T.ρ (Φ.i v)) * g) =
      Φ.r v b * (dx k _ (Φ.r v (M.κ (s v) * f)) / Φ.r v (M.κ (s v) * f)) := by
    intro v hv
    obtain ⟨a1, a2⟩ := h3 K k O π hπ M T.I T.c T.ρ Φ hρ v _ (hm v)
    obtain ⟨a3, a4⟩ := (Φ.rs v).div a1 (hm v) (hr v)
    have e : M.κ (T.ρ (Φ.i v)) * g = b * (M.κ (T.ρ (Φ.i v)) * dx K _ (M.κ (s v) * f) / (M.κ (s v) * f)) := by
      rw [mul_div_assoc, dlog_const_mul (hn v), hg]; ring
    rw [e]
    exact ⟨mul_mem hv a3, by rw [(Φ.rs v).mul _ hv _ a3, a4, a2]⟩
  have hbv : ∀ v ξ, rd π T (Φ.i v) ξ = Φ.dw δ → b ∈ Φ.R v := fun v ξ e => mem_R_of_mem_B_rd Φ hN (ξ := ξ) (e ▸ hb)
  obtain ⟨-, main⟩ := ((r2 (Φ.dw δ)).2.2 (Algebra.trace _ _ g)
    fun j => ∑ v with Φ.i v = j, Algebra.trace (RatFunc k) _ (Φ.r v (M.κ (T.ρ j) * g))).2 (by
      intro j ξ e
      have := ((h2 K k O π hπ M T.I T.c T.ρ Φ hρ j).2.2.2 (M.κ (T.ρ j) * g) (by
        rintro v rfl
        exact (key v (hbv v ξ e)).1)).2
      rwa [← algebraMap_ratFunc_C_eq_const₂, ← Algebra.smul_def, map_smul, smul_eq_mul, Algebra.smul_def, algebraMap_ratFunc_C_eq_const₂] at this)
  have fin : (Function.support fun P : M.FunctionFieldPlace => ord P f).Finite := ord_finite f
  set A := fin.toFinset.filter fun P => In O π T (Φ.dw δ) (CoordinatisedFunctionField.xp P) with hA
  set E := (finite_dw_fibre Φ hN (Φ.dw δ)).toFinset with hE'
  have mE : ∀ ε, ε ∈ E ↔ Φ.dw ε = Φ.dw δ := fun ε => by simp [hE']
  rw [finsum_mem_eq_sum_of_fiber_sums CoordinatisedFunctionField.xp _ (fun P => CoordinatisedFunctionField.ev P b * (ord P f : K)) A _ (fun P hP => (Finset.mem_filter.1 hP).2),
    finsum_mem_eq_sum_of_fiber_sums Φ.en _ (fun ε => Φ.ch ε b * (ord ε.2 (Φ.r ε.1 (M.κ (s ε.1) * f)) : k)) E _ (fun ε hε => (mE ε).1 hε)] at main
  · rw [finsum_cond_eq_sum_filter _ _ A, finsum_cond_eq_sum_filter _ _ E (fun ε h _ => (mE ε).2 h.1)]
    · apply Int.cast_injective (α := k)
      have hO : ∀ P ∈ A, CoordinatisedFunctionField.ev P b ∈ O := fun P hP => (c1 _ b hb).1 P (Finset.mem_filter.1 hP).2
      rw [hπ.sum _ _ fun P hP => mul_mem (hO P hP) (intCast_mem O _)] at main
      rw [Finset.sum_filter (s := A), Finset.sum_filter (s := E)]
      push_cast
      refine Eq.trans (Finset.sum_congr rfl fun P hP => ?_) (main.trans (Finset.sum_congr rfl fun ε hε => ?_))
      · rw [hπ.mul _ (hO P hP) _ (intCast_mem O _), hπ.int]
        obtain ⟨ε, e1, e2⟩ := c2 P _ _ (Finset.mem_filter.1 hP).2
        have e3 : Φ.dw ε = Φ.dw δ := dw_eq_rd_of_en_eq Φ e1
        rw [e2.2 b (e3 ▸ hb), hsep ε e3]
        by_cases h : Φ.SpecializesToDirection P δ
        · rw [if_pos h, if_pos (e2.edge_of₂ ru h), one_mul]
        · rw [if_neg h, if_neg fun h' => h (e2.ed h'), zero_mul]
      · rw [hsep ε ((mE ε).1 hε)]
        split_ifs <;> simp
    · intro P h h0
      exact Finset.mem_filter.2 ⟨fin.mem_toFinset.2 h0, h.1⟩
  · rintro ⟨j, ξ⟩ e
    have e1 : @Finset.filter _ (fun ε => Φ.en ε = (j, ξ)) (fun _ => Classical.propDecidable _) E = (Finset.univ.filter fun v => Φ.i v = j).sigma
        fun v => (finite_places_over_point (M := Φ.F v) ξ).toFinset := by
      ext ε
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq, mE]
      exact ⟨fun h => Prod.mk.inj h.2, fun h => ⟨(dw_eq_rd_of_en_eq Φ (Prod.ext h.1 h.2)).trans e, Prod.ext h.1 h.2⟩⟩
    rw [e1, Finset.sum_sigma, rs_finset_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain rfl := (Finset.mem_filter.1 hv).2
    rw [(((hN k (Φ.F v)).2 ξ).2.2 _).2.2, finsum_cond_eq_sum_filter _ _ (finite_places_over_point (M := Φ.F v) ξ).toFinset
      (fun P h _ => by simpa using h), @Finset.filter_true_of_mem _ _ (_) _ (fun P h => by simpa using h)]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hP' : CoordinatisedFunctionField.xp P = ξ := by simpa using hP
    rw [(key v (hbv v ξ e)).2, res_mul_dlog_eq_ev_mul_ord P ((c1 _ b hb).2 ⟨v, P⟩ (by subst hP'; exact e)) (hr v)]
    rfl
  · intro x hx
    rw [(((hN K M).2 x).2.2 _).2.2, finsum_cond_eq_sum_filter _ _ A]
    · refine Finset.sum_congr rfl fun P hP => res_mul_dlog_eq_ev_mul_ord P (hb.1 P ?_) hf
      simp only [Finset.mem_filter] at hP
      exact hP.2 ▸ hx
    · rintro P rfl h0
      rw [res_mul_dlog_eq_ev_mul_ord P (hb.1 P hx) hf] at h0
      exact Finset.mem_filter.2 ⟨fin.mem_toFinset.2 fun e => h0 (by simp [e]), hx⟩
end ProPGrothendieck.NodalCurveReduction
