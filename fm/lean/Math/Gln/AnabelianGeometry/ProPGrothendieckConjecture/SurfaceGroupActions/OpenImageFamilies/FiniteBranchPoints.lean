import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ConstantReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Pointwise Matrix Classical
section
variable {F E : Type} [Field F] [Field E] {e : F →+* E} {U : ValuationSubring F} {V : ValuationSubring E}
theorem valuation_map_lt_one_iff_of_mem_iff₂ (h : ∀ z, e z ∈ V ↔ z ∈ U) (z : F) : V.valuation (e z) < 1 ↔ U.valuation z < 1 := by
  rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, h, map_eq_zero]
theorem valuation_map_eq_one_iff (h : ∀ z, e z ∈ V ↔ z ∈ U) (z : F) : V.valuation (e z) = 1 ↔ U.valuation z = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff, ← not_lt (a := V.valuation _), ← not_lt (a := U.valuation _), valuation_map_lt_one_iff_of_mem_iff₂ h,
    V.valuation_le_one_iff, U.valuation_le_one_iff, h]
theorem exists_residueField_hom_of_mem_iff {k L : Type} [Field k] [Field L] {π : F → k} {r : E → L} (hπ : IsResidueMap₂ U π) (hr : IsResidueMap₂ V r) (h : ∀ z, e z ∈ V ↔ z ∈ U) :
    ∃ ψ : k →+* L, ∀ a ∈ U, ψ (π a) = r (e a) := by
  let g : U →+* L := hr.hom.comp ((e.comp U.subtype).codRestrict V fun a => (h a).2 a.2)
  have hk : RingHom.ker hπ.hom ≤ RingHom.ker g := fun a ha =>
    (hr.ker _ ((h a).2 a.2)).2 ((valuation_map_lt_one_iff_of_mem_iff₂ h a).2 ((hπ.ker a a.2).1 ha))
  exact ⟨hπ.hom.liftOfSurjective hπ.hom_surjective ⟨g, hk⟩, fun a ha =>
    RingHom.liftOfRightInverse_comp_apply hπ.hom _ _ ⟨g, hk⟩ ⟨a, ha⟩⟩
end
theorem gs_map_iff {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] {e : F →+* E} {U : ValuationSubring F} {V : ValuationSubring E}
    (h : ∀ z, e z ∈ V ↔ z ∈ U) (hc : ∀ a, e (algebraMap k F a) = algebraMap k E a) (O : ValuationSubring k) (x : F) : LiesOverGaussPoint O (e x) V ↔ LiesOverGaussPoint O x U := by
  simp only [LiesOverGaussPoint, ← hc, ← map_sub, h, valuation_map_eq_one_iff h]
theorem ga_zero_one_iff_gs {k : Type} [Field k] (O : ValuationSubring k) (M : CoordinatisedFunctionField k) (R : ValuationSubring M.F) : NodalCurveReduction.IsGaussValuation₂ O M 0 1 R ↔ LiesOverGaussPoint O M.x R := by
  simp [NodalCurveReduction.IsGaussValuation₂, LiesOverGaussPoint]
section
variable {Q L : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [Field L] {af : Q →* RingAut L}
theorem exists_openNormalSubgroup_fixes [TotallyDisconnectedSpace Q] (hO : ∀ z, IsOpen {f : Q | af f z = z}) (z : L) : ∃ N : OpenNormalSubgroup Q, ∀ d ∈ N, af d z = z := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hO z) (by simp)
  exact ⟨N, fun d hd => hN hd⟩
theorem exists_fixed_lift_of_fixed_residue (hO : ∀ z, IsOpen {f : Q | af f z = z}) {L₀ : Type} [Field L₀] [CharZero L₀] {R : ValuationSubring L} {r : L → L₀} (hr : IsResidueMap₂ R r) (V : Subgroup Q)
    (z : L) (h : ∀ d ∈ V, af d z ∈ R ∧ r (af d z) = r z) : ∃ w ∈ R, r w = r z ∧ ∀ d ∈ V, af d w = w := by
  have hf : ((fun d => af d z) '' V).Finite := (isLocallyConstant_orbit_map₂ hO z).range_finite.subset (Set.image_subset_range _ _)
  have hs : ∀ w ∈ hf.toFinset, w ∈ R ∧ r w = r z := fun w hw => by
    obtain ⟨d, hd, rfl⟩ := hf.mem_toFinset.1 hw
    exact h d hd
  have hn : r (hf.toFinset.card : L) ≠ 0 := by
    rw [hr.nat, Nat.cast_ne_zero]
    exact (Finset.card_pos.2 ⟨_, hf.mem_toFinset.2 ⟨1, V.one_mem, rfl⟩⟩).ne'
  have h1 := hr.div (sum_mem fun w hw => (hs w hw).1) (natCast_mem R _) hn
  refine ⟨_, h1.1, ?_, fun d hd => ?_⟩
  · rw [h1.2, hr.sum _ (fun w => w) fun w hw => (hs w hw).1, Finset.sum_congr rfl fun w hw => (hs w hw).2, Finset.sum_const, nsmul_eq_mul,
      ← hr.nat, mul_div_cancel_left₀ _ hn]
  · rw [map_div₀, map_natCast, map_sum]
    congr 1
    refine Finset.sum_equiv (af d).toEquiv (fun w => ?_) fun _ _ => rfl
    simp only [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨d * c, V.mul_mem hd hc, by simp⟩
    · rintro ⟨c, hc, e⟩
      refine ⟨d⁻¹ * c, V.mul_mem (V.inv_mem hd) hc, (af d).injective ?_⟩
      have : af d (af (d⁻¹ * c) z) = af c z := by rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
      exact this.trans e
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra k L]
theorem exists_place_below (O : Place k L) (F : CoordinatisedFunctionField k) (j : F.F →ₐ[k] L) (h : j F.x ∉ O.1 ∨ ∃ a, O.1.valuation (j F.x - algebraMap k L a) < 1) :
    ∃ P : F.FunctionFieldPlace, ∀ z, (j : F.F →+* L) z ∈ O.1 ↔ z ∈ P.1 := by
  refine ⟨⟨O.1.comap j, fun c => by simpa using O.2.1 c, fun e => ?_⟩, fun _ => Iff.rfl⟩
  have h1 : ∀ z, j z ∈ O.1 := fun z => (e.ge (ValuationSubring.mem_top z) : z ∈ O.1.comap (j : F.F →+* L))
  rcases h with h | ⟨a, h⟩
  · exact h (h1 _)
  · rw [← j.commutes, ← map_sub, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, ← map_inv₀] at h
    exact h.elim (NodalCurveReduction.x_sub_const_ne_zero a) (· (h1 _))
omit [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] in
theorem eq_one_of_fixes_place_of_uniformizer {x : L} {B : Finset k} (hl : ∀ w, ∃ (F : CoordinatisedFunctionField k) (j : F.F →ₐ[k] L) (f : F.F), j f = w ∧ j F.x = x ∧ F.IsEtaleOutside B) (O : Place k L) (a : k) (ha : a ∉ B)
    (h : O.1.valuation (x - algebraMap k L a) < 1) (τ : RingAut L) (hc : ∀ c, τ (algebraMap k L c) = algebraMap k L c) (hx : τ x = x)
    (hτ : ∀ z ∈ O.1, τ z ∈ O.1) : τ = 1 := by
  set t := x - algebraMap k L a with ht
  have key : ∀ w, t ≠ 0 ∧ (w ∈ O.1 → ∃ c, (w - algebraMap k L c) / t ∈ O.1) ∧ (w ≠ 0 → ∃ n : ℕ, w / t ^ n ∉ O.1) := fun w => by
    obtain ⟨F, j, f, rfl, rfl, hE⟩ := hl w
    obtain ⟨P, hP⟩ := exists_place_below O F j (.inr ⟨a, h⟩)
    have hP' : ∀ z, j z ∈ O.1 ↔ z ∈ P.1 := hP
    have e : t = j (F.x - F.κ a) := by rw [map_sub, j.commutes]
    have h1 := (NodalCurveReduction.valuation_sub_const_lt_one_iff_ev P _ _).1 ((valuation_map_lt_one_iff_of_mem_iff₂ hP _).1 (e ▸ h))
    have h2 : FunctionFieldAdelesRiemannRoch.ord P (F.x - F.κ a) = 1 := by
      rw [← NodalCurveReduction.e_some ((NodalCurveReduction.xp_eq_some_iff_mem_and_ev_eq P a).2 h1)]
      exact hE P ⟨h1.1, h1.2 ▸ ha⟩
    have h0 := NodalCurveReduction.x_sub_const_ne_zero (M := F) a
    rw [e]
    refine ⟨(map_ne_zero j).2 h0, fun hw => ⟨CoordinatisedFunctionField.ev P f, ?_⟩, fun hw => ⟨(FunctionFieldAdelesRiemannRoch.ord P f).toNat + 1, ?_⟩⟩
    · rw [← j.commutes, ← map_sub, ← map_div₀, hP']
      by_cases h3 : f - F.κ (CoordinatisedFunctionField.ev P f) = 0
      · rw [h3, zero_div]; exact zero_mem _
      · have h4 := ((NodalCurveReduction.valuation_lt_one_iff_ord_pos₂ P _).1 (NodalCurveReduction.valuation_sub_ev_lt_one P ((hP' f).1 hw))).resolve_left h3
        refine (NodalCurveReduction.mem_place_iff_ord_nonneg₂ P _).2 (.inr ?_)
        rw [FunctionFieldAdelesRiemannRoch.ord_div P h3 h0, h2]; omega
    · have h3 : f ≠ 0 := (map_ne_zero j).1 hw
      rw [← map_pow, ← map_div₀, hP', NodalCurveReduction.mem_place_iff_ord_nonneg₂, FunctionFieldAdelesRiemannRoch.ord_div P h3 (pow_ne_zero _ h0), FunctionFieldAdelesRiemannRoch.ord_pow, h2]
      rintro (h4 | h4)
      · exact div_ne_zero h3 (pow_ne_zero _ h0) h4
      · omega
  have h0 := (key 0).1
  have hτt : τ t = t := by rw [ht, map_sub, hx, hc]
  have ind : ∀ n : ℕ, ∀ z ∈ O.1, (τ z - z) / t ^ n ∈ O.1 := fun n => by
    induction n with
    | zero => exact fun z hz => by simpa using sub_mem (hτ z hz) hz
    | succ n ih =>
      intro z hz
      obtain ⟨c, h1⟩ := (key z).2.1 hz
      have h2 := ih _ h1
      rw [map_div₀, map_sub, hc, hτt] at h2
      convert h2 using 1
      field_simp
      ring
  have h3 : ∀ z ∈ O.1, τ z = z := fun z hz => by
    by_contra h4
    obtain ⟨n, h5⟩ := (key _).2.2 (sub_ne_zero.2 h4)
    exact h5 (ind n z hz)
  ext z
  rcases O.1.mem_or_inv_mem z with hz | hz
  · exact h3 z hz
  · simpa using h3 _ hz
theorem finite_branch_points_up_to_action (hL : ProfiniteSurfaceGroupLocal.Lin k af) (hi : Function.Injective af) {B : Finset k} (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] L) (hM : ∀ z, (∀ d, af d z = z) ↔ ∃ f, i f = z)
    (hl : ∀ w, ∃ (F : CoordinatisedFunctionField k) (j : F.F →ₐ[k] L) (f : F.F), j f = w ∧ j F.x = i M.x ∧ F.IsEtaleOutside B) :
    ∃ S : Finset (Place k L), ∀ (O : Place k L) (d : Q), d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → ∃ O0 ∈ S, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f O0 O := by
  have h1 : ∀ O : Place k L, ∃ P : M.FunctionFieldPlace, ∀ z, (i : M.F →+* L) z ∈ O.1 ↔ z ∈ P.1 := fun O => by
    refine exists_place_below O M i (or_iff_not_imp_left.2 fun hx => ?_)
    obtain ⟨w, hw⟩ : ∃ w, w ∉ O.1 := not_forall.1 fun h => O.2.2 (top_unique fun w _ => h w)
    obtain ⟨F, j, f, rfl, e, -⟩ := hl w
    let P : F.FunctionFieldPlace := ⟨O.1.comap j, fun c => by simpa using O.2.1 c, fun e => hw (e.ge (ValuationSubring.mem_top f) : f ∈ O.1.comap (j : F.F →+* L))⟩
    rw [← e] at hx ⊢
    have h2 := (valuation_map_lt_one_iff_of_mem_iff₂ (e := (j : F.F →+* L)) (V := O.1) (U := P.1) (fun _ => Iff.rfl) _).2 (NodalCurveReduction.valuation_sub_ev_lt_one P (not_not.1 hx))
    exact ⟨_, by simpa using h2⟩
  choose ρ hρ using h1
  have hW : {P : M.FunctionFieldPlace | ¬ CoordinatisedFunctionField.LiesOutside P B ∧ ∃ O, ρ O = P}.Finite := by
    refine ((NodalCurveReduction.finite_places_over_point none).union (B.finite_toSet.biUnion fun b _ => NodalCurveReduction.finite_places_over_point (some b))).subset fun P hP => ?_
    by_cases hx : M.x ∈ P.1
    · exact .inr (Set.mem_biUnion (not_not.1 fun h => hP.1 ⟨hx, h⟩) ((NodalCurveReduction.xp_eq_some_iff_mem_and_ev_eq P _).2 ⟨hx, rfl⟩))
    · exact .inl ((NodalCurveReduction.xp_eq_none_iff_x_not_mem P).2 hx)
  have := hW.to_subtype
  choose g hg using fun P : {P : M.FunctionFieldPlace | ¬ CoordinatisedFunctionField.LiesOutside P B ∧ ∃ O, ρ O = P} => P.2.2
  refine ⟨(Set.finite_range g).toFinset, fun O d hd hm => ?_⟩
  have h2 : ¬ CoordinatisedFunctionField.LiesOutside (ρ O) B := fun h => hd (hi ((eq_one_of_fixes_place_of_uniformizer hl O _ h.2 (by simpa using (valuation_map_lt_one_iff_of_mem_iff₂ (hρ O) _).2 (NodalCurveReduction.valuation_sub_ev_lt_one _ h.1)) (af d) (hL.1 d)
    ((hM _).2 ⟨_, rfl⟩ d) fun z => (hm z).1).trans (map_one af).symm))
  refine ⟨g ⟨_, h2, O, rfl⟩, (Set.Finite.mem_toFinset _).2 ⟨_, rfl⟩, ?_⟩
  let _ : Algebra M.F L := (i : M.F →+* L).toAlgebra
  have : IsGalois M.F L := ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser hL.2 fun z hz => (hM z).1 hz
  obtain ⟨γ, hγ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := M.F) (g ⟨_, h2, O, rfl⟩).1 O.1 (SetLike.ext fun z => (hρ _ z).trans (by rw [hg]; exact (hρ O z).symm))
  obtain ⟨f, -, e⟩ := exists_mem_closed_subgroup_eq_of_fixes hL.2 ⊤ isClosed_univ γ.toRingEquiv fun z hz => by
    obtain ⟨f, rfl⟩ := (hM z).1 fun d => hz d trivial
    exact γ.commutes f
  exact ⟨f, fun z => by rw [e]; exact (hγ z).symm⟩
end
end ProPGrothendieck.SurfaceActionWeightCriterion
