import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.PlaneRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFields.LargeRoots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFields.ValuationCombinations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFields.EmbeddingLimits

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch in
theorem exists_pole_only_at_place₂ {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] (b : Place k M) :
    ∃ ψ : M, ψ ∉ b.1 ∧ ∀ W : Place k M, W ≠ b → ψ ∈ W.1 := by
  obtain ⟨ψ, h1, h2⟩ := exists_function_pole_only_at_place b
  have hv : ∀ W : Place k M, ψ ≠ 0 → (ψ ∈ W.1 ↔ 0 ≤ ord W ψ) := fun W h0 => by
    obtain ⟨t, ht⟩ := exists_isUnif_thm W
    rw [← W.1.valuation_le_one_iff, ((w63_Ord k M).1 W t ψ ht h0).1]
    exact zpow_le_one_iff_right_of_lt_one₀ ((Valuation.pos_iff _).mpr ht.1) ht.2.1
  have h0 : ψ ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := exists_isUnif_thm b
    rw [ord, dif_neg] at h1
    · exact lt_irrefl _ h1
    · rintro ⟨n, t, ht, h3⟩
      rw [map_zero] at h3
      exact zpow_ne_zero n ((Valuation.ne_zero_iff _).mpr ht.1) h3.symm
  exact ⟨ψ, fun h => absurd ((hv b h0).mp h) (not_le.mpr h1), fun W hW => (hv W h0).mpr (h2 W hW)⟩

open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch in
theorem hyperplanePointsTendToPlace_of_functionField (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] : HyperplanePointsTendToPlace k M := by
  classical
  intro E _ _ _ _ n g θ J b η s 𝒰 hθ ⟨j1, hj1, hg1⟩ ⟨l, hl, hlt⟩ hs hη
  obtain ⟨M', _, _, _, _, _, ι, hι⟩ := FunctionFieldLemmas.constantClassDimensionBound_holds₃ k M E
  obtain ⟨b', hb', -⟩ := existsUnique_over_thm hι b
  have hlin := hθ.linearIndependent
  let g0 : Fin n → M := fun j => if j ∈ J then g j else 0
  let g1 : Fin n → M := fun j => if j ∈ J then 0 else g j
  have hpos : 0 < b.1.valuation (g l) := zero_le'.trans_lt (hlt j1 hj1)
  obtain ⟨F0, hF0⟩ : ∃ F0, F0 = ∑ j, algebraMap E M' (θ j) * ι (g0 j) := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ F1, F1 = ∑ j, algebraMap E M' (θ j) * ι (g1 j) := ⟨_, rfl⟩
  have h0 : F0 ≠ 0 := fun h => hg1 (by simpa [g0, hj1] using pt_indep hι n θ g0 hlin (hF0 ▸ h) j1)
  have h1 : F1 ≠ 0 := fun h => (Valuation.pos_iff _).mp hpos
    (by simpa [g1, hl] using pt_indep hι n θ g1 hlin (hF1 ▸ h) l)
  have hv : b'.1.valuation (-F0 / F1) < 1 := by
    rw [map_div₀, Valuation.map_neg, div_lt_one₀ ((Valuation.pos_iff _).mpr h1)]
    obtain ⟨j0, e, -⟩ := FunctionFieldLemmas.valuation_combination_eq_largest_term hι hb' (Fin.pos l) θ hlin g0
    have e2 := FunctionFieldLemmas.val_term_le hι hb' θ hlin g1 l
    rw [hF0, hF1, e]
    refine (FunctionFieldLemmas.val_lt_over hι hb' ?_).trans_le e2
    by_cases hj : j0 ∈ J
    · simpa [g0, g1, hj, hl] using hlt j0 hj
    · simpa [g0, g1, hj, hl] using hpos
  have hh0 : -F0 / F1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h0) h1
  have hh : Transcendental E (-F0 / F1) := fun ha => by
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one E _
      (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible ha.isIntegral))
    exact hv.ne (valuation_eq_one_of_sub_const_lt_one b' (c := c) (fun h2 => hh0 (by rw [← hc, h2, map_zero])) (by rw [hc]; simp))
  obtain ⟨ψ, hψ, hψ'⟩ := exists_pole_only_at_place₂ b
  obtain ⟨G, hG, hG0, hG1, i, hG2⟩ := irreducibleRelationAtPole_holds E M' b' _ (ι ψ) hv hh0 fun h => hψ ((FunctionFieldLemmas.map_mem_place_iff_of_over hb' ψ).mp h)
  obtain ⟨r, hr, hr'⟩ := FunctionFieldLemmas.exists_unbounded_roots_of_leadingCoeff_tendsto_zero G hG1 i hG2 (fun N => algebraMap k E (η N)) 𝒰
    (fun N => (map_ne_zero _).mpr (hs N).1) (tendsto_zero_iff_norm_tendsto_zero.mpr hη)
  have hex : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ φ : M →ₐ[k] E, φ ∈ HyperplanePointSet k (fun j => s N j • g j) θ ∧ φ ψ = r N :=
    hr.mono fun N hN => by
      obtain ⟨P, a1, a2⟩ := placeOverPointOfRelation_holds E M' _ (ι ψ) G hh hG hG0 _ _ hN
      have e : ∑ j, algebraMap E M' (θ j) * ι (s N j • g j) =
          F1 * -(-F0 / F1 - algebraMap E M' (algebraMap k E (η N))) := by
        rw [mul_neg, mul_sub, mul_div_cancel₀ _ h1, hF0, hF1, Finset.sum_mul, neg_sub, sub_neg_eq_add,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, map_mul, hι.const]
        by_cases hj : j ∈ J
        · simp [g0, g1, hj, ((hs N).2 j).1 hj]
        · simp [g0, g1, hj, ((hs N).2 j).2 hj]
          ring
      have e2 : P.1.valuation (∑ j, algebraMap E M' (θ j) * ι (s N j • g j)) < P.1.valuation F1 := by
        rw [e, map_mul, Valuation.map_neg]
        exact mul_lt_of_lt_one_right ((Valuation.pos_iff _).mpr h1) a1
      obtain ⟨φ, hφ⟩ := ((w63_Pts k M E M' ι hι).2 P).1.mp fun V hV => by
        obtain ⟨j0, e3, -⟩ := FunctionFieldLemmas.valuation_combination_eq_largest_term hι hV (Fin.pos l) θ hlin g1
        have e4 := FunctionFieldLemmas.val_term_le hι hV θ hlin (fun j => s N j • g j) j0
        rw [hF1, e3] at e2
        refine absurd (e4.trans_lt e2) (not_lt.mpr (FunctionFieldLemmas.val_le_over hV ?_))
        by_cases hj : j0 ∈ J
        · simp [g1, hj]
        · rw [((hs N).2 j0).2 hj, Algebra.smul_def, map_mul,
            valuation_eq_one_of_sub_const_lt_one V (a := algebraMap k M (η N)) (hs N).1 (by simp), one_mul]
          simp [g1, hj]
      refine ⟨φ, ?_, ?_⟩
      · by_contra hne
        have e5 := valuation_eq_one_of_sub_const_lt_one P hne (valuation_combination_sub_value_lt_one hφ θ fun j => s N j • g j)
        rw [e5, hF1] at e2
        exact absurd e2 (not_lt.mpr (valuation_le_one_of_sub_const_lt_one P (valuation_combination_sub_value_lt_one hφ θ g1)))
      · by_contra hne
        have e5 := Valuation.map_sub_lt _ a2 (hφ ψ)
        rw [sub_sub_sub_cancel_left, ← map_sub] at e5
        exact e5.ne (valuation_eq_one_of_sub_const_lt_one P (sub_ne_zero.mpr hne) (by simp))
  haveI : Nonempty (M →ₐ[k] E) := ⟨hex.exists.choose_spec.choose⟩
  obtain ⟨φ, hφ⟩ := hex.choice
  refine ⟨φ, hφ.mono fun N h => h.1, ?_⟩
  obtain ⟨O, hO⟩ := FunctionFieldLemmas.limitSetNonemptyStable_proof M E (fun N => (φ N : M →+* E)) 𝒰
  have hn : ψ ∉ O := fun h => by
    obtain ⟨B, hB⟩ := (hO ψ).1.mp h
    obtain ⟨N, a1, a2, a3⟩ := (hB.and ((hr' B).and hφ)).exists
    exact absurd (a3.2 ▸ a1 : ‖r N‖ ≤ B) (not_le.mpr a2)
  let Q : Place k M := ⟨O, fun c => (hO _).1.mpr ⟨‖algebraMap k E c‖, Eventually.of_forall fun N => by
    rw [RingHom.coe_coe, AlgHom.commutes]⟩, fun h => hn (h ▸ trivial)⟩
  have hQ : Q = b := by_contra fun h => hn (hψ' Q h)
  intro a
  rw [← hQ]
  exact (hO a).2

end
end AbsoluteGrothendieck.TowerFormsPoints.KY
