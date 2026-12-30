import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NearbyPoints

namespace AbsoluteGrothendieck.W82.N2
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {E : Type} [NontriviallyNormedField E] [CharZero E] [IsAlgClosed E] [Algebra k E]

theorem n2_zero {n : ℕ} (g0 g1 : Fin n → M) (θ : Fin n → E) (hθ : AlgebraicIndependent k θ) (h00 : g0 ≠ 0)
    (hd : ∀ j, g0 j = 0 ∨ g1 j = 0) (φ0 : M →ₐ[k] E) (hz : φ0 ∈ HyperplanePointSet k g0 θ) (ψ : M) (η : ℕ → k) (𝒰 : Ultrafilter ℕ)
    (hη0 : ∀ N, η N ≠ 0) (hη : Tendsto (fun N => ‖algebraMap k E (η N)‖) 𝒰 (𝓝 0)) :
    ∃ φ : ℕ → (M →ₐ[k] E), (∀ᶠ N in (𝒰 : Filter ℕ), φ N ∈ HyperplanePointSet k (fun j => g0 j + η N • g1 j) θ) ∧
      Tendsto (fun N => φ N ψ) 𝒰 (𝓝 (φ0 ψ)) := by
  classical
  by_cases hc : ∑ j, θ j * φ0 (g1 j) = 0
  · refine ⟨fun _ => φ0, Eventually.of_forall fun N => ?_, tendsto_const_nhds⟩
    have hz' : ∑ j, θ j * φ0 (g0 j) = 0 := hz
    change ∑ j, θ j * φ0 (g0 j + η N • g1 j) = 0
    simp only [map_add, map_smul, mul_add, Finset.sum_add_distrib, hz', mul_smul_comm, ← Finset.smul_sum, hc,
      smul_zero, add_zero]
  obtain ⟨j1, hg1⟩ := Function.ne_iff.mp h00
  obtain ⟨M', _, _, _, _, _, ι, hι⟩ := FunctionFieldLemmas.constantClassDimensionBound_holds₃ k M E
  obtain ⟨b', hb', -⟩ := (w63_Pts k M E M' ι hι).1 φ0
  have hlin := hθ.linearIndependent
  obtain ⟨F0, hF0⟩ : ∃ F0, F0 = ∑ j, algebraMap E M' (θ j) * ι (g0 j) := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ F1, F1 = ∑ j, algebraMap E M' (θ j) * ι (g1 j) := ⟨_, rfl⟩
  have h0 : F0 ≠ 0 := fun h => hg1 (pt_indep hι n θ g0 hlin (hF0 ▸ h) j1)
  have v1 : b'.1.valuation F1 = 1 := hF1 ▸ valuation_eq_one_of_sub_const_lt_one b' hc (valuation_combination_sub_value_lt_one hb' θ g1)
  have h1 : F1 ≠ 0 := fun h => by simp [h] at v1
  have hv : b'.1.valuation (-F0 / F1) < 1 := by
    have := valuation_combination_sub_value_lt_one hb' θ g0
    rw [show ∑ j, θ j * φ0 (g0 j) = 0 from hz, map_zero, sub_zero, ← hF0] at this
    rwa [map_div₀, Valuation.map_neg, v1, div_one]
  have hh0 : -F0 / F1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h0) h1
  have hh : Transcendental E (-F0 / F1) := fun ha => by
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one E _
      (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible ha.isIntegral))
    exact hv.ne (valuation_eq_one_of_sub_const_lt_one b' (c := c) (fun h2 => hh0 (by rw [← hc, h2, map_zero])) (by rw [hc]; simp))
  have key : ∀ (N : ℕ) (P : Place E M'), P.1.valuation (-F0 / F1 - algebraMap E M' (algebraMap k E (η N))) < 1 →
      ∃ φ : M →ₐ[k] E, φ ∈ HyperplanePointSet k (fun j => g0 j + η N • g1 j) θ ∧ IsVal ι P φ := fun N P a1 => by
    have e : ∑ j, algebraMap E M' (θ j) * ι (g0 j + η N • g1 j) =
        F1 * -(-F0 / F1 - algebraMap E M' (algebraMap k E (η N))) := by
      rw [mul_neg, mul_sub, mul_div_cancel₀ _ h1, hF0, hF1, Finset.sum_mul, neg_sub, sub_neg_eq_add,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_add, map_mul, hι.const]
      ring
    have e2 : P.1.valuation (∑ j, algebraMap E M' (θ j) * ι (g0 j + η N • g1 j)) < P.1.valuation F1 := by
      rw [e, map_mul, Valuation.map_neg]
      exact mul_lt_of_lt_one_right ((Valuation.pos_iff _).mpr h1) a1
    obtain ⟨φ, hφ⟩ := ((w63_Pts k M E M' ι hι).2 P).1.mp fun V hV => by
      obtain ⟨j0, e3, -⟩ := FunctionFieldLemmas.valuation_combination_eq_largest_term hι hV (Fin.pos j1) θ hlin g1
      have e4 := FunctionFieldLemmas.val_term_le hι hV θ hlin (fun j => g0 j + η N • g1 j) j0
      rw [hF1, e3] at e2
      refine absurd (e4.trans_lt e2) (not_lt.mpr (FunctionFieldLemmas.val_le_over hV ?_))
      rcases hd j0 with hj | hj
      · rw [hj, zero_add, Algebra.smul_def, map_mul, valuation_eq_one_of_sub_const_lt_one V (a := algebraMap k M (η N)) (hη0 N) (by simp), one_mul]
      · simp [hj]
    refine ⟨φ, ?_, hφ⟩
    by_contra hne
    have e5 := valuation_eq_one_of_sub_const_lt_one P hne (valuation_combination_sub_value_lt_one hφ θ fun j => g0 j + η N • g1 j)
    rw [e5, hF1] at e2
    exact absurd e2 (not_lt.mpr (valuation_le_one_of_sub_const_lt_one P (valuation_combination_sub_value_lt_one hφ θ g1)))
  obtain ⟨χ, c1, c2⟩ : ∃ χ : M', χ ∉ b'.1 ∧ (ι ψ - algebraMap E M' (φ0 ψ) = 0 ∨ χ = (ι ψ - algebraMap E M' (φ0 ψ))⁻¹) := by
    rcases (valuation_lt_one_iff_eq_zero_or_inv_notMem₅ _ _).mp (hb' ψ) with h | h
    · obtain ⟨χ, h2, -⟩ := exists_pole_only_at_place₂ b'
      exact ⟨χ, h2, Or.inl h⟩
    · exact ⟨_, h, Or.inr rfl⟩
  obtain ⟨G, hG, hG0, hG1, i, hG2⟩ := irreducibleRelationAtPole_holds E M' b' _ χ hv hh0 c1
  obtain ⟨r, hr, hr'⟩ := FunctionFieldLemmas.exists_unbounded_roots_of_leadingCoeff_tendsto_zero G hG1 i hG2 (fun N => algebraMap k E (η N)) 𝒰
    (fun N => (map_ne_zero _).mpr (hη0 N)) (tendsto_zero_iff_norm_tendsto_zero.mpr hη)
  have hex : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ φ : M →ₐ[k] E, φ ∈ HyperplanePointSet k (fun j => g0 j + η N • g1 j) θ ∧
      ‖φ ψ - φ0 ψ‖ ≤ ‖r N‖⁻¹ := (hr.and (hr' 0)).mono fun N hN => by
    obtain ⟨P, a1, a2⟩ := placeOverPointOfRelation_holds E M' _ χ G hh hG hG0 _ _ hN.1
    obtain ⟨φ, b1, b2⟩ := key N P a1
    refine ⟨φ, b1, ?_⟩
    have b3 : P.1.valuation (ι ψ - algebraMap E M' (φ0 ψ) - algebraMap E M' (φ ψ - φ0 ψ)) < 1 := by
      rw [map_sub (algebraMap E M'), sub_sub_sub_cancel_right]
      exact b2 ψ
    by_cases b4 : φ ψ - φ0 ψ = 0
    · rw [b4, norm_zero]
      positivity
    have b5 := valuation_eq_one_of_sub_const_lt_one P b4 b3
    rcases c2 with h | h
    · simp [h] at b5
    have b6 : φ ψ - φ0 ψ = (r N)⁻¹ := by
      by_contra hne
      have hr0 : r N ≠ 0 := norm_pos_iff.mp hN.2
      have b7 : ι ψ - algebraMap E M' (φ0 ψ) ≠ 0 := fun e => by simp [e] at b5
      generalize ι ψ - algebraMap E M' (φ0 ψ) = u at *
      have b8 : P.1.valuation (u - algebraMap E M' (r N)⁻¹) < 1 := by
        have b9 : algebraMap E M' (r N) ≠ 0 := (map_ne_zero _).mpr hr0
        rw [show u - algebraMap E M' (r N)⁻¹ = -(χ - algebraMap E M' (r N)) * u * algebraMap E M' (r N)⁻¹ by
          rw [h, map_inv₀]; field_simp; ring, map_mul, map_mul, b5, Valuation.map_neg,
          valuation_eq_one_of_sub_const_lt_one P (a := algebraMap E M' (r N)⁻¹) (inv_ne_zero hr0) (by simp), mul_one, mul_one]
        exact a2
      have e5 := Valuation.map_sub_lt _ b8 b3
      rw [sub_sub_sub_cancel_left, ← map_sub] at e5
      exact e5.ne (valuation_eq_one_of_sub_const_lt_one P (sub_ne_zero.mpr hne) (by simp))
    rw [b6, norm_inv]
  have : Nonempty (M →ₐ[k] E) := ⟨φ0⟩
  obtain ⟨φ, hφ⟩ := hex.choice
  refine ⟨φ, hφ.mono fun N h => h.1, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
    fun _ => norm_nonneg _) (hφ.mono fun N h => h.2) (tendsto_inv_atTop_zero.comp ?_))⟩
  exact tendsto_atTop.mpr fun B => (hr' B).mono fun _ h => h.le
end

end
end AbsoluteGrothendieck.W82.N2
