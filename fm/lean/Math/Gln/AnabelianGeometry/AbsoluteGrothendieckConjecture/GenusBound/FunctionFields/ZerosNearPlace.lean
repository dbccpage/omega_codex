import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NearbyPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FunctionFields.ZerosNearPlace.ValueLimit

namespace AbsoluteGrothendieck.W83.GenusFunctionFields
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter Topology

theorem ne_main (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M]
    [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] :
    NearbyHyperplanePoints k M := by
  classical
  intro E _ _ _ _ _ n g θ J φ0 η s 𝒰 hθ ⟨j1, hj1, hg1⟩ hJ hnew hs hη
  by_cases hall : ∀ j ∈ Jᶜ, g j = 0
  · refine ⟨fun _ => φ0, Eventually.of_forall fun N => ?_, fun a => tendsto_const_nhds⟩
    show ∑ j, θ j * φ0 (s N j • g j) = 0
    rw [← Finset.sum_add_sum_compl J]
    have e1 : ∑ j ∈ J, θ j * φ0 (s N j • g j) = ∑ j ∈ J, θ j * φ0 (g j) :=
      Finset.sum_congr rfl fun j hj => by rw [((hs N).2 j).1 hj, one_smul]
    have e2 : ∑ j ∈ Jᶜ, θ j * φ0 (s N j • g j) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hall j hj, smul_zero, map_zero, mul_zero]
    rw [e1, e2, hJ, add_zero]
  push Not at hall
  obtain ⟨l, hl, hgl⟩ := hall
  have hl' : l ∉ J := Finset.mem_compl.mp hl
  have hc1 : ∑ j ∈ Jᶜ, θ j * φ0 (g j) ≠ 0 := fun h => hgl (hnew h l hl)
  obtain ⟨M', _, _, _, _, _, ι, hι⟩ := FunctionFieldLemmas.constantClassDimensionBound_holds₃ k M E
  obtain ⟨P, hP, -⟩ := (w63_Pts k M E M' ι hι).1 φ0
  have hlin := hθ.linearIndependent
  let g0 : Fin n → M := fun j => if j ∈ J then g j else 0
  let g1 : Fin n → M := fun j => if j ∈ J then 0 else g j
  obtain ⟨F0, hF0⟩ : ∃ F0, F0 = ∑ j, algebraMap E M' (θ j) * ι (g0 j) := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ F1, F1 = ∑ j, algebraMap E M' (θ j) * ι (g1 j) := ⟨_, rfl⟩
  have h0 : F0 ≠ 0 := fun h => hg1 (by simpa [g0, hj1] using pt_indep hι n θ g0 hlin (hF0 ▸ h) j1)
  have h1 : F1 ≠ 0 := fun h => hgl (by simpa [g1, hl'] using pt_indep hι n θ g1 hlin (hF1 ▸ h) l)
  have hs0 : ∑ j, θ j * φ0 (g0 j) = 0 := by
    rw [← Finset.sum_add_sum_compl J]
    have e1 : ∑ j ∈ J, θ j * φ0 (g0 j) = ∑ j ∈ J, θ j * φ0 (g j) :=
      Finset.sum_congr rfl fun j hj => by simp [g0, hj]
    have e2 : ∑ j ∈ Jᶜ, θ j * φ0 (g0 j) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [g0, Finset.mem_compl.mp hj]
    rw [e1, e2, hJ, add_zero]
  have hs1 : ∑ j, θ j * φ0 (g1 j) = ∑ j ∈ Jᶜ, θ j * φ0 (g j) := by
    rw [← Finset.sum_add_sum_compl J]
    have e : ∑ j ∈ J, θ j * φ0 (g1 j) = 0 := Finset.sum_eq_zero fun j hj => by simp [g1, hj]
    rw [e, zero_add]
    exact Finset.sum_congr rfl fun j hj => by simp [g1, Finset.mem_compl.mp hj]
  have hv0 : P.1.valuation F0 < 1 := by
    have := valuation_combination_sub_value_lt_one hP θ g0
    rwa [hs0, map_zero, sub_zero, ← hF0] at this
  have hv1 : P.1.valuation F1 = 1 :=
    valuation_eq_one_of_sub_const_lt_one P (c := ∑ j, θ j * φ0 (g1 j)) (by rw [hs1]; exact hc1) (by rw [hF1]; exact valuation_combination_sub_value_lt_one hP θ g1)
  have hv : P.1.valuation (-F0 / F1) < 1 := by
    rw [map_div₀, Valuation.map_neg, hv1, div_one]; exact hv0
  have hh0 : -F0 / F1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h0) h1
  have hh : Transcendental E (-F0 / F1) := fun ha => by
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one E _
      (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible ha.isIntegral))
    exact hv.ne (valuation_eq_one_of_sub_const_lt_one P (c := c) (fun h2 => hh0 (by rw [← hc, h2, map_zero])) (by rw [hc]; simp))
  obtain ⟨ψ, hψ, hψ'⟩ := exists_pole_only_at_place₂ P
  obtain ⟨G, hG, hG0, hG1, i, hG2⟩ := irreducibleRelationAtPole_holds E M' P _ ψ hv hh0 hψ
  obtain ⟨r, hr, hr'⟩ := FunctionFieldLemmas.exists_unbounded_roots_of_leadingCoeff_tendsto_zero G hG1 i hG2 (fun N => algebraMap k E (η N)) 𝒰
    (fun N => (map_ne_zero _).mpr (hs N).1) (tendsto_zero_iff_norm_tendsto_zero.mpr hη)
  have hex : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ q : (M →ₐ[k] E) × Place E M',
      q.1 ∈ HyperplanePointSet k (fun j => s N j • g j) θ ∧ IsVal ι q.2 q.1 ∧
        q.2.1.valuation (ψ - algebraMap E M' (r N)) < 1 :=
    hr.mono fun N hN => by
      obtain ⟨Q, a1, a2⟩ := placeOverPointOfRelation_holds E M' _ ψ G hh hG hG0 _ _ hN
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
      have e2 : Q.1.valuation (∑ j, algebraMap E M' (θ j) * ι (s N j • g j)) < Q.1.valuation F1 := by
        rw [e, map_mul, Valuation.map_neg]
        exact mul_lt_of_lt_one_right ((Valuation.pos_iff _).mpr h1) a1
      obtain ⟨φ, hφ⟩ := ((w63_Pts k M E M' ι hι).2 Q).1.mp fun V hV => by
        obtain ⟨j0, e3, -⟩ := FunctionFieldLemmas.valuation_combination_eq_largest_term hι hV (Fin.pos l) θ hlin g1
        have e4 := FunctionFieldLemmas.val_term_le hι hV θ hlin (fun j => s N j • g j) j0
        rw [hF1, e3] at e2
        refine absurd (e4.trans_lt e2) (not_lt.mpr (FunctionFieldLemmas.val_le_over hV ?_))
        by_cases hj : j0 ∈ J
        · simp [g1, hj]
        · rw [((hs N).2 j0).2 hj, Algebra.smul_def, map_mul,
            valuation_eq_one_of_sub_const_lt_one V (a := algebraMap k M (η N)) (hs N).1 (by simp), one_mul]
          simp [g1, hj]
      refine ⟨(φ, Q), ?_, hφ, a2⟩
      by_contra hne
      have e5 := valuation_eq_one_of_sub_const_lt_one Q hne (valuation_combination_sub_value_lt_one hφ θ fun j => s N j • g j)
      rw [e5, hF1] at e2
      exact absurd e2 (not_lt.mpr (valuation_le_one_of_sub_const_lt_one Q (valuation_combination_sub_value_lt_one hφ θ g1)))
  have : Nonempty ((M →ₐ[k] E) × Place E M') := ⟨hex.exists.choose_spec.choose⟩
  obtain ⟨q, hq⟩ := hex.choice
  refine ⟨fun N => (q N).1, hq.mono fun N h => h.1, fun a => ?_⟩
  have hd := ne_lim (fun N => (q N).2) 𝒰 P ψ hψ' r (hq.mono fun N h => h.2.2) hr'
    (ι a - algebraMap E M' (φ0 a)) (fun N => (q N).1 a - φ0 a) (hP a) (hq.mono fun N h => by
      have e : ι a - algebraMap E M' (φ0 a) - algebraMap E M' ((q N).1 a - φ0 a) =
          ι a - algebraMap E M' ((q N).1 a) := by rw [map_sub]; ring
      rw [e]; exact h.2.1 a)
  have := hd.add_const (φ0 a)
  simpa using this

end AbsoluteGrothendieck.W83.GenusFunctionFields
