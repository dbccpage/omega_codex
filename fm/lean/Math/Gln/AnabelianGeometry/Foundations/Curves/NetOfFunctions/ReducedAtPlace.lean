import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.TangentSeparation
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.SeparatingPlaces

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem const_eq_of_valuation_sub_lt_one₆ {V : HPlace k F} {f : F} {α β : k} (h1 : V.1.valuation (f - algebraMap k F α) < 1)
    (h2 : V.1.valuation (f - algebraMap k F β) < 1) : α = β := by
  have : algebraMap k F (α - β) = (f - algebraMap k F β) - (f - algebraMap k F α) := by
    rw [map_sub]; ring
  have h := eq_zero_of_valuation_const_lt_one (V := V) (c := α - β) (by
    rw [this]; exact lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt h2 h1))
  exact sub_eq_zero.1 h

theorem valuation_le_one_of_pole_part_eq_zero [IsAlgClosed k] (hF : IsFunField k F) {f : F} {A B : HDiv k F}
    (hf : IsDivOf k F f (A - B)) (hA : 0 ≤ A) {V : HPlace k F} (hV : B V = 0) :
    V.1.valuation f ≤ 1 := by
  obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF V
  rw [hf V t ht, Finsupp.sub_apply, hV, sub_zero, ← zpow_zero (V.1.valuation t)]
  exact (valuation_unif_zpow_le_iff₂ ht).2 (by simpa using Finsupp.le_def.1 hA V)

theorem valuation_eq_inv_uniformizer_of_simple_pole {f : F} {A B : HDiv k F} (hf : IsDivOf k F f (A - B))
    (hAB : ∀ V, A V = 0 ∨ B V = 0) {V : HPlace k F} {t : F} (ht : IsUnif V t) (hV : B V = 1) :
    V.1.valuation f = V.1.valuation t ^ (-1 : ℤ) := by
  rw [hf V t ht, Finsupp.sub_apply, hV]
  rcases hAB V with h | h
  · rw [h]; norm_num
  · rw [hV] at h; exact absurd h one_ne_zero


theorem nonreducedTangentsFinite_of_generatorsSeparatePlaces (hSep : GeneratorsSeparatePlaces k F) (p : ℕ) : NonreducedTangentsFinite k F p := by
  intro y g Z B0 W δ H G hy1 hdd hgen
  obtain ⟨hFF, hk, hch, hp, -, hy, hZ, hZB, hB0, -⟩ := H
  obtain ⟨hW, -, hBW, -, ⟨Zg, hg, hZg, hZgW⟩, -, -⟩ := G
  have hDI : PadicSections.Z.DerivIntegralOfIntegralOn k F := PadicSections.Y.derivIntegralOfIntegral_holds p k F hp hFF
  obtain ⟨-, hunif, hdiv, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hFF
  set F0 := B0 + W with hF0
  have hB0n : ∀ V, 0 ≤ B0 V := fun V => by simpa using Finsupp.le_def.1 hB0.1 V
  have hWn : ∀ V, 0 ≤ W V := fun V => by simpa using Finsupp.le_def.1 hW.1 V
  have hF0V : ∀ V, F0 V = B0 V + W V := fun V => by simp [hF0]
  have hF0z : ∀ V, F0 V = 0 → B0 V = 0 ∧ W V = 0 := fun V h => by
    have := hB0n V; have := hWn V; have := hF0V V; omega
  have hyR : ∀ V : HPlace k F, F0 V = 0 → V.1.valuation y ≤ 1 ∧ V.1.valuation g ≤ 1 := fun V h =>
    ⟨valuation_le_one_of_pole_part_eq_zero hFF hy hZ (hF0z V h).1, valuation_le_one_of_pole_part_eq_zero hFF hg hZg (hF0z V h).2⟩
  have hBp : ∀ (V : HPlace k F) (t : F), IsUnif V t → F0 V ≠ 0 → F0 V = 1 ∧
      ((V.1.valuation y = V.1.valuation t ^ (-1 : ℤ) ∧ V.1.valuation g ≤ 1) ∨
       (V.1.valuation g = V.1.valuation t ^ (-1 : ℤ) ∧ V.1.valuation y ≤ 1)) := by
    intro V t ht h0
    have h1 := hB0.2 V; have h2 := hW.2 V; have h3 := hB0n V; have h4 := hWn V
    have h5 := hF0V V
    rcases hBW V with hb | hw
    · have hw1 : W V = 1 := by omega
      exact ⟨by omega, Or.inr ⟨valuation_eq_inv_uniformizer_of_simple_pole hg hZgW ht hw1, valuation_le_one_of_pole_part_eq_zero hFF hy hZ hb⟩⟩
    · have hb1 : B0 V = 1 := by omega
      exact ⟨by omega, Or.inl ⟨valuation_eq_inv_uniformizer_of_simple_pole hy hZB ht hb1, valuation_le_one_of_pole_part_eq_zero hFF hg hZg hw⟩⟩
  have hDy : KaehlerDifferential.D k F y ≠ 0 := by
    intro h0
    have := δ.liftKaehlerDifferential_comp_D y
    rw [h0, map_zero, hy1] at this
    exact one_ne_zero this.symm
  have hu0 : δ g ≠ 0 := by intro h0; apply hdd; rw [h0, map_zero]
  set vf := g - y * δ g with hvf
  have fF0 : {V : HPlace k F | F0 V ≠ 0}.Finite :=
    F0.support.finite_toSet.subset fun V h => Finsupp.mem_support_iff.2 h
  have fram := PadicSections.V.finite_not_isUnif_sub_const PadicSections.V.CBaseT_base hFF hDy
  have fup := PadicSections.V.finite_places_not_regular hunif hdiv (δ g)
  have fdd := PadicSections.V.finite_places_valuation_ne_one hunif hdiv hdd
  have fu := PadicSections.V.finite_places_valuation_ne_one hunif hdiv hu0
  have fsep := hSep hFF hk (δ g) vf hgen
  have hval : ∀ V : HPlace k F, ∃ c e : k, F0 V = 0 →
      V.1.valuation (y - algebraMap k F c) < 1 ∧ V.1.valuation (g - algebraMap k F e) < 1 := by
    intro V
    by_cases h : F0 V = 0
    · obtain ⟨c, hc⟩ := exists_valuation_sub_const_lt_one V (PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hFF V) y (hyR V h).1
      obtain ⟨e, he⟩ := exists_valuation_sub_const_lt_one V (PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hFF V) g (hyR V h).2
      exact ⟨c, e, fun _ => ⟨hc, he⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose cV eV hcV using hval
  set E0 := {V : HPlace k F | F0 V = 0 ∧
    ¬ ((∃ c' : k, IsUnif V (y - algebraMap k F c')) ∧ V.1.valuation (δ g) ≤ 1)} with hE0
  have fE0 : E0.Finite := (fram.union fup).subset fun V hV => by
    by_cases h1 : ∃ c' : k, IsUnif V (y - algebraMap k F c')
    · right; intro hin; exact hV.2 ⟨h1, (V.1.valuation_le_one_iff _).2 hin⟩
    · left; exact h1
  have hφ : ∀ V, algebraMap k F (eV V) - algebraMap k F (cV V) * δ g - vf ≠ 0 := by
    intro V h0
    have h1 : δ (algebraMap k F (eV V) - algebraMap k F (cV V) * δ g - vf) =
        (y - algebraMap k F (cV V)) * δ (δ g) := by
      simp only [hvf, map_sub, Derivation.leibniz, Derivation.map_algebraMap, hy1, smul_eq_mul]; ring
    rw [h0, map_zero] at h1
    rcases mul_eq_zero.1 h1.symm with h | h
    · have := congrArg δ h
      rw [map_sub, hy1, Derivation.map_algebraMap, sub_zero, map_zero] at this
      exact one_ne_zero this
    · exact hdd h
  have f6 : (⋃ V ∈ E0, {x : HPlace k F | x.1.valuation
      (algebraMap k F (eV V) - algebraMap k F (cV V) * δ g - vf) ≠ 1}).Finite :=
    fE0.biUnion fun V _ => PadicSections.V.finite_places_valuation_ne_one hunif hdiv (hφ V)
  refine ((((((fF0.union fram).union fup).union fdd).union fu).union fsep).union f6).subset ?_
  rintro x ⟨s, hs, hns⟩
  by_contra hx
  simp only [Set.mem_union, not_or] at hx
  obtain ⟨⟨⟨⟨⟨⟨hx0, hxr⟩, hxu⟩, hxd⟩, hxu1⟩, hxs⟩, hx6⟩ := hx
  have hx0' : F0 x = 0 := not_not.1 hx0
  obtain ⟨c, hc⟩ := not_not.1 hxr
  have hxu' : δ g ∈ x.1 := not_not.1 hxu
  have hxd' : x.1.valuation (δ (δ g)) = 1 := not_not.1 hxd
  have hxu1' : x.1.valuation (δ g) = 1 := not_not.1 hxu1
  apply hns
  obtain ⟨a, ha⟩ := exists_valuation_sub_const_lt_one x (PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hFF x) (δ g) ((x.1.valuation_le_one_iff _).2 hxu')
  obtain ⟨e, he⟩ := exists_valuation_sub_const_lt_one x (PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hFF x) g (hyR x hx0').2
  have hvx : x.1.valuation (vf - algebraMap k F (e - c * a)) < 1 := by
    have e2 : vf - algebraMap k F (e - c * a) = (g - algebraMap k F e) - (y - algebraMap k F c) * δ g -
        algebraMap k F c * (δ g - algebraMap k F a) := by rw [hvf]; simp only [map_sub, map_mul]; ring
    rw [e2]
    refine lt_of_le_of_lt (x.1.valuation.map_sub _ _) (max_lt ?_ (valuation_algebraMap_mul_lt_one _ ha))
    refine lt_of_le_of_lt (x.1.valuation.map_sub _ _) (max_lt he ?_)
    rw [map_mul, hxu1', mul_one]; exact hc.1
  refine tangent_member_local_analysis hFF hDI δ hy1 hyR hBp x hx0' hc ha he hxd' hxu1' ?_ ?_ s hs
  · intro V hVx hV
    exact hxs ⟨V, hVx, a, e - c * a, ha, hvx, hV.1, hV.2⟩
  · intro V hVx hV0 hng c' e' hc' he' hlt
    have h1 := const_eq_of_valuation_sub_lt_one₆ hc' (hcV V hV0).1
    have h2 := const_eq_of_valuation_sub_lt_one₆ he' (hcV V hV0).2
    subst h1; subst h2
    exact hx6 (Set.mem_biUnion (show V ∈ E0 from ⟨hV0, hng⟩) (ne_of_lt hlt))

theorem nonreducedTangentsFinite_holds (k F : Type) [Field k] [Field F] [Algebra k F] (p : ℕ) : NonreducedTangentsFinite k F p :=
  nonreducedTangentsFinite_of_generatorsSeparatePlaces (generatorsSeparatePlaces_holds k F) p

end G
end PadicSections
