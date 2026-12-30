import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.Transport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.ActionFromComponents
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.DirectionPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Counting.FibrePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.Norm

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
theorem sum_ramificationIndex_fibre_eq_deg (hN : FunctionAndNormValues₂) (M : CoordinatisedFunctionField k) (x : Option k) : ∑ P ∈ fibreFinset M x, CoordinatisedFunctionField.e P = (M.deg : ℤ) := by
  rw [← finsum_F]; exact ((hN k M).2 x).2.1
theorem ramificationIndex_le_deg (hN : FunctionAndNormValues₂) {M : CoordinatisedFunctionField k} (P : M.FunctionFieldPlace) : CoordinatisedFunctionField.e P ≤ M.deg := by
  rw [← sum_ramificationIndex_fibre_eq_deg hN M (CoordinatisedFunctionField.xp P)]
  exact Finset.single_le_sum (f := fun Q : M.FunctionFieldPlace => CoordinatisedFunctionField.e Q) (fun Q _ => by have := one_le_ramificationIndex Q; omega) (mem_fibreFinset_iff.2 rfl)
theorem deg_dvd_four_of_ramificationIndex_le_two (hN : FunctionAndNormValues₂) (M : CoordinatisedFunctionField k) (h2 : ∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.e P ≤ 2) (h1 : M.IsEtaleOutside {0, 1}) : M.deg ∣ 4 := by
  have a := (cna_of_nrm hN k M).2 {none, some 0, some 1} fun P hP => h1 P (by
    cases e : CoordinatisedFunctionField.xp P with
    | none => simp [e] at hP
    | some a =>
      obtain ⟨b, c⟩ := (xp_eq_some_iff_mem_and_ev_eq P a).1 e
      exact ⟨b, by rw [c]; simpa [e] using hP⟩)
  have c : ∀ x, (M.deg : ℤ) ≤ 2 * (fibreFinset M x).card := fun x => by
    rw [← sum_ramificationIndex_fibre_eq_deg hN M x]
    refine (Finset.sum_le_sum fun P _ => h2 P).trans ?_
    simp [mul_comm]
  rw [ncard_preimage_eq_sum_card_fibreFinset, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_singleton] at a
  have c0 := c none
  have c1 := c (some 0)
  have c2 := c (some 1)
  have d := functionField_deg_pos M
  push_cast at a
  have : M.deg = 1 ∨ M.deg = 2 ∨ M.deg = 4 := by omega
  rcases this with e | e | e <;> rw [e] <;> decide
end
variable {K k : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field k] [CharZero k] [IsAlgClosed k]
  {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {B : Finset K} {M : CoordinatisedFunctionField K} (Φ : Fa O π M T.c T.ρ)
  (hN : FunctionAndNormValues₂) (hR : RegionValuesAndResidues) (hC : CharacterMultisetStatement) (hK : ReductionCountFormula) (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) (hE : CoordinatisedFunctionField.IsEtaleOutside M B)
include hC hK hπ hT hE
theorem finsum_ramificationIndex_specialising_eq (δ : Φ.GaussFamilyDirection) {x : Option K} (hx : In O π T (Φ.dw δ) x) : ∑ᶠ (P : M.FunctionFieldPlace) (_ : CoordinatisedFunctionField.xp P = x ∧ Φ.SpecializesToDirection P δ), CoordinatisedFunctionField.e P = CoordinatisedFunctionField.e δ.2 := by
  rw [((hC K k O π hπ T B M Φ hT hE).2.2 δ).2 x hx]
  have : ∀ ε : Φ.GaussFamilyDirection, (Φ.en ε = Φ.en δ ∧ Φ.AreEdgeDirections ε δ) = (ε = δ) := fun ε =>
    propext ⟨fun h => (hK K k O π hπ T B M Φ hT hE).1 _ _ h.1 h.2, fun h => h ▸ ⟨rfl, ed_refl Φ _⟩⟩
  simp only [this]
  exact finsum_cond_eq_left
include hR in
theorem ramificationIndex_eq_of_edge {δ ε : Φ.GaussFamilyDirection} (h : Φ.AreEdgeDirections δ ε) : CoordinatisedFunctionField.e δ.2 = CoordinatisedFunctionField.e ε.2 := by
  obtain ⟨x, hx⟩ := ((hR K k O π hπ T B hT).2 (Φ.dw δ)).1
  rw [← finsum_ramificationIndex_specialising_eq Φ hC hK hπ hT hE δ hx, ← finsum_ramificationIndex_specialising_eq Φ hC hK hπ hT hE ε (h.1 ▸ hx)]
  have : ∀ P, Φ.SpecializesToDirection P δ = Φ.SpecializesToDirection P ε := fun P => propext ⟨fun a => a.ed h, fun a => a.ed h.symm⟩
  simp only [this]
include hN hR in
theorem exists_place_ramificationIndex_eq (δ : Φ.GaussFamilyDirection) (h : ¬ IsAnnulusDirection π T (Φ.dw δ)) : ∃ P : M.FunctionFieldPlace, In O π T (Φ.dw δ) (CoordinatisedFunctionField.xp P) ∧ CoordinatisedFunctionField.e P = CoordinatisedFunctionField.e δ.2 := by
  obtain ⟨x, hx⟩ := ((hR K k O π hπ T B hT).2 (Φ.dw δ)).2.1 h
  obtain ⟨P, rfl, hP⟩ := exists_place_specialises_of_mem_region Φ hN hC hπ hT hE δ hx.2.1
  refine ⟨P, hx.2.1, ?_⟩
  rw [← finsum_ramificationIndex_specialising_eq Φ hC hK hπ hT hE δ hx.2.1]
  have : ∀ Q : M.FunctionFieldPlace, (CoordinatisedFunctionField.xp Q = CoordinatisedFunctionField.xp P ∧ Φ.SpecializesToDirection Q δ) = (Q = P) := fun Q =>
    propext ⟨fun h => ((hK K k O π hπ T B M Φ hT hE).2.1 δ P Q hx h.1 hP h.2).symm, fun h => by rw [h]; exact ⟨rfl, hP⟩⟩
  simp only [this]
  exact finsum_cond_eq_left.symm
include hN hR in
theorem ramificationIndex_eq_one_away_from_nodes (δ : Φ.GaussFamilyDirection) {ξ : k} (hξ : CoordinatisedFunctionField.xp δ.2 = some ξ) (h : ¬ IsAnnulusDirection π T (Φ.dw δ))
    (hB : ∀ b ∈ B, (b - T.c (Φ.i δ.1)) / T.ρ (Φ.i δ.1) ∈ O → π ((b - T.c (Φ.i δ.1)) / T.ρ (Φ.i δ.1)) ≠ ξ) : CoordinatisedFunctionField.e δ.2 = 1 := by
  obtain ⟨P, hP, e⟩ := exists_place_ramificationIndex_eq Φ hN hR hC hK hπ hT hE δ h
  rw [← e]
  unfold Fa.dw at hP
  rw [hξ] at hP
  have := hP.1
  cases e' : CoordinatisedFunctionField.xp P with
  | none => simp [e', cl] at this
  | some a =>
    obtain ⟨b, c⟩ := (xp_eq_some_iff_mem_and_ev_eq P a).1 e'
    refine hE P ⟨b, fun m => ?_⟩
    rw [c] at m
    simp only [e', cl] at this
    split_ifs at this with o
    exact hB a m o (Option.some.inj this)
omit hC hK hπ hE [CharZero K] [IsAlgClosed K] [CharZero k] [IsAlgClosed k] in
theorem tree_compatible_refl : PreservesTreeAndInducesResidue O π T (RingEquiv.refl K) (RingEquiv.refl k) :=
  ⟨fun _ => Iff.rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun j h => (hT.up j h).2⟩
omit hC hK hπ hT hE [CharZero K] [IsAlgClosed K] in
theorem algEquiv_lies_over_refl (γ : M.F ≃ₐ[RatFunc K] M.F) : LiesOverFixingCoordinate (RingEquiv.refl K) γ.toRingEquiv := ⟨(isSemilinearCoordEquiv_refl_of_algEquiv γ).cs, (isSemilinearCoordEquiv_refl_of_algEquiv γ).x⟩
omit hC hK hπ hT hE [Field K] [CharZero K] [IsAlgClosed K] [CharZero k] [IsAlgClosed k] in
theorem direction_map_refl (w : Option (T.I × k)) : wm T (RingEquiv.refl k) w = w := by cases w <;> rfl
omit hC hK hE [CharZero K] [IsAlgClosed K] [CharZero k] [IsAlgClosed k] in
theorem vertex_deg_eq_of_maps {γ : M.F ≃ₐ[RatFunc K] M.F} {v w : Φ.V} (m : MapsVertex γ.toRingEquiv v w) : (Φ.F w).deg = (Φ.F v).deg := by
  obtain ⟨τ, h, -⟩ := exists_vertexField_equiv_of_mv hπ (tree_compatible_refl hT) (algEquiv_lies_over_refl γ) m
  exact (AlgEquiv.ofRingEquiv (f := τ) (map_algebraMap_of_isSemilinearCoordEquiv_refl ⟨h.1, h.2⟩)).toLinearEquiv.finrank_eq.symm
omit hC hK hE [CharZero K] [IsAlgClosed K] [CharZero k] [IsAlgClosed k] in
theorem existsUnique_mapsDirection (γ : M.F ≃ₐ[RatFunc K] M.F) (δ : Φ.GaussFamilyDirection) : ∃! ε : Φ.GaussFamilyDirection, MapsDirection γ.toRingEquiv ε δ := by
  obtain ⟨ε, a, b⟩ := existsUnique_direction_md hπ (tree_compatible_refl hT) (algEquiv_lies_over_refl γ.symm) Φ δ
  exact ⟨ε, a.symm, fun ζ c => b ζ c.symm⟩
include hN in
theorem exists_mapsDirection_of_same_point (H : Subgroup (M.F ≃ₐ[RatFunc K] M.F)) {δ ε : Φ.GaussFamilyDirection} (e1 : ε.1 = δ.1) (e2 : CoordinatisedFunctionField.xp ε.2 = CoordinatisedFunctionField.xp δ.2)
    (hH : ∀ f ∈ Φ.R δ.1, (∀ γ ∈ H, γ f = f) → Φ.r δ.1 f ∈ (algebraMap (RatFunc k) _).range) : ∃ γ ∈ H, MapsDirection γ.toRingEquiv δ ε := by
  obtain ⟨v, P⟩ := δ
  obtain ⟨v', Q⟩ := ε
  obtain rfl : v' = v := e1
  have en : Φ.en ⟨v', Q⟩ = Φ.en ⟨v', P⟩ := Prod.ext rfl e2
  have dw := dw_eq_of_en_eq Φ en
  obtain ⟨c1, -, c2⟩ := hC K k O π hπ T B M Φ hT hE
  obtain ⟨b, hb, hb'⟩ := (c2 ⟨v', P⟩).1
  set w := Φ.dw ⟨v', P⟩ with hw
  have b1 : 1 - b ∈ Φ.RegionSubring w := sub_mem (one_mem _) hb
  have mB : ∀ γ : M.F ≃ₐ[RatFunc K] M.F, γ (1 - b) ∈ Φ.RegionSubring w := fun γ =>
    mem_b_of_map_mem_b_wm hπ (tree_compatible_refl hT) (algEquiv_lies_over_refl γ.symm) (Ψ := Φ) Φ (by rw [direction_map_refl]; simpa using (mem_BS_iff_mem_B Φ w _).1 b1)
  let χ : ∀ ζ : Φ.GaussFamilyDirection, Φ.dw ζ = w → (Φ.RegionSubring w →+* k) := fun ζ h => Φ.chH hN ζ h fun f hf => (c1 w f hf).2 ζ h
  have χ1 : ∀ ζ (h : Φ.dw ζ = w), Φ.ch ζ (1 - b) = 0 ↔ Φ.AreEdgeDirections ζ ⟨v', P⟩ := fun ζ h => by
    have : Φ.ch ζ (1 - b) = 1 - Φ.ch ζ b := (map_sub (χ ζ h) 1 ⟨b, hb⟩).trans (by rw [map_one]; rfl)
    rw [this, hb' ζ h]
    split_ifs with a <;> simp [a]
  let f : Φ.RegionSubring w := ∏ γ : H, ⟨γ.1 (1 - b), mB γ⟩
  have fv : f.1 = ∏ γ : H, γ.1 (1 - b) := by simp [f]
  obtain ⟨u, hu⟩ := hH f (f.2.2 _ rfl) fun γ hγ => by
    rw [fv, map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨γ, hγ⟩ : H)) _ _ fun _ => rfl
  have z : χ _ rfl f = 0 := by
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) ((χ1 _ rfl).2 (ed_refl Φ _))
  have z' : χ _ dw f = 0 := by
    have := (ratFuncHasValueAt_iff_ev_place (P := P) rfl u 0).2 (by rw [hu]; exact ⟨(c1 w f f.2).2 _ rfl, z⟩)
    have := ((ratFuncHasValueAt_iff_ev_place e2 u 0).1 this).2
    rw [hu] at this
    exact this
  rw [map_prod, Finset.prod_eq_zero_iff] at z'
  obtain ⟨γ, -, hγ⟩ := z'
  obtain ⟨ζ, m, -⟩ := existsUnique_mapsDirection Φ hπ hT γ.1 ⟨v', Q⟩
  obtain ⟨x1, x2, x3⟩ := xp_dw_ch_eq_of_md hπ (tree_compatible_refl hT) (algEquiv_lies_over_refl γ.1) m
  rw [direction_map_refl, dw] at x2
  have := (χ1 ζ x2.symm).1 ((x3 _ (b1.2 ζ x2.symm)).symm.trans hγ)
  refine ⟨γ, γ.2, (hK K k O π hπ T B M Φ hT hE).1 _ _ ?_ this ▸ m⟩
  rw [← en]
  exact Prod.ext m.1.1.symm (by simpa [Fa.en] using x1.symm)
include hN in
theorem exists_maps_edge_of_maps_vertex (H : Subgroup (M.F ≃ₐ[RatFunc K] M.F)) {δ ε δ' ε' : Φ.GaussFamilyDirection} (d : Φ.AreEdgeDirections δ ε) (n : ε ≠ δ) (d' : Φ.AreEdgeDirections δ' ε') (n' : ε' ≠ δ')
    (e2 : CoordinatisedFunctionField.xp δ'.2 = CoordinatisedFunctionField.xp δ.2) (hH : ∀ f ∈ Φ.R δ.1, (∀ γ ∈ H, γ f = f) → Φ.r δ.1 f ∈ (algebraMap (RatFunc k) _).range)
    {h : M.F ≃ₐ[RatFunc K] M.F} (hh : h ∈ H) (m : MapsVertex h.toRingEquiv δ.1 δ'.1) : ∃ g ∈ H, MapsVertex g.toRingEquiv ε.1 ε'.1 := by
  obtain ⟨ζ, a, -⟩ := existsUnique_mapsDirection Φ hπ hT h δ'
  obtain ⟨g, hg, b⟩ := exists_mapsDirection_of_same_point Φ hN hC hK hπ hT hE H (δ := δ) (ε := ζ)
    ((existsUnique_vertex_mv (tree_compatible_refl hT) (algEquiv_lies_over_refl h.symm) Φ δ'.1).unique a.1.symm m.symm)
    (by rw [← e2]; simpa using (xp_dw_ch_eq_of_md hπ (tree_compatible_refl hT) (algEquiv_lies_over_refl h) a).1.symm) hH
  have c : MapsDirection (h * g).toRingEquiv δ δ' := ⟨⟨a.1.1.trans b.1.1, fun f => (a.1.2 (g f)).trans (b.1.2 f)⟩,
    fun f hf => (a.2 (g f) ((b.1.2 f).2 hf)).trans (b.2 f hf)⟩
  obtain ⟨η, c', -⟩ := existsUnique_direction_md hπ (tree_compatible_refl hT) (algEquiv_lies_over_refl (h * g)) Φ ε
  have : η = ε' := direction_partner_unique Φ hK hπ hT hE (fun e : η = δ' => n ((existsUnique_mapsDirection Φ hπ hT (h * g) δ').unique (e ▸ c') c))
    (ed_of_md hπ (tree_compatible_refl hT) (algEquiv_lies_over_refl _) c c' d) n' d'
  exact ⟨_, mul_mem hh hg, this ▸ c'.1⟩
end ProPGrothendieck.NodalCurveReduction
