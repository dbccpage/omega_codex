import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.EdgeOrbit

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} {B : Finset K}
abbrev twoDiscTree (a a' : K) : DiscTree₂ K := { I := Bool, c := fun _ => a, ρ := fun j => bif j then a' - a else 1, o := false, pa := fun _ => false }
variable (hπ : IsResidueMap₂ O π) {a a' : K}
include hπ
theorem twoDiscTree_direction_true_none : rd π (twoDiscTree a a') true none = some (false, 0) := by simp [rd, hπ.zero]
theorem twoDiscTree_isAnnulusDirection_eq {j : Bool} {ξ : Option k} (h : IsAnnulusDirection π (twoDiscTree a a') (rd π (twoDiscTree a a') j ξ)) : ξ = bif j then none else some 0 := by
  obtain ⟨l, hl, e⟩ := h
  obtain rfl : l = true := by simpa using hl
  rw [twoDiscTree_direction_true_none hπ] at e
  cases j <;> cases ξ <;> simp_all [rd]
variable (hB : ∀ b ∈ B, b ∈ O) (ha : a ∈ B) (ha' : a' ∈ B) (n : a ≠ a') (e : π a = π a') (hi : Set.InjOn π (B.erase a'))
include hB ha ha' n e hi
omit ha' e in
theorem eq_or_eq_of_residue_sub_eq_zero {b : K} (hb : b ∈ B) (h : π (b - a) = 0) : b = a ∨ b = a' := by
  rw [hπ.sub (hB b hb) (hB a ha), sub_eq_zero] at h
  by_cases c : b = a'
  · exact .inr c
  · exact .inl (hi (by simp [hb, c]) (by simp [ha, n]) h)
theorem residue_ratio_eq_zero_or_one {b : K} (hb : b ∈ B) (h : (b - a) / (a' - a) ∈ O) : b = a ∧ π ((b - a) / (a' - a)) = 0 ∨ b = a' ∧ π ((b - a) / (a' - a)) = 1 := by
  have n' : a' - a ≠ 0 := sub_ne_zero.2 n.symm
  rcases eq_or_eq_of_residue_sub_eq_zero hπ hB ha n hi hb (by
    rw [← div_mul_cancel₀ (b - a) n', hπ.mul _ h _ (sub_mem (hB _ ha') (hB _ ha)), hπ.sub (hB _ ha') (hB _ ha), e, sub_self, mul_zero]) with rfl | rfl
  · simp [hπ.zero]
  · simp [n', hπ.one]
theorem twoDiscTree_spec : IsTreeOfFinset O π (twoDiscTree a a') B := by
  have n' : a' - a ≠ 0 := sub_ne_zero.2 n.symm
  have k1 : ∀ b ∈ B, ∀ ξ, In O π (twoDiscTree a a') (some (false, ξ)) (some b) → π (b - a) = ξ ∧ b ≠ a ∧ b ≠ a' := fun b hb ξ h => by
    have h1 := h.1
    have h2 := h.2 true (by simp) rfl
    simp only [cl, cond_true, cond_false, div_one, if_pos (sub_mem (hB b hb) (hB a ha))] at h1 h2
    refine ⟨Option.some.inj h1, ?_, ?_⟩ <;> rintro rfl <;> simp [n', O.zero_mem, O.one_mem] at h2
  have k0 : ∀ b ∈ B, ¬ In O π (twoDiscTree a a') none (some b) := fun b hb h => by
    simp [In, cl, sub_mem (hB b hb) (hB a ha)] at h
  refine ⟨fun j => ⟨by cases j <;> simp [n'], ha⟩, fun j h => ?_, fun j l h => ?_, fun b hb j => ?_, fun w b hb b' hb' h h' => ?_⟩
  · obtain rfl : j = true := by simpa using h
    simpa [O.zero_mem] using (hπ.eq_iff (hB _ ha') (hB _ ha)).1 e.symm
  · cases j <;> cases l <;> simp_all [rd]
  · cases j
    · simpa [rd] using k0 b hb
    · rw [twoDiscTree_direction_true_none hπ]
      intro h
      obtain ⟨x, y, z⟩ := k1 b hb _ h
      exact (eq_or_eq_of_residue_sub_eq_zero hπ hB ha n hi hb x).elim y z
  · obtain _ | ⟨_ | _, ξ⟩ := w
    · exact (k0 b hb h).elim
    · obtain ⟨x, -, z⟩ := k1 b hb _ h
      obtain ⟨x', -, z'⟩ := k1 b' hb' _ h'
      rw [← x', hπ.sub (hB _ hb) (hB _ ha), hπ.sub (hB _ hb') (hB _ ha), sub_left_inj] at x
      exact hi (by simp [hb, z]) (by simp [hb', z']) x
    · have h1 := h.1
      have h2 := h'.1
      simp only [cl, cond_true] at h1 h2
      split_ifs at h1 h2 with c c'
      rw [← h2, Option.some.injEq] at h1
      rcases residue_ratio_eq_zero_or_one hπ hB ha ha' n e hi hb c with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases residue_ratio_eq_zero_or_one hπ hB ha ha' n e hi hb' c' with ⟨x', y'⟩ | ⟨x', y'⟩
      · rw [x, x']
      · rw [y, y'] at h1; simp at h1
      · rw [y, y'] at h1; simp at h1
      · rw [x, x']
variable [CharZero K] [IsAlgClosed K] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField K} (Φ : Fa O π M (twoDiscTree a a').c (twoDiscTree a a').ρ)
theorem exists_vertex_deg_dvd_four_sup_eq_top (hN : FunctionAndNormValues₂) (hR : RegionValuesAndResidues) (hC : CharacterMultisetStatement) (hK : ReductionCountFormula) (hO : ConnectednessStatement) (hE : M.IsEtaleOutside B) (h2 : ∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.e P ≤ 2)
    (S : Φ.V → Subgroup (M.F ≃ₐ[RatFunc K] M.F)) (hS : ∀ v γ, (∀ z, γ z ∈ Φ.R v ↔ z ∈ Φ.R v) → γ ∈ S v)
    (hV : ∀ v, ∀ f ∈ Φ.R v, (∀ γ ∈ S v, γ f = f) → Φ.r v f ∈ (algebraMap (RatFunc k) _).range) (v : Φ.V) (hv : Φ.i v = false) (d : (Φ.F v).deg ≤ 2) :
    ∃ w, (Φ.F w).deg ∣ 4 ∧ S v ⊔ S w = ⊤ := by
  have hT := twoDiscTree_spec hπ hB ha ha' n e hi
  have an : ∀ δ : Φ.GaussFamilyDirection, IsAnnulusDirection π (twoDiscTree a a') (Φ.dw δ) → CoordinatisedFunctionField.xp δ.2 = bif Φ.i δ.1 then none else some 0 := fun δ h => twoDiscTree_isAnnulusDirection_eq hπ h
  have df : ∀ δ ε : Φ.GaussFamilyDirection, Φ.AreEdgeDirections δ ε → ε ≠ δ → Φ.i ε.1 ≠ Φ.i δ.1 := fun δ ε h m c => m <| (hK K k O π hπ _ B M Φ hT hE).1 _ _
    (Prod.ext c (by
      have := annulus_of_partner_ne Φ hK hπ hT hE m.symm h
      show CoordinatisedFunctionField.xp ε.2 = CoordinatisedFunctionField.xp δ.2
      rw [an δ this, an ε (h.1 ▸ this), c])) h.symm
  obtain ⟨P, hP⟩ := exists_place_over_point₄ hN (Φ.F v) (some 0)
  have A : IsAnnulusDirection π (twoDiscTree a a') (Φ.dw ⟨v, P⟩) := ⟨true, by simp, by rw [twoDiscTree_direction_true_none hπ]; simp [Fa.dw, hP, hv, rd]⟩
  obtain ⟨ε, m, E⟩ := exists_partner_ne_of_annulus Φ hN hR hC hπ hT hE A
  have hw : Φ.i ε.1 = true := by simpa [hv] using df _ _ E m
  set H := S v ⊔ S ε.1 with hH
  have all := hO K k O π hπ _ B M Φ hT hE (fun u => ∃ h ∈ H, MapsVertex h.toRingEquiv v u ∨ MapsVertex h.toRingEquiv ε.1 u) (fun δ' ε' E' ⟨h, hh, c⟩ => by
    by_cases m' : ε' = δ'
    · exact ⟨h, hh, m' ▸ c⟩
    have x := an _ (annulus_of_partner_ne Φ hK hπ hT hE (Ne.symm m') E')
    rcases c with c | c
    · obtain ⟨g, hg, y⟩ := exists_maps_edge_of_maps_vertex Φ hN hC hK hπ hT hE H E m E' m' (by rw [x, an _ A, c.1])
        (fun f hf q => hV _ f hf fun γ r => q γ (Subgroup.mem_sup_left r)) hh c
      exact ⟨g, hg, .inr y⟩
    · obtain ⟨g, hg, y⟩ := exists_maps_edge_of_maps_vertex Φ hN hC hK hπ hT hE H E.symm m.symm E' m' (by rw [x, an _ (E.1 ▸ A), c.1])
        (fun f hf q => hV _ f hf fun γ r => q γ (Subgroup.mem_sup_right r)) hh c
      exact ⟨g, hg, .inl y⟩) v
  have al : ∀ u, Φ.i u = false → ∃ h ∈ H, MapsVertex h.toRingEquiv v u := fun u hu => by
    obtain ⟨h, hh, c | c⟩ := all u ⟨1, one_mem _, .inl ⟨rfl, fun _ => Iff.rfl⟩⟩
    · exact ⟨h, hh, c⟩
    · have := c.1
      rw [hu, hw] at this
      cases this
  refine ⟨ε.1, deg_dvd_four_of_ramificationIndex_le_two hN _ (fun Q => ?_) fun Q hQ => ?_, eq_top_iff.2 fun γ _ => ?_⟩
  · by_cases A' : IsAnnulusDirection π (twoDiscTree a a') (Φ.dw ⟨ε.1, Q⟩)
    · obtain ⟨ζ, m', E'⟩ := exists_partner_ne_of_annulus Φ hN hR hC hπ hT hE A'
      obtain ⟨h, -, c⟩ := al ζ.1 (by simpa [hw] using df _ _ E' m')
      have x := ramificationIndex_eq_of_edge Φ hR hC hK hπ hT hE E'
      have y := ramificationIndex_le_deg hN ζ.2
      rw [vertex_deg_eq_of_maps Φ hπ hT c] at y
      simp only at x
      omega
    · obtain ⟨P', -, x⟩ := exists_place_ramificationIndex_eq Φ hN hR hC hK hπ hT hE _ A'
      exact x ▸ h2 P'
  · have x := (xp_eq_some_iff_mem_and_ev_eq Q _).2 ⟨hQ.1, rfl⟩
    refine ramificationIndex_eq_one_away_from_nodes Φ hN hR hC hK hπ hT hE ⟨ε.1, Q⟩ x (fun A' => ?_) fun b hb c y => hQ.2 ?_
    · have := an _ A'
      simp [hw, x] at this
    · simp only [hw, cond_true] at c y
      rw [← y]
      rcases residue_ratio_eq_zero_or_one hπ hB ha ha' n e hi hb c with z | z <;> simp [z.2]
  · obtain ⟨u, c, -⟩ := existsUnique_vertex_mv (tree_compatible_refl hT) (algEquiv_lies_over_refl γ) Φ v
    obtain ⟨h, hh, c'⟩ := al u (c.1.trans hv)
    have : h⁻¹ * γ ∈ S v := hS _ _ fun z => (c'.symm.2 (γ z)).trans (c.2 z)
    simpa using mul_mem hh (Subgroup.mem_sup_left this : _ ∈ H)
end ProPGrothendieck.NodalCurveReduction
