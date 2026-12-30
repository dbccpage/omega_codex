import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.SixMaps

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.MarkedLine AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} {t : Ω} (p : ℕ) [Fact p.Prime] [CharZero K] [IsAlgClosed Ω] {C : Set (ValuationSubring L)}
theorem exists_commutator_notMem_of_three_le_ncard (hC : Cv L C) (ι : AlgebraicClosure K →+* PadicAlgCl p) (h3 : 3 ≤ {V ∈ C | V ≠ ⊤ ∧ ∀ c, algebraMap K L c ∈ V}.ncard) : ∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel L C p := by
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  have j : algebraicClosure K Ω →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨⟨n, hn⟩, hA, -, -, ψ, S, -, -, -, hS, hN⟩ := geometricGroup_comparison p K Ω L C hC
  have hc : 3 ≤ S.card := by
    refine h3.trans ?_
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard (t := (fun W : Place (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L) => W.1.comap (CurvesBelowTowersStatements.geometricFunctionFieldInclusion L)) '' (S : Set _)) (fun V hV => ?_)
      (S.finite_toSet.image _)).trans (Set.ncard_image_le S.finite_toSet)
    obtain ⟨W, hW⟩ := exists_place_constantExtension_comap_eq L V hV.2.1 hV.2.2
    exact ⟨W, (hS W).2 (hW ▸ hV.1), hW⟩
  obtain ⟨u, v, e⟩ := exists_commutator_not_inG_of_three_le_card (Ω := Ω) (pk p) hA hn ⟨ι.comp j.toRingHom⟩ S hc
  refine ⟨ψ u, ψ v, fun h => e ((hN _).1 ?_)⟩
  simpa using h
theorem exists_commutator_notMem_tripod (h : Transcendental K t) (e : K⟮t⟯ = L) (ι : Nonempty (AlgebraicClosure K →+* PadicAlgCl p)) (hC : Cv L C)
    (c : ∀ V, IsPlaceTrivialOnConstants K V → (V.comap (algebraMap L Ω) ∉ C ↔ V.valuation (t * (1 - t)) = 1)) : ∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p} := by
  have := hC.2.2.2.1
  obtain ⟨t, rfl⟩ : ∃ z : L, z = t := ⟨⟨t, e ▸ mem_adjoin_simple_self K t⟩, rfl⟩
  have P : ∀ z : L, Transcendental K z.1 → K⟮z.1⟯ = L → (∀ V : ValuationSubring Ω, V.valuation (t * (1 - t)) = 1 → V.valuation z = 1) →
      ∃ W ∈ {V ∈ C | V ≠ ⊤ ∧ ∀ c, algebraMap K L c ∈ V}, z⁻¹ ∉ W ∧ z ∈ W ∧ (1 - z)⁻¹ ∈ W := fun z a b o => by
    obtain ⟨V, v, l⟩ := (exists_inertia_moving_root_of_coordinate p a b).1 0
    rw [map_zero, sub_zero] at l
    have i : z⁻¹ ∉ V.comap (algebraMap L Ω) := ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l).resolve_left (transcendental_inv_and_one_sub a).1
    exact ⟨_, ⟨by_contra fun q => l.ne (o V ((c V v).1 q)), fun q => i (q.ge (ValuationSubring.mem_top _)), fun c => v.2 _ (isAlgebraic_algebraMap c)⟩, i,
      (V.valuation_le_one_iff z.1).1 l.le, ((valuation_eq_one_iff_mem_and_inv_mem₁₀ (transcendental_inv_and_one_sub (transcendental_inv_and_one_sub a).2.2).1).1 (V.valuation.map_one_sub_of_lt l)).2⟩
  obtain ⟨W0, s0, -, a0, b0⟩ := P t h e fun V v => (valuation_mul_one_sub_eq_one_iff.1 v).1
  obtain ⟨W1, s1, a1, b1, -⟩ := P (1 - t) (transcendental_inv_and_one_sub h).2.2 (adjoin_inv_and_one_sub_eq e).2 fun V v => (valuation_mul_one_sub_eq_one_iff.1 v).2
  obtain ⟨W2, s2, a2, -⟩ := P t⁻¹ (transcendental_inv_and_one_sub h).2.1 (adjoin_inv_and_one_sub_eq e).1 fun V v => (map_inv₀ _ t.1).trans (by rw [(valuation_mul_one_sub_eq_one_iff.1 v).1, inv_one])
  rw [inv_inv] at a2
  have b2 := sub_mem (one_mem _) b1
  rw [sub_sub_cancel] at b2
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ (Fact.out : p.Prime)]
  exact exists_commutator_notMem_of_three_le_ncard p hC ι.some ((Set.two_lt_ncard (hC.2.2.2.2.subset fun _ h => h.1)).2 ⟨W0, s0, W1, s1, W2, s2, fun q => a1 (q ▸ b0), fun q => a2 (q ▸ a0), fun q => a2 (q ▸ b2)⟩)
end ProPGrothendieck.HyperbolicCurves
