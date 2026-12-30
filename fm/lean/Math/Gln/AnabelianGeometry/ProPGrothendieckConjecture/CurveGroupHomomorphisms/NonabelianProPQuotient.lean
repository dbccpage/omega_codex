import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ExtendedStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Heis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.ValuationSubringExtension

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂

theorem exists_commutator_ne_one_of_three_le_punctures {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {g n : ℕ} (hn : 3 ≤ n) {α β : Fin g → F}
    {x : Fin n → F} (h : CurveSurfaceGroup.Pre p α β x) : ∃ u v : F, u * v * u⁻¹ * v⁻¹ ≠ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := grp_heis_finite p
  let u : grp_Heis p := ⟨1, 0, 0⟩
  let v : grp_Heis p := ⟨0, 1, 0⟩
  let ξ : Fin (m + 3) → grp_Heis p := Fin.cons u (Fin.cons v (Fin.cons (u * v)⁻¹ fun _ => 1))
  obtain ⟨t, ⟨-, -, -, ht⟩, -⟩ := h.2 _ (grp_heis_pgroup p) (fun _ => 1) (fun _ => 1) ξ (by
    simp [CuspedSurfaceGroupWeights.rel, ξ, List.ofFn_succ])
  refine ⟨x 0, x 1, fun e => ?_⟩
  have e1 := congrArg t e
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, ht, ht, map_one] at e1
  have e2 : u * v * u⁻¹ * v⁻¹ = 1 := e1
  have e3 := congrArg grp_Heis.c e2
  simp [u, v, grp_heis_mul, grp_heis_inv, grp_heis_one] at e3

theorem exists_commutator_not_inG_of_three_le_card {p : ℕ} [Fact p.Prime] (hk : ProPKernelProperty p) {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M]
    [Field Ω] [Algebra M Ω] [IsAlgClosed Ω] (hA : Algebra.IsAlgebraic M Ω) {n : ℕ} (hn : IsFunctionFieldOfGenus k M n) (hι : Nonempty (k →+* PadicAlgCl p))
    (S : Finset (Place k M)) (hS : 3 ≤ S.card) : ∃ u v : Ω ≃ₐ[M] Ω, ¬ CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S (u * v * u⁻¹ * v⁻¹) := by
  obtain ⟨_, _, _, -⟩ := hn
  have : IsAlgClosure M Ω := ⟨inferInstance, hA⟩
  obtain ⟨-, ⟨F, _, _, _, _, _, _, π, hπ⟩, -⟩ := CurveSurfaceGroup.curveGroupExists_holds p k M Ω S
  obtain ⟨α, β, x, h⟩ := hk k M Ω F π S hι hπ
  obtain ⟨u, v, e⟩ := exists_commutator_ne_one_of_three_le_punctures hS h
  obtain ⟨u, rfl⟩ := hπ.2.1 u
  obtain ⟨v, rfl⟩ := hπ.2.1 v
  refine ⟨u, v, fun H => e ?_⟩
  simpa using (hπ.2.2 _).2 H

theorem mem_valuationSubring_of_isIntegral_base {K M : Type} [Field K] [Field M] [Algebra K M] (O : ValuationSubring M) (h : ∀ c, algebraMap K M c ∈ O)
    {x : M} (hx : IsIntegral K x) : x ∈ O := by
  let _ : Algebra K O := ((algebraMap K M).codRestrict O h).toAlgebra
  have : IsScalarTower K O M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := O))
  exact y.2

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)

theorem exists_place_constantExtension_comap_eq (V : ValuationSubring L) (h1 : V ≠ ⊤) (h2 : ∀ c, algebraMap K L c ∈ V) :
    ∃ W : Place (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L), W.1.comap (CurvesBelowTowersStatements.geometricFunctionFieldInclusion L) = V := by
  obtain ⟨O, hO⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := Ω) V
  have e : (O.comap (algebraMap (CurvesBelowTowersStatements.GeometricFunctionField L) Ω)).comap (CurvesBelowTowersStatements.geometricFunctionFieldInclusion L) = V := hO
  refine ⟨⟨O.comap (algebraMap (CurvesBelowTowersStatements.GeometricFunctionField L) Ω), fun c => ?_, fun e' => h1 ?_⟩, e⟩
  · refine mem_valuationSubring_of_isIntegral_base (K := K) O (fun a => ?_) (mem_algebraicClosure_iff'.1 c.2)
    have := h2 a
    rw [← hO] at this
    exact this
  · rw [← e, e']
    rfl

theorem valuation_comap_algEquiv_lt_one_iff (V : ValuationSubring Ω) (s : Ω ≃ₐ[L] Ω) (y : Ω) :
    (V.comap (s : Ω →+* Ω)).valuation y < 1 ↔ V.valuation (s y) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap, map_inv₀, map_eq_zero_iff _ s.injective]
  rfl

theorem pl_comap_algEquiv {V : ValuationSubring Ω} (hV : IsPlaceTrivialOnConstants K V) (s : Ω ≃ₐ[L] Ω) : IsPlaceTrivialOnConstants K (V.comap (s : Ω →+* Ω)) := by
  refine ⟨fun e => hV.1 (eq_top_iff.2 fun x _ => ?_), fun x hx => hV.2 (s x) (hx.algHom (s.restrictScalars K).toAlgHom)⟩
  obtain ⟨y, rfl⟩ := s.surjective x
  exact (e.ge (show y ∈ (⊤ : ValuationSubring Ω) from trivial) :)

theorem comap_algEquiv_comap_algebraMap_eq (V : ValuationSubring Ω) (s : Ω ≃ₐ[L] Ω) :
    (V.comap (s : Ω →+* Ω)).comap (algebraMap L Ω) = V.comap (algebraMap L Ω) :=
  ValuationSubring.ext _ _ fun a => by
    show s (algebraMap L Ω a) ∈ V ↔ algebraMap L Ω a ∈ V
    rw [s.commutes]

theorem normal_map_maxProPUnramifiedKernel (hG : (Ge L).Normal) (C : Set (ValuationSubring L)) (p : ℕ) : ((MaxProPUnramifiedKernel L C p).map (Ge L).subtype).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨n, hn, rfl⟩ s
  let c : Ge L →* Ge L := (MulAut.conjNormal s).toMonoidHom
  have hc : ∀ t : Ge L, (c t).1 = s * t.1 * s⁻¹ := fun t => MulAut.conjNormal_apply s t
  have hcc : Continuous c := continuous_induced_rng.2 (by
    rw [show Subtype.val ∘ c = fun t : Ge L => s * t.1 * s⁻¹ from funext hc]
    fun_prop)
  refine ⟨c n, Subgroup.mem_sInf.2 fun U hU => Subgroup.mem_sInf.1 hn (U.comap c) ⟨hU.1.comap _, hU.2.1.preimage hcc, ?_,
    fun V hV hC t ht => hU.2.2.2 _ (pl_comap_algEquiv L hV s⁻¹) (by rwa [comap_algEquiv_comap_algebraMap_eq]) (c t) fun x hx => ?_⟩, hc n⟩
  · rw [U.index_comap_of_surjective (f := c) (MulAut.conjNormal s).surjective]
    exact hU.2.2.1
  · rw [valuation_comap_algEquiv_lt_one_iff, map_sub, hc, ← AlgEquiv.mul_apply, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
    exact ht _ hx

theorem isClosed_map_maxProPUnramifiedKernel (hG : IsClosed (Ge L : Set (Ω ≃ₐ[L] Ω))) (C : Set (ValuationSubring L)) (p : ℕ) :
    IsClosed ((MaxProPUnramifiedKernel L C p).map (Ge L).subtype : Set (Ω ≃ₐ[L] Ω)) := by
  refine hG.isClosedEmbedding_subtypeVal.isClosedMap _ ?_
  rw [MaxProPUnramifiedKernel, Subgroup.coe_sInf]
  exact isClosed_biInter fun U hU => U.isClosed_of_isOpen hU.2.1
end

theorem threePuncturedLineNonabelianQuotient_of_quotientType (H : ConstantDescentStatements) (hk : allMaximalProPQuotientType) (hb : CurvesBelowTowersStatements.CurveTowerComparison) (hl : RestrictionToConstantsOpenSurjective) : ThreePuncturedLineNonabelianQuotient := by
  intro p _ K Ω _ _ _ _ _ L C hC
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  refine ⟨normal_map_maxProPUnramifiedKernel L (hl K Ω L C hC).2.2.1 C p, isClosed_map_maxProPUnramifiedKernel L (hl K Ω L C hC).2.1 C p, fun hs h3 => ?_⟩
  obtain ⟨⟨n, hn⟩, hA, -, -, ψ, S, -, -, -, hS, hN⟩ := hb p K Ω L C hC
  have hc : 3 ≤ S.card := by
    refine h3.trans ?_
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard (t := (fun W : Place (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L) => W.1.comap (CurvesBelowTowersStatements.geometricFunctionFieldInclusion L)) '' (S : Set _)) (fun V hV => ?_)
      (S.finite_toSet.image _)).trans (Set.ncard_image_le S.finite_toSet)
    obtain ⟨W, hW⟩ := exists_place_constantExtension_comap_eq L V hV.2.1 hV.2.2
    exact ⟨W, (hS W).2 (hW ▸ hV.1), hW⟩
  obtain ⟨u, v, e⟩ := exists_commutator_not_inG_of_three_le_card (Ω := Ω) (hk p) hA hn (H.emb p _ K hs).1 S hc
  refine ⟨ψ u, ψ v, fun h => e ((hN _).1 ?_)⟩
  simpa using h
end ProPGrothendieck
