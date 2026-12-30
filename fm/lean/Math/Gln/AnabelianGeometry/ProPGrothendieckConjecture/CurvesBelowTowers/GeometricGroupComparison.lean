import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part07
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField CurvesBelowTowersStatements

theorem isAlgebraic_intermediateField_of_algebraMap_mem {k A Ω : Type} [Field k] [Field A] [Field Ω] [Algebra k Ω] [Algebra A Ω] [Algebra.IsAlgebraic A Ω]
    (E : IntermediateField k Ω) (h : ∀ a, algebraMap A Ω a ∈ E) : Algebra.IsAlgebraic E Ω :=
  ⟨fun z => ((Algebra.IsIntegral.isIntegral (R := A) z).map_of_comp_eq
    ((algebraMap A Ω).codRestrict E h) (RingHom.id Ω) (by ext; rfl)).isAlgebraic⟩

theorem valuationSubring_eq_top_of_isAlgebraic {A Ω : Type} [Field A] [Field Ω] [Algebra A Ω] [Algebra.IsAlgebraic A Ω]
    (V : ValuationSubring Ω) (h : ∀ a, algebraMap A Ω a ∈ V) : V = ⊤ := by
  refine top_unique fun y _ => ?_
  have hi : IsIntegral V y := (Algebra.IsIntegral.isIntegral (R := A) y).map_of_comp_eq
    ((algebraMap A Ω).codRestrict V h) (RingHom.id Ω) (by ext; rfl)
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  exact w.2

theorem exists_genus_of_adjoin_finset {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (x : Ω) (hx : Transcendental k x)
    [Algebra.IsAlgebraic k⟮x⟯ Ω] (s : Finset Ω) (M : IntermediateField k Ω) (hM : adjoin k (s : Set Ω) = M) (hxM : x ∈ M) :
    ∃ n, IsFunctionFieldOfGenus k M n := by
  have e : (adjoin k⟮x⟯ (s : Set Ω)).restrictScalars k = M := by
    rw [restrictScalars_adjoin_eq_sup, hM, sup_eq_right, adjoin_simple_le_iff]; exact hxM
  have hf : FiniteDimensional k⟮x⟯ (adjoin k⟮x⟯ (s : Set Ω)) :=
    finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have key : ∀ (N : Type) [Field N] [Algebra k N] [Algebra k⟮x⟯ N] [IsScalarTower k k⟮x⟯ N] [FiniteDimensional k⟮x⟯ N],
      ∃ n, IsFunctionFieldOfGenus k N n := by
    intro N _ _ _ _ _
    let φ := RatFunc.algEquivOfTranscendental x hx
    let i : Algebra (RatFunc k) N := ((algebraMap k⟮x⟯ N).comp φ.toRingEquiv.toRingHom).toAlgebra
    have l : IsScalarTower k (RatFunc k) N := IsScalarTower.of_algebraMap_eq fun c => by
      change _ = algebraMap k⟮x⟯ N (φ _)
      rw [φ.commutes, ← IsScalarTower.algebraMap_apply]
    have j : FiniteDimensional (RatFunc k) N :=
      Module.Finite.of_equiv_equiv φ.symm.toRingEquiv (RingEquiv.refl N) (RingHom.ext fun u => by
        change algebraMap k⟮x⟯ N (φ (φ.symm u)) = algebraMap _ N u
        rw [φ.apply_symm_apply])
    exact ⟨_, i, j, l, rfl⟩
  rw [← e]
  exact key (adjoin k⟮x⟯ (s : Set Ω))

theorem mem_iff_map_mem_iff_valuation_sub_lt_one {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (V : ValuationSubring Ω) (s : Ω ≃+* Ω)
    (hs : ∀ c, s (algebraMap k Ω c) = algebraMap k Ω c)
    (hV : ∀ z ∈ V, ∃ c : k, V.valuation (z - algebraMap k Ω c) < 1) :
    (∀ z, z ∈ V ↔ s z ∈ V) ↔ ∀ x ∈ V, V.valuation (s x - x) < 1 := by
  have nu : ∀ z, V.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ V := fun z => by
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  constructor
  · intro h x hx
    obtain ⟨c, hc⟩ := hV x hx
    have h2 : V.valuation (s x - algebraMap k Ω c) < 1 := by
      rw [← hs, ← map_sub, nu, ← map_inv₀, ← h, map_eq_zero]
      exact (nu _).1 hc
    have := V.valuation.map_sub_lt h2 hc
    rwa [sub_sub_sub_cancel_right] at this
  · intro h z
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · have := add_mem ((V.valuation_le_one_iff _).1 (h z hz).le) hz
      rwa [sub_add_cancel] at this
    · by_contra hn
      have h0 : z ≠ 0 := fun e => hn (e ▸ zero_mem V)
      have h1 : V.valuation z⁻¹ < 1 := (nu _).2 (Or.inr (by rwa [inv_inv]))
      have h2 := V.valuation.map_add_lt (h _ ((V.valuation_le_one_iff _).1 h1.le)) h1
      rw [sub_add_cancel, nu, map_inv₀, inv_inv] at h2
      rcases h2 with h2 | h2
      · exact h0 (by simpa using h2)
      · exact h2 hz

theorem finite_places_comap_mem {k L M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Field M] [Algebra k M] [Algebra L M]
    [Algebra.IsAlgebraic L M] {n : ℕ} (h : IsFunctionFieldOfGenus k M n) (C : Set (ValuationSubring L)) (hC : C.Finite) :
    {V : Place k M | V.1.comap (algebraMap L M) ∈ C}.Finite := by
  obtain ⟨_, _, _, -⟩ := h
  refine Set.Finite.of_finite_fibers (fun V : Place k M => V.1.comap (algebraMap L M))
    (hC.subset (by rintro _ ⟨V, hV, rfl⟩; exact hV)) ?_
  rintro _ ⟨V0, -, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, algebraMap L M f ∉ V0.1 := by
    by_contra hn
    push Not at hn
    exact V0.2.2 (valuationSubring_eq_top_of_isAlgebraic V0.1 hn)
  refine (FunctionFieldAdelesRiemannRoch.ord_finite (k := k) (algebraMap L M f)).subset fun V hV h0 => hf ?_
  have e : V.1.comap (algebraMap L M) = V0.1.comap (algebraMap L M) := hV.2
  have : f ∈ V.1.comap (algebraMap L M) := (FunctionFieldAdelesRiemannRoch.mem_iff_ord V _).2 (le_of_eq h0.symm)
  rwa [e] at this

theorem continuous_galois_monoidHom_of_apply_eq {L M Ω : Type} [Field L] [Field M] [Field Ω] [Algebra L Ω] [Algebra M Ω] [Algebra.IsAlgebraic M Ω]
    (ψ : (Ω ≃ₐ[M] Ω) →* (Ω ≃ₐ[L] Ω)) (h : ∀ γ x, ψ γ x = γ x) : Continuous ψ := by
  refine continuous_of_continuousAt_one ψ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff L Ω s).1 hs
  let b := Module.finBasis L E
  refine (krullTopology_mem_nhds_one_iff M Ω _).2 ⟨adjoin M (Set.range fun i => (b i : Ω)),
    finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z, fun γ hγ => hs ?_⟩
  have hγ' := (mem_fixingSubgroup_iff _ _).1 hγ
  have : (ψ γ).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap := b.ext fun i => by
    change ψ γ (b i) = b i
    rw [h]; exact hγ' _ (subset_adjoin _ _ ⟨i, rfl⟩)
  exact (mem_fixingSubgroup_iff _ _).2 fun x hx => LinearMap.congr_fun this ⟨x, hx⟩

theorem isGalois_and_compactSpace_of_isAlgClosed (M Ω : Type) [Field M] [CharZero M] [Field Ω] [IsAlgClosed Ω] [Algebra M Ω] [h : Algebra.IsAlgebraic M Ω] :
    IsGalois M Ω ∧ CompactSpace (Ω ≃ₐ[M] Ω) := by
  have : IsAlgClosure M Ω := ⟨inferInstance, h⟩
  have : IsGalois M Ω := { }
  exact ⟨this, inferInstance⟩

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)

theorem geometricGroup_fixes_algebraicClosure (s : Ge L) (c : algebraicClosure K Ω) : s.1 c = c :=
  (_root_.mem_fixingSubgroup_iff _).1 s.2 c (mem_algebraicClosure_iff.1 c.2)

theorem geometricGroup_apply_eq_of_mem_constantExtension (s : Ge L) (x : Ω) (hx : x ∈ GeometricFunctionField L) : s.1 x = x := by
  induction hx using adjoin_induction with
  | mem x hx => exact s.1.commutes ⟨x, hx⟩
  | algebraMap c => exact geometricGroup_fixes_algebraicClosure L s c
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

def geometricGroupEquiv : (Ω ≃ₐ[GeometricFunctionField L] Ω) ≃* Ge L where
  toFun γ := ⟨{ γ.toRingEquiv with commutes' := fun z => γ.commutes (geometricFunctionFieldInclusion L z) },
    (_root_.mem_fixingSubgroup_iff _).2 fun z hz =>
      γ.commutes (algebraMap (algebraicClosure K Ω) (GeometricFunctionField L) ⟨z, mem_algebraicClosure_iff.2 hz⟩)⟩
  invFun s := { s.1.toRingEquiv with commutes' := fun z => geometricGroup_apply_eq_of_mem_constantExtension L s z z.2 }
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem exists_transcendental_over_algebraicClosure (h : Algebra.trdeg K L = 1) [Algebra.IsAlgebraic L Ω] : ∃ x ∈ L,
    Transcendental (algebraicClosure K Ω) x ∧ Algebra.IsAlgebraic (algebraicClosure K Ω)⟮x⟯ Ω := by
  have ht : Algebra.Transcendental K L := trdeg_ne_zero_iff.1 (by rw [h]; exact one_ne_zero)
  obtain ⟨x, hx⟩ := ht.transcendental
  have h2 : AlgebraicIndependent K (fun _ : Unit => x) := algebraicIndependent_unique_type_iff.2 hx
  have h3 := (h2.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [h])).algebraMap_comp (A := Ω)
  have h4 := h3.isAlgebraic_field
  have h5 : Transcendental K (x : Ω) := algebraicIndependent_unique_type_iff.1 h3.1
  refine ⟨x, x.2, h5.extendScalars _, isAlgebraic_intermediateField_of_algebraMap_mem (A := adjoin K (Set.range (algebraMap L Ω ∘ fun _ : Unit => x))) _ fun a => ?_⟩
  have : adjoin K (Set.range (algebraMap L Ω ∘ fun _ : Unit => x)) ≤ ((algebraicClosure K Ω)⟮(x : Ω)⟯).restrictScalars K := by
    rw [adjoin_le_iff]
    rintro _ ⟨_, rfl⟩
    exact mem_adjoin_simple_self (algebraicClosure K Ω) (x : Ω)
  exact this a.2
end

theorem geometricGroup_comparison : CurvesBelowTowersStatements.CurveTowerComparison := by
  intro p _ K Ω _ _ _ _ _ _ _ L C ⟨⟨t, ht⟩, hd, _, ha, hC⟩
  obtain ⟨x, hxL, hx, hxa⟩ := exists_transcendental_over_algebraicClosure L hd
  have hL : ∀ z ∈ L, z ∈ GeometricFunctionField L := fun z hz => subset_adjoin _ _ hz
  have hg : ∃ n, IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField L) n := by
    refine exists_genus_of_adjoin_finset x hx t _ (le_antisymm (adjoin.mono _ _ _ (ht ▸ subset_adjoin K _)) ?_) (hL x hxL)
    have : L ≤ (adjoin (algebraicClosure K Ω) (t : Set Ω)).restrictScalars K := by
      rw [← ht, adjoin_le_iff]; exact subset_adjoin (algebraicClosure K Ω) _
    exact adjoin_le_iff.2 this
  have hb : Algebra.IsAlgebraic (GeometricFunctionField L) Ω := isAlgebraic_intermediateField_of_algebraMap_mem (A := L) _ fun a => hL _ a.2
  have : CharZero (GeometricFunctionField L) := algebraRat.charZero _
  obtain ⟨hG, hK⟩ := isGalois_and_compactSpace_of_isAlgClosed (GeometricFunctionField L) Ω
  have hin : ∀ V, IsPlaceTrivialOnConstants K V → ∀ s : Ge L, (∀ z, z ∈ V ↔ s.1 z ∈ V) ↔ ∀ x ∈ V, V.valuation (s.1 x - x) < 1 := fun V hV s =>
    mem_iff_map_mem_iff_valuation_sub_lt_one (k := algebraicClosure K Ω) V s.1.toRingEquiv (geometricGroup_fixes_algebraicClosure L s)
      (rational_residue_of_isAlgebraic _ Ω x hxa ⟨V, fun c => hV.2 _ (mem_algebraicClosure_iff.1 c.2), hV.1⟩)
  obtain ⟨n, hn⟩ := hg
  have hS : {V : Place (algebraicClosure K Ω) (GeometricFunctionField L) | V.1.comap (geometricFunctionFieldInclusion L) ∈ C}.Finite := by
    let _ : Algebra L (GeometricFunctionField L) := (geometricFunctionFieldInclusion L).toAlgebra
    have : IsScalarTower L (GeometricFunctionField L) Ω := .of_algebraMap_eq fun _ => rfl
    have : Algebra.IsAlgebraic L (GeometricFunctionField L) := .tower_bot_of_injective (A := Ω) (algebraMap (GeometricFunctionField L) Ω).injective
    exact finite_places_comap_mem hn C hC
  have hc : Continuous (geometricGroupEquiv L) :=
    continuous_induced_rng.2 (continuous_galois_monoidHom_of_apply_eq ((Ge L).subtype.comp (geometricGroupEquiv L).toMonoidHom) fun _ _ => rfl)
  have hc' : Continuous (geometricGroupEquiv L).symm := (hc.homeoOfEquivCompactToT2 (f := (geometricGroupEquiv L).toEquiv)).symm.continuous
  have hcm : ∀ O : ValuationSubring Ω, (O.comap (algebraMap (GeometricFunctionField L) Ω)).comap (geometricFunctionFieldInclusion L) = O.comap (algebraMap L Ω) := fun _ => rfl
  refine ⟨⟨n, hn⟩, hb, fun z => ⟨fun hz s => geometricGroup_apply_eq_of_mem_constantExtension L s z hz, fun h => ?_⟩, hin, geometricGroupEquiv L, hS.toFinset, hc, hc',
    fun _ _ => rfl, fun V => hS.mem_toFinset, fun γ => ⟨fun h N h1 h2 h3 h4 => ?_, fun h => ?_⟩⟩
  · obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := GeometricFunctionField L) z).2 fun γ => h (geometricGroupEquiv L γ)
    exact y.2
  · refine Subgroup.mem_sInf.1 h (N.comap (geometricGroupEquiv L).symm.toMonoidHom) ⟨h1.comap _, h2.preimage hc', ?_, fun V hV hVC s hs => ?_⟩
    · rwa [Subgroup.index_comap_of_surjective _ (geometricGroupEquiv L).symm.surjective]
    · refine h4 ⟨V.comap (algebraMap (GeometricFunctionField L) Ω), fun c => hV.2 _ (mem_algebraicClosure_iff.1 c.2), fun e => hV.1
        (valuationSubring_eq_top_of_isAlgebraic (A := GeometricFunctionField L) V fun a => (show a ∈ V.comap (algebraMap (GeometricFunctionField L) Ω) from e ▸ trivial))⟩ V _
        (fun hm => hVC (hcm V ▸ hS.mem_toFinset.1 hm)) ⟨rfl, (hin V hV s).2 hs⟩
  · refine Subgroup.mem_sInf.2 fun U ⟨h1, h2, h3, h4⟩ => h (U.comap (geometricGroupEquiv L).toMonoidHom) (h1.comap _) (h2.preimage hc) ?_
      fun V O δ hV ⟨e, hδ⟩ => ?_
    · rwa [Subgroup.index_comap_of_surjective _ (geometricGroupEquiv L).surjective]
    · have hO : IsPlaceTrivialOnConstants K O := ⟨fun e' => V.2.2 (by rw [← e, e']; rfl), fun z hz => by
        have := V.2.1 ⟨z, mem_algebraicClosure_iff.2 hz⟩
        rw [← e] at this
        exact this⟩
      refine h4 O hO (fun hm => hV (hS.mem_toFinset.2 ?_)) (geometricGroupEquiv L δ) ((hin O hO _).1 hδ)
      change V.1.comap (geometricFunctionFieldInclusion L) ∈ C
      rwa [← e, hcm]
end ProPGrothendieck
