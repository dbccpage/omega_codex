import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCoreStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantBaseChange
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.NonabelianOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine

noncomputable section
namespace ProPGrothendieck.NodalFibres
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion

theorem finite_poles_of_nonconstant {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [CharZero K] [IsAlgClosed Ω] (h1 : Algebra.trdeg K Ω = 1) {L : IntermediateField K Ω}
    (f : L.FG) (x : L) (n : Transcendental K x.1) : {W : ValuationSubring L | (∀ c, algebraMap K L c ∈ W) ∧ x ∉ W}.Finite := by
  have n' : Transcendental K x.1⁻¹ := mt IsAlgebraic.inv_iff.1 n
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h1 _ (mem_adjoin_simple_self K _) n').2
  have u := existsUnique_place_at_natCast n' rfl (u := AdjoinSimple.gen K x.1⁻¹) rfl 0
  have le : K⟮x.1⁻¹⟯ ≤ L := adjoin_simple_le_iff.2 (inv_mem x.2)
  refine (klF le f (Set.Subsingleton.finite (s := Set.ofPred _) fun _ a _ b => u.unique a b)).subset fun W ⟨a, b⟩ => ⟨a, fun o => b ?_⟩
  have e : (inclusion le : _ →+* L) (AdjoinSimple.gen K x.1⁻¹ - (0 : ℕ))⁻¹ = x := Subtype.ext (by
    rw [Nat.cast_zero, sub_zero]; exact inv_inv x.1)
  rw [← e]
  exact o

theorem map_mem_nuS_of_base_change {K K' Ω : Type} [Field K] [Field K'] [Field Ω] [Algebra K Ω] [Algebra K' Ω] {L : IntermediateField K Ω} {L' : IntermediateField K' Ω}
    {C C'} (P : Set ℕ) (hC : ∀ V, IsPlaceTrivialOnConstants K' V → V.comap (algebraMap L' Ω) ∉ C' → IsPlaceTrivialOnConstants K V ∧ V.comap (algebraMap L Ω) ∉ C) (r : Ge L' →* Ge L) (hc : Continuous r)
    (hr : ∀ s x, (r s).1 x = s.1 x) {s} (hs : s ∈ NuS L' C' P) : r s ∈ NuS L C P := by
  refine Subgroup.mem_sInf.2 fun U ⟨h1, h2, h3, h4⟩ => ?_
  refine Subgroup.mem_sInf.1 hs (U.comap r) ⟨h1.comap r, h2.preimage hc, fun q a b => h3 q a (b.trans ?_), fun V hV n t ht =>
    h4 V (hC V hV n).1 (hC V hV n).2 (r t) fun x hx => by rw [hr]; exact ht x hx⟩
  rw [Subgroup.index_comap]
  exact Subgroup.relIndex_dvd_index_of_normal U _

section
variable {k k' Ω : Type} [Field k] [Field k'] [Field Ω] [Algebra k Ω] [Algebra k' Ω] [Algebra k k'] [IsScalarTower k k' Ω] [Algebra.IsAlgebraic k k']

theorem pl_base_change_iff (V : ValuationSubring Ω) : IsPlaceTrivialOnConstants k' V ↔ IsPlaceTrivialOnConstants k V :=
  and_congr_right' (forall_congr' fun x => imp_congr_left (isAlgebraic_iff_of_algebraic_base x))

omit [IsScalarTower k k' Ω] [Algebra.IsAlgebraic k k'] in
theorem places_over_finite_set_base_change [CharZero k] [IsAlgClosed Ω] (h1 : Algebra.trdeg k' Ω = 1) {M : IntermediateField k Ω} {M' : IntermediateField k' Ω} [Algebra.IsAlgebraic M Ω]
    (le : ∀ x ∈ M, x ∈ M') (f : M'.FG) {C : Set (ValuationSubring M)} (hC : C.Finite) :
    ∃ C' : Set (ValuationSubring M'), C'.Finite ∧ ∀ V, IsPlaceTrivialOnConstants k' V → (V.comap (algebraMap M' Ω) ∈ C' ↔ V.comap (algebraMap M Ω) ∈ C) := by
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  refine ⟨⋃ A ∈ C, (fun V : ValuationSubring Ω => V.comap (algebraMap M' Ω)) '' {V | IsPlaceTrivialOnConstants k' V ∧ V.comap (algebraMap M Ω) = A}, hC.biUnion fun A _ => ?_, fun V hV => ⟨fun o => ?_,
    fun o => Set.mem_biUnion o ⟨V, ⟨hV, rfl⟩, rfl⟩⟩⟩
  · rcases Set.eq_empty_or_nonempty {V | IsPlaceTrivialOnConstants k' V ∧ V.comap (algebraMap M Ω) = A} with e | ⟨V0, p0, rfl⟩
    · rw [e, Set.image_empty]; exact Set.finite_empty
    obtain ⟨x, hx⟩ : ∃ x, algebraMap M Ω x ∉ V0 := not_forall.1 fun o => p0.1 (valuationSubring_eq_top_of_isAlgebraic V0 o)
    refine (finite_poles_of_nonconstant h1 f ⟨x.1, le _ x.2⟩ fun a => hx (p0.2 _ a)).subset ?_
    rintro _ ⟨V, ⟨a, b⟩, rfl⟩
    exact ⟨fun c => a.2 _ (isAlgebraic_algebraMap c), fun o => hx ((SetLike.ext_iff.1 b x).1 o)⟩
  · obtain ⟨A, hA, V1, ⟨-, rfl⟩, e⟩ := Set.mem_iUnion₂.1 o
    rwa [show V.comap (algebraMap M Ω) = V1.comap (algebraMap M Ω) from
      ValuationSubring.ext _ _ fun x => (SetLike.ext_iff.1 e ⟨x.1, le _ x.2⟩).symm]

theorem exists_constant_base_change [CharZero k] [IsAlgClosed Ω] {Q : Type} [Group Q] [TopologicalSpace Q] {p : ℕ} {P 𝓘} {M : IntermediateField k Ω} {C} {h : Ge M →* Q}
    (hM : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P 𝓘 M C h) : ∃ (M' : IntermediateField k' Ω) (C' : _) (r : (Ω ≃ₐ[M'] Ω) →* (Ω ≃ₐ[M] Ω)) (h' : Ge M' →* Q),
      SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P 𝓘 M' C' h' ∧ (∀ s x, r s x = s x) ∧ ∀ (s : Ω ≃ₐ[M'] Ω) (u v : Ge M'), v.1 = s * u.1 * s⁻¹ →
        ∃ u₀ v₀ : Ge M, h' u = h u₀ ∧ h' v = h v₀ ∧ v₀.1 = r s * u₀.1 * (r s)⁻¹ := by
  obtain ⟨⟨⟨t, ht⟩, hd, hb, ha, hC⟩, hc, hs, hk, ⟨x, y, hn⟩, hI⟩ := hM
  have h1 : Algebra.trdeg k Ω = 1 := by rw [← trdeg_add_eq k M (A := Ω), hd, trdeg_eq_zero, add_zero]
  have h2 : Algebra.trdeg k' Ω = 1 := by
    rw [← h1, ← trdeg_add_eq k k' (A := Ω), trdeg_eq_zero (R := k) (A := k'), zero_add]
  obtain ⟨u, hu⟩ := (trdeg_ne_zero_iff.1 (hd ▸ one_ne_zero : Algebra.trdeg k M ≠ 0)).transcendental
  have hu' : Transcendental k' (u : Ω) := fun h =>
    hu (IntermediateField.isAlgebraic_iff.2 ((isAlgebraic_iff_of_algebraic_base (k := k) (k' := k') _).1 h))
  obtain ⟨h3, h4⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h2 (adjoin k' (t : Set Ω)) (mem_adjoin_baseChange_of_mem ht u.1 u.2) hu'
  have hb' := algebraicClosure_adjoin_baseChange_eq_bot (k' := k') ht hb
  obtain ⟨r, rc, hr⟩ := exists_continuous_galois_hom_toRingEquiv_eq (L := M) (L' := adjoin k' (t : Set Ω)) (mem_adjoin_baseChange_of_mem ht)
  obtain ⟨C', fC, eC⟩ := places_over_finite_set_base_change h2 (M' := adjoin k' (t : Set Ω)) (mem_adjoin_baseChange_of_mem ht) ⟨t, rfl⟩ hC
  have hr1 : ∀ s x, r s x = s x := fun s x => DFunLike.congr_fun (hr s) x
  let M' := adjoin k' (t : Set Ω)
  let ρ : Ge M' →* Ge M := (r.comp (Ge M').subtype).codRestrict (Ge M) fun s =>
    (mem_Ge_iff_fixes_algebraic₂ _).2 fun x hx => by
      show r s.1 x = x
      rw [hr1]; exact (mem_Ge_iff_fixes_algebraic₂ s.1).1 s.2 x ((isAlgebraic_iff_of_algebraic_base (k := k) (k' := k') x).2 hx)
  have ρc : Continuous ρ := (rc.comp continuous_subtype_val).subtype_mk _
  have ρe : ∀ s x, (ρ s).1 x = s.1 x := fun s x => hr1 _ _
  let ι0 : Ge M →* (Ω ≃ₐ[M'] Ω) := MonoidHom.mk'
    (fun s => { s.1.toRingEquiv with commutes' := fun c => fixes_adjoin_baseChange_of_mem_Ge ht s.1 s.2 c.1 c.2 }) fun _ _ => rfl
  have ι0c : Continuous ι0 := continuous_of_continuousAt_one ι0 fun W hW => by
    rw [map_one] at hW
    obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset W).1 hW
    have hN : {σ : Ω ≃ₐ[M] Ω | ∀ x ∈ S, σ x = x} ∈ nhds (1 : Ω ≃ₐ[M] Ω) := (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun σ h => h⟩
    rw [Filter.mem_map]
    exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hN) fun s hs => hS _ hs
  let ι1 : Ge M →* Ge M' := ι0.codRestrict (Ge M') fun s =>
    (mem_Ge_iff_fixes_algebraic₂ _).2 fun x hx => (mem_Ge_iff_fixes_algebraic₂ s.1).1 s.2 x ((isAlgebraic_iff_of_algebraic_base (k := k) (k' := k') x).1 hx)
  have ι1c : Continuous ι1 := ι0c.subtype_mk _
  have e1 : ∀ s, ι1 (ρ s) = s := fun s => Subtype.ext (AlgEquiv.ext fun x => hr1 _ _)
  have e2 : ∀ s, ρ (ι1 s) = s := fun s => Subtype.ext (AlgEquiv.ext fun x => hr1 _ _)
  have nu : ∀ P s, s ∈ NuS M' C' P ↔ ρ s ∈ NuS M C P := fun P s =>
    ⟨map_mem_nuS_of_base_change P (fun V a b => ⟨(pl_base_change_iff V).1 a, mt (eC V a).2 b⟩) ρ ρc ρe, fun o => e1 s ▸
      map_mem_nuS_of_base_change P (fun V a b => ⟨(pl_base_change_iff V).2 a, mt (eC V ((pl_base_change_iff V).2 a)).1 b⟩) ι1 ι1c (fun _ _ => rfl) o⟩
  refine ⟨M', C', r, h.comp ρ, ⟨⟨⟨t, rfl⟩, h3, hb', h4, fC⟩, hc.comp ρc, fun q => ?_, SetLike.ext fun s => ?_, ⟨ι1 x, ι1 y, fun o => hn ?_⟩, ?_⟩, hr1, ?_⟩
  · obtain ⟨s, rfl⟩ := hs q
    exact ⟨ι1 s, by rw [MonoidHom.comp_apply, e2]⟩
  · rw [nu, ← hk]; rfl
  · simpa only [map_mul, map_inv, e2] using (nu _ _).1 o
  · rw [hI]
    refine Set.ext fun H => exists_congr fun V => and_congr (pl_base_change_iff V).symm (iff_of_eq (congrArg (H = ·) (Set.ext fun q =>
      ⟨fun ⟨s, a, b⟩ => ⟨ι1 s, a, (congrArg h (e2 s)).trans b⟩, fun ⟨s, a, b⟩ => ⟨ρ s, fun z o => ?_, b⟩⟩)))
    rw [ρe]; exact a z o
  · intro s u v huv
    refine ⟨ρ u, ρ v, rfl, rfl, ?_⟩
    show r v.1 = r s * r u.1 * (r s)⁻¹
    rw [huv, map_mul, map_mul, map_inv]
end

theorem nodalFibres_cb_holds : MarkedChangeOfConstants := by
  rintro p P Q k κ k' κ' _ _ 𝓘 _ _ _ _ _ _ _ _ f ι R R' hι hR ⟨Ω, _, _, _, M, C, θ, h, mc, H⟩
  let _ : Algebra k k' := f.toAlgebra
  let g : k' →ₐ[k] κ := { ι.symm.toRingHom.comp (algebraMap k' κ') with commutes' := fun a => ι.symm_apply_eq.2 (hι a).symm }
  let _ : Algebra k' Ω := (θ.comp g).toRingHom.toAlgebra
  have : IsScalarTower k k' Ω := IsScalarTower.of_algebraMap_eq fun a => ((θ.comp g).commutes a).symm
  have : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.of_injective g g.injective
  obtain ⟨M', C', r, h', c1, c5, c6⟩ := exists_constant_base_change (k' := k') mc
  refine ⟨Ω, _, _, inferInstance, M', C', { θ.toRingHom.comp ι.symm.toRingHom with commutes' := fun _ => rfl }, h', c1, fun s σ' c a b => ?_⟩
  let σ : κ ≃ₐ[k] κ := { (ι.trans σ'.toRingEquiv).trans ι.symm with
    commutes' := fun a => ι.symm_apply_eq.2 (show σ' (ι _) = _ by rw [hι, σ'.commutes]) }
  obtain ⟨q, hq⟩ := H (r s) σ c (fun y => (a (ι y)).trans (show s (θ (ι.symm (ι y))) = _ by rw [ι.symm_apply_apply, c5]))
    (hR σ σ' c (fun y => ι.apply_symm_apply _) b)
  refine ⟨q, fun u v e => ?_⟩
  obtain ⟨u₀, v₀, e1, e2, e3⟩ := c6 s u v e
  rw [e1, e2, hq u₀ v₀ e3]
end ProPGrothendieck.NodalFibres
