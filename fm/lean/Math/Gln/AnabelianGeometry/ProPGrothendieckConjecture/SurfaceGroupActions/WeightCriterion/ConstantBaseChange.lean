import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.QuotientExtensionGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix

section
variable {k k' Ω : Type} [Field k] [Field k'] [Field Ω] [Algebra k Ω] [Algebra k' Ω] [Algebra k k'] [IsScalarTower k k' Ω]

theorem mem_Ge_iff_fixes_algebraic₂ {K : Type} [Field K] [Algebra K Ω] {L : IntermediateField K Ω} (s : Ω ≃ₐ[L] Ω) :
    s ∈ Ge L ↔ ∀ x, IsAlgebraic K x → s x = x :=
  mem_fixingSubgroup_iff _

theorem isAlgebraic_iff_of_algebraic_base [Algebra.IsAlgebraic k k'] (x : Ω) : IsAlgebraic k' x ↔ IsAlgebraic k x :=
  ⟨fun h => h.restrictScalars k, fun h => h.extendScalars (algebraMap k k').injective⟩


theorem mem_adjoin_baseChange_of_mem {M : IntermediateField k Ω} {t : Finset Ω} (ht : adjoin k (t : Set Ω) = M) (x : Ω) (hx : x ∈ M) :
    x ∈ adjoin k' (t : Set Ω) :=
  (show adjoin k (t : Set Ω) ≤ (adjoin k' (t : Set Ω)).restrictScalars k from
    adjoin_le_iff.2 fun y hy => subset_adjoin k' _ hy) (ht ▸ hx)

theorem fixes_adjoin_baseChange_of_mem_Ge [Algebra.IsAlgebraic k k'] {M : IntermediateField k Ω} {t : Finset Ω} (ht : adjoin k (t : Set Ω) = M)
    (s : Ω ≃ₐ[M] Ω) (hs : s ∈ Ge M) (x : Ω) (hx : x ∈ adjoin k' (t : Set Ω)) : s x = x :=
  ringEquiv_fixes_adjoin_of_fixes_generators (F := k') s.toRingEquiv _ (fun c => (mem_Ge_iff_fixes_algebraic₂ s).1 hs _ (Algebra.IsAlgebraic.isAlgebraic c).algebraMap)
    (fun y hy => s.commutes ⟨y, ht ▸ subset_adjoin k _ hy⟩) x hx

theorem algebraicClosure_adjoin_baseChange_eq_bot [CharZero k] [IsAlgClosed Ω] [Algebra.IsAlgebraic k k'] {M : IntermediateField k Ω} {t : Finset Ω}
    (ht : adjoin k (t : Set Ω) = M) [Algebra.IsAlgebraic M Ω] (hb : algebraicClosure k M = ⊥) :
    algebraicClosure k' (adjoin k' (t : Set Ω)) = ⊥ := by
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  refine bot_unique fun x hx => ?_
  have hx' : IsAlgebraic k' (x : Ω) := IntermediateField.isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 hx)
  have hA : ∀ z : Ω, z ∈ algebraicClosure k Ω ↔ z ∈ algebraicClosure k' Ω := fun z => by
    rw [mem_algebraicClosure_iff, mem_algebraicClosure_iff]; exact (isAlgebraic_iff_of_algebraic_base (k := k) z).symm
  suffices hσ : ∀ σ : algebraicClosure k' Ω ≃ₐ[k'] algebraicClosure k' Ω,
      σ ⟨x.1, mem_algebraicClosure_iff.2 hx'⟩ = ⟨x.1, mem_algebraicClosure_iff.2 hx'⟩ by
    obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k')
      (⟨x.1, mem_algebraicClosure_iff.2 hx'⟩ : algebraicClosure k' Ω)).2 hσ
    refine mem_bot.2 ⟨c, Subtype.ext ?_⟩
    have e := congrArg Subtype.val hc
    exact e
  intro σ
  let σ0 : algebraicClosure k Ω ≃ₐ[k] algebraicClosure k Ω :=
    { toFun := fun z => ⟨(σ ⟨z.1, (hA _).1 z.2⟩ : Ω), (hA _).2 (σ _).2⟩
      invFun := fun z => ⟨(σ.symm ⟨z.1, (hA _).1 z.2⟩ : Ω), (hA _).2 (σ.symm _).2⟩
      left_inv := fun z => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by
        have e := congrArg Subtype.val (map_mul σ ⟨a.1, (hA _).1 a.2⟩ ⟨b.1, (hA _).1 b.2⟩)
        exact e)
      map_add' := fun a b => Subtype.ext (by
        have e := congrArg Subtype.val (map_add σ ⟨a.1, (hA _).1 a.2⟩ ⟨b.1, (hA _).1 b.2⟩)
        exact e)
      commutes' := fun a => Subtype.ext (by
        have e : (⟨(algebraMap k (algebraicClosure k Ω) a : Ω), (hA _).1 (algebraMap k (algebraicClosure k Ω) a).2⟩ :
            algebraicClosure k' Ω) = algebraMap k' (algebraicClosure k' Ω) (algebraMap k k' a) :=
          Subtype.ext (IsScalarTower.algebraMap_apply k k' Ω a)
        show (σ ⟨_, _⟩ : Ω) = _
        rw [e, σ.commutes]
        exact (IsScalarTower.algebraMap_apply k k' Ω a).symm) }
  obtain ⟨s, hs⟩ := restrictToConstants_surjective₂ M hb σ0
  have hsz : ∀ z : algebraicClosure k Ω, s z.1 = (σ0 z).1 := fun z => by rw [← hs]; rfl
  have hfix : s x.1 = x.1 := ringEquiv_fixes_adjoin_of_fixes_generators (F := k') s.toRingEquiv _ (fun c => by
      have e := hsz ⟨algebraMap k' Ω c, (hA _).2 (algebraMap k' (algebraicClosure k' Ω) c).2⟩
      refine e.trans ?_
      exact congrArg Subtype.val (σ.commutes c))
    (fun y hy => s.commutes ⟨y, ht ▸ subset_adjoin k _ hy⟩) x.1 x.2
  exact Subtype.ext ((hsz ⟨x.1, (hA _).2 (mem_algebraicClosure_iff.2 hx')⟩).symm.trans hfix)

theorem exists_conj_compatible_lift_of_isAlgebraic [CharZero k] [IsAlgClosed Ω] [Algebra.IsAlgebraic k k'] {Q : Type} [Group Q] [TopologicalSpace Q]
    {p : ℕ} [Fact p.Prime] (M : IntermediateField k Ω) (hM : Cv M ∅) (h : Ge M →* Q) (hc : Continuous h)
    (hs : Function.Surjective h) (hk : h.ker = MaxProPUnramifiedKernel M ∅ p) :
    ∃ (M' : IntermediateField k' Ω) (r : (Ω ≃ₐ[M'] Ω) →* (Ω ≃ₐ[M] Ω)) (h' : Ge M' →* Q),
      Cv M' ∅ ∧ Continuous h' ∧ Function.Surjective h' ∧ h'.ker = MaxProPUnramifiedKernel M' ∅ p ∧ (∀ s x, r s x = s x) ∧
      ∀ (s : Ω ≃ₐ[M'] Ω) (u v : Ge M'), v.1 = s * u.1 * s⁻¹ →
        ∃ u₀ v₀ : Ge M, h' u = h u₀ ∧ h' v = h v₀ ∧ v₀.1 = r s * u₀.1 * (r s)⁻¹ := by
  obtain ⟨⟨t, ht⟩, hd, hb, ha, -⟩ := hM
  have h1 : Algebra.trdeg k Ω = 1 := by rw [← trdeg_add_eq k M (A := Ω), hd, trdeg_eq_zero, add_zero]
  have h2 : Algebra.trdeg k' Ω = 1 := by
    rw [← h1, ← trdeg_add_eq k k' (A := Ω), trdeg_eq_zero (R := k) (A := k'), zero_add]
  obtain ⟨u, hu⟩ := (trdeg_ne_zero_iff.1 (hd ▸ one_ne_zero : Algebra.trdeg k M ≠ 0)).transcendental
  have hu' : Transcendental k' (u : Ω) := fun h =>
    hu (IntermediateField.isAlgebraic_iff.2 ((isAlgebraic_iff_of_algebraic_base (k := k) (k' := k') _).1 h))
  obtain ⟨h3, h4⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h2 (adjoin k' (t : Set Ω)) (mem_adjoin_baseChange_of_mem ht u.1 u.2) hu'
  have hb' := algebraicClosure_adjoin_baseChange_eq_bot (k' := k') ht hb
  obtain ⟨r, rc, hr⟩ := exists_continuous_galois_hom_toRingEquiv_eq (L := M) (L' := adjoin k' (t : Set Ω)) (mem_adjoin_baseChange_of_mem ht)
  have hr1 : ∀ s x, r s x = s x := fun s x => DFunLike.congr_fun (hr s) x
  let M' := adjoin k' (t : Set Ω)
  let ρ : Ge M' →* Ge M := (r.comp (Ge M').subtype).codRestrict (Ge M) fun s =>
    (mem_Ge_iff_fixes_algebraic₂ _).2 fun x hx => by
      show r s.1 x = x
      rw [hr1]; exact (mem_Ge_iff_fixes_algebraic₂ s.1).1 s.2 x ((isAlgebraic_iff_of_algebraic_base (k := k) (k' := k') x).2 hx)
  have ρc : Continuous ρ := (rc.comp continuous_subtype_val).subtype_mk _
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
  refine ⟨M', r, h.comp ρ, ⟨⟨t, rfl⟩, h3, hb', h4, Set.finite_empty⟩, hc.comp ρc, fun q => ?_, ?_, hr1, ?_⟩
  · obtain ⟨s, rfl⟩ := hs q
    exact ⟨ι1 s, by rw [MonoidHom.comp_apply, e2]⟩
  · apply le_antisymm
    · intro x hx
      have hx1 : ρ x ∈ MaxProPUnramifiedKernel M ∅ p := hk ▸ hx
      have hx2 := maxProPUnramifiedKernel_le_comap (Fact.out : p.Prime) (fun y => (isAlgebraic_iff_of_algebraic_base (k := k) (k' := k') y).symm) ι1 ι1c (fun _ _ => rfl) hx1
      rwa [Subgroup.mem_comap, e1] at hx2
    · intro x hx
      have hx2 := maxProPUnramifiedKernel_le_comap (Fact.out : p.Prime) (fun y => isAlgebraic_iff_of_algebraic_base (k := k) (k' := k') y) ρ ρc (fun s x => hr1 _ _) hx
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, hk]
      exact hx2
  · intro s u v huv
    refine ⟨ρ u, ρ v, rfl, rfl, ?_⟩
    show r v.1 = r s * r u.1 * (r s)⁻¹
    rw [huv, map_mul, map_mul, map_inv]

end

theorem curveChangeOfConstants_holds : CurveChangeOfConstants := by
  rintro p _ Q k κ k' κ' _ _ _ _ _ _ _ _ _ _ f ι R R' hι hR ⟨Ω, _, _, _, M, θ, h, cv, hc, hs, hk, H⟩
  let _ : Algebra k k' := f.toAlgebra
  let g : k' →ₐ[k] κ := { ι.symm.toRingHom.comp (algebraMap k' κ') with commutes' := fun a => ι.symm_apply_eq.2 (hι a).symm }
  let _ : Algebra k' Ω := (θ.comp g).toRingHom.toAlgebra
  have : IsScalarTower k k' Ω := IsScalarTower.of_algebraMap_eq fun a => ((θ.comp g).commutes a).symm
  have : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.of_injective g g.injective
  obtain ⟨M', r, h', c1, c2, c3, c4, c5, c6⟩ := exists_conj_compatible_lift_of_isAlgebraic (k' := k') M cv h hc hs hk
  refine ⟨Ω, _, _, inferInstance, M', { θ.toRingHom.comp ι.symm.toRingHom with commutes' := fun _ => rfl }, h', c1, c2, c3, c4, fun s σ' c a b => ?_⟩
  let σ : κ ≃ₐ[k] κ := { (ι.trans σ'.toRingEquiv).trans ι.symm with
    commutes' := fun a => ι.symm_apply_eq.2 (show σ' (ι _) = _ by rw [hι, σ'.commutes]) }
  obtain ⟨q, hq⟩ := H (r s) σ c (fun y => (a (ι y)).trans (show s (θ (ι.symm (ι y))) = _ by rw [ι.symm_apply_apply, c5]))
    (hR σ σ' c (fun y => ι.apply_symm_apply _) b)
  refine ⟨q, fun u v e => ?_⟩
  obtain ⟨u₀, v₀, e1, e2, e3⟩ := c6 s u v e
  rw [e1, e2, hq u₀ v₀ e3]
end ProPGrothendieck.SurfaceActionWeightCriterion
