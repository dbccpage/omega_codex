import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.NumberFieldCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.QuotientExtensionGroup

noncomputable section
namespace ProPGrothendieck.OpenImageReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.FreeGroupTowers
open ProPGrothendieck.HigherDimensionalSources (HasVarietySource)
section
variable {p : ℕ} [Fact p.Prime] {P : Set ℕ} {K k Q E : Type} [Field K] [CharZero K] [Field k] [Algebra K k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {j : Q →* E} {π : E →* (k ≃ₐ[K] k)}
omit [CharZero K] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] in
theorem fm_subgroupComap (sf : ProSigmaFreeSchreier) (h : IsProSigmaExtension p P j π) {R : Subgroup E} (o : IsOpen (R : Set E)) : IsProSigmaExtension p P (j.subgroupComap R) (π.comp R.subtype) :=
  ⟨(sf p P Q h.1 _ (o.preimage h.2.1)).1, (h.2.1.comp continuous_subtype_val).subtype_mk _, fun _ _ e => Subtype.ext (h.2.2.1 (congrArg Subtype.val e)),
    SetLike.ext fun x => ⟨fun m => let ⟨y, e⟩ := h.2.2.2.le m; ⟨⟨y, (show j y ∈ R from e ▸ x.2)⟩, Subtype.ext e⟩, fun ⟨y, e⟩ => h.2.2.2.ge ⟨y, congrArg Subtype.val e⟩⟩⟩
theorem compactSpace_open_subgroup {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {R : Subgroup G} (o : IsOpen (R : Set G)) : CompactSpace R :=
  isCompact_iff_compactSpace.1 (R.isClosed_of_isOpen o).isCompact
variable {Ω Ω' : Type} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω]
  [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] {M : IntermediateField K Ω'} [Algebra.IsAlgebraic M Ω']
theorem comap_range_eq_geometric_group {K k Q E Ω : Type} [Field K] [Field k] [Algebra K k] [Group Q] [Group E] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} {j : Q →* E}
    {π : E →* (k ≃ₐ[K] k)} (jk : π.ker = j.range) {e : algebraicClosure K Ω ≃ₐ[K] k} {φ : (Ω ≃ₐ[L] Ω) →* E}
    (g : ∀ (s : Ω ≃ₐ[L] Ω) (x y : algebraicClosure K Ω), (y : Ω) = s x → e y = π (φ s) (e x)) : j.range.comap φ = Ge L := SetLike.ext fun s => by
  rw [Subgroup.mem_comap, ← jk, MonoidHom.mem_ker, hs_mem]
  refine ⟨fun h z hz => ?_, fun h => AlgEquiv.ext (e.surjective.forall.2 fun c => (g s c c (h _ (mem_algebraicClosure_iff.1 c.2)).symm).symm)⟩
  have := g s ⟨z, mem_algebraicClosure_iff.2 hz⟩ ⟨s z, mem_algebraicClosure_iff.2 (isAlgebraic_algEquiv_apply₂ s hz)⟩ rfl
  rw [h] at this
  exact congrArg Subtype.val (e.injective this)
omit [T2Space Q] [IsTopologicalGroup Q] [TotallyDisconnectedSpace Q] [CompactSpace E] [TotallyDisconnectedSpace E] in
theorem exists_algHom_inducing_group_map (h : IsProSigmaExtension p P j π) (sp : IsSubPadic p K) (na : ∃ x y : Q, x * y * x⁻¹ * y⁻¹ ∉ primeSetResidualKernel {p} {1}) {A : Finset Ω} {e : algebraicClosure K Ω ≃ₐ[K] k} {φ : (Ω ≃ₐ[L] Ω) →* E}
    (a1 : L = adjoin K (A : Set Ω)) (a2 : Continuous φ) (a3 : IsOpen (φ.range : Set E))
    (a4 : ∀ (s : Ω ≃ₐ[L] Ω) (x y : algebraicClosure K Ω), (y : Ω) = s x → e y = π (φ s) (e x))
    (a5 : ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1)
    {D} {i : (Ω' ≃ₐ[M] Ω') →* E} {e' : algebraicClosure K Ω' ≃ₐ[K] k} (b1 : M.FG) (b2 : Algebra.trdeg K M = 1) (b3 : D.Finite) (b4 : Continuous i)
    (b5 : Function.Surjective i) (b6 : i.ker = (NuS M D P).map (Ge M).subtype)
    (b7 : ∀ (t : Ω' ≃ₐ[M] Ω') (x y : algebraicClosure K Ω'), (y : Ω') = t x → e' y = π (i t) (e' x)) :
    ∃! f : M →ₐ[K] L, ∃ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e.symm (e' x)) ∧ (∀ z : M, θ z = f z) ∧
      ∀ s t, (∀ x, θ (t x) = s (θ x)) → i t = φ s := by
  obtain ⟨⟨p2, pP, -⟩, j1, j2, jk⟩ := h
  have ge := comap_range_eq_geometric_group jk b7
  obtain ⟨r, hr⟩ := exists_geometricGroup_hom_of_comap_range_eq j2 ge
  have rc : Continuous r := (j1.isClosedEmbedding j2).isEmbedding.continuous_iff.2 ((b4.comp continuous_subtype_val).congr fun s => (hr s).symm)
  have rs : Function.Surjective r := fun y => let ⟨s, o⟩ := b5 (j y); ⟨⟨s, ge.le ⟨y, o.symm⟩⟩, j2 ((hr _).trans o)⟩
  refine hs_main p P K Ω Ω' E L M D A (e'.trans e.symm) φ i p2 pP sp a1 b1 b2 b3 b4 b5 b6 ?_ a2 a3 a5 fun s t o x y u => ?_
  · obtain ⟨x, y, n⟩ := na
    obtain ⟨x, rfl⟩ := rs x
    obtain ⟨y, rfl⟩ := rs y
    refine ⟨x, y, fun m => n ?_⟩
    rw [klE] at m b6
    simpa using klA (J := {1}) r rc (fun s o => j2 ((hr s).trans ((b6.ge ⟨s, Subgroup.mem_sInf.2 fun _ v => v.2.2.2 o, rfl⟩).trans (map_one j).symm))) m
  · have := a4 s (e.symm (e' x)) (restrictToConstants L s (e.symm (e' x))) rfl
    rw [e.apply_symm_apply, o, ← b7 t x y u] at this
    exact congrArg Subtype.val (e.symm_apply_eq.2 this.symm)
end
def LevelExtensionCondition (S : ExtensionCondition₂) : ExtensionCondition₂ := fun p _ _ K k _ E _ _ _ _ _ _ _ j π => ∃ (F G : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
  (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G)
  (_ : TotallyDisconnectedSpace G) (i : F →* G) (ρ : G →* (k ≃ₐ[K] k)) (m : E →* G), IsProSigmaExtension p {p} i ρ ∧ Continuous m ∧ Function.Surjective m ∧ ρ.comp m = π ∧
    m.ker = (primeSetResidualKernel {p} {1}).map j ∧ S p {p} K k F G i ρ
def Gd (S : ExtensionCondition₂) : Prop := ForallProSigmaExtensions fun p _ P K k Q E _ _ _ _ _ _ _ j π => S p P K k Q E j π → IsSubPadic p K ∧ IsSurfaceOrFreeProSigma P Q ∧ ∀ W : Subgroup E, IsOpen (W : Set E) →
  S p P K k _ W (j.subgroupComap W) (π.comp W.subtype) ∧ ∃ R ≤ W, IsOpen (R : Set E) ∧ LevelExtensionCondition S p P K k _ R (j.subgroupComap R) (π.comp R.subtype)
theorem source_dimension_one_of_source (gp : SurfaceOrFreeGroupProperties) (ep : FinitelyGeneratedNormalTrivial) (dm : SourceDimensionReduction) {b S} (on : SurjectiveCurveCase b S) (gd : Gd S) : ForallProSigmaExtensions fun p _ P K k Q E _ _ _ _ _ _ _ j π => IsSurfaceOrFreeProSigma P Q → LevelExtensionCondition S p P K k Q E j π →
    ∀ n, HasVarietySource π ⊤ n → HasVarietySource π ⊤ 1 := by
  classical
  rintro p _ P K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j _ fm cl ⟨F, G, _, _, _, _, _, _, _, _, _, _, _, _, i, ρ, m, f0, m1, m2, rfl, m4, s0⟩ n
    ⟨Ω, _, _, _, L, _, A, e, φ, a1, a2, a3, a4, a5, a6⟩
  obtain ⟨sp, c0, -⟩ := gd p _ K k F G i ρ f0 s0
  obtain ⟨⟨s, fg⟩, -, -, na⟩ := gp p _ F f0.1 c0
  have r0 : (m.comp φ).range = ⊤ := by rw [MonoidHom.range_comp, a4, ← MonoidHom.range_eq_map, m.range_eq_top.2 m2]
  have u0 := fun V a b s c => show m.comp φ s = 1 by rw [MonoidHom.comp_apply, a6 V a b s c, map_one]
  obtain _ | n := n
  · have : Algebra.IsAlgebraic K L := trdeg_eq_zero_iff.1 (by simpa using a2)
    have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K L Ω
    obtain ⟨x, y, h⟩ := na
    obtain ⟨u, hu⟩ := r0.ge (Subgroup.mem_top (i x))
    obtain rfl : u = 1 := AlgEquiv.ext fun z => (hs_mem u).1 ((comap_range_eq_geometric_group f0.2.2.2 (φ := m.comp φ) a5).le ⟨x, hu.symm⟩) z (Algebra.IsAlgebraic.isAlgebraic z)
    rw [map_one, eq_comm, map_eq_one_iff i f0.2.2.1] at hu
    exact (h (by simp [hu])).elim
  obtain ⟨H, h1, h3⟩ := HigherDimensionalSources.fr p F s ⊤ (exists_index_openSubgroup_eq_pow_of_proP Fact.out fun U o _ => have := U.quotient_finite_of_isOpen o
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Subgroup.index_ne_zero_of_finite (f0.1.2.2 ⟨⟨U, o⟩, ‹_›⟩ _)⟩) fg.symm isOpen_univ
  have ⟨_, j1, j2, jk⟩ := f0
  rw [(j1.isClosedEmbedding j2).isInducing.nhds_eq_comap, map_one] at h1
  obtain ⟨H', k1, k2⟩ := h1
  have ind : ∀ n, HasVarietySource ρ ⊤ (n + 1) → HasVarietySource ρ ⊤ 1 := fun n => by
    induction n with
    | zero => exact id
    | succ n ih =>
      refine fun h => ih (HigherDimensionalSources.higherDimensionalSource_ST K _ G ρ _ H' n k1 (fun Z z1 z2 z3 g hg => ?_) h)
      obtain ⟨g, rfl⟩ := jk.le hg.2
      refine h3 (Z.comap i) le_top (z2.preimage j1) (fun d hd => ?_) trivial
      obtain ⟨z, a, b⟩ := z3 (i d) ⟨hd, jk.ge ⟨d, rfl⟩⟩
      obtain ⟨z, rfl⟩ := jk.le (z1 a).2
      exact ⟨z, a, k2 (by simpa using b)⟩
  obtain ⟨Ω', _, _, _, M, _, D, i', e', b1, b2, b3, -, b4, b5, b6, b7⟩ := on p _ K k F G i ρ f0 s0
    (ind n ⟨Ω, _, _, ‹_›, L, ‹_›, A, e, m.comp φ, a1, a2, m1.comp a3, r0, a5, u0⟩)
  obtain ⟨f, ⟨θ, -, t2, t3⟩, -⟩ := exists_algHom_inducing_group_map f0 sp na a1 (m1.comp a3) (r0 ▸ isOpen_univ) a5 u0 b1 b2 b3 b4 b5 b6 b7
  obtain ⟨z, hz⟩ : ∃ z : M, Transcendental K z := by
    by_contra! h
    rw [trdeg_eq_zero_iff.2 ⟨fun z => not_not.1 (h z)⟩] at b2
    exact zero_ne_one b2
  have z1 : Transcendental K (z : Ω') := fun a => hz (isAlgebraic_iff.2 a)
  have al := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem ((klT (L := M)).symm.trans b2) _ (mem_adjoin_simple_self K _) z1).2
  have dn : ∀ n, HasSourceWithFibreIn (ρ.comp m) m.ker (n + 1) → HasSourceWithFibreIn (ρ.comp m) m.ker 1 := fun n => by
    induction n with
    | zero => exact id
    | succ n ih =>
      refine fun h => ih (dm p K k E _ _ n sp (fun N le nN ⟨B, hB⟩ => ?_) h)
      have ce := fm.2.1.isClosedEmbedding fm.2.2.1
      have l2 : N ≤ j.range := le.trans (m4 ▸ Subgroup.map_le_range _ _)
      rw [← Subgroup.map_comap_eq_self l2, ep p P Q fm.1 cl (N.comap j) inferInstance ⟨B.preimage j fm.2.2.1.injOn, ?_⟩ ?_, Subgroup.map_bot]
      · apply Subgroup.map_injective fm.2.2.1
        apply SetLike.coe_injective
        rw [Subgroup.map_comap_eq_self l2, Subgroup.coe_map, Subgroup.topologicalClosure_coe, ← ce.closure_image_eq, ← Subgroup.coe_map,
          MonoidHom.map_closure, Finset.coe_preimage, Set.image_preimage_eq_of_subset fun x m =>
            l2 (hB ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_closure m)), hB, Subgroup.topologicalClosure_coe]
      · exact fun x m => (Subgroup.mem_map_iff_mem fm.2.2.1).1 (m4.le (le m))
  obtain ⟨Ω, _, _, _, L, _, A, e, φ, h, -⟩ := dn n ⟨Ω, _, _, ‹_›, L, ‹_›, A, e, φ, ⟨a1, a2, a3, a4, a5, a6⟩, θ z, t2 z ▸ (f z).2,
    fun a => z1 ((isAlgebraic_algHom_iff θ θ.toRingHom.injective).1 a), fun s o => ((map_one i').symm.trans (t3 s 1 fun y => (o _ (
      ((al.isAlgebraic y).isIntegral.map_of_comp_eq ((θ.toRingHom.comp (algebraMap K⟮(z : Ω')⟯ Ω')).codRestrict K⟮θ z⟯ fun c =>
        (adjoin_simple_le_iff.2 (mem_adjoin_simple_self K (θ z)) : _ ≤ K⟮θ z⟯.comap θ) c.2) θ.toRingHom rfl).isAlgebraic)).symm)).symm⟩
  exact ⟨Ω, _, _, ‹_›, L, ‹_›, A, e, φ, h⟩
theorem at_of (sf : ProSigmaFreeSchreier) (gp : SurfaceOrFreeGroupProperties) (ep : FinitelyGeneratedNormalTrivial) (dm : SourceDimensionReduction) (sh : FiniteCoversOfSource) (ex : CurveGroupOfOpenNormalSubgroup) {b S} (on : SurjectiveCurveCase b S) (gd : Gd S) : OpenSubgroupCriterion b S := by
  intro p _ P K Ω Q E _ _ _ _ _ L _ A _ _ _ _ _ _ _ _ _ _ j π φ p2 pP hP j1 j2 jk ps hA f1 f2 f3 f4 hS
  have fm : IsProSigmaExtension p P j π := ⟨⟨p2, pP, hP⟩, j1, j2, jk⟩
  have f5 : ∀ (s : Ω ≃ₐ[L] Ω) (x y : algebraicClosure K Ω), (y : Ω) = s x → AlgEquiv.refl (R := K) y = π (φ s) (AlgEquiv.refl (R := K) x) :=
    fun s x y h => Subtype.ext (h.trans (f3 s x).symm)
  obtain ⟨sp, cl, g⟩ := gd p P K _ Q E j π fm hS
  obtain ⟨-, tf, sl, na⟩ := gp p P Q fm.1 cl
  have : Algebra.EssFiniteType K L := essFiniteType_iff.2 ⟨A, hA.symm⟩
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 ((finTrdeg_iff_trdeg (K := K) (L := L)).1 inferInstance)
  obtain ⟨-, R, le, o, lv⟩ := g _ f2
  have := compactSpace_open_subgroup o
  have := compactSpace_open_subgroup (R := R.comap j) (o.preimage j1)
  have fR := fm_subgroupComap sf fm o
  obtain ⟨Ω1, _, _, _, L1, _, A1, e1, ψ, a1, a2, a3, a4, a5, a6⟩ := source_dimension_one_of_source gp ep dm on gd p P K _ _ R _ _ fR (gd p P K _ _ R _ _ fR (g R o).1).2.1 lv n
    (sh p P K _ Q E j π fm _ R n le o ⟨Ω, _, _, ‹_›, L, ‹_›, A, .refl, φ, hA, hn, f1, rfl, f5, f4⟩)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o R.one_mem
  have o1 : IsOpen (N.toSubgroup : Set E) := N.isOpen
  have := compactSpace_open_subgroup o1
  have := compactSpace_open_subgroup (R := N.toSubgroup.comap j) (o1.preimage j1)
  have fN := fm_subgroupComap sf fm o1
  obtain ⟨Ω', _, _, _, M, _, D, i, e, b1, b2, b3, b0, b4, b5, b6, b7⟩ := ex p P K _ Q E j π fm sp tf sl _ b N.isNormal' o1
    (gp p P _ fN.1 (gd p P K _ _ _ _ _ fN (g _ o1).1).2.1).2.2.2 (on p P K _ _ _ _ _ fN (g _ o1).1 (sh p P K _ Q E j π fm R _ 1 hN o1
      ⟨Ω1, _, _, ‹_›, L1, ‹_›, A1, e1, R.subtype.comp ψ, a1, a2, continuous_subtype_val.comp a3,
        by rw [MonoidHom.range_comp, a4, ← MonoidHom.range_eq_map, Subgroup.range_subtype], a5, fun V a b s c => congrArg Subtype.val (a6 V a b s c)⟩))
  refine ⟨Ω', _, _, ‹_›, M, D, i, e, ⟨b1, b2, bot_unique fun z hz => ?_, ‹_›, b3⟩, b0, b4, b5, b6, b7, exists_algHom_inducing_group_map fm sp na hA f1 f2 f5 f4 b1 b2 b3 b4 b5 b6 b7⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsGalois K (algebraicClosure K Ω) := {}
  let y : algebraicClosure K Ω' := ⟨z, mem_algebraicClosure_iff.2 (isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 hz))⟩
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (e y)).2 fun σ => by
    obtain ⟨t, rfl⟩ := (ps.comp b5) σ
    exact (b7 t y y (t.commutes z).symm).symm
  exact ⟨c, Subtype.ext (congrArg Subtype.val (e.injective ((e.commutes c).trans hc)) :)⟩
section
variable (sc : SchreierForClosedSurfaces) (sf : ProSigmaFreeSchreier) (q0 : Q0) (ho : ConditionPassesToOpenSubgroups)
theorem sp_of_lk {p : ℕ} [Fact p.Prime] {K k : Type} [Field K] [Field k] [Algebra K k] {ι : k →+* PadicAlgCl p} (h : MapsIntoFinitePadicExtension₂ p K ι) : IsSubPadic p K := by
  have : FiniteDimensional ℚ_[p] _ := h
  exact ⟨adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K _ c)), _, _, intermediateField_fg_of_finiteDimensional ⊤,
    ⟨(ι.comp (algebraMap K _)).codRestrict _ fun c => subset_adjoin _ _ ⟨c, rfl⟩⟩⟩
theorem subPadic_of_finitely_generated (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharZero K] : (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → IsSubPadic p K := fun ⟨s, o⟩ =>
  vs_holds₂ p ℚ K ⟨s, top_unique fun _ _ => (Subfield.closure_le (t := (adjoin ℚ (s : Set K)).toSubfield)).2 (subset_adjoin _ _) (o.ge trivial)⟩ (sp_of_numberField p ℚ)
include sf in
theorem gd_of_open_subgroup_stable {S : ExtensionCondition₂} (h1 : ForallProSigmaExtensions fun p _ P K k Q E _ _ _ _ _ _ _ j π => S p P K k Q E j π → IsSubPadic p K ∧ IsSurfaceOrFreeProSigma P Q ∧ LevelExtensionCondition S p P K k Q E j π ∧
    ∀ W : Subgroup E, IsOpen (W : Set E) → S p P K k _ W (j.subgroupComap W) (π.comp W.subtype)) : Gd S := by
  intro p _ P K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π fm s
  obtain ⟨a, b, -, c⟩ := h1 p P K k Q E j π fm s
  refine ⟨a, b, fun W o => ⟨c W o, W, le_rfl, o, ?_⟩⟩
  have := compactSpace_open_subgroup o
  have := compactSpace_open_subgroup (R := W.comap j) (o.preimage fm.2.1)
  exact (h1 p P K k _ W _ _ (fm_subgroupComap sf fm o) (c W o)).2.2.1
include sf q0
section
include sc
theorem good_E : Gd sE := gd_of_open_subgroup_stable sf (by
  rintro p _ P K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π fm ⟨sp, g, a, b, h, U, u⟩
  obtain ⟨F, G, _, _, _, _, _, _, _, _, _, _, _, _, i, ρ, m, f0, m1, m2, rfl, m4, c, -⟩ := q0 p P K k Q E j π fm
  obtain ⟨a0, b0, h0, c⟩ := c g a b h
  refine ⟨sp, .inl ⟨g, a, b, h⟩, ⟨F, G, _, _, ‹_›, ‹_›, ‹_›, ‹_›, _, _, ‹_›, ‹_›, ‹_›, ‹_›, i, ρ, m, f0, m1, m2, rfl, m4, sp, g, a0, b0, h0,
    ⟨_, ProSigmaSurfaceGroups.res_open m m1 m2 U.isOpen⟩, by rintro _ ⟨s, o, rfl⟩; exact (c s _).1 (u s o)⟩, fun W o => ?_⟩
  obtain ⟨n, a', b', h', c⟩ := sc p P K k Q E j _ fm g a b W h o
  exact ⟨sp, n, a', b', h', U.comap W.subtype continuous_subtype_val, fun s o => (c s _).1 (u s o)⟩)
theorem good_L : Gd sL := gd_of_open_subgroup_stable sf (by
  rintro p _ P K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π fm ⟨ι, l, g, a, b, h, u⟩
  obtain ⟨F, G, _, _, _, _, _, _, _, _, _, _, _, _, i, ρ, m, f0, m1, m2, rfl, m4, c, -⟩ := q0 p P K k Q E j π fm
  obtain ⟨a0, b0, h0, c⟩ := c g a b h
  refine ⟨sp_of_lk l, .inl ⟨g, a, b, h⟩, ⟨F, G, _, _, ‹_›, ‹_›, ‹_›, ‹_›, _, _, ‹_›, ‹_›, ‹_›, ‹_›, i, ρ, m, f0, m1, m2, rfl, m4, ι, l, g, a0, b0, h0,
    fun U => let ⟨s, o, v, w⟩ := u (U.comap m m1); ⟨m s, o, v, mt (c s _).2 w⟩⟩, fun W o => ?_⟩
  obtain ⟨n, a', b', h', c⟩ := sc p P K k Q E j _ fm g a b W h o
  refine ⟨ι, l, n, a', b', h', fun U => ?_⟩
  obtain ⟨_, ⟨s, o, rfl⟩, v, w⟩ := u ⟨U.toSubgroup.map W.subtype, o.isOpenMap_subtype_val _ U.isOpen⟩
  exact ⟨s, o, v, mt (c s _).2 w⟩)
theorem good_marked_group_instance : Gd sG := gd_of_open_subgroup_stable sf (by
  rintro p _ P K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π fm ⟨l, g, a, b, h⟩
  obtain ⟨F, G, _, _, _, _, _, _, _, _, _, _, _, _, i, ρ, m, f0, m1, m2, rfl, m4, c, -⟩ := q0 p P K k Q E j π fm
  obtain ⟨a0, b0, h0, -⟩ := c g a b h
  refine ⟨subPadic_of_finitely_generated p l, .inl ⟨g, a, b, h⟩, ⟨F, G, _, _, ‹_›, ‹_›, ‹_›, ‹_›, _, _, ‹_›, ‹_›, ‹_›, ‹_›, i, ρ, m, f0, m1, m2, rfl, m4, l, g, a0, b0, h0⟩, fun W o => ?_⟩
  obtain ⟨n, a', b', h', -⟩ := sc p P K k Q E j _ fm g a b W h o
  exact ⟨l, n, a', b', h'⟩)
end
theorem good_H₂ : Gd sH := gd_of_open_subgroup_stable sf (by
  rintro p _ P K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π fm ⟨l, r, a, h⟩
  obtain ⟨F, G, _, _, _, _, _, _, _, _, _, _, _, _, i, ρ, m, f0, m1, m2, rfl, m4, -, c⟩ := q0 p P K k Q E j π fm
  exact ⟨subPadic_of_finitely_generated p l, .inr ⟨r, a, h⟩, ⟨F, G, _, _, ‹_›, ‹_›, ‹_›, ‹_›, _, _, ‹_›, ‹_›, ‹_›, ‹_›, i, ρ, m, f0, m1, m2, rfl, m4, l, r, (c r a h).1⟩,
    fun W o => ⟨l, _, (sf p P Q fm.1 _ (o.preimage fm.2.1)).2 r a h⟩⟩)
include ho
theorem exists_free_hasTopPowerWeightCofinally (T : ∀ (p : ℕ) [Fact p.Prime] (K k : Type) [Field K] [Field k] [Algebra K k], ((k ≃ₐ[K] k) → Prop) → Prop)
    (hT : ∀ p i K k a b c I, @T p i K k a b c I → @IsSubPadic p i K a) : Gd fun p _ P K k Q _ _ _ _ _ _ _ _ j π => ∃ I, T p K k I ∧ ∃ (r : ℕ) (a : Fin r → Q), FeS P a ∧
      HasTopPowerWeightCofinally p r (fun s c => I (π s) ∧ IsConjugationBy₂ j s c) fun s => ck p (π s) := by
  rintro p _ P K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π fm ⟨I, t, r, a, h, c⟩
  refine ⟨hT _ _ _ _ _ _ _ _ t, .inr ⟨r, a, h⟩, fun W o => ?_⟩
  obtain ⟨c1, R, le, o1, c2⟩ := ho p P K k Q E j π fm r _ _ W o c
  obtain ⟨a1, h1⟩ := (sf p P Q fm.1 (W.comap j) (o.preimage fm.2.1)).2 r a h
  obtain ⟨a2, h2⟩ := (sf p P Q fm.1 (R.comap j) (o1.preimage fm.2.1)).2 r a h
  have := compactSpace_open_subgroup o1
  have := compactSpace_open_subgroup (R := R.comap j) (o1.preimage fm.2.1)
  obtain ⟨F, G, _, _, _, _, _, _, _, _, _, _, _, _, i, ρ, m, f0, m1, m2, m3, m4, -, c⟩ := q0 p P K k _ R _ _ (fm_subgroupComap sf fm o1)
  obtain ⟨⟨a0, h0⟩, c⟩ := c _ a2 h2
  exact ⟨⟨I, t, _, a1, h1, c1⟩, R, le, o1, F, G, _, _, ‹_›, ‹_›, ‹_›, ‹_›, _, _, ‹_›, ‹_›, ‹_›, ‹_›, i, ρ, m, f0, m1, m2, m3, m4, I, t, _, a0, h0, c I (ck p) c2⟩
theorem good_base_case : Gd sS := by
  convert exists_free_hasTopPowerWeightCofinally sf q0 ho (fun p _ K _ _ _ _ I => I = (fun _ => True) ∧ IsSubPadic p K) fun _ _ _ _ _ _ _ _ h => h.2
  simp only [sS, and_assoc, exists_eq_left, true_and]
theorem good_F₂ : Gd sF := by
  convert exists_free_hasTopPowerWeightCofinally sf q0 ho (fun p _ K _ _ _ _ I => ∃ ι, I = IsPadicInertiaElement p ι ∧ MapsIntoFinitePadicExtension₂ p K ι) fun _ _ _ _ _ _ _ _ ⟨_, h⟩ => sp_of_lk h.2
  exact ⟨fun ⟨ι, l, h⟩ => ⟨_, ⟨ι, rfl, l⟩, h⟩, fun ⟨_, ⟨ι, rfl, l⟩, h⟩ => ⟨ι, l, h⟩⟩
include sc in
theorem six_cases_of_surjectiveCurveCase (gp : SurfaceOrFreeGroupProperties) (ep : FinitelyGeneratedNormalTrivial) (dm : SourceDimensionReduction) (sh : FiniteCoversOfSource) (ex : CurveGroupOfOpenNormalSubgroup) : (SurjectiveCurveCase True sE → OpenSubgroupCriterionTrueCase) ∧ (SurjectiveCurveCase True sL → OpenSubgroupCriterionFirstCase) ∧ (SurjectiveCurveCase True sG → OpenSubgroupCriterionSecondCase) ∧
    (SurjectiveCurveCase False sS → OpenSubgroupCriterionThirdCase) ∧ (SurjectiveCurveCase False sF → OpenSubgroupCriterionFalseCase) ∧ (SurjectiveCurveCase False sH → OpenSubgroupCriterionFifthCase) :=
  ⟨(at_of sf gp ep dm sh ex · (good_E sc sf q0)), (at_of sf gp ep dm sh ex · (good_L sc sf q0)), (at_of sf gp ep dm sh ex · (good_marked_group_instance sc sf q0)),
    (at_of sf gp ep dm sh ex · (good_base_case sf q0 ho)), (at_of sf gp ep dm sh ex · (good_F₂ sf q0 ho)), (at_of sf gp ep dm sh ex · (good_H₂ sf q0))⟩
end
end ProPGrothendieck.OpenImageReduction
