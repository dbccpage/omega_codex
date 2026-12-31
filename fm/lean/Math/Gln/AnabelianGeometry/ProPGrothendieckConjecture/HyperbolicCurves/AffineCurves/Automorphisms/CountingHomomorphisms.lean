import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtensionStabilizers.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.OpenCurveFreeGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField geometricFunctionFieldInclusion)
def bcN (G : Type) [Group G] (n s : ℕ) : ℕ := if s = 0 then Nat.card {a : (Fin n → G) × (Fin n → G) // ProPGrothendieck.rel a.1 a.2 = 1} else Nat.card G ^ (2 * n + (s - 1))
theorem homCount_mono (G : Type) [Group G] [Finite G] (n : ℕ) {s s' : ℕ} (h : s' ≤ s) : bcN G n s' ≤ bcN G n s := by
  have o : 0 < Nat.card G := Nat.card_pos
  unfold bcN
  split_ifs with a b b
  · rfl
  · refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans ?_
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right o (by omega)
  · omega
  · exact Nat.pow_le_pow_right o (by omega)
theorem finite_and_card_continuous_homs_eq_card_subtype {Γ E G A : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] [Group E] [TopologicalSpace E] [T2Space E] [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite A]
    {π : Γ →* E} (c : Continuous π) (s : Function.Surjective π) (f : (E →* G) → A) (R : A → Prop) (h1 : ∀ t, R (f t)) (h2 : ∀ a, R a → ∃! t : E →* G, IsLocallyConstant t ∧ f t = a) :
    Finite {t : Γ →* G // Continuous t ∧ π.ker ≤ t.ker} ∧ Nat.card {t : Γ →* G // Continuous t ∧ π.ker ≤ t.ker} = Nat.card {a // R a} := by
  choose T a b using fun a : {a // R a} => h2 a.1 a.2
  have : Function.Bijective fun x => (⟨(T x).comp π, (a x).1.continuous.comp c, fun u o => by simp [MonoidHom.mem_ker.1 o]⟩ : {t : Γ →* G // Continuous t ∧ π.ker ≤ t.ker}) := by
    refine ⟨fun x y e => Subtype.ext ?_, fun ⟨t, u, v⟩ => ?_⟩
    · rw [← (a x).2, ← (a y).2, (MonoidHom.cancel_right s).1 (congrArg Subtype.val e)]
    · obtain ⟨q, hq, e⟩ := CurveSurfaceGroup.as_lift π t c s u fun _ o => v o
      exact ⟨⟨f q, h1 q⟩, Subtype.ext (MonoidHom.ext fun z => (DFunLike.congr_fun (b ⟨f q, h1 q⟩ q ⟨(IsLocallyConstant.iff_continuous _).2 hq, rfl⟩) _).symm.trans (e z))⟩
  exact ⟨.of_surjective _ this.2, (Nat.card_eq_of_bijective _ this).symm⟩
theorem card_unramified_continuous_homs_eq_homCount {p : ℕ} [Fact p.Prime] {P : Set ℕ} {K Ω G : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)]
    [IsAlgClosed (algebraicClosure K Ω)] {L : IntermediateField K Ω} {C : Set (ValuationSubring L)} (hC : ProPGrothendieck.Cv L C) (hι : Nonempty (algebraicClosure K Ω →+* PadicAlgCl p)) {n : ℕ}
    (hn : ProPGrothendieck.IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField L) n) {S : Finset (Place (algebraicClosure K Ω) (GeometricFunctionField L))} (hS : ∀ V, V ∈ S ↔ V.1.comap (geometricFunctionFieldInclusion L) ∈ C)
    [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] (hG : ∀ q, q.Prime → q ∣ Nat.card G → q ∈ P) :
    Finite {t : ProPGrothendieck.Ge L →* G // Continuous t ∧ NuS L C P ≤ t.ker} ∧ Nat.card {t : ProPGrothendieck.Ge L →* G // Continuous t ∧ NuS L C P ≤ t.ker} = bcN G n S.card := by
  have := hC.2.2.2.1
  have := compactSpace_Ge L
  obtain rfl | o := S.eq_empty_or_nonempty
  · obtain ⟨E, _, _, _, _, α, β, π, h', πc, πs, πk⟩ := ProSigmaSurfaceGroups.exists_proP_surface_quotient_ker_NuS P hC hι hn
    have d : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C := fun V hV hD => by
      obtain ⟨W, hW⟩ := rep_dn (L := L) (GeometricFunctionField L).val (fun a => ⟨geometricFunctionFieldInclusion L a, rfl⟩) hV
      refine Finset.notMem_empty W ((hS W).2 ?_)
      convert hD using 1
      ext a
      exact (hW (geometricFunctionFieldInclusion L a)).symm
    rw [← πk.trans (show _ = NuS L C P from congrArg sInf (Set.ext fun U => and_congr_right' (and_congr_right'
      (and_congr_right' (forall₂_congr fun V hV => imp_congr_left (iff_of_true id (d V hV))))))), bcN, if_pos Finset.card_empty]
    exact finite_and_card_continuous_homs_eq_card_subtype πc πs (fun t => (t ∘ α, t ∘ β)) _ (fun t => by rw [ProSigmaSurfaceGroups.rel_comp_map, h'.1, map_one]) fun a r => by simpa only [Prod.ext_iff] using h'.2 G hG _ _ r
  · have := o.card_pos
    obtain ⟨E, _, _, _, _, α, π, h', πc, πs, πk⟩ := ProSigmaFreeGroups.openCurveProPFree_holds K Ω L C hC p P n (2 * n + (S.card - 1)) S hι hn hS o (by omega)
    rw [← πk, bcN, if_neg this.ne']
    simpa [Nat.card_fun] using finite_and_card_continuous_homs_eq_card_subtype πc πs (· ∘ α) (fun _ => True) (fun _ => trivial) fun a _ => h' G hG a
theorem restrict_mem_unramifiedKernel_of_comap {k k' K F : Type} [Field k] [IsAlgClosed k] [Field k'] [Field K] [Algebra k K] [Field F] [Algebra k' F] {ι : k →+* k'} {J : K →+* F}
    (hJ : ∀ c, J (algebraMap k K c) = algebraMap k' F (ι c)) {M : IntermediateField k K} {M' : IntermediateField k' F} {C C'} (P : Set ℕ) {r : ProPGrothendieck.Ge M' →* ProPGrothendieck.Ge M}
    (hc : Continuous r) (hs : Function.Surjective r) (hr : ∀ u z, J ((r u).1 z) = u.1 (J z))
    (hC : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants k' V → V.comap J ≠ ⊤ ∧ (V.comap J).comap (algebraMap M _) ∈ C → V.comap (algebraMap M' _) ∈ C') {u} (hu : u ∈ NuS M' C' P) : r u ∈ NuS M C P := by
  refine Subgroup.mem_sInf.2 fun U ⟨h1, h2, h3, h4⟩ => ?_
  refine Subgroup.mem_sInf.1 hu (U.comap r) ⟨h1.comap r, h2.preimage hc, by rwa [Subgroup.index_comap_of_surjective _ hs], fun V hV n s hs => ?_⟩
  have key : ∀ z, J z ∈ V → (r s).1 z - z = 0 ∨ J ((r s).1 z - z)⁻¹ ∉ V := fun z hz => by
    have := hs _ hz
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ← hr, ← map_sub, map_eq_zero, ← map_inv₀] at this
    exact this
  by_cases h : V.comap J = ⊤
  · have ht : ∀ z, J z ∈ V := fun z => (h ▸ ValuationSubring.mem_top z : z ∈ V.comap J)
    have : r s = 1 := Subtype.ext (AlgEquiv.ext fun z => sub_eq_zero.1 ((key z (ht z)).resolve_right fun h => h (ht _)))
    simp [this]
  · refine h4 (V.comap J) ⟨h, fun x hx => ?_⟩ (fun o => n (hC V hV ⟨h, o⟩)) _ fun z hz => ?_
    · obtain ⟨c, rfl⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ hx
      change J _ ∈ V
      rw [hJ]
      exact hV.2 _ (isAlgebraic_algebraMap _)
    · rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
      exact key z hz
theorem trdeg_eq_of_isAlgebraic_intermediateField {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (E : IntermediateField k Ω) [Algebra.IsAlgebraic E Ω] : Algebra.trdeg k Ω = Algebra.trdeg k E := by
  rw [← trdeg_add_eq k E (A := Ω), trdeg_eq_zero (R := E), add_zero]
theorem groupInvariantUnderConstantChange_holds : GroupInvariantUnderConstantChange := by
  rintro p hp K Ω Q _ _ _ _ _ _ _ _ _ M C h - - ⟨c, hc, hs, hk⟩ K' Ω' _ _ _ _ _ ι J M' C' ⟨i0⟩ hJ e c' hC
  classical
  have : CharZero K' := i0.charZero
  have : CharZero K := ι.charZero
  let k := algebraicClosure K Ω
  let k' := algebraicClosure K' Ω'
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap K' _).injective
  have : IsAlgClosed k' := IsAlgClosure.isAlgClosed K'
  have i : k' →+* PadicAlgCl p := i0.comp (IsAlgClosed.lift (R := K') (M := K') (S := k')).toRingHom
  have al : ∀ {z}, IsAlgebraic K z → IsAlgebraic K' (J z) := fun o => o.ringHom_of_comp_eq ι J ι.injective (RingHom.ext fun c => (hJ c).symm)
  let ι' : k →+* k' := (J.comp (algebraMap k Ω)).codRestrict k' fun z => mem_algebraicClosure_iff.2 (al (mem_algebraicClosure_iff.1 z.2))
  obtain ⟨r, rc, rs, hr⟩ := AbsoluteGenusZero.exists_continuous_surjective_restriction₂ hJ c c' e
  have nu := @restrict_mem_unramifiedKernel_of_comap _ _ _ _ _ _ _ _ _ _ _ _ _ hJ _ _ _ _ {p} _ rc rs hr fun V o => (hC V o).2
  rw [← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.out] at hk
  refine ⟨h.comp r, ⟨c', hc.comp rc, hs.comp rs, .trans (le_antisymm (fun u hu => Subgroup.mem_sInf.2 fun N hN => ?_) fun u hu => hk.ge (nu hu)) (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.out)⟩,
    fun u => ⟨r u, fun z => (hr u z).symm, rfl⟩⟩
  have := c.2.2.2.1
  have := c'.2.2.2.1
  obtain ⟨⟨n, hn⟩, hb, -, -, -, S, -, -, -, hS, -⟩ := geometricGroup_comparison p K Ω M C c
  obtain ⟨-, -, -, -, -, S', -, -, -, hS', -⟩ := geometricGroup_comparison p K' Ω' M' C' c'
  obtain ⟨x, ht⟩ : ∃ x : M, Transcendental K' (J x) := by
    by_contra hn
    have : Algebra.IsAlgebraic K' M' := e ▸ isAlgebraic_adjoin (by
      rintro _ ⟨w, hw, rfl⟩
      exact (not_not.1 fun h => hn ⟨⟨w, hw⟩, h⟩ : IsAlgebraic _ _).isIntegral)
    exact zero_ne_one (trdeg_eq_zero.symm.trans c'.2.1)
  have h1 := (trdeg_eq_of_isAlgebraic_intermediateField M).trans c.2.1
  rw [← trdeg_add_eq K k, trdeg_eq_zero, zero_add, trdeg_eq_of_isAlgebraic_intermediateField (GeometricFunctionField M)] at h1
  have ha := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one h1 (geometricFunctionFieldInclusion M x) fun o => Transcendental.extendScalars k (mt al ht) (IntermediateField.isAlgebraic_iff.1 o)
  obtain ⟨j, cx, ej⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental ι' (J.comp (algebraMap (GeometricFunctionField M) Ω)) (fun _ => rfl) (GeometricFunctionField M') (le_antisymm (by
      have v : M' ≤ (adjoin k' (Set.range (J.comp (algebraMap (GeometricFunctionField M) Ω)))).restrictScalars K' := e ▸ adjoin_le_iff.2 (by
        rintro _ ⟨y, hy, rfl⟩
        exact subset_adjoin k' _ ⟨geometricFunctionFieldInclusion M ⟨y, hy⟩, rfl⟩)
      exact adjoin_le_iff.2 v) (adjoin_le_iff.2 (by
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      change J y ∈ GeometricFunctionField M'
      induction hy using adjoin_induction with
      | mem y hy => exact subset_adjoin _ _ (e.ge (subset_adjoin _ _ ⟨y, hy, rfl⟩))
      | algebraMap a => exact (GeometricFunctionField M').algebraMap_mem (ι' a)
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy))) (geometricFunctionFieldInclusion M x) ha (ht.extendScalars k')
  choose g _ hg using constantExtension_existsUnique_place k k' ι' _ _ j cx (rational_residue_of_isAlgebraic k _ _ ha)
  have le : S' ⊆ S.image g := fun O o => by
    obtain ⟨V, hV, v⟩ := rep_up (GeometricFunctionField M').val O
    have w : ∀ z, j z ∈ O.1 ↔ J z.1 ∈ V := fun z => (v _).symm.trans (iff_of_eq (congrArg (· ∈ V) (ej z)))
    obtain ⟨a, b⟩ := (hC V hV).1 (by
      convert (hS' O).1 o using 1
      ext a
      exact v (geometricFunctionFieldInclusion M' a))
    refine Finset.mem_image.2 ⟨⟨O.1.comap j, fun a => ?_, fun t => a (valuationSubring_eq_top_of_isAlgebraic (A := GeometricFunctionField M) _ fun z => (w z).1 (t.ge trivial))⟩, (hS _).2 ?_, (hg _ O rfl).symm⟩
    · rw [ValuationSubring.mem_comap, cx.cst]; exact O.2.1 _
    · convert b using 1
      ext a
      exact w (geometricFunctionFieldInclusion M a)
  have := compactSpace_Ge M'
  have := hN.1
  have : Finite (ProPGrothendieck.Ge M' ⧸ N) := N.quotient_finite_of_isOpen hN.2.1
  have : DiscreteTopology (ProPGrothendieck.Ge M' ⧸ N) := QuotientGroup.discreteTopology hN.2.1
  obtain ⟨-, a⟩ := card_unramified_continuous_homs_eq_homCount (G := ProPGrothendieck.Ge M' ⧸ N) c ⟨i.comp ι'⟩ hn hS hN.2.2.1
  obtain ⟨_, b⟩ := card_unramified_continuous_homs_eq_homCount (G := ProPGrothendieck.Ge M' ⧸ N) c' ⟨i⟩ (constantExtension_genus k k' ι' _ _ j cx n hn) hS' hN.2.2.1
  obtain ⟨t, ht⟩ := (Function.Injective.bijective_of_nat_card_le (f := fun t => ⟨t.1.comp r, t.2.1.comp rc, fun u o => t.2.2 (nu o)⟩)
    (fun t t' o => Subtype.ext ((MonoidHom.cancel_right rs).1 (congrArg Subtype.val o)))
    (b.trans_le ((homCount_mono _ n ((Finset.card_le_card le).trans Finset.card_image_le)).trans_eq a.symm))).2
    ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk, fun δ o => (QuotientGroup.eq_one_iff δ).2 (Subgroup.mem_sInf.1 o N hN)⟩
  exact (QuotientGroup.eq_one_iff u).1 ((DFunLike.congr_fun (congrArg Subtype.val ht) u).symm.trans (t.2.2 (hk.le hu)))
end ProPGrothendieck.HyperbolicCurves
