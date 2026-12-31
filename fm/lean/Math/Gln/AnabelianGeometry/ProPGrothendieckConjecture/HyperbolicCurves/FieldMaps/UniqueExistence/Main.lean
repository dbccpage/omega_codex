import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.UniqueExistence.Induction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck IntermediateField
theorem exists_algHom_extension_compatible (gs : SubPadicGaloisFieldClass) (nug : NN) (p : ℕ) [Fact p.Prime] (K Ω Ω' E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra K Ω']
    [IsAlgClosed Ω'] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (L' : IntermediateField K Ω') (C' : Set (ValuationSubring L'))
    (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω' ≃ₐ[L'] Ω') →* E) (t : nrT p C' j) (hL : L.FG) (pc : Continuous φ) (po : IsOpen (φ.range : Set E))
    (cmp : ∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x)) :
    ∃! f : L' →ₐ[K] L, ∃ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ (∀ z : L', θ z = f z) ∧ ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s := by
  have : Algebra.EssFiniteType K L := essFiniteType_iff.2 hL
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 ((finTrdeg_iff_trdeg (K := K) (L := L)).1 inferInstance)
  exact nr_ind gs nug t n L Ω ((algebraicClosure K Ω).val.comp e.toAlgHom) φ (fg_top K L) hn ⟨pc, po, cmp⟩

theorem nr_core (gs : SubPadicGaloisFieldClass) (nug : NN) (p : ℕ) [Fact p.Prime] (K K1 Ω Ω' E : Type) [Field K] [CharZero K] [Field K1] [Algebra K K1]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] [Algebra K1 Ω] [Algebra K1 Ω']
    [IsScalarTower K K1 Ω] [IsScalarTower K K1 Ω'] [Module.Finite K K1]
    (L : IntermediateField K Ω) [ha : Algebra.IsAlgebraic L Ω] (L' : IntermediateField K Ω') [ha' : Algebra.IsAlgebraic L' Ω']
    (C' : Set (ValuationSubring L')) (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω' ≃ₐ[L'] Ω') →* E)
    (he : ∀ c : K1, (e (hnD K K1 (algebraMap K1 _ c)) : Ω) = algebraMap K1 Ω c)
    (m : ∀ c, algebraMap K1 Ω c ∈ L) (m' : ∀ c, algebraMap K1 Ω' c ∈ L') (b : ∀ x ∈ L', IsAlgebraic K x → ∃ c, algebraMap K1 Ω' c = x)
    (h2 : p ≠ 2) (sp : IsGaloisOverSubPadic p K) (hA : L.FG) (fg : L'.FG) (tr : Algebra.trdeg K L' = 1) (hC : C'.Finite)
    (jc : Continuous j) (js : Function.Surjective j) (jk : j.ker = (MaxProPUnramifiedKernel L' C' p).map (ProPGrothendieck.Ge L').subtype)
    (na : ∃ x ∈ ProPGrothendieck.Ge L', ∃ y ∈ ProPGrothendieck.Ge L', j (x * y) ≠ j (y * x)) (fc : Continuous φ) (fo : IsOpen (φ.range : Set E))
    (ov : ∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x))
    (hy : ∀ W : Subgroup E, IsOpen (W : Set E) → ∀ x ∈ (ProPGrothendieck.Ge L').map j, (∀ s ∈ W, ∃ t ∈ (ProPGrothendieck.Ge L').map j, t * s * x * (t * s)⁻¹ ∈ closure (Subgroup.zpowers x : Set E)) → x = 1)
    (ix : ((ProPGrothendieck.Ge L').map j ⊔ Subgroup.centralizer ((ProPGrothendieck.Ge L').map j)).index = 0) :
    ∃! f : L' →ₐ[K] L, ∃ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ (∀ z : L', θ z = f z) ∧
      ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s := by
  obtain ⟨M, rfl⟩ : ∃ M : IntermediateField K1 Ω, M.restrictScalars K = L := ⟨L.toSubfield.toIntermediateField m, rfl⟩
  obtain ⟨M', rfl⟩ : ∃ M : IntermediateField K1 Ω', M.restrictScalars K = L' := ⟨L'.toSubfield.toIntermediateField m', rfl⟩
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  have : Algebra.IsAlgebraic M Ω := ha
  have ad : ∀ {Θ : Type} [Field Θ] [Algebra K Θ] [Algebra K1 Θ] [IsScalarTower K K1 Θ] (N : IntermediateField K1 Θ) (B : Set Θ),
      N.restrictScalars K = adjoin K B → N = adjoin K1 B := fun N B h =>
    le_antisymm (fun x hx => (show adjoin K B ≤ (adjoin K1 B).restrictScalars K from adjoin_le_iff.2 (subset_adjoin K1 B)) (h.le hx))
      (adjoin_le_iff.2 fun x hx => h.ge (subset_adjoin K B hx))
  have cv : ProPGrothendieck.Cv M' C' := by
    obtain ⟨t, ht⟩ := fg
    refine ⟨⟨t, (ad M' t ht.symm).symm⟩, ?_, eq_bot_iff.2 fun x hx => ?_, ha', hC⟩
    · have := trdeg_add_eq K K1 (A := M')
      rw [trdeg_eq_zero, zero_add] at this
      exact this.trans tr
    · obtain ⟨c, hc⟩ := b x x.2 ((isAlgebraic_iff_of_constantExtension K K1 _).1 (IntermediateField.isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 hx)))
      exact ⟨c, Subtype.ext hc⟩
  obtain ⟨A, hA⟩ := hA
  obtain ⟨f, ⟨θ, h1, h3, h4⟩, u⟩ := exists_algHom_extension_compatible gs nug p K1 Ω Ω' E M M' C' (hnE e he) φ j ⟨h2, (gs p K K1 sp).2 (fg_top_iff.2 inferInstance), cv, jc, js,
      jk.trans (maxProPUnramifiedKernel_restrictScalars_map M' C' p), hn_ge (K := K) M' ▸ na, hn_ge (K := K) M' ▸ hy, hn_ge (K := K) M' ▸ ix⟩ ⟨A, (ad M A hA.symm).symm⟩ fc fo
    fun s t h x y hy => ov s t h (hnD K K1 x) (hnD K K1 y) hy
  refine ⟨f.restrictScalars K, ⟨θ.restrictScalars K, fun x => h1 (hnU K K1 x), h3, h4⟩, ?_⟩
  rintro g ⟨η, k1, k3, k4⟩
  have hη : ∀ c, η (algebraMap K1 Ω' c) = algebraMap K1 Ω c := fun c => (k1 (hnD K K1 (algebraMap K1 _ c))).trans (he c)
  let g1 : M' →ₐ[K1] M := ⟨g.toRingHom, fun c => Subtype.ext ((k3 (algebraMap K1 M' c)).symm.trans (hη c))⟩
  have := u g1 ⟨⟨η.toRingHom, hη⟩, fun x => k1 (hnD K K1 x), k3, k4⟩
  exact AlgHom.ext fun z => DFunLike.congr_fun this z

theorem birationalMapToCompleteCurve_of_stableClass (gs : SubPadicGaloisFieldClass) (yb : StableClassOverGaloisExtension) (nug : NN) : BirationalMapToCompleteCurve := by
  intro p _ P K Ω Ω' E _ _ _ _ _ _ _ _ L _ L' _ N e _ _ _ _ φ j h2 _ sp hA fg jc js jk fc fo ov tr hN na iu
  subst hN
  have ix := index_sup_centralizer_eq_zero_of_hasInfiniteOuterImage jc js jk iu
  have hy : ∀ W : Subgroup E, IsOpen (W : Set E) → ∀ x ∈ (ProPGrothendieck.Ge L').map j, (∀ s ∈ W, ∃ t ∈ (ProPGrothendieck.Ge L').map j, t * s * x * (t * s)⁻¹ ∈ closure (Subgroup.zpowers x : Set E)) → x = 1 := by
    rintro W o _ ⟨x, m, rfl⟩ h
    have := isGalois_of_isAlgClosed_of_charZero L'
    refine jk.ge (yb p {p} K Ω' L' ∅ h2 rfl sp fg tr Set.finite_empty na rfl iu ⟨W.comap j, o.preimage jc⟩ x m fun s hs => ?_)
    obtain ⟨_, ⟨t, ht, rfl⟩, a⟩ := h _ hs
    refine ⟨t, ht, ?_⟩
    rw [← jk]
    rw [← map_mul, ← map_inv, ← map_mul, ← map_mul, ← MonoidHom.map_zpowers, Subgroup.coe_map] at a
    obtain ⟨y, b, c⟩ := (jc.isClosedMap.closure_image_eq_of_continuous jc _).le a
    rw [← mul_inv_cancel_left y (_ * _⁻¹)]
    refine mul_mem (Subgroup.topologicalClosure_mono le_sup_left b) (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right ?_))
    rw [MonoidHom.mem_ker, map_mul, map_inv, c, inv_mul_cancel]
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L' ∅ Fact.out] at jk na
  have : Algebra.EssFiniteType K L' := essFiniteType_iff.2 fg
  have := finite_of_isAlgebraic_of_essFiniteType K (algebraicClosure K L') L'
  let i : algebraicClosure K L' →ₐ[K] algebraicClosure K Ω' := ((L'.val.comp (algebraicClosure K L').val).codRestrict
    (algebraicClosure K Ω').toSubalgebra fun c => mem_algebraicClosure_iff.2
      (IntermediateField.isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 c.2)))
  let k : algebraicClosure K L' →ₐ[K] Ω := (algebraicClosure K Ω).val.comp (e.toAlgHom.comp i)
  let : Algebra (algebraicClosure K L') Ω := k.toRingHom.toAlgebra
  have : IsScalarTower K (algebraicClosure K L') Ω := IsScalarTower.of_algebraMap_eq fun c => (k.commutes c).symm
  have : IsScalarTower K (algebraicClosure K L') Ω' := IsScalarTower.of_algebraMap_eq fun c => rfl
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois L Ω := inferInstance
  refine nr_core gs nug p K (algebraicClosure K L') Ω Ω' E L L' ∅ e φ j (fun _ => rfl) (fun c => ?_) (fun c => c.1.2)
    (fun x hx h => ⟨⟨⟨x, hx⟩, mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_iff.2 h)⟩, rfl⟩)
    h2 sp hA fg tr Set.finite_empty jc js jk ?_ fc fo ov hy ix
  · obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (k c)).2 fun s => by
      obtain ⟨t, ht⟩ := js (φ s)
      exact (ov s t ht.symm (i c) (i c) (t.commutes c.1).symm).symm
    exact (show (z : Ω) = algebraMap _ Ω c from hz) ▸ z.2
  · obtain ⟨x, y, h⟩ := na
    refine ⟨x, x.2, y, y.2, fun q => h ((Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L').subtype_injective).1 (jk.le ?_))⟩
    rw [MonoidHom.mem_ker]
    simp only [map_mul, map_inv, Subgroup.coe_subtype] at q ⊢
    rw [q]; group
theorem nr_of (hY : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂ ∧ ProPGrothendieck.HyperbolicCurves.KoszulCocycleRows ∧ ProPGrothendieck.HyperbolicCurves.KernelValuesFinrank) (gs : ProPGrothendieck.HyperbolicCurves.SubPadicGaloisFieldClass) (sm : ProPGrothendieck.HyperbolicCurves.TrivialCentraliserInfiniteImageUp) (bc : ProPGrothendieck.HyperbolicCurves.GroupInvariantUnderConstantChange) (yb : ProPGrothendieck.HyperbolicCurves.StableClassOverGaloisExtension) (nn : ProPGrothendieck.HyperbolicCurves.NN) : ProPGrothendieck.HyperbolicCurves.BirationalMapToCompleteCurve :=
  (fun _ _ _ => birationalMapToCompleteCurve_of_stableClass gs yb nn) hY sm bc
end ProPGrothendieck.HyperbolicCurves
