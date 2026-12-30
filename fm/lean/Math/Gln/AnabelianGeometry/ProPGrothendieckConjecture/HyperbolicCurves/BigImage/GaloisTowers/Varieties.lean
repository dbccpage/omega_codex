import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisTowers.TranscendenceInduction

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck IntermediateField
theorem exists_algHom_inducing_variety_map {m0 : ℕ} (gs : GT') (sc : TowerCompleteTargetOnePrime m0) (p : ℕ) [Fact p.Prime] (K Ω Ω' E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra K Ω']
    [IsAlgClosed Ω'] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (L' : IntermediateField K Ω') (C' : Set (ValuationSubring L')) (A : Finset Ω)
    (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω' ≃ₐ[L'] Ω') →* E) (t : commonClosureTargetHypotheses p m0 C' j) (hL : L = adjoin K A) (pc : Continuous φ) (po : IsOpen (φ.range : Set E))
    (un : ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1)
    (cmp : ∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x)) :
    ∃! f : L' →ₐ[K] L, ∃ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ (∀ z : L', θ z = f z) ∧ ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s := by
  have : Algebra.EssFiniteType K L := essFiniteType_iff.2 ⟨A, hL.symm⟩
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 ((finTrdeg_iff_trdeg (K := K) (L := L)).1 inferInstance)
  exact existsUnique_map_trdeg_induction gs sc t n L Ω A ((algebraicClosure K Ω).val.comp e.toAlgHom) φ (fg_top K L) hn ⟨hL ▸ Subtype.range_val, pc, po, un, cmp⟩

theorem sv3_core {m0 : ℕ} (gs : GT') (sc : TowerCompleteTargetOnePrime m0) (p : ℕ) [Fact p.Prime] (K K1 Ω Ω' E : Type) [Field K] [CharZero K] [Field K1] [Algebra K K1]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] [Algebra K1 Ω] [Algebra K1 Ω']
    [IsScalarTower K K1 Ω] [IsScalarTower K K1 Ω'] [Module.Finite K K1]
    (L : IntermediateField K Ω) [ha : Algebra.IsAlgebraic L Ω] (L' : IntermediateField K Ω') [ha' : Algebra.IsAlgebraic L' Ω']
    (C' : Set (ValuationSubring L')) (A : Finset Ω) (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω' ≃ₐ[L'] Ω') →* E)
    (he : ∀ c : K1, (e (hnD K K1 (algebraMap K1 _ c)) : Ω) = algebraMap K1 Ω c)
    (m : ∀ c, algebraMap K1 Ω c ∈ L) (m' : ∀ c, algebraMap K1 Ω' c ∈ L') (b : ∀ x ∈ L', IsAlgebraic K x → ∃ c, algebraMap K1 Ω' c = x)
    (h2 : p ≠ 2) (sp : IsGaloisTowerOverSubPadic p m0 K) (hA : L = adjoin K A) (fg : L'.FG) (tr : Algebra.trdeg K L' = 1) (hC : C'.Finite)
    (jc : Continuous j) (js : Function.Surjective j) (jk : j.ker = (MaxProPUnramifiedKernel L' C' p).map (ProPGrothendieck.Ge L').subtype)
    (na : ∃ x ∈ ProPGrothendieck.Ge L', ∃ y ∈ ProPGrothendieck.Ge L', j (x * y) ≠ j (y * x)) (fc : Continuous φ) (fo : IsOpen (φ.range : Set E))
    (un : ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω,
      (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1)
    (ov : ∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x))
    (hy : C' = ∅) (ix : ((ProPGrothendieck.Ge L').map j ⊔ Subgroup.centralizer ((ProPGrothendieck.Ge L').map j)).index = 0) :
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
  obtain ⟨f, ⟨θ, h1, h3, h4⟩, u⟩ := exists_algHom_inducing_variety_map gs sc p K1 Ω Ω' E M M' C' A (hnE e he) φ j ⟨h2, (gs p m0 K K1 sp).2.1 (fg_top_iff.2 inferInstance), cv, jc, js,
      jk.trans (maxProPUnramifiedKernel_restrictScalars_map M' C' p), hn_ge (K := K) M' ▸ na, hy, hn_ge (K := K) M' ▸ ix⟩ (ad M A hA) fc fo
    (fun V h => un V fun c => IsScalarTower.algebraMap_apply K K1 Ω c ▸ h _)
    fun s t h x y hy => ov s t h (hnD K K1 x) (hnD K K1 y) hy
  refine ⟨f.restrictScalars K, ⟨θ.restrictScalars K, fun x => h1 (hnU K K1 x), h3, h4⟩, ?_⟩
  rintro g ⟨η, k1, k3, k4⟩
  have hη : ∀ c, η (algebraMap K1 Ω' c) = algebraMap K1 Ω c := fun c => (k1 (hnD K K1 (algebraMap K1 _ c))).trans (he c)
  let g1 : M' →ₐ[K1] M := ⟨g.toRingHom, fun c => Subtype.ext ((k3 (algebraMap K1 M' c)).symm.trans (hη c))⟩
  have := u g1 ⟨⟨η.toRingHom, hη⟩, fun x => k1 (hnD K K1 x), k3, k4⟩
  exact AlgHom.ext fun z => DFunLike.congr_fun this z

theorem towerCompleteProPGeometric_of_curves {m0 : ℕ} (gs : GT') (sc : TowerCompleteTargetOnePrime m0) : TowerCompleteProPGeometric m0 := by
  intro p _ P K Ω Ω' E _ _ _ _ _ _ _ _ L _ L' _ C' A e _ _ _ _ φ j h2 _ sp hA fg tr hC jc js jk na fc fo un ov hP hy iu
  subst hP
  have ix := index_sup_centralizer_eq_zero_of_hasInfiniteOuterImage jc js jk iu
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L' C' Fact.out] at jk na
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
  refine sv3_core gs sc p K (algebraicClosure K L') Ω Ω' E L L' C' A e φ j (fun _ => rfl) (fun c => ?_) (fun c => c.1.2)
    (fun x hx h => ⟨⟨⟨x, hx⟩, mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_iff.2 h)⟩, rfl⟩)
    h2 sp hA fg tr hC jc js jk ?_ fc fo un ov hy ix
  · obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (k c)).2 fun s => by
      obtain ⟨t, ht⟩ := js (φ s)
      exact (ov s t ht.symm (i c) (i c) (t.commutes c.1).symm).symm
    exact (show (z : Ω) = algebraMap _ Ω c from hz) ▸ z.2
  · obtain ⟨x, y, h⟩ := na
    refine ⟨x, x.2, y, y.2, fun q => h ((Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L').subtype_injective).1 (jk.le ?_))⟩
    rw [MonoidHom.mem_ker]
    simp only [map_mul, map_inv, Subgroup.coe_subtype] at q ⊢
    rw [q]; group
theorem towerCompleteProPGeometric_of_covering_of_curves (gtp : ProPGrothendieck.HyperbolicCurves.GT') (hsm : ∀ n, ProPGrothendieck.HyperbolicCurves.TowerCoveringProperty n) (n : ℕ) (sc : ProPGrothendieck.HyperbolicCurves.TowerCompleteTargetOnePrime n) : ProPGrothendieck.HyperbolicCurves.TowerCompleteProPGeometric n := (fun _ => towerCompleteProPGeometric_of_curves gtp sc) hsm
end ProPGrothendieck.HyperbolicCurves
