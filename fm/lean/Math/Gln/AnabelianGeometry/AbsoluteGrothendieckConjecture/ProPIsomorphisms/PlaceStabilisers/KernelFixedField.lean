import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.PlaceStabilisers.DecompositionImage

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CurveSurfaceGroup Polynomial
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
noncomputable section

theorem valuationSubring_comap_ne_top {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    {O : ValuationSubring L} (hO : O ≠ ⊤) : O.comap (algebraMap K L) ≠ ⊤ := by
  intro htop
  apply hO
  rw [eq_top_iff]
  intro z _
  have hall : ∀ c : K, algebraMap K L c ∈ O := fun c => by
    have : c ∈ O.comap (algebraMap K L) := by rw [htop]; exact ValuationSubring.mem_top _
    exact this
  obtain ⟨P, hPm, hPz⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral
  have hl : P.map (algebraMap K L) ∈ lifts (O.subtype) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact ⟨⟨_, hall _⟩, rfl⟩
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_degree_eq_and_monic hl (hPm.map _)
  have hint : IsIntegral O z := by
    refine ⟨Q, hQm, ?_⟩
    rw [eval₂_eq_eval_map]
    have e : Q.map (algebraMap O L) = P.map (algebraMap K L) := hQ
    rw [e, ← eval₂_eq_eval_map]
    exact hPz
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

variable {M : Type} [Field M] [CharZero M] {F : Type} [Group F] [TopologicalSpace F] [T2Space F] {π : GaM M →* F}

theorem fixingSubgroup_kernelField (hc : Continuous π) : (KernelFixedField₃ π).fixingSubgroup = π.ker :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨π.ker, isClosed_singleton.preimage hc⟩

theorem map_eq_one_of_fixes_kernel_field (hc : Continuous π) {γ : GaM M} (h : ∀ z : KernelFixedField₃ π, γ z = z) : π γ = 1 := by
  rw [← MonoidHom.mem_ker, ← fixingSubgroup_kernelField hc, IntermediateField.mem_fixingSubgroup_iff]
  exact fun z hz => h ⟨z, hz⟩

theorem isGalois_kernelField (hc : Continuous π) : IsGalois M (KernelFixedField₃ π) :=
  (InfiniteGalois.normal_iff_isGalois _).1 (by rw [fixingSubgroup_kernelField hc]; infer_instance)

theorem exists_acts_kernelField (hc : Continuous π) (hs : Function.Surjective π) : ∃ ac : F →* RingAut (KernelFixedField₃ π), Acts π ac := by
  have := isGalois_kernelField hc
  let r : GaM M →* RingAut (KernelFixedField₃ π) := MonoidHom.mk' (fun γ => (AlgEquiv.restrictNormalHom (KernelFixedField₃ π) γ).toRingEquiv)
    fun γ δ => by rw [map_mul]; rfl
  have hr : ∀ (γ : GaM M) (z : KernelFixedField₃ π), ((r γ z : KernelFixedField₃ π) : AlgebraicClosure M) = γ z :=
    fun γ z => AlgEquiv.restrictNormal_commutes γ (KernelFixedField₃ π) z
  have hk : π.ker ≤ r.ker := fun γ h => RingEquiv.ext fun z => Subtype.ext
    ((hr γ z).trans ((IntermediateField.mem_fixedField_iff _ _).1 z.2 γ h))
  refine ⟨π.liftOfRightInverse _ (Function.rightInverse_surjInv hs) ⟨r, hk⟩, fun γ z => ?_⟩
  rw [π.liftOfRightInverse_comp_apply]
  exact hr γ z

variable {ac : F →* RingAut (KernelFixedField₃ π)}

theorem injective_of_acts_kernelField (hc : Continuous π) (hs : Function.Surjective π) (ha : Acts π ac) : Function.Injective ac := by
  refine (injective_iff_map_eq_one ac).2 fun d hd => ?_
  obtain ⟨γ, rfl⟩ := hs d
  exact map_eq_one_of_fixes_kernel_field hc fun z => by rw [← ha, hd]; rfl

theorem fixed_iff_mem_range_algebraMap_kernelField (hs : Function.Surjective π) (ha : Acts π ac) (z : KernelFixedField₃ π) :
    (∀ d : F, ac d z = z) ↔ ∃ m : M, algebraMap M (KernelFixedField₃ π) m = z := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) (z : AlgebraicClosure M)).2
      fun γ => by rw [← ha, h]
    exact ⟨m, Subtype.ext hm⟩
  · rintro ⟨m, rfl⟩ d
    obtain ⟨γ, rfl⟩ := hs d
    exact Subtype.ext ((ha γ _).trans (γ.commutes m))

theorem exists_conj_valuationSubring_of_comap_eq (hc : Continuous π) (ha : Acts π ac) (O O' : ValuationSubring (KernelFixedField₃ π))
    (h : O.comap (algebraMap M (KernelFixedField₃ π)) = O'.comap (algebraMap M (KernelFixedField₃ π))) :
    ∃ d : F, ∀ z : KernelFixedField₃ π, z ∈ O ↔ ac d z ∈ O' := by
  have := isGalois_kernelField hc
  obtain ⟨δ, hδ⟩ := valuationSubring_conj_of_isGalois (L := M) O O' fun m => SetLike.ext_iff.1 h m
  obtain ⟨γ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := M) (K₁ := KernelFixedField₃ π) (AlgebraicClosure M) δ
  refine ⟨π γ, fun z => (hδ z).trans ?_⟩
  rw [show ac (π γ) z = AlgEquiv.restrictNormalHom (KernelFixedField₃ π) γ z from
    Subtype.ext ((ha γ z).trans (AlgEquiv.restrictNormal_commutes γ (KernelFixedField₃ π) z).symm)]

theorem stabilises_iff_exists_lift_stabilises (hc : Continuous π) (hs : Function.Surjective π) (ha : Acts π ac)
    {O : ValuationSubring (KernelFixedField₃ π)} {O1 : ValuationSubring (AlgebraicClosure M)}
    (h : O1.comap (algebraMap (KernelFixedField₃ π) (AlgebraicClosure M)) = O) (d : F) :
    (∀ z : KernelFixedField₃ π, z ∈ O ↔ ac d z ∈ O) ↔ ∃ δ : GaM M, (∀ z, z ∈ O1 ↔ δ z ∈ O1) ∧ π δ = d := by
  subst h
  constructor
  · intro hd
    obtain ⟨γ, rfl⟩ := hs d
    have : CharZero (KernelFixedField₃ π) := charZero_of_injective_algebraMap (algebraMap M (KernelFixedField₃ π)).injective
    have : Algebra.IsAlgebraic (KernelFixedField₃ π) (AlgebraicClosure M) := Algebra.IsAlgebraic.tower_top (K := M) _
    have : IsAlgClosure (KernelFixedField₃ π) (AlgebraicClosure M) := ⟨inferInstance, inferInstance⟩
    have : IsGalois (KernelFixedField₃ π) (AlgebraicClosure M) := inferInstance
    obtain ⟨κ, hκ⟩ := valuationSubring_conj_of_isGalois (L := KernelFixedField₃ π) O1 (O1.comap γ.toRingEquiv.toRingHom) fun z => (hd z).trans (by
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
      exact iff_of_eq (congrArg (· ∈ O1) (ha γ z)))
    refine ⟨γ * κ.restrictScalars M, hκ, ?_⟩
    rw [map_mul, map_eq_one_of_fixes_kernel_field hc (γ := κ.restrictScalars M) fun z => κ.commutes z, mul_one]
  · rintro ⟨δ, hδ, rfl⟩ z
    exact (hδ z).trans (iff_of_eq (congrArg (· ∈ O1) (ha δ z).symm))

theorem exists_open_normal_fixing_kernelField [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F] (hc : Continuous π)
    (hs : Function.Surjective π) (ha : Acts π ac) (z : KernelFixedField₃ π) :
    ∃ N : Subgroup F, IsOpen (N : Set F) ∧ N.Normal ∧ ∀ d ∈ N, ac d z = z := by
  have h1 : IsOpen {d : F | ac d z = z} := by
    rw [← (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage]
    convert open_eval (F := M) (z : AlgebraicClosure M) fun w => w = z using 1
    ext γ
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Subtype.ext_iff, ha γ z]
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one h1 (by
    rw [Set.mem_setOf_eq, map_one]; rfl)
  exact ⟨N.toSubgroup, N.isOpen', N.isNormal', fun d hd => hN hd⟩

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers
