import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Embedding.GaloisRestriction

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime] {H : Type} [NontriviallyNormedField H]
variable (Cl : CompletedAlgClosure p H) (iK : completedMaxUnramified p →+* H)

def padicToFieldRange : ℚ_[p] →+* Cl.iH.fieldRange := Cl.iH.rangeRestrictField.comp (iK.comp padicToCompletedUnramified)

theorem algebraMap_comp_padicToFieldRange : (algebraMap Cl.iH.fieldRange Cl.F.Cp).comp (padicToFieldRange Cl iK) =
    (padicAlgClEmbedding Cl iK).comp (algebraMap ℚ_[p] (PadicAlgCl p)) := by
  ext c
  show Cl.iH (iK (padicToCompletedUnramified c)) = padicAlgClEmbedding Cl iK (algebraMap ℚ_[p] (PadicAlgCl p) c)
  rw [padicAlgClEmbedding_alg]

theorem exists_completedMaxUnramified_eq_coeff_of_dvd_minpoly (hreg : ∀ x : H, IsAlgebraic iK.fieldRange x → x ∈ iK.fieldRange)
    (γ : PadicAlgCl p) (m : Cl.iH.fieldRange[X]) (hm : m.Monic)
    (hdvd : m ∣ (minpoly ℚ_[p] γ).map (padicToFieldRange Cl iK)) (k : ℕ) :
    ∃ y : completedMaxUnramified p, Cl.iH (iK y) = (m.coeff k : Cl.F.Cp) := by
  letI : Algebra iK.fieldRange Cl.F.Cp := (Cl.iH.comp iK.fieldRange.subtype).toAlgebra
  set P := m.map (algebraMap Cl.iH.fieldRange Cl.F.Cp) with hP
  have hint : ∀ r ∈ P.roots, IsIntegral iK.fieldRange r := by
    intro r hr
    have hr0 : aeval r m = 0 := by
      have h1 := (mem_roots (hm.map _).ne_zero).1 hr
      rwa [IsRoot, eval_map, ← aeval_def] at h1
    have hQ := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hr0
    rw [aeval_def, eval₂_map, algebraMap_comp_padicToFieldRange] at hQ
    let jA : ℚ_[p] →+* iK.fieldRange := iK.rangeRestrictField.comp padicToCompletedUnramified
    refine ⟨(minpoly ℚ_[p] γ).map jA, (minpoly.monic (Algebra.IsIntegral.isIntegral γ)).map jA, ?_⟩
    rw [eval₂_map]
    have hc : (algebraMap iK.fieldRange Cl.F.Cp).comp jA =
        (padicAlgClEmbedding Cl iK).comp (algebraMap ℚ_[p] (PadicAlgCl p)) := by
      ext c
      show Cl.iH (iK (padicToCompletedUnramified c)) = padicAlgClEmbedding Cl iK (algebraMap ℚ_[p] (PadicAlgCl p) c)
      rw [padicAlgClEmbedding_alg]
    rw [hc]
    exact hQ
  have hcint : IsIntegral iK.fieldRange (m.coeff k : Cl.F.Cp) := by
    rw [← mem_integralClosure_iff]
    by_cases hk : k ≤ P.natDegree
    · have hv := coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P) hk
      have e1 : (m.coeff k : Cl.F.Cp) = P.coeff k := by rw [hP, coeff_map]; rfl
      have e2 : P.leadingCoeff = 1 := (hm.map _).leadingCoeff
      rw [e1, hv, e2, one_mul]
      refine mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_
      rw [Multiset.esymm]
      refine multiset_sum_mem _ fun x hx => ?_
      obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hx
      refine multiset_prod_mem _ fun r hr => ?_
      exact (mem_integralClosure_iff _ _).2 (hint r (Multiset.mem_of_le (Multiset.mem_powersetCard.1 hs).1 hr))
    · have h0 : m.coeff k = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [hP, natDegree_map] at hk
        omega
      rw [h0]
      exact zero_mem _
  obtain ⟨h, hh⟩ := RingHom.mem_fieldRange.1 (m.coeff k).2
  let f : H →ₐ[iK.fieldRange] Cl.F.Cp := { Cl.iH with commutes' := fun _ => rfl }
  have hhint : IsIntegral iK.fieldRange h := by
    refine (isIntegral_algHom_iff f (fun a b hab => Cl.iH.injective hab)).1 ?_
    show IsIntegral iK.fieldRange (Cl.iH h)
    rw [hh]
    exact hcint
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 (hreg h hhint.isAlgebraic)
  exact ⟨y, hh⟩

variable {iK}

theorem exists_smul_padicAlgClEmbedding_eq_conj [CompleteSpace H] (hiK : ∀ x, ‖iK x‖ = ‖x‖)
    (hreg : ∀ x : H, IsAlgebraic iK.fieldRange x → x ∈ iK.fieldRange)
    (τ : padicInertiaSubgroup p) (γ : PadicAlgCl p) :
    ∃ σ : Cl.F.G, σ • padicAlgClEmbedding Cl iK γ = padicAlgClEmbedding Cl iK ((τ : padicAbsGaloisGroup p) γ) := by
  have hγ : IsIntegral ℚ_[p] γ := Algebra.IsIntegral.isIntegral γ
  have hQm : ((minpoly ℚ_[p] γ).map (padicToFieldRange Cl iK)).Monic := (minpoly.monic hγ).map _
  have hQ0 : (minpoly ℚ_[p] γ).map (padicToFieldRange Cl iK) ≠ 0 := hQm.ne_zero
  have hroot : ∀ z : PadicAlgCl p, aeval z (minpoly ℚ_[p] γ) = 0 →
      aeval (padicAlgClEmbedding Cl iK z) ((minpoly ℚ_[p] γ).map (padicToFieldRange Cl iK)) = 0 := by
    intro z hz
    rw [aeval_def, eval₂_map, algebraMap_comp_padicToFieldRange, ← hom_eval₂, ← aeval_def, hz, map_zero]
  have hβ := hroot γ (minpoly.aeval _ _)
  have hβ' := hroot ((τ : padicAbsGaloisGroup p) γ) (by
    rw [show (τ : padicAbsGaloisGroup p) γ = (τ : padicAbsGaloisGroup p).toAlgHom γ from rfl, aeval_algHom_apply,
      minpoly.aeval, map_zero])
  have hβint : IsIntegral Cl.iH.fieldRange (padicAlgClEmbedding Cl iK γ) := ⟨_, hQm, hβ⟩
  let L : IntermediateField Cl.iH.fieldRange Cl.F.Cp := IntermediateField.adjoin Cl.iH.fieldRange
    (((minpoly ℚ_[p] γ).map (padicToFieldRange Cl iK)).rootSet Cl.F.Cp)
  haveI hsp : ((minpoly ℚ_[p] γ).map (padicToFieldRange Cl iK)).IsSplittingField Cl.iH.fieldRange L :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  haveI : FiniteDimensional Cl.iH.fieldRange L :=
    Polynomial.IsSplittingField.finiteDimensional (K := Cl.iH.fieldRange) (L := L)
      ((minpoly ℚ_[p] γ).map (padicToFieldRange Cl iK))
  have hsep : ((minpoly ℚ_[p] γ).map (padicToFieldRange Cl iK)).Separable :=
    (minpoly.irreducible hγ).separable.map
  haveI : IsGalois Cl.iH.fieldRange L := IsGalois.of_separable_splitting_field hsep
  have hβL : padicAlgClEmbedding Cl iK γ ∈ L :=
    IntermediateField.subset_adjoin _ _ (mem_rootSet.2 ⟨hQ0, hβ⟩)
  have hβ'L : padicAlgClEmbedding Cl iK ((τ : padicAbsGaloisGroup p) γ) ∈ L :=
    IntermediateField.subset_adjoin _ _ (mem_rootSet.2 ⟨hQ0, hβ'⟩)
  have hmon := minpoly.monic hβint
  have hdvd : minpoly Cl.iH.fieldRange (padicAlgClEmbedding Cl iK γ) ∣
      (minpoly ℚ_[p] γ).map (padicToFieldRange Cl iK) := minpoly.dvd _ _ hβ
  have hz : aeval (padicAlgClEmbedding Cl iK ((τ : padicAbsGaloisGroup p) γ))
      (minpoly Cl.iH.fieldRange (padicAlgClEmbedding Cl iK γ)) = 0 := by
    obtain ⟨f, hf⟩ : minpoly Cl.iH.fieldRange (padicAlgClEmbedding Cl iK γ) ∈
        Polynomial.lifts (Cl.iH.rangeRestrictField.comp iK) := by
      rw [lifts_iff_coeff_lifts]
      intro k
      obtain ⟨y, hy⟩ := exists_completedMaxUnramified_eq_coeff_of_dvd_minpoly Cl iK hreg γ _ hmon hdvd k
      exact ⟨y, Subtype.ext hy⟩
    replace hf : f.map (Cl.iH.rangeRestrictField.comp iK) = _ := hf
    have hcK : (algebraMap Cl.iH.fieldRange Cl.F.Cp).comp (Cl.iH.rangeRestrictField.comp iK) =
        (padicComplexEmbedding Cl hiK).comp (completedMaxUnramified p).subtype := by
      ext y
      show Cl.iH (iK y) = padicComplexEmbedding Cl hiK (y : ℂ_[p])
      rw [padicComplexEmbedding_K]
    have h0 : aeval (padicAlgClEmbedding Cl iK γ) (minpoly Cl.iH.fieldRange (padicAlgClEmbedding Cl iK γ)) = 0 :=
      minpoly.aeval _ _
    rw [← hf, aeval_def, eval₂_map, hcK, ← padicComplexEmbedding_coe Cl hiK, ← hom_eval₂] at h0
    rw [← hf, aeval_def, eval₂_map, hcK, ← padicComplexEmbedding_coe Cl hiK, ← hom_eval₂]
    have h1 : f.eval₂ (completedMaxUnramified p).subtype (γ : ℂ_[p]) = 0 :=
      (padicComplexEmbedding Cl hiK).injective (by rw [h0, map_zero])
    let g := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (τ : padicAbsGaloisGroup p)
    have hg : g.comp (completedMaxUnramified p).subtype = (completedMaxUnramified p).subtype := by
      ext y
      exact completedMaxUnramified_fix τ y y.2
    have h2 := Polynomial.hom_eval₂ f (completedMaxUnramified p).subtype g (γ : ℂ_[p])
    rw [hg, h1, map_zero] at h2
    rw [← padicAbsGalois_smul_coe, show (τ : padicAbsGaloisGroup p) • (γ : ℂ_[p]) = g (γ : ℂ_[p]) from rfl, ← h2,
      map_zero]
  have hmp : minpoly Cl.iH.fieldRange (padicAlgClEmbedding Cl iK ((τ : padicAbsGaloisGroup p) γ)) =
      minpoly Cl.iH.fieldRange (padicAlgClEmbedding Cl iK γ) :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hβint) hz hmon).symm
  have hmpL : minpoly Cl.iH.fieldRange (⟨_, hβ'L⟩ : L) = minpoly Cl.iH.fieldRange (⟨_, hβL⟩ : L) := by
    rw [IntermediateField.minpoly_eq, IntermediateField.minpoly_eq]
    exact hmp
  obtain ⟨e, he⟩ := MulAction.mem_orbit_iff.1 ((Normal.minpoly_eq_iff_mem_orbit L).1 hmpL)
  have hclosed : IsClosed (Cl.iH.fieldRange : Set Cl.F.Cp) := by
    have hi : Isometry Cl.iH := AddMonoidHomClass.isometry_of_norm Cl.iH Cl.iH_norm
    rw [RingHom.coe_fieldRange]
    exact hi.isClosedEmbedding.isClosed_range
  obtain ⟨σ, -, hσ⟩ := Cl.galM Cl.iH.fieldRange le_rfl
    (fun x hx => isAlgebraic_algebraMap (A := Cl.F.Cp) (⟨x, hx⟩ : Cl.iH.fieldRange))
    Cl.iH.fieldRange hclosed.closure_eq.symm L inferInstance inferInstance e
  refine ⟨σ, ?_⟩
  have h3 := hσ ⟨_, hβL⟩
  have h4 : e ⟨_, hβL⟩ = ⟨_, hβ'L⟩ := he
  rw [h4] at h3
  exact h3

theorem exists_smul_padicAlgClEmbedding_eq_on_finite_ext [CompleteSpace H] (hiK : ∀ x, ‖iK x‖ = ‖x‖)
    (hreg : ∀ x : H, IsAlgebraic iK.fieldRange x → x ∈ iK.fieldRange)
    (τ : padicInertiaSubgroup p) (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] :
    ∃ σ : Cl.F.G, ∀ x ∈ E,
      σ • padicAlgClEmbedding Cl iK x = padicAlgClEmbedding Cl iK ((τ : padicAbsGaloisGroup p) x) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ_[p] E
  obtain ⟨σ, hσ⟩ := exists_smul_padicAlgClEmbedding_eq_conj Cl hiK hreg τ (α : PadicAlgCl p)
  have hσα : padicAlgClActionAlgHom Cl iK σ (α : PadicAlgCl p) = (τ : padicAbsGaloisGroup p).toAlgHom α :=
    padicAlgClEmbedding_injective Cl iK (by rw [padicAlgClActionAlgHom_apply, padicAlgClEmbedding_padicAlgClAction]; exact hσ)
  refine ⟨σ, fun x hx => ?_⟩
  have hαa : IsAlgebraic ℚ_[p] α := Algebra.IsAlgebraic.isAlgebraic α
  have hmem : (⟨x, hx⟩ : E) ∈ Algebra.adjoin ℚ_[p] {α} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hαa, hα]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨f, hf⟩ := hmem
  have hx' : x = aeval (α : PadicAlgCl p) f := by
    have h1 : E.val (aeval α f) = E.val ⟨x, hx⟩ := congrArg E.val hf
    rw [← aeval_algHom_apply] at h1
    exact h1.symm
  rw [hx', ← padicAlgClEmbedding_padicAlgClAction, ← padicAlgClActionAlgHom_apply, ← aeval_algHom_apply, hσα,
    aeval_algHom_apply]
  rfl

theorem c_onto [CompleteSpace H] (hiK : ∀ x, ‖iK x‖ = ‖x‖)
    (hreg : ∀ x : H, IsAlgebraic iK.fieldRange x → x ∈ iK.fieldRange) :
    Function.Surjective (galoisRestrictionHom Cl iK) := by
  intro τ
  haveI := Cl.compact
  let ι := {E : IntermediateField ℚ_[p] (PadicAlgCl p) // FiniteDimensional ℚ_[p] E}
  let t : ι → Set Cl.F.G := fun E =>
    {σ | ∀ x ∈ E.1, σ • padicAlgClEmbedding Cl iK x = padicAlgClEmbedding Cl iK ((τ : padicAbsGaloisGroup p) x)}
  have hcl : ∀ E, IsClosed (t E) := by
    intro E
    have ht : t E = ⋂ x ∈ E.1,
        {σ : Cl.F.G | σ • padicAlgClEmbedding Cl iK x = padicAlgClEmbedding Cl iK ((τ : padicAbsGaloisGroup p) x)} := by
      ext σ
      simp only [t, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [ht]
    exact isClosed_biInter fun x _ => isClosed_eq (Cl.orbit_cont _) continuous_const
  haveI : Nonempty ι := ⟨⟨⊥, inferInstance⟩⟩
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    (fun E1 E2 => ⟨⟨E1.1 ⊔ E2.1, haveI := E1.2; haveI := E2.2; inferInstance⟩,
      fun σ h x hx => h x (le_sup_left (a := E1.1) hx),
      fun σ h x hx => h x (le_sup_right (b := E2.1) hx)⟩)
    (fun E => haveI := E.2; exists_smul_padicAlgClEmbedding_eq_on_finite_ext Cl hiK hreg τ E.1)
    (fun E => (hcl E).isCompact) hcl
  rw [Set.mem_iInter] at hσ
  refine ⟨σ, Subtype.ext (AlgEquiv.ext fun a => ?_)⟩
  have ha := hσ ⟨IntermediateField.adjoin ℚ_[p] {a},
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)⟩ a
    (IntermediateField.mem_adjoin_simple_self ℚ_[p] a)
  show padicAlgClAction Cl iK σ a = (τ : padicAbsGaloisGroup p) a
  exact padicAlgClEmbedding_injective Cl iK (by rw [padicAlgClEmbedding_padicAlgClAction]; exact ha)

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
