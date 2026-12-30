import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.FixedFields

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.Base

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem fld_exists {h : ℕ} (act : OpenInertiaAction p h) (m : ℕ) : Nonempty (finiteExtOpenFixer act m) := by
  classical
  obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.1 act.G_open
  have h1 : (1 : padicAbsGaloisGroup p) ∈ V := by
    have : (1 : padicInertiaSubgroup p) ∈ (Subtype.val ⁻¹' V : Set (padicInertiaSubgroup p)) := by
      rw [hV]; exact act.G.one_mem
    exact this
  obtain ⟨E, hE, hEV⟩ :=
    (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) V).1 (hVo.mem_nhds h1)
  let b := Module.finBasis ℚ_[p] E
  let f : Option (Fin (Module.finrank ℚ_[p] E)) → PadicAlgCl p :=
    fun o => o.elim (rootOfP p m) (fun i => (b i : PadicAlgCl p))
  let S : Set ℂ_[p] := Set.range fun o => ((f o : PadicAlgCl p) : ℂ_[p])
  let K := IntermediateField.adjoin (completedMaxUnramified p) S
  have hfd : FiniteDimensional (completedMaxUnramified p) K := by
    have : Finite S := Set.finite_range _ |>.to_subtype
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ ⟨o, rfl⟩
    exact (isAlgebraic_completedMaxUnramified_coe _).isIntegral
  have hS : ∀ o, ((f o : PadicAlgCl p) : ℂ_[p]) ∈ K :=
    fun o => IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩
  have hfix : (inertiaFixingSubgroup K : Set (padicInertiaSubgroup p)) =
      ⋂ o, {τ : padicInertiaSubgroup p | τ • ((f o : PadicAlgCl p) : ℂ_[p]) = (f o : PadicAlgCl p)} := by
    ext τ
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq, mem_fixH]
    refine ⟨fun hτ o => hτ _ (hS o), fun hτ => inertia_smul_eq_of_mem_adjoin S τ ?_⟩
    rintro _ ⟨o, rfl⟩
    exact hτ o
  refine ⟨⟨K, hfd, ?_, ?_, hS none⟩⟩
  · rw [hfix]
    exact isOpen_iInter_of_finite fun o => isOpen_inertia_stabilizer_algebraic (f o)
  · intro τ hτ
    have hb : ∀ i, (τ : padicAbsGaloisGroup p) (b i : PadicAlgCl p) = b i := by
      intro i
      have h2 := (mem_fixH K τ).1 hτ _ (hS (some i))
      rw [padicAbsGalois_subgroup_smul_def, padicAbsGalois_smul_coe] at h2
      exact AbsoluteGrothendieck.PadicGaloisTowers.Gal.padicAlgCl_coe_injective h2
    have hfE : (τ : padicAbsGaloisGroup p) ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hs := congrArg (fun y : E => (y : PadicAlgCl p)) (b.sum_repr ⟨x, hx⟩)
      simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at hs
      rw [← hs, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, hb i, ← Algebra.smul_def]
    have h3 : τ ∈ (Subtype.val ⁻¹' V : Set (padicInertiaSubgroup p)) := hEV hfE
    rw [hV] at h3
    exact h3

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.Base
