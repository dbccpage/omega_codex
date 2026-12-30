import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightDecompositionBounds.Saturation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.DenseGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspFormNondegeneracy.HeisenbergMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.PerfectForm

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Hi
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.DeterminantFactorization.Hi
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}

theorem hc_ioc : Continuous (padicIntToComplexPadic p) := (AddMonoidHomClass.isometry_of_norm (rankOneBaseCp p).ι
    (AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds.norm_padicIntToComplexPadic p)).continuous

theorem hc_rep (hP : ProP p F) (hS : Surf p (⊤ : Subgroup F)) {V : Subgroup F} (hV : IsOpen (V : Set F)) :
    ∃ (h : ℕ) (a : Fin h → V) (π : Fin h → F → ℤ_[p]), (∀ i, IsHom p V (π i)) ∧
      ∀ ψ : V → ℂ_[p], ψ ∈ ContinuousPadicComplexHoms p V → ∀ v : V, ψ v = ∑ i, padicIntToComplexPadic p (π i v) * ψ (a i) := by
  classical
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨g, a, b, hs⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP hS V hV
  obtain ⟨π, hπ, hπe⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.exists_dual_homs_surfaceGenerators p hs
  refine ⟨g + g, fun i => Sum.elim a b (finSumFinEquiv.symm i), fun i => π (finSumFinEquiv.symm i),
    fun i => hπ _, fun ψ hψ v => ?_⟩
  rw [Equiv.sum_comp finSumFinEquiv.symm fun j => padicIntToComplexPadic p (π j v) * ψ (Sum.elim a b j)]
  let f : V →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun v => Multiplicative.ofAdd (ψ v)) fun u v => by
    rw [hψ.2]; rfl
  let f' : V →* Multiplicative ℂ_[p] :=
    MonoidHom.mk' (fun v => Multiplicative.ofAdd (∑ j, padicIntToComplexPadic p (π j v) * ψ (Sum.elim a b j))) fun u v => by
      rw [← ofAdd_add]
      simp only [Subgroup.coe_mul, (hπ _).2 _ u.2 _ v.2, padicIntToComplexPadic, map_add, add_mul, Finset.sum_add_distrib]
  have gen : ∀ k, Sum.elim a b k ∈ f.eqLocus f' := fun k => by
    show Multiplicative.ofAdd (ψ _) = Multiplicative.ofAdd (∑ j, padicIntToComplexPadic p (π j _) * ψ (Sum.elim a b j))
    simp only [hπe]
    rw [Finset.sum_eq_single k] <;> simp +contextual [padicIntToComplexPadic, eq_comm]
  have := AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation.eq_top_of_isClosed_of_surface_generators_mem p (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hV) (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular.surf_top p V a b hs) (f.eqLocus f')
    (isClosed_eq (f := fun v : V => ψ v) (g := fun v : V => ∑ j, padicIntToComplexPadic p (π j v) * ψ (Sum.elim a b j)) hψ.1
      (continuous_finsetSum _ fun j _ => (hc_ioc.comp (hπ j).1.restrict).mul continuous_const))
    (fun j => gen (.inl j)) fun j => gen (.inr j)
  exact (this ▸ Subgroup.mem_top v : v ∈ f.eqLocus f')

theorem hc_sat (hP : ProP p F) (hS : Surf p (⊤ : Subgroup F)) {V : Subgroup F} (hV : IsOpen (V : Set F))
    (φ : V → ℂ_[p]) (hφ : φ ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ V 1)) (D : ℝ) (hD : ∀ v, ‖φ v‖ ≤ D) :
    ∃ (r : ℕ) (l : Fin r → F → ℤ_[p]) (d : Fin r → ℂ_[p]), (∀ j, AbH p ρ V (l j) ∧ ‖d j‖ ≤ D) ∧
      ∀ v : V, φ v = ∑ j, d j * padicIntToComplexPadic p (l j v) := by
  obtain ⟨h, a, π, hπ, rep⟩ := hc_rep hP hS hV
  have sub : Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ V 1) ≤ ContinuousPadicComplexHoms p V := Submodule.span_le.2 fun ψ ⟨_, _, _, h⟩ => h.1
  obtain ⟨r, c, e, h1, h2⟩ := hi_lin h {y | ∃ ψ ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ V 1), y = fun i => ψ (a i)}
  refine ⟨r, fun j x => ∑ i, c j i * π i x, fun j => ∑ i, padicIntToComplexPadic p (e j i) * φ (a i), fun j => ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩,
    fun v => ?_⟩
  · exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hπ i).1
  · intro x hx y hy
    simp only [(hπ _).2 x hx y hy, mul_add, Finset.sum_add_distrib]
  · intro v hv
    refine h1 (fun i => π i v) ?_ j
    rintro _ ⟨ψ, hψ, rfl⟩
    rw [← rep ψ (sub hψ) v]
    exact (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := ℂ_[p]) (φ := fun _ : V => ℂ_[p]) v))).2
      (fun ψ hψ => hv ψ hψ) hψ
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hD 1)) fun i _ => ?_
    rw [norm_mul, AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds.norm_padicIntToComplexPadic]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hD _)
  · rw [rep φ (sub hφ) v, h2 _ ⟨φ, hφ, rfl⟩]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Hi
