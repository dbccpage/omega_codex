import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
import Gln.Functoriality.SmallRank.Statements.CuspForms.Converses
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.PartialSums
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.XiBound
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.AlmostSquareIntegrable
import Gln.Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
section
open Set Filter Topology Function MeasureTheory
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.V.HilbertDerivativeAdmissibility
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.HarishChandraAdmissibility LocalHarmonicAnalysis.GlobalFlathSymplectic ContinuousLinearMap
section der
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem ext_dense {S : Set E} (dS : Dense S) {w : E} (h : ∀ a ∈ S, ⟪a, w⟫_ℂ = 0) : w = 0 := by
  have c : IsClosed {a : E | ⟪a, w⟫_ℂ = 0} := isClosed_eq (by fun_prop) continuous_const
  have : ⟪w, w⟫_ℂ = 0 := (c.closure_subset_iff.2 h) (dS w)
  exact inner_self_eq_zero.1 this
theorem derAll (c : ℝ → E ≃ₗᵢ[ℂ] E) (add : ∀ s t x, c (s + t) x = c s (c t x)) (zero : ∀ x, c 0 x = x)
    (cont : ∀ x, Continuous fun t => c t x) {S : Set E} (dS : Dense S) (iS : ∀ t, ∀ a ∈ S, c t a ∈ S) {v v' : E}
    (h : ∀ a ∈ S, HasDerivAt (fun t : ℝ => ⟪a, c t v⟫_ℂ) ⟪a, v'⟫_ℂ 0) : HasDerivAt (fun t => c t v) v' 0 := by
  have inv : ∀ t x, c t (c (-t) x) = x := fun t x => by rw [← add, add_neg_cancel, zero]
  have s1 : ∀ a ∈ S, ∀ t, HasDerivAt (fun r => ⟪a, c r v⟫_ℂ) ⟪a, c t v'⟫_ℂ t := fun a ha t => by
    have d := h _ (iS (-t) a ha)
    rw [← sub_self t] at d
    have e : ∀ r, ⟪c (-t) a, c (r - t) v⟫_ℂ = ⟪a, c r v⟫_ℂ := fun r => by
      have : c r v = c t (c (r - t) v) := by rw [← add]; congr 2; ring
      rw [this]
      conv_rhs => rw [← inv t a]
      rw [LinearIsometryEquiv.inner_map_map]
    have e' : ⟪c (-t) a, v'⟫_ℂ = ⟪a, c t v'⟫_ℂ := by
      conv_rhs => rw [← inv t a]
      rw [LinearIsometryEquiv.inner_map_map]
    rw [← e']
    simpa only [e] using d.comp_sub_const t t
  have cv : Continuous fun t => c t v' := cont v'
  have s2 : ∀ t : ℝ, c t v = v + ∫ s in (0 : ℝ)..t, c s v' := fun t => by
    refine sub_eq_zero.1 (ext_dense dS fun a ha => ?_)
    have i1 : ⟪a, ∫ s in (0 : ℝ)..t, c s v'⟫_ℂ = ∫ s in (0 : ℝ)..t, ⟪a, c s v'⟫_ℂ :=
      ((innerSL ℂ a).intervalIntegral_comp_comm (cv.intervalIntegrable _ _)).symm
    have i2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => s1 a ha s)
      ((continuous_const.inner cv).intervalIntegrable _ _)
    rw [inner_sub_right, inner_add_right, i1, i2, zero]; ring
  have d := (cv.integral_hasStrictDerivAt 0 0).hasDerivAt.const_add v
  rw [zero] at d
  exact d.congr_of_eventuallyEq (.of_forall s2)
end der
section adm
variable {H G C : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [Group C] [TopologicalSpace C]
theorem admAbs {Kc : Subgroup G} (M : IwasawaMatrixGroup G Kc) (E : URep H) (A : URep G) (j : G →* H) (q : C →* H) (B : URep C)
    (Φ : B.E ≃ₗ[ℂ] BoundedIntertwiners A (ur E) j) (h1 : ∀ h b u, (Φ (B.ρ h b)).1 u = E.ρ (q h) ((Φ b).1 u))
    (h2 : ∀ b b' u u', ⟪(Φ b).1 u, (Φ b').1 u'⟫_ℂ = ⟪b, b'⟫_ℂ * ⟪u, u'⟫_ℂ) (hA : BoundedIntertwiners A (ur E) j ≠ ⊥)
    (dec : ∀ k : H, ∃ a c, k = j a * q c) {x : E.E} (kx : IsKFiniteVector₂ (ur E) (j '' Kc) x) (L : Submodule ℂ (Kc → ℂ))
    [FiniteDimensional ℂ L] : ∃ W : Submodule ℂ E.E, FiniteDimensional ℂ W ∧
      ∀ y ∈ (Submodule.span ℂ (Set.range fun g => E.ρ (j g) x)).topologicalClosure,
        (∀ z, (fun k : Kc => ⟪z, E.ρ (j k) y⟫_ℂ) ∈ L) → y ∈ W := by
  set U := Submodule.span ℂ ((fun k => E.ρ k x) '' (j '' Kc))
  have : FiniteDimensional ℂ U := kx
  let Lm : U →ₗ[ℂ] (Kc → ℂ) := LinearMap.pi fun k => (innerₛₗ ℂ (E.ρ (j k) x)) ∘ₗ U.subtype
  obtain ⟨W1, fd, hW⟩ := exists_finiteDimensional_of_inner_mem M A (LinearMap.range Lm)
  let W0 := Submodule.span ℂ (Set.range fun b => adjoint (Φ b).1 x)
  have ad : ∀ b g y, adjoint (Φ b).1 (E.ρ (j g) y) = A.ρ g (adjoint (Φ b).1 y) := fun b g => adj_tw _ _ _ ((Φ b).2 g)
  have : FiniteDimensional ℂ W0 := Submodule.finiteDimensional_of_le (S₂ := W1) (Submodule.span_le.2 (by
    rintro _ ⟨b, rfl⟩
    refine hW _ fun y => ⟨U.orthogonalProjectionOnto ((Φ b).1 y), funext fun k => ?_⟩
    show ⟪_, U.starProjection _⟫_ℂ = _
    rw [← ad, adjoint_inner_left, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (show E.ρ (j k) x ∈ U from Submodule.subset_span ⟨_, ⟨_, k.2, rfl⟩, rfl⟩)]))
  let u := stdOrthonormalBasis ℂ W0
  have nm : ∀ b (a : A.E), ‖(Φ b).1 a‖ = ‖a‖ * ‖b‖ := fun b a => by
    have := congrArg norm (h2 b b a a)
    simp only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, norm_algebraMap', norm_norm] at this
    rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, this]; ring
  let β : A.E → B.E →L[ℂ] E.E := fun a => LinearMap.mkContinuous
    { toFun := fun b => (Φ b).1 a, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp } ‖a‖ fun b => (nm b a).le
  have ex : x = ∑ i, (Φ (adjoint (β (u i).1) x)).1 (u i).1 := by
    obtain ⟨S, hS, S0⟩ := (Submodule.ne_bot_iff _).1 hA
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 S0
    refine sub_eq_zero.1 (total E {y | ∃ b a, y = (Φ b).1 a} ?_ ⟨Φ.symm ⟨S, hS⟩, a, by simp⟩ ha ?_)
    · rintro g _ ⟨b, a, rfl⟩
      obtain ⟨a', c, rfl⟩ := dec g
      refine Submodule.subset_span ⟨B.ρ c b, A.ρ a' a, ?_⟩
      rw [(Φ _).2, h1, ← (ur E).mul]
    · rintro _ ⟨b, a, rfl⟩
      have := congrArg (fun y : W0 => ⟪a, y.1⟫_ℂ) (u.sum_repr' ⟨_, Submodule.subset_span ⟨b, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, inner_sum, inner_smul_right, Submodule.coe_inner,
        adjoint_inner_right] at this
      rw [inner_sub_right, inner_sum, ← this, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [h2, adjoint_inner_right]; rfl
  let Z := Submodule.span ℂ (Set.range fun i => adjoint (β (u i).1) x)
  have : FiniteDimensional ℂ Z := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let e := stdOrthonormalBasis ℂ Z
  let Q : E.E →L[ℂ] E.E := ∑ m, (Φ (e m).1).1 ∘L adjoint (Φ (e m).1).1
  have Q1 : ∀ y, Q y = ∑ m, (Φ (e m).1).1 (adjoint (Φ (e m).1).1 y) := fun y => by simp [Q, sum_apply]
  have ae : ∀ (c b : B.E) a, adjoint (Φ c).1 ((Φ b).1 a) = ⟪c, b⟫_ℂ • a := fun c b a => ext_inner_left ℂ fun w => by
    rw [adjoint_inner_right, h2, inner_smul_right]
  have Qb : ∀ b ∈ Z, ∀ a, Q ((Φ b).1 a) = (Φ b).1 a := fun b hb a => by
    have := congrArg Subtype.val (e.sum_repr' ⟨b, hb⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at this
    rw [Q1]
    conv_rhs => rw [← this]
    simp only [ae, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  have Qj : ∀ y ∈ (Submodule.span ℂ (Set.range fun g => E.ρ (j g) x)).topologicalClosure, Q y = y := fun y hy => by
    have c : IsClosed {y | Q y = y} := isClosed_eq Q.continuous continuous_id
    refine (Submodule.topologicalClosure_minimal _ (t := LinearMap.eqLocus Q.toLinearMap LinearMap.id) ?_ c) hy
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    have e2 : E.ρ (j g) x = ∑ i, (Φ (adjoint (β (u i).1) x)).1 (A.ρ g (u i).1) := by
      conv_lhs => rw [ex]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => ((Φ _).2 g _).symm
    show Q (E.ρ (j g) x) = E.ρ (j g) x
    rw [e2, map_sum]
    exact Finset.sum_congr rfl fun i _ => Qb _ (Submodule.subset_span ⟨i, rfl⟩) _
  obtain ⟨WA, fA, hWA⟩ := exists_finiteDimensional_of_coefficient_mem M A L
  refine ⟨⨆ m, WA.map (Φ (e m).1).1.toLinearMap, inferInstance, fun y hy hL => ?_⟩
  rw [← Qj y hy, Q1]
  refine Submodule.sum_mem _ fun m _ => Submodule.mem_iSup_of_mem m ⟨_, hWA _ fun w => ?_, rfl⟩
  convert hL ((Φ (e m).1).1 w) using 1
  funext k
  show ⟪w, A.ρ k _⟫_ℂ = _
  rw [← ad, adjoint_inner_right]
end adm
end CyclicBaseChange.V.HilbertDerivativeAdmissibility
end
end
section
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.V.HilbertDerivativeAdmissibility
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath
theorem inner_eq_integral_mul_conj {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H} {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
    (hσ : ClosedInv Γ 𝒩 μ D σ) (a b : σ) :
    ⟪EisensteinContinuation.N.jH hσ b, EisensteinContinuation.N.jH hσ a⟫_ℂ = ∫ y in D, a.1 y * conj (b.1 y) ∂μ := by
  rw [EisensteinContinuation.N.inner_hilbertEmbedding]
  refine integral_congr_ae ?_
  filter_upwards [EisensteinContinuation.N.jH_ae_eq_restrict hσ b] with y hy
  rw [hy]
theorem pack' {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ]
    {μ : Measure H} [μ.IsHaarMeasure] {D : Set H} {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
    (h : CuspRep Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite)
    (hf : μ D < ⊤) (hs : Smoother Γ 𝒩 μ D) : ∃ (E : URep H) (i : σ →ₗ[ℂ] E.E), Function.Injective i ∧ DenseRange i ∧
    (∀ g (φ ψ : σ), ψ.1 = rt g φ.1 → i ψ = E.ρ g (i φ)) ∧ CompactApproximateIdentity (ur E) μ ∧
    (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      [SecondCountableTopology X] (ν : Measure X) [IsFiniteMeasure ν] (p : X → H), Continuous p →
      ∀ α : X → ℂ, Continuous α → ∀ φ : σ, ∃ ψ : σ, (ψ.1 = fun g => ∫ x, α x * φ.1 (g * p x) ∂ν) ∧
        i ψ = ∫ x, α x • E.ρ (p x) (i φ) ∂ν) ∧
    ∀ a b : σ, ⟪i b, i a⟫_ℂ = ∫ y in D, a.1 y * conj (b.1 y) ∂μ := by
  have := WhittakerFunctionals.right_of_lattice μ hD hf
  refine ⟨hsURep h hD hΓ, EisensteinContinuation.N.jH h.1, EisensteinContinuation.N.hilbertEmbedding_injective h.1 hD, EisensteinContinuation.N.denseRange_jH h.1, fun g φ ψ e => ?_,
    compactApproximateIdentity_of_smoother h.1 hD hΓ hf hs, fun X _ _ _ _ _ ν _ p hp α hα φ => ?_, inner_eq_integral_mul_conj h.1⟩
  · exact (congrArg _ (Subtype.ext e)).trans (EisensteinContinuation.N.π0_j h.1 hD g φ).symm
  · obtain ⟨m, e⟩ := EisensteinContinuation.N.integral_smul_rep_jH_eq_jH_conv h.1 hD ν hp hα (.of_compactSpace _) φ
    exact ⟨_, rfl, e.symm⟩
open AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem dat' (π : Cusp K (Fin n)) : ∃ D : Dat π, Cen π.1 D.s ∧ ∃ (μ : Measure (G1 K (Fin n))) (Dm : Set (G1 K (Fin n))),
    μ.IsHaarMeasure ∧ SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) Dm μ ∧ SymplecticTransfer.CuspRep (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ Dm (π.1.map res1) ∧
    ∀ a b : π.1, ⟪D.i b, D.i a⟫_ℂ = RamanujanSelberg.ipK μ Dm a.1 b.1 := by
  obtain ⟨⟨s, hs⟩, μ, D, hμ, hD, h⟩ := π.2
  obtain ⟨hf, sm⟩ := reductionTheoryStatement_numberField K n μ D hμ hD
  obtain ⟨E, i, i1, i2, i3, i4, i5, i6⟩ := pack' h hD Γ1_fin hf sm
  let r := (res1 (K := K) (ι := Fin n)).submoduleMap π.1
  have rs := (res1 (K := K) (ι := Fin n)).submoduleMap_surjective π.1
  have ri : Function.Injective r := fun a b e => Subtype.ext (funext fun g => by
    rw [hs.eq a.2, hs.eq b.2]; exact congrArg _ (congrFun (congrArg Subtype.val e) (AutomorphicRepresentationsGL.pj g)))
  have k : ∀ φ ∈ π.1, ∀ g x, φ (g * x) = Complex.exp (s * tG g) * (Complex.exp (s * tG x) * φ (AutomorphicRepresentationsGL.pj g * AutomorphicRepresentationsGL.pj x).1) :=
    fun φ hφ g x => by rw [hs.eq hφ, logNormDet_mul, AutomorphicRepresentationsGL.normOneProj_mul]; push_cast; rw [mul_add, Complex.exp_add, mul_assoc]
  refine ⟨⟨s, unitaryPullback E pjH AutomorphicRepresentationsGL.continuous_normOneProj fun g => ⟨g.1, AutomorphicRepresentationsGL.normOneProj_coe g⟩, i ∘ₗ r, i1.comp ri,
    (congrArg Dense (rs.range_comp i)).mpr i2, fun g φ => ?_,
    ⟨μ.map Subtype.val, ⟨fun C hC => ?_⟩, compactApproximateIdentity_ucomp_map_val E μ i4⟩, fun X _ _ _ _ _ ν _ p hp α hα φ => ?_⟩,
    hs, μ, D, hμ, hD, h, fun a b => i6 (r a) (r b)⟩
  · refine .trans ?_ (congrArg _ (i3 (AutomorphicRepresentationsGL.pj g) (r φ) ⟨_, h.1.2.1 _ _ (r φ).2⟩ rfl))
    rw [← map_smul]
    refine congrArg i (Subtype.ext (funext fun x => ?_))
    have := k _ φ.2 x.1 g
    rw [tG_eq_zero_of_mem_G1, AutomorphicRepresentationsGL.normOneProj_coe] at this
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at this
    exact this
  · rw [me.map_apply]
    exact (AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal.isCompact_preimage hC).measure_lt_top
  · obtain ⟨ψ, e1, e2⟩ := i5 X ν _ (AutomorphicRepresentationsGL.continuous_normOneProj.comp hp) (fun x => α x * Complex.exp (s * tG (p x)))
      (by have := continuous_logNormDet (K := K) (ι := Fin n); fun_prop) (r φ)
    obtain ⟨ψ, rfl⟩ := rs ψ
    refine ⟨ψ, funext fun g => ?_, e2⟩
    rw [hs.eq ψ.2, show ψ.1 (AutomorphicRepresentationsGL.pj g).1 = _ from congrFun e1 (AutomorphicRepresentationsGL.pj g), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [k _ φ.2 g (p x)]
    show _ * (_ * φ.1 (AutomorphicRepresentationsGL.pj g * AutomorphicRepresentationsGL.pj (p x)).1) = _
    ring
end CyclicBaseChange.V.HilbertDerivativeAdmissibility
end
end
section
open NumberField MeasureTheory Matrix Filter
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.V
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis (UnitaryContinuousRep)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (IsKFiniteVector₂)
open LocalHarmonicAnalysis.Lr (MaximalCompactGL dk Adm nM pr)
open LocalHarmonicAnalysis.Lr.L (at' sj)
open RamanujanSelberg (GLFin GK L2e ipK)
open RamanujanSelberg.HarishChandraXiIntegrability (SLn)
section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def Low (j : ℕ) (r : ℝ) (x : GLFin n 𝕜) : Prop := ∀ a b : Fin n, b.val < j → j ≤ a.val → ‖x.val a b‖ ≤ r
def Ray (j : ℕ) (t : ℝ) (b : GLFin n 𝕜) : Prop := b.val.det = 1 ∧ ∃ z, b = GeneralLinearGroup.scalar (Fin n) z * (at' 𝕜 n j t)⁻¹
def ex (𝕜 : Type) [RCLike 𝕜] (n j : ℕ) (p : ℝ) : ℝ := dk 𝕜 * (j * (n - j : ℝ)) / p
def Dec (c : GLFin n 𝕜 → ℂ) : Prop := ∀ Ω : Set (GLFin n 𝕜), IsCompact Ω → (∀ g ∈ Ω, g.val.det = 1) → ∀ j ≤ n, ∀ p : ℝ, 2 < p →
  ∃ C : ℝ, ∀ g ∈ Ω, ∀ g' ∈ Ω, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ b, Ray j t b → ‖c (g * b * g')‖ ≤ C * t ^ ex 𝕜 n j p
def DecaysAlongTorusInverse (c : GLFin n 𝕜 → ℂ) : Prop := ∀ k ∈ MaximalCompactGL 𝕜 n, ∀ j ≤ n, ∀ p : ℝ, 2 < p →
  ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ‖c (k⁻¹ * (at' 𝕜 n j t)⁻¹)‖ ≤ C * t ^ ex 𝕜 n j p
structure AdR (R : UnitaryContinuousRep (GLFin n 𝕜)) : Prop where
  cen : ∀ z, ∃ c : ℂ, ∀ x, R.ρ (GeneralLinearGroup.scalar (Fin n) z) x = c • x
  den : ∀ x : R.E, x ≠ 0 → ∃ a, IsKFiniteVector₂ R (MaximalCompactGL 𝕜 n) a ∧ ⟪a, x⟫_ℂ ≠ 0
  adm : ∀ x, IsKFiniteVector₂ R (MaximalCompactGL 𝕜 n) x → ∀ L : Submodule ℂ (MaximalCompactGL 𝕜 n → ℂ), FiniteDimensional ℂ L →
    ∃ W : Submodule ℂ R.E, FiniteDimensional ℂ W ∧
      ∀ y ∈ (Submodule.span ℂ (Set.range fun g => R.ρ g x)).topologicalClosure,
        (∀ z, (fun k : MaximalCompactGL 𝕜 n => ⟪z, R.ρ k y⟫_ℂ) ∈ L) → y ∈ W
end
section
variable (𝕜 : Type) [RCLike 𝕜]
def SmallLowerBlockVolume : Prop := ∀ (n j : ℕ) [MeasurableSpace (SLn 𝕜 n)] [BorelSpace (SLn 𝕜 n)] (ν : Measure (SLn 𝕜 n)), ν.IsHaarMeasure → j ≤ n →
  ∀ W : Set (GLFin n 𝕜), IsCompact W → ∃ C : ℝ, ∀ r : ℝ, 0 < r →
    ν {x | x.1 ∈ W ∧ Low j r x.1 ∧ Low j r x.1⁻¹} ≤ ENNReal.ofReal (C * r ^ (dk 𝕜 * (j * (n - j)) : ℕ))
def Hold : Prop := SmallLowerBlockVolume 𝕜 → ∀ (n : ℕ) (R : UnitaryContinuousRep (GLFin n 𝕜)) (x : R.E), x ≠ 0 → (L2e fun h => ⟪x, R.ρ h x⟫_ℂ) →
  ∃ x₀ : R.E, x₀ ≠ 0 ∧ Dec fun h => ⟪x₀, R.ρ h x₀⟫_ℂ
def KFiniteCoefficientDecay : Prop := ∀ (n : ℕ) (R : UnitaryContinuousRep (GLFin n 𝕜)) (x₀ : R.E), 0 < n → AdR R → x₀ ≠ 0 → (Dec fun h => ⟪x₀, R.ρ h x₀⟫_ℂ) →
  ∃ u : R.E, u ≠ 0 ∧ IsKFiniteVector₂ R (MaximalCompactGL 𝕜 n) u ∧ ∀ y, IsKFiniteVector₂ R (MaximalCompactGL 𝕜 n) y → DecaysAlongTorusInverse fun h => ⟪u, R.ρ h y⟫_ℂ
def LanglandsLimitAgainstDecay : Prop := ∀ (n : ℕ) (χ : Fin n → 𝕜 → ℂ) (ν : Fin n → ℝ) P S, Adm χ ν P S → sj n ν = 0 →
  ∀ f₀ ∈ P, f₀ ≠ 0 → (∀ f ∈ P, DecaysAlongTorusInverse (pr f₀ f)) → ν = 0
end
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
structure ArchimedeanHilbertRepresentation (π : Cusp K (Fin n)) (j : GLFin n 𝕜 →* GK K n) where
  R : UnitaryContinuousRep (GLFin n 𝕜)
  i : π.1 →ₗ[ℂ] R.E
  inj : Function.Injective i
  eqv : ∀ g (φ : π.1), i ⟨rt (j g) φ.1, π.rinv _ _ φ.2⟩ = R.ρ g (i φ)
  ip : ∃ μ D, μ.IsHaarMeasure ∧ SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ ∧ ∀ a b : π.1, ⟪i b, i a⟫_ℂ = ipK μ D a.1 b.1
  auxiliaryProperty₄ : AdR R
  tot : ∀ u : R.E, u ≠ 0 → ∀ φ : π.1, φ ≠ 0 → ∃ (a : GLFin n 𝕜) (b : GK K n), (∀ h, j h * b = b * j h) ∧
    ⟪u, R.ρ a (i ⟨rt b φ.1, π.rinv _ _ φ.2⟩)⟫_ℂ ≠ 0
  der : ∀ P T, IsGK P → ∀ hT : IsGKModuleMap j P π.1 T, ∀ f (hf : f ∈ P) X (hX : lieDerivativeAlong (MonoidHom.id _) X f ∈ P) (a : R.E),
    HasDerivAt (fun t : ℝ => ⟪a, R.ρ (matrixExpGL X t) (i ⟨T f, (hT f hf).1⟩)⟫_ℂ) ⟪a, i ⟨T (lieDerivativeAlong (MonoidHom.id _) X f), (hT _ hX).1⟩⟫_ℂ 0
end
def HilbertModelExists : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), 0 < n → π.Unitary →
  (∀ w, Nonempty (ArchimedeanHilbertRepresentation π (jR w))) ∧ ∀ w, Nonempty (ArchimedeanHilbertRepresentation π (jC w))
def Mem : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (ψ : RamanujanSelberg.G K n → ℂ) (e : RamanujanSelberg.G K n ≃ₜ* GK K n),
  0 < n → π.Unitary → RamanujanSelberg.IsAdelicModelComparison e → RamanujanSelberg.IsCuspForm ψ → (∀ᶠ v in cofinite, RamanujanSelberg.Sat v ψ (RamanujanSelberg.satR π v)) → (fun g => ψ (e.symm g)) ∈ π.1
def InvariantProbMeasureUnique : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
  (Z : Subgroup H) [MeasurableSpace (H ⧸ Z)] [BorelSpace (H ⧸ Z)] (μ μ' : Measure (H ⧸ Z)), IsProbabilityMeasure μ →
  IsProbabilityMeasure μ' → SMulInvariantMeasure H _ μ → SMulInvariantMeasure H _ μ' → μ = μ'
def Coe : Prop := InvariantProbMeasureUnique → Mem → ∀ (K : Type) [Field K] [NumberField K] (π : UC K) (f : RamanujanSelberg.Form K) (h : f.n = π.1.1), RamanujanSelberg.IsVectorOf₂ f π →
  (∀ w hw, RamanujanSelberg.IsTemperedAtPlace (RamanujanSelberg.infinitePlaceEmbedding w (InfinitePlace.Completion.ringEquivRealOfIsReal hw)) f.φ → ∀ D : ArchimedeanHilbertRepresentation π.1.2 (jR ⟨w, hw⟩),
    ∃ x : D.R.E, x ≠ 0 ∧ L2e fun h => ⟪x, D.R.ρ h x⟫_ℂ) ∧
  ∀ w hw, RamanujanSelberg.IsTemperedAtPlace (RamanujanSelberg.infinitePlaceEmbedding w (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw)) f.φ → ∀ D : ArchimedeanHilbertRepresentation π.1.2 (jC ⟨w, hw⟩),
    ∃ x : D.R.E, x ≠ 0 ∧ L2e fun h => ⟪x, D.R.ρ h x⟫_ℂ
def Zer (𝕜 : Type) [RCLike 𝕜] : Prop := LanglandsLimitAgainstDecay 𝕜 → ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n))
  (j : GLFin n 𝕜 →* GK K n) (D : ArchimedeanHilbertRepresentation π j) (u : D.R.E), u ≠ 0 → IsKFiniteVector₂ D.R (MaximalCompactGL 𝕜 n) u →
  (∀ y, IsKFiniteVector₂ D.R (MaximalCompactGL 𝕜 n) y → DecaysAlongTorusInverse fun h => ⟪u, D.R.ρ h y⟫_ℂ) →
  ∀ (χ : Fin n → 𝕜 → ℂ) (ν : Fin n → ℝ) P S, Adm χ ν P S → sj n ν = 0 → Maps j P π.1 → ν = 0
def ArchimedeanTemperedConverse : Prop := ∀ (K : Type) [Field K] [NumberField K] (π : UC K) (f : RamanujanSelberg.Form K), RamanujanSelberg.IsVectorOf₂ f π →
  (∀ w hw, RamanujanSelberg.IsTemperedAtPlace (RamanujanSelberg.infinitePlaceEmbedding w (InfinitePlace.Completion.ringEquivRealOfIsReal hw)) f.φ → ∀ a ∈ π.1.2.parR ⟨w, hw⟩, a.2 = 0) ∧
  ∀ w hw, RamanujanSelberg.IsTemperedAtPlace (RamanujanSelberg.infinitePlaceEmbedding w (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw)) f.φ →
    ∀ a ∈ π.1.2.parC ⟨w, hw⟩, a.2.re = 0
end CyclicBaseChange.V
end
end
section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.V.InvariantSubspaceAdmissibility
open LocalHarmonicAnalysis (UnitaryContinuousRep)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (IsKFiniteVector₂)
section gen
variable {G : Type} [Group G] [TopologicalSpace G] (π : UnitaryContinuousRep G)
theorem in_inv (g) (x y : π.E) : ⟪π.ρ g x, y⟫_ℂ = ⟪x, π.ρ g⁻¹ y⟫_ℂ := by
  rw [← (π.ρ g).inner_map_map x, ← π.mul, mul_inv_cancel, π.one]
theorem apply_mem_span_subgroup_orbit (S : Subgroup G) (u : π.E) {g} (hg : g ∈ S) :
    ∀ x ∈ Submodule.span ℂ ((fun k => π.ρ k u) '' S), π.ρ g x ∈ Submodule.span ℂ ((fun k => π.ρ k u) '' S) :=
  (Submodule.span_le (p := (Submodule.span ℂ ((fun k => π.ρ k u) '' S)).comap (π.ρ g).toLinearEquiv.toLinearMap)).2 (by
    rintro _ ⟨k', h, rfl⟩; exact Submodule.subset_span ⟨g * k', mul_mem hg h, π.mul _ _ _⟩)
theorem kf_mem (S : Subgroup G) {u x : π.E} (h : IsKFiniteVector₂ π S u) (hx : x ∈ Submodule.span ℂ ((fun k => π.ρ k u) '' S)) :
    IsKFiniteVector₂ π S x :=
  have : FiniteDimensional ℂ _ := h
  Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => π.ρ k u) '' S))
    (Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact apply_mem_span_subgroup_orbit π S u hk x hx))
end gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] (π : UnitaryContinuousRep H) (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
theorem cc (a b : π.E) : Continuous fun k => ⟪π.ρ k b, a⟫_ℂ := (π.cont b).inner continuous_const
theorem ci {f : H → ℂ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
def O (a b : π.E) : π.E →L[ℂ] π.E := π.op μ (ci μ (cc π a b))
theorem O_ap (a b w : π.E) : O π μ a b w = ∫ k, ⟪π.ρ k b, a⟫_ℂ • π.ρ k w ∂μ := rfl
theorem O_in (a b w t : π.E) : ⟪t, O π μ a b w⟫_ℂ = ∫ k, ⟪π.ρ k b, a⟫_ℂ * ⟪t, π.ρ k w⟫_ℂ ∂μ := by
  rw [O_ap, ← integral_inner (π.op_int (ci μ (cc π a b)) w)]
  simp only [inner_smul_right]
def CoefficientOperatorLinear (b w : π.E) : π.E →ₗ[ℂ] π.E where
  toFun a := O π μ a b w
  map_add' a a' := by
    simp only [O_ap, inner_add_right, add_smul]
    exact integral_add (π.op_int (ci μ (cc π a b)) w) (π.op_int (ci μ (cc π a' b)) w)
  map_smul' c a := by
    simp only [O_ap, inner_smul_right, mul_smul, integral_smul, RingHom.id_apply]
theorem O_eq (h : H) (a b w : π.E) : π.ρ h (O π μ a b w) = O π μ (π.ρ h a) b w := ext_inner_left ℂ fun t => by
  rw [← inv_inv h, ← in_inv, inv_inv, O_in, O_in, ← integral_mul_left_eq_self _ h⁻¹]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only [π.mul]
  rw [in_inv π h⁻¹, (π.ρ h⁻¹).inner_map_map, inv_inv]
theorem O_le (a b w t : π.E) {B : ℝ} (h : ∀ k, ‖⟪t, π.ρ k w⟫_ℂ‖ ≤ B) : ‖⟪t, O π μ a b w⟫_ℂ‖ ≤ ‖b‖ * ‖a‖ * B := by
  rw [O_in]
  refine (norm_integral_le_of_norm_le_const (C := ‖b‖ * ‖a‖ * B) (.of_forall fun k => ?_)).trans_eq (by simp)
  rw [norm_mul]
  refine mul_le_mul ((norm_inner_le_norm _ _).trans_eq ?_) (h k) (norm_nonneg _) (by positivity)
  rw [LinearIsometryEquiv.norm_map]
theorem O_orth (a b w t : π.E) (h : ∀ k, ⟪t, π.ρ k w⟫_ℂ = 0) : ⟪t, O π μ a b w⟫_ℂ = 0 := by
  simp only [O_in, h, mul_zero, integral_zero]
theorem O_mem (a b w : π.E) (U : Submodule ℂ π.E) (h : ∀ k, π.ρ k w ∈ U) : O π μ a b w ∈ U.topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  exact fun t ht => O_orth π μ a b w t fun k => (Submodule.mem_orthogonal' _ _).1 ht _ (h k)
theorem O_pos {a b : π.E} (h : ⟪a, b⟫_ℂ ≠ 0) : ⟪a, O π μ a b b⟫_ℂ ≠ 0 := by
  have e : ∀ k, ⟪π.ρ k b, a⟫_ℂ * ⟪a, π.ρ k b⟫_ℂ = ((‖⟪π.ρ k b, a⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [← inner_conj_symm a, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [O_in, e, integral_complex_ofReal, Ne, Complex.ofReal_eq_zero]
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) ((cc π a b).norm.pow 2)
    (HasCompactSupport.of_compactSpace _) (fun k => sq_nonneg _) ?_).ne'
  show ‖⟪π.ρ 1 b, a⟫_ℂ‖ ^ 2 ≠ 0
  rw [π.one]
  exact pow_ne_zero _ (norm_ne_zero_iff.2 fun z => h (inner_eq_zero_symm.1 z))
theorem O_kf {a : π.E} (h : IsKFiniteVector₂ π (⊤ : Subgroup H) a) (b w : π.E) : IsKFiniteVector₂ π (⊤ : Subgroup H) (O π μ a b w) :=
  h.map (CoefficientOperatorLinear π μ b w) fun k hk => ⟨k, hk, O_eq π μ k a b w⟩
theorem O_span (V : Submodule ℂ π.E) (hV : ∀ a, IsKFiniteVector₂ π (⊤ : Subgroup H) a → O π μ a a a ∈ V) {y}
    (hy : IsKFiniteVector₂ π (⊤ : Subgroup H) y) : y ∈ V := by
  set U := Submodule.span ℂ ((fun k => π.ρ k y) '' (⊤ : Subgroup H)) with hU
  have : FiniteDimensional ℂ U := hy
  have : FiniteDimensional ℂ (V ⊓ U : Submodule ℂ π.E) := Submodule.finiteDimensional_of_le inf_le_right
  obtain ⟨y1, h1, z, hz, e⟩ := Submodule.exists_add_mem_mem_orthogonal (K := V ⊓ U) y
  have yU : y ∈ U := Submodule.subset_span ⟨1, trivial, π.one y⟩
  have zU : z ∈ U := by rw [show z = y - y1 by rw [e]; abel]; exact sub_mem yU h1.2
  have m := O_mem π μ z z z U fun k => apply_mem_span_subgroup_orbit π ⊤ y trivial z zU
  rw [(Submodule.closed_of_finiteDimensional U).submodule_topologicalClosure_eq] at m
  have z0 : z = 0 := by
    by_contra z0
    exact O_pos π μ (inner_self_ne_zero.2 z0)
      ((Submodule.mem_orthogonal' _ _).1 hz _ ⟨hV z (kf_mem π ⊤ hy zU), m⟩)
  rw [e, z0, add_zero]; exact h1.1
theorem clo {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : E →L[ℂ] E) (V0 W : Submodule ℂ E)
    [FiniteDimensional ℂ W] (h : ∀ v ∈ V0, T v ∈ W) {w} (hw : w ∈ V0.topologicalClosure) : ∃ v ∈ V0, T v = T w := by
  have : FiniteDimensional ℂ (V0.map T.toLinearMap) :=
    Submodule.finiteDimensional_of_le (S₂ := W) (by rintro _ ⟨v, hv, rfl⟩; exact h v hv)
  exact Submodule.topologicalClosure_minimal V0 (t := (V0.map T.toLinearMap).comap T.toLinearMap)
    (fun v hv => ⟨v, hv, rfl⟩) ((Submodule.closed_of_finiteDimensional (V0.map T.toLinearMap)).preimage T.continuous) hw
end CyclicBaseChange.V.InvariantSubspaceAdmissibility
end
end
section
open MeasureTheory Matrix Filter
open scoped InnerProductSpace ComplexConjugate Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.V.InvariantSubspaceAdmissibility
open LocalHarmonicAnalysis (UnitaryContinuousRep)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (IsKFiniteVector₂)
open LocalHarmonicAnalysis.Lr (MaximalCompactGL)
open LocalHarmonicAnalysis.Lr.L (at')
open RamanujanSelberg (GLFin)
open RamanujanSelberg.HarishChandraXiIntegrability (SLn)
open AutomorphicRepresentationsGL.Loc (mem_unitaryMaximalCompact isCompact_unitaryMaximalCompact)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem mS {g : GLFin n 𝕜} : g ∈ SLn 𝕜 n ↔ g.val.det = 1 := by
  rw [MonoidHom.mem_ker, ← Units.val_eq_one, GeneralLinearGroup.val_det_apply]
abbrev SpecialUnitaryCompact (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Subgroup (GLFin n 𝕜) := MaximalCompactGL 𝕜 n ⊓ SLn 𝕜 n
theorem isCompact_specialUnitaryCompact : IsCompact (SpecialUnitaryCompact 𝕜 n : Set (GLFin n 𝕜)) := by
  have : (SLn 𝕜 n : Set (GLFin n 𝕜)) = {g | g.val.det = 1} := Set.ext fun g => mS
  rw [Subgroup.coe_inf, this]
  exact isCompact_unitaryMaximalCompact.inter_right (isClosed_eq Units.continuous_val.matrix_det continuous_const)
instance : CompactSpace (SpecialUnitaryCompact 𝕜 n) := isCompact_iff_compactSpace.1 isCompact_specialUnitaryCompact
theorem atv {j : ℕ} {t : ℝ} (h : t ≠ 0) : (at' 𝕜 n j t).val = diagonal fun a => if a.val < j then (t : 𝕜) else 1 := by
  rw [at', dif_neg h]
theorem at_comm {j j' : ℕ} {t t' : ℝ} (h : t ≠ 0) (h' : t' ≠ 0) : Commute (at' 𝕜 n j t) (at' 𝕜 n j' t') :=
  Units.ext (by simp only [Units.val_mul, atv h, atv h']; exact (commute_diagonal _ _).eq)
def sg (e : Bool) : ℝ := if e then -1 else 1
theorem sg0 (e : Bool) : sg e ≠ 0 := by cases e <;> simp [sg]
def ep (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (e : Bool) : GLFin n 𝕜 := at' 𝕜 n 1 (sg e)
theorem ep_mem_KK (e : Bool) : ep 𝕜 n e ∈ MaximalCompactGL 𝕜 n := mem_unitaryMaximalCompact.2 (by
  rw [ep, atv (sg0 e), diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext a
  rw [Pi.star_apply]
  cases e <;> by_cases h : a.val < 1 <;> simp only [h, if_true, if_false] <;> simp [sg])
theorem det_signMatrix (hn : 0 < n) (e : Bool) : (ep 𝕜 n e).val.det = (sg e : 𝕜) := by
  rw [ep, atv (sg0 e), det_diagonal, Finset.prod_eq_single ⟨0, hn⟩]
  · simp
  · intro b _ hb
    rw [if_neg fun h => hb (Fin.ext (by simpa using h))]
  · simp
theorem sc_det (z : 𝕜ˣ) : (GeneralLinearGroup.scalar (Fin n) z).val.det = (z : 𝕜) ^ n := by
  show (scalar (Fin n) (z : 𝕜)).det = _
  rw [scalar_apply, det_diagonal]; simp
theorem sc_comm (z : 𝕜ˣ) (g : GLFin n 𝕜) : Commute (GeneralLinearGroup.scalar (Fin n) z) g :=
  Units.ext (scalar_commute (z : 𝕜) (fun r => Commute.all _ _) g.val).eq
theorem root (hn : 0 < n) {d : 𝕜} (h : star d * d = 1) : ∃ (z : 𝕜) (e : Bool), z ^ n * (sg e : 𝕜) = d := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · have r : star d = d := by
      rw [RCLike.star_def, RCLike.conj_eq_iff_im]; exact RCLike.im_eq_zero hI d
    rw [r] at h
    rcases mul_self_eq_one_iff.1 h with rfl | rfl
    exacts [⟨1, false, by simp [sg]⟩, ⟨1, true, by simp [sg]⟩]
  · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (RCLike.complexRingEquiv hI d) hn
    exact ⟨(RCLike.complexRingEquiv hI).symm w, false, by rw [← map_pow, hw]; simp [sg]⟩
theorem dec (hn : 0 < n) {k : GLFin n 𝕜} (hk : k ∈ MaximalCompactGL 𝕜 n) :
    ∃ (z : 𝕜ˣ) (e : Bool), ∃ h ∈ SpecialUnitaryCompact 𝕜 n, k = GeneralLinearGroup.scalar (Fin n) z * (ep 𝕜 n e * h) := by
  have hd : star k.val.det * k.val.det = 1 := by rw [← det_conjTranspose, ← det_mul, mem_unitaryMaximalCompact.1 hk, det_one]
  obtain ⟨z, e, hz⟩ := root hn hd
  have n1 : ‖z‖ = 1 := by
    have a := congrArg norm hd
    have b := congrArg norm hz
    rw [norm_mul, norm_star, norm_one, mul_self_eq_one_iff, or_iff_left (by linarith [norm_nonneg k.val.det])] at a
    rw [a, norm_mul, norm_pow, show ‖(sg e : 𝕜)‖ = 1 by cases e <;> simp [sg], mul_one] at b
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 b
  have z0 : z ≠ 0 := by rintro rfl; simp at n1
  have zK : GeneralLinearGroup.scalar (Fin n) (Units.mk0 z z0) ∈ MaximalCompactGL 𝕜 n := mem_unitaryMaximalCompact.2 (by
    show (scalar (Fin n) z)ᴴ * scalar (Fin n) z = 1
    rw [scalar_apply, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext a
    simp [RCLike.conj_mul, n1])
  refine ⟨Units.mk0 z z0, e, (GeneralLinearGroup.scalar (Fin n) (Units.mk0 z z0) * ep 𝕜 n e)⁻¹ * k,
    Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (mul_mem zK (ep_mem_KK e))) hk, ?_⟩, by group⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  refine Units.ext ?_
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply, Units.val_mul, det_mul, sc_det, det_signMatrix hn]
  exact hz
theorem ray (hn : 0 < n) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ z, Ray j t (GeneralLinearGroup.scalar (Fin n) z * (at' 𝕜 n j t)⁻¹) := by
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 < r ∧ (at' 𝕜 n j t).val.det = r :=
    ⟨∏ a : Fin n, if a.val < j then t else 1, Finset.prod_pos fun a _ => by split_ifs <;> positivity, by
      rw [atv ht.ne', det_diagonal, RCLike.ofReal_prod]
      exact Finset.prod_congr rfl fun a _ => by split_ifs <;> simp⟩
  have z0 : ((r ^ (n : ℝ)⁻¹ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (Real.rpow_pos_of_pos r0 _).ne'
  refine ⟨Units.mk0 _ z0, mS.1 ?_, _, rfl⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  refine Units.ext ?_
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply, sc_det, hr, Units.val_mk0, ← RCLike.ofReal_pow,
    Real.rpow_inv_natCast_pow r0.le hn.ne']
theorem dec_of {c c' : GLFin n 𝕜 → ℂ} (hc : Dec c) {A : Set (GLFin n 𝕜)} (hA : IsCompact A) (hS : ∀ g ∈ A, g ∈ SLn 𝕜 n)
    {M : ℝ} (h : ∀ g ∈ SLn 𝕜 n, ∀ B, (∀ k ∈ A, ∀ k' ∈ A, ‖c (k * g * k')‖ ≤ B) → ‖c' g‖ ≤ M * B) : Dec c' := by
  intro Ω hΩ h1 j hj p hp
  obtain ⟨C, hC⟩ := hc (A * Ω ∪ Ω * A) ((hA.mul hΩ).union (hΩ.mul hA)) (by
    rintro _ (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    exacts [mS.1 (mul_mem (hS a ha) (mS.2 (h1 b hb))), mS.1 (mul_mem (mS.2 (h1 a ha)) (hS b hb))]) j hj p hp
  refine ⟨M * C, fun g hg g' hg' t t0 t1 b hb => ?_⟩
  rw [mul_assoc M]
  refine h _ (mul_mem (mul_mem (mS.2 (h1 g hg)) (mS.2 hb.1)) (mS.2 (h1 g' hg'))) _ fun k hk k' hk' => ?_
  have := hC (k * g) (.inl ⟨k, hk, g, hg, rfl⟩) (g' * k') (.inr ⟨g', hg', k', hk', rfl⟩) t t0 t1 b hb
  simpa only [mul_assoc] using this
theorem dec_add {c c' : GLFin n 𝕜 → ℂ} (hc : Dec c) (hc' : Dec c') : Dec fun g => c g + c' g := by
  intro Ω hΩ h1 j hj p hp
  obtain ⟨C, hC⟩ := hc Ω hΩ h1 j hj p hp
  obtain ⟨C', hC'⟩ := hc' Ω hΩ h1 j hj p hp
  exact ⟨C + C', fun g hg g' hg' t t0 t1 b hb => (norm_add_le _ _).trans
    ((add_le_add (hC g hg g' hg' t t0 t1 b hb) (hC' g hg g' hg' t t0 t1 b hb)).trans_eq (add_mul _ _ _).symm)⟩
theorem dec_zero {c : GLFin n 𝕜 → ℂ} (h : ∀ g ∈ SLn 𝕜 n, c g = 0) : Dec c := fun Ω hΩ h1 j hj p hp =>
  ⟨0, fun g hg g' hg' t t0 t1 b hb => by
    rw [h _ (mul_mem (mul_mem (mS.2 (h1 g hg)) (mS.2 hb.1)) (mS.2 (h1 g' hg')))]; simp⟩
def DecayingCoefficientVectors (R : UnitaryContinuousRep (GLFin n 𝕜)) (u : R.E) : Submodule ℂ R.E where
  carrier := {y | Dec fun h => ⟪u, R.ρ h y⟫_ℂ}
  zero_mem' := dec_zero (c := fun h => ⟪u, R.ρ h 0⟫_ℂ) fun g _ => by simp
  add_mem' := fun {y y'} h h' => by
    show Dec fun h => ⟪u, R.ρ h (y + y')⟫_ℂ
    simpa only [map_add, inner_add_right] using dec_add (c := fun h => ⟪u, R.ρ h y⟫_ℂ) (c' := fun h => ⟪u, R.ρ h y'⟫_ℂ) h h'
  smul_mem' := fun c y h => dec_of (c := fun h => ⟪u, R.ρ h y⟫_ℂ) (c' := fun h => ⟪u, R.ρ h (c • y)⟫_ℂ) h 
    (isCompact_singleton (x := 1)) (fun g hg => hg ▸ one_mem _) (M := ‖c‖)
    fun g _ B hB => by
      have := hB 1 rfl 1 rfl
      rw [one_mul, mul_one] at this
      rw [map_smul, inner_smul_right, norm_mul]
      exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
theorem mDV {R : UnitaryContinuousRep (GLFin n 𝕜)} {u y : R.E} : y ∈ DecayingCoefficientVectors R u ↔ Dec fun h => ⟪u, R.ρ h y⟫_ℂ := Iff.rfl
theorem rho_mem_DV_of_mem_SLn {R : UnitaryContinuousRep (GLFin n 𝕜)} {u y : R.E} (h : y ∈ DecayingCoefficientVectors R u) {s} (hs : s ∈ SLn 𝕜 n) : R.ρ s y ∈ DecayingCoefficientVectors R u :=
  mDV.2 <| dec_of (mDV.1 h) (A := {1, s}) (Set.toFinite _).isCompact (by rintro _ (rfl | rfl); exacts [one_mem _, hs]) (M := 1)
    fun g _ B hB => by simpa only [one_mul, R.mul] using hB 1 (.inl rfl) s (.inr rfl)
end CyclicBaseChange.V.InvariantSubspaceAdmissibility
end
end
section
open MeasureTheory Matrix Filter
open scoped InnerProductSpace ComplexConjugate Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.V
open LocalHarmonicAnalysis (UnitaryContinuousRep)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (IsKFiniteVector₂)
open LocalHarmonicAnalysis.Lr
open LocalHarmonicAnalysis.Lr.L (at')
open RamanujanSelberg (GLFin)
open RamanujanSelberg.HarishChandraXiIntegrability (SLn)
open AutomorphicRepresentationsGL.Loc (mem_unitaryMaximalCompact isCompact_unitaryMaximalCompact)
namespace InvariantSubspaceAdmissibility
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {R : UnitaryContinuousRep (GLFin n 𝕜)}
abbrev RestrictionToSpecialUnitary (R : UnitaryContinuousRep (GLFin n 𝕜)) : UnitaryContinuousRep (SpecialUnitaryCompact 𝕜 n) := R.comp (SpecialUnitaryCompact 𝕜 n).subtype continuous_subtype_val
abbrev OO (R : UnitaryContinuousRep (GLFin n 𝕜)) (a b : R.E) : R.E →L[ℂ] R.E := O (RestrictionToSpecialUnitary R) (hm (SpecialUnitaryCompact 𝕜 n)) a b
theorem kf_down {x : R.E} (h : IsKFiniteVector₂ R (MaximalCompactGL 𝕜 n) x) : IsKFiniteVector₂ (RestrictionToSpecialUnitary R) (⊤ : Subgroup (SpecialUnitaryCompact 𝕜 n)) x :=
  have : FiniteDimensional ℂ _ := h
  Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => R.ρ k x) '' MaximalCompactGL 𝕜 n))
    (Submodule.span_mono (by rintro _ ⟨k, -, rfl⟩; exact ⟨k.1, (Subgroup.mem_inf.1 k.2).1, rfl⟩))
theorem exists_specialUnitary_decomposition (hn : 0 < n) (A : AdR R) (k : MaximalCompactGL 𝕜 n) :
    ∃ (c : ℂ) (e : Bool) (h : SpecialUnitaryCompact 𝕜 n), ∀ x, R.ρ k x = c • R.ρ (ep 𝕜 n e) ((RestrictionToSpecialUnitary R).ρ h x) := by
  obtain ⟨z, e, h, hh, E⟩ := dec hn k.2
  obtain ⟨c, hc⟩ := A.cen z
  exact ⟨c, e, ⟨h, hh⟩, fun x => by rw [E, R.mul, hc, R.mul]; rfl⟩
theorem kf_up (hn : 0 < n) (A : AdR R) {x : R.E} (h : IsKFiniteVector₂ (RestrictionToSpecialUnitary R) (⊤ : Subgroup (SpecialUnitaryCompact 𝕜 n)) x) : IsKFiniteVector₂ R (MaximalCompactGL 𝕜 n) x := by
  set U : Submodule ℂ R.E := Submodule.span ℂ ((fun k => (RestrictionToSpecialUnitary R).ρ k x) '' (⊤ : Subgroup (SpecialUnitaryCompact 𝕜 n))) with hU
  have : FiniteDimensional ℂ U := h
  refine Submodule.finiteDimensional_of_le (S₂ := ⨆ e, U.map (R.ρ (ep 𝕜 n e)).toLinearEquiv.toLinearMap)
    (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨c, e, h, E⟩ := exists_specialUnitary_decomposition hn A ⟨k, hk⟩
  have m : (RestrictionToSpecialUnitary R).ρ h x ∈ U := Submodule.subset_span ⟨h, trivial, rfl⟩
  refine Set.mem_of_eq_of_mem (E x) (Submodule.smul_mem _ c (Submodule.mem_iSup_of_mem e ⟨_, m, rfl⟩))
theorem specialUnitaryCompact_mem_specialLinear : ∀ g ∈ (SpecialUnitaryCompact 𝕜 n : Set (GLFin n 𝕜)), g ∈ SLn 𝕜 n := fun _ h => h.2
theorem OO_mem_DV {u y : R.E} (h : y ∈ DecayingCoefficientVectors R u) (a b : R.E) : OO R a b y ∈ DecayingCoefficientVectors R u :=
  mDV.2 <| dec_of (mDV.1 h) isCompact_specialUnitaryCompact specialUnitaryCompact_mem_specialLinear (M := ‖b‖ * ‖a‖) fun g _ B hB => by
    rw [← inv_inv g, ← in_inv]
    refine O_le (RestrictionToSpecialUnitary R) _ a b y _ fun k => ?_
    have := hB 1 (one_mem _) k.1 k.2
    rw [one_mul, R.mul] at this
    rw [in_inv, inv_inv]
    exact this
theorem mem_DV_OO {u y : R.E} (h : y ∈ DecayingCoefficientVectors R u) (a b : R.E) : y ∈ DecayingCoefficientVectors R (OO R a b u) :=
  mDV.2 <| dec_of (mDV.1 h) isCompact_specialUnitaryCompact specialUnitaryCompact_mem_specialLinear (M := ‖b‖ * ‖a‖) fun g _ B hB => by
    rw [norm_inner_symm]
    refine O_le (RestrictionToSpecialUnitary R) _ a b u _ fun k => ?_
    have := hB k⁻¹.1 k⁻¹.2 1 (one_mem _)
    rw [mul_one, R.mul] at this
    rw [norm_inner_symm, in_inv]
    exact this
theorem fin (hn : 0 < n) (A : AdR R) {u a : R.E} (hu : IsKFiniteVector₂ R (MaximalCompactGL 𝕜 n) u) (ha : IsKFiniteVector₂ (RestrictionToSpecialUnitary R) (⊤ : Subgroup (SpecialUnitaryCompact 𝕜 n)) a)
    (b : R.E) : ∃ W : Submodule ℂ R.E, FiniteDimensional ℂ W ∧
      ∀ v ∈ Submodule.span ℂ ((fun k => R.ρ k u) '' SLn 𝕜 n), OO R a b v ∈ W := by
  set U : Submodule ℂ R.E := Submodule.span ℂ ((fun k => (RestrictionToSpecialUnitary R).ρ k a) '' (⊤ : Subgroup (SpecialUnitaryCompact 𝕜 n))) with hU
  have : FiniteDimensional ℂ U := ha
  choose c e h E using exists_specialUnitary_decomposition hn A
  have m : ∀ k, (RestrictionToSpecialUnitary R).ρ (h k) a ∈ U := fun k => Submodule.subset_span ⟨h k, trivial, rfl⟩
  let Φ : (Bool → Module.Dual ℂ U) →ₗ[ℂ] (MaximalCompactGL 𝕜 n → ℂ) :=
    { toFun := fun φ k => c k * φ (e k) ⟨_, m k⟩
      map_add' := fun _ _ => funext fun k => mul_add _ _ _
      map_smul' := fun _ _ => funext fun k => mul_left_comm _ _ _ }
  obtain ⟨W, hW, H⟩ := A.adm u hu (LinearMap.range Φ) inferInstance
  refine ⟨W, hW, fun v hv => H _ (O_mem (RestrictionToSpecialUnitary R) _ a b v _ fun k => ?_) fun z => ⟨fun i =>
    (innerSL ℂ z).toLinearMap ∘ₗ (R.ρ (ep 𝕜 n i)).toLinearEquiv.toLinearMap ∘ₗ CoefficientOperatorLinear (RestrictionToSpecialUnitary R) (hm _) b v ∘ₗ U.subtype,
    funext fun k => ?_⟩⟩
  · exact Submodule.span_mono (Set.image_subset_range _ _) (apply_mem_span_subgroup_orbit R _ u k.2.2 v hv)
  · rw [E, inner_smul_right, O_eq]; rfl
theorem all (hn : 0 < n) (A : AdR R) {u : R.E} (hu : IsKFiniteVector₂ R (MaximalCompactGL 𝕜 n) u) (hD : u ∈ DecayingCoefficientVectors R u) {y}
    (hy : IsKFiniteVector₂ R (MaximalCompactGL 𝕜 n) y) : y ∈ DecayingCoefficientVectors R u := by
  refine O_span (RestrictionToSpecialUnitary R) (hm _) (DecayingCoefficientVectors R u) (fun a ha => ?_) (kf_down hy)
  set V0 : Submodule ℂ R.E := Submodule.span ℂ ((fun k => R.ρ k u) '' SLn 𝕜 n) with hV
  have le : V0 ≤ DecayingCoefficientVectors R u := Submodule.span_le.2 (by rintro _ ⟨s, hs, rfl⟩; exact rho_mem_DV_of_mem_SLn hD hs)
  obtain ⟨W, hW, H⟩ := fin hn A hu ha a
  have : CompleteSpace V0.topologicalClosure := V0.isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨w, hw, w', hw', e⟩ := Submodule.exists_add_mem_mem_orthogonal (K := V0.topologicalClosure) a
  obtain ⟨v, hv, ev⟩ := clo (OO R a a) V0 W H hw
  have : OO R a a a = OO R a a v + OO R a a w' := by rw [ev, ← map_add, ← e]
  show OO R a a a ∈ _
  rw [this]
  refine add_mem (OO_mem_DV (le hv) a a) (mDV.2 (dec_zero fun g hg => ?_))
  rw [← inv_inv g, ← in_inv]
  refine O_orth (RestrictionToSpecialUnitary R) _ a a w' _ fun k => ?_
  rw [← inv_inv k, ← in_inv (RestrictionToSpecialUnitary R)]
  exact hw' _ (V0.le_topologicalClosure (apply_mem_span_subgroup_orbit R _ u k⁻¹.2.2 _ (Submodule.subset_span ⟨_, inv_mem hg, rfl⟩)))
theorem fin2 (hn : 0 < n) (A : AdR R) {u : R.E} (H : ∀ y, IsKFiniteVector₂ R (MaximalCompactGL 𝕜 n) y → y ∈ DecayingCoefficientVectors R u) {y}
    (hy : IsKFiniteVector₂ R (MaximalCompactGL 𝕜 n) y) : DecaysAlongTorusInverse fun h => ⟪u, R.ρ h y⟫_ℂ := by
  intro k hk j hj p hp
  obtain ⟨z, e, h, hh, rfl⟩ := dec hn hk
  have hy' := kf_mem R _ hy (Submodule.subset_span ⟨_, inv_mem (ep_mem_KK e), rfl⟩)
  obtain ⟨C, hC⟩ := mDV.1 (H _ hy') {h⁻¹, 1} (Set.toFinite _).isCompact
    (by rintro _ (rfl | rfl); exacts [mS.1 (inv_mem hh.2), det_one]) j hj p hp
  refine ⟨C, fun t t0 t1 => ?_⟩
  obtain ⟨z', hb⟩ := ray (𝕜 := 𝕜) hn j t0
  refine Eq.trans_le ?_ (hC _ (.inl rfl) 1 (.inr rfl) t t0 t1 _ hb)
  have key : ∀ (z : 𝕜ˣ) g, ‖⟪u, R.ρ (GeneralLinearGroup.scalar (Fin n) z * g) y⟫_ℂ‖ = ‖⟪u, R.ρ g y⟫_ℂ‖ := fun z g => by
    obtain ⟨c, hc⟩ := A.cen z
    rw [R.mul, hc, inner_smul_right, norm_mul]
    by_cases x0 : R.ρ g y = 0
    · simp [x0]
    have := (R.ρ (GeneralLinearGroup.scalar (Fin n) z)).norm_map (R.ρ g y)
    rw [hc, norm_smul, mul_eq_right₀ (norm_ne_zero_iff.2 x0)] at this
    rw [this, one_mul]
  have cm : (ep 𝕜 n e)⁻¹ * (at' 𝕜 n j t)⁻¹ = (at' 𝕜 n j t)⁻¹ * (ep 𝕜 n e)⁻¹ :=
    (at_comm (sg0 e) t0.ne').inv_inv.eq
  simp only [← R.mul]
  rw [mul_one, ← mul_assoc h⁻¹, ← (sc_comm z' _).eq, mul_assoc, mul_assoc, key, _root_.mul_inv_rev,
    ← map_inv, ← (sc_comm z⁻¹ _).eq, mul_assoc, key, _root_.mul_inv_rev, mul_assoc, cm]
end InvariantSubspaceAdmissibility
open InvariantSubspaceAdmissibility in
theorem kFiniteCoefficientDecay_holds (𝕜 : Type) [RCLike 𝕜] : KFiniteCoefficientDecay 𝕜 := fun n R x₀ hn A h0 hD => by
  obtain ⟨a, ha, h⟩ := A.den x₀ h0
  have k := kf_up hn A (O_kf (RestrictionToSpecialUnitary R) (hm _) (kf_down ha) x₀ x₀)
  refine ⟨OO R a x₀ x₀, fun z => O_pos (RestrictionToSpecialUnitary R) (hm _) h ?_, k, fun y hy =>
    fin2 hn A (fun y => all hn A k (OO_mem_DV (mem_DV_OO (mDV.2 hD) a x₀) a x₀)) hy⟩
  exact (congrArg _ z).trans (inner_zero_right _)
end CyclicBaseChange.V
end
end
section
open MeasureTheory Matrix Metric Set
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.V.CoefficientHolderDecay
open LocalHarmonicAnalysis.Lr (nM nb LowerLeftBlockIndex dk nM_mul_nM)
open RamanujanSelberg (GLFin)
open RamanujanSelberg.HarishChandraXiIntegrability (SLn)
theorem measure_mul_le_of_fubini {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsMulLeftInvariant] [SFinite ν]
    (φ : V → H) (hφ : Continuous φ) (A K : Set H) (hA : IsClosed A) (B : Set V) (hB : IsClosed B) (ε : ℝ)
    (hK : ∀ X ∈ B, ∀ x ∈ A, φ X * x ∈ K)
    (hf : ∀ X ∈ B, ∀ X' ∈ B, ∀ x ∈ A, ∀ x' ∈ A, φ X * x = φ X' * x' → ‖X - X'‖ ≤ ε) :
    ν A * μ B ≤ ν K * μ (closedBall 0 ε) := by
  set Z : Set (V × H) := {p | p.1 ∈ B ∧ (φ p.1)⁻¹ * p.2 ∈ A} with hZ
  have cZ : IsClosed Z := (hB.preimage continuous_fst).inter
    (hA.preimage (((hφ.comp continuous_fst).inv).mul continuous_snd))
  have mZ : MeasurableSet Z := cZ.measurableSet
  have e1 : (μ.prod ν) Z = ν A * μ B := by
    rw [Measure.prod_apply mZ]
    have : ∀ X, ν (Prod.mk X ⁻¹' Z) = B.indicator (fun _ => ν A) X := by
      intro X
      by_cases hX : X ∈ B
      · rw [indicator_of_mem hX]
        have : Prod.mk X ⁻¹' Z = (fun y => (φ X)⁻¹ * y) ⁻¹' A := by
          ext y; simp [hZ, hX]
        rw [this, measure_preimage_mul]
      · rw [indicator_of_notMem hX]
        have : Prod.mk X ⁻¹' Z = ∅ := by
          ext y; simp [hZ, hX]
        rw [this, measure_empty]
    simp_rw [this]
    rw [lintegral_indicator_const hB.measurableSet]
  have e2 : (μ.prod ν) Z ≤ ν K * μ (closedBall 0 ε) := by
    rw [Measure.prod_apply_symm mZ]
    have : ∀ y, μ ((fun X => (X, y)) ⁻¹' Z) ≤ K.indicator (fun _ => μ (closedBall 0 ε)) y := by
      intro y
      by_cases hy : ((fun X => (X, y)) ⁻¹' Z).Nonempty
      · obtain ⟨X₀, h₀⟩ := hy
        have hyK : y ∈ K := by
          have := hK X₀ h₀.1 _ h₀.2
          simpa using this
        rw [indicator_of_mem hyK]
        have sub : (fun X => (X, y)) ⁻¹' Z ⊆ closedBall X₀ ε := by
          intro X hX
          rw [mem_closedBall, dist_eq_norm]
          exact hf X hX.1 X₀ h₀.1 _ hX.2 _ h₀.2 (by simp)
        calc _ ≤ μ (closedBall X₀ ε) := measure_mono sub
          _ = _ := Measure.addHaar_closedBall_center μ X₀ ε
      · rw [not_nonempty_iff_eq_empty.1 hy, measure_empty]; exact zero_le
    calc _ ≤ ∫⁻ y, K.indicator (fun _ => μ (closedBall 0 ε)) y ∂ν := lintegral_mono this
      _ ≤ μ (closedBall 0 ε) * ν K := lintegral_indicator_const_le _ _
      _ = _ := mul_comm _ _
  rwa [e1] at e2
section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem nM_map_sub (j : ℕ) (X Y : LowerLeftBlockIndex n j → 𝕜) : nM j (X - Y) = nM j X - nM j Y := by
  ext a b; simp only [nM, Matrix.sub_apply]; split_ifs <;> simp
theorem nM_eq_zero_of_row_lt {j : ℕ} (X : LowerLeftBlockIndex n j → 𝕜) {a : Fin n} (b : Fin n) (h : a.val < j) : nM j X a b = 0 := by
  simp only [nM]; rw [dif_neg]; omega
theorem nM_eq_zero_of_le_col {j : ℕ} (X : LowerLeftBlockIndex n j → 𝕜) (a : Fin n) {b : Fin n} (h : j ≤ b.val) : nM j X a b = 0 := by
  simp only [nM]; rw [dif_neg]; omega
theorem norm_nM_apply_le {j : ℕ} (X : LowerLeftBlockIndex n j → 𝕜) (a b : Fin n) : ‖nM j X a b‖ ≤ ‖X‖ := by
  simp only [nM]; split_ifs with h
  · exact norm_le_pi_norm X _
  · simp
theorem fib {j : ℕ} {x x' : GLFin n 𝕜} {X X' : LowerLeftBlockIndex n j → 𝕜} (h : nb j X * x = nb j X' * x') {M r : ℝ}
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hX : ‖X‖ ≤ 1) (hX' : ‖X'‖ ≤ 1) (Mx : ∀ a b, ‖x.val a b‖ ≤ M)
    (My : ∀ a b, ‖(x⁻¹).val a b‖ ≤ M) (L : Low j r x) (L' : Low j r x') (Li : Low j r x⁻¹) :
    ‖X - X'‖ ≤ (2 * n * M + 2 * n * n * M) * r := by
  have hv : x.val + nM j X * x.val = x'.val + nM j X' * x'.val := by
    have := congrArg Units.val h
    simpa [nb, add_mul] using this
  have top : ∀ c e : Fin n, c.val < j → x.val c e = x'.val c e := by
    intro c e hc
    have := congrFun (congrFun hv c) e
    simpa [Matrix.mul_apply, nM_eq_zero_of_row_lt _ _ hc] using this
  set D := nM j (X - X') with hD
  have hDx : ∀ a e : Fin n, (D * x.val) a e = x'.val a e - x.val a e := by
    intro a e
    have e1 : (nM j X' * x.val) a e = (nM j X' * x'.val) a e := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : d.val < j
      · rw [top d e hd]
      · rw [nM_eq_zero_of_le_col _ _ (not_lt.1 hd)]; simp
    have e2 := congrFun (congrFun hv a) e
    simp only [Matrix.add_apply] at e2
    rw [hD, nM_map_sub, Matrix.sub_mul, Matrix.sub_apply, e1]
    linear_combination e2
  have hDn : ∀ a b, ‖D a b‖ ≤ 2 := by
    intro a b
    calc _ ≤ ‖X - X'‖ := norm_nM_apply_le _ _ _
      _ ≤ ‖X‖ + ‖X'‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hDe : D = (D * x.val) * (x⁻¹).val := by
    rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  have nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
  obtain ⟨⟨a, b⟩, hb, ha⟩ := p
  simp only at hb ha
  have hp : (X - X') ⟨(a, b), hb, ha⟩ = D a b := by
    simp only [hD, nM]; rw [dif_pos ⟨hb, ha⟩]
  rw [hp, hDe, Matrix.mul_apply]
  have term : ∀ e : Fin n, ‖(D * x.val) a e * (x⁻¹).val e b‖ ≤ 2 * M * r + 2 * n * M * r := by
    intro e
    rw [norm_mul]
    by_cases he : e.val < j
    · have h1 : ‖(D * x.val) a e‖ ≤ 2 * r := by
        rw [hDx]
        calc _ ≤ ‖x'.val a e‖ + ‖x.val a e‖ := norm_sub_le _ _
          _ ≤ r + r := add_le_add (L' a e he ha) (L a e he ha)
          _ = _ := by ring
      have : 0 ≤ n * M * r := by positivity
      have h2 := mul_le_mul h1 (My e b) (norm_nonneg _) (by positivity)
      nlinarith
    · have h1 : ‖(D * x.val) a e‖ ≤ n * (2 * M) := by
        rw [Matrix.mul_apply]
        refine (norm_sum_le _ _).trans ?_
        have : ∀ d ∈ (Finset.univ : Finset (Fin n)), ‖D a d * x.val d e‖ ≤ 2 * M := fun d _ => by
          rw [norm_mul]; exact mul_le_mul (hDn _ _) (Mx _ _) (norm_nonneg _) (by norm_num)
        simpa using Finset.sum_le_card_nsmul _ _ _ this
      have h2 := mul_le_mul h1 (Li e b hb (not_lt.1 he)) (norm_nonneg _) (by positivity)
      have : 0 ≤ M * r := by positivity
      nlinarith
  refine (norm_sum_le _ _).trans ?_
  have := Finset.sum_le_card_nsmul Finset.univ _ _ fun e _ => term e
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  refine this.trans (le_of_eq (by ring))
end
end CyclicBaseChange.V.CoefficientHolderDecay
end
end
section
open MeasureTheory Matrix Metric Set Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.V.CoefficientHolderDecay
open LocalHarmonicAnalysis.Lr (nM nb LowerLeftBlockIndex dk nM_mul_nM)
open RamanujanSelberg (GLFin)
open RamanujanSelberg.HarishChandraXiIntegrability (SLn)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem mem_SL {g : GLFin n 𝕜} : g ∈ SLn 𝕜 n ↔ g.val.det = 1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff]; simp [GeneralLinearGroup.val_det_apply]
theorem sl_closed : IsClosed (SLn 𝕜 n : Set (GLFin n 𝕜)) := by
  have : (SLn 𝕜 n : Set (GLFin n 𝕜)) = {g | g.val.det = 1} := by ext g; exact mem_SL
  rw [this]
  exact isClosed_eq (Continuous.matrix_det Units.continuous_val) continuous_const
theorem sl_emb : IsClosedEmbedding (Subtype.val : SLn 𝕜 n → GLFin n 𝕜) := sl_closed.isClosedEmbedding_subtypeVal
instance locallyCompactSpace_SLn : LocallyCompactSpace (SLn 𝕜 n) := sl_closed.locallyCompactSpace
theorem det_nb_eq_one (j : ℕ) (X : LowerLeftBlockIndex n j → 𝕜) : (nb j X).val.det = 1 := by
  have h : (nb j X).val.BlockTriangular OrderDual.toDual := by
    intro a b hab
    have hab' : a < b := hab
    show (1 + nM j X) a b = 0
    rw [Matrix.add_apply, Matrix.one_apply_ne hab'.ne, zero_add]
    simp only [nM]; rw [dif_neg]
    have : a.val < b.val := hab'
    omega
  rw [Matrix.det_of_isLowerTriangular _ h]
  refine Finset.prod_eq_one fun a _ => ?_
  show (1 + nM j X) a a = 1
  rw [Matrix.add_apply, Matrix.one_apply_eq]
  simp only [nM]; rw [dif_neg]; · simp
  omega
def nbS (j : ℕ) (X : LowerLeftBlockIndex n j → 𝕜) : SLn 𝕜 n := ⟨nb j X, mem_SL.2 (det_nb_eq_one j X)⟩
theorem nbS_cont (j : ℕ) : Continuous (nbS (𝕜 := 𝕜) (n := n) j) :=
  LocalHarmonicAnalysis.Lr.L.continuous_nb.subtype_mk _
theorem ent {W : Set (GLFin n 𝕜)} (hW : IsCompact W) : ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ W, ∀ a b, ‖w.val a b‖ ≤ M ∧ ‖(w⁻¹).val a b‖ ≤ M := by
  let f : GLFin n 𝕜 → (Fin n → Fin n → 𝕜) × (Fin n → Fin n → 𝕜) := fun w => (fun a b => w.val a b, fun a b => (w⁻¹).val a b)
  have cf : Continuous f := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_pi fun a => continuous_pi fun b => Units.continuous_val.matrix_elem a b
    · exact continuous_pi fun a => continuous_pi fun b => Units.continuous_coe_inv.matrix_elem a b
  obtain ⟨C, hC⟩ := hW.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun w hw a b => ?_⟩
  have h := hC w hw
  rw [Prod.norm_def, max_le_iff] at h
  exact ⟨((norm_le_pi_norm (f w).1 a).trans' (norm_le_pi_norm ((f w).1 a) b)).trans (h.1.trans (le_max_left _ _)),
    ((norm_le_pi_norm (f w).2 a).trans' (norm_le_pi_norm ((f w).2 a) b)).trans (h.2.trans (le_max_left _ _))⟩
theorem low_closed (j : ℕ) (r : ℝ) : IsClosed {x : GLFin n 𝕜 | Low j r x} := by
  simp only [Low, Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (Units.continuous_val.matrix_elem a b).norm continuous_const
theorem isClosed_low_inv (j : ℕ) (r : ℝ) : IsClosed {x : GLFin n 𝕜 | Low j r x⁻¹} :=
  (low_closed j r).preimage continuous_inv
theorem card_blockIndex {j : ℕ} (hj : j ≤ n) : Fintype.card (LowerLeftBlockIndex n j) = j * (n - j) := by
  let e : LowerLeftBlockIndex n j ≃ {a : Fin n // ¬ a.val < j} × {b : Fin n // b.val < j} :=
    { toFun := fun p => (⟨p.1.1, by have := p.2.2; omega⟩, ⟨p.1.2, p.2.1⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1), q.2.2, not_lt.1 q.1.2⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  have h1 : Fintype.card {b : Fin n // b.val < j} = j := by
    rw [← Fintype.card_congr (Fin.castLEOrderIso hj).toEquiv, Fintype.card_fin]
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype_compl, h1, Fintype.card_fin, mul_comm]
theorem finrank_blockIndex_fun {j : ℕ} (hj : j ≤ n) : Module.finrank ℝ (LowerLeftBlockIndex n j → 𝕜) = dk 𝕜 * (j * (n - j)) := by
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, card_blockIndex hj, smul_eq_mul]
  exact mul_comm _ _
theorem core (j : ℕ) [MeasurableSpace (SLn 𝕜 n)] [BorelSpace (SLn 𝕜 n)] (ν : Measure (SLn 𝕜 n)) [ν.IsHaarMeasure]
    (hj : j ≤ n) {W : Set (GLFin n 𝕜)} (hW : IsCompact W) {A : Set (SLn 𝕜 n)} (hA : IsCompact A) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → ∀ a ∈ A, ν {x | (x * a⁻¹).1 ∈ W ∧ Low j r (x * a⁻¹).1 ∧ Low j r (x * a⁻¹).1⁻¹}
      ≤ ENNReal.ofReal (C * r ^ (dk 𝕜 * (j * (n - j)) : ℕ)) := by
  let _ : MeasurableSpace (LowerLeftBlockIndex n j → 𝕜) := borel _
  have : BorelSpace (LowerLeftBlockIndex n j → 𝕜) := ⟨rfl⟩
  let μ : Measure (LowerLeftBlockIndex n j → 𝕜) := Measure.addHaar
  obtain ⟨M, hM, hWM⟩ := ent hW
  have hWs : IsCompact (Subtype.val ⁻¹' W : Set (SLn 𝕜 n)) := sl_emb.isCompact_preimage hW
  set K : Set (SLn 𝕜 n) := (fun p : (LowerLeftBlockIndex n j → 𝕜) × SLn 𝕜 n × SLn 𝕜 n => nbS j p.1 * p.2.1 * p.2.2) ''
    (closedBall 0 1 ×ˢ (Subtype.val ⁻¹' W) ×ˢ A) with hK
  have cK : IsCompact K := ((isCompact_closedBall _ _).prod (hWs.prod hA)).image
    (((nbS_cont j).comp continuous_fst).mul (continuous_fst.comp continuous_snd) |>.mul (continuous_snd.comp continuous_snd))
  have fK : ν K ≠ ⊤ := cK.measure_lt_top.ne
  set C₁ : ℝ := 2 * n * M + 2 * n * n * M with hC₁
  have C₁0 : 0 ≤ C₁ := by positivity
  rw [← finrank_blockIndex_fun (𝕜 := 𝕜) hj]
  set d := Module.finrank ℝ (LowerLeftBlockIndex n j → 𝕜) with hd
  refine ⟨(ν K).toReal * C₁ ^ d, fun r r0 a ha => ?_⟩
  set S : Set (SLn 𝕜 n) := {x | (x * a⁻¹).1 ∈ W ∧ Low j r (x * a⁻¹).1 ∧ Low j r (x * a⁻¹).1⁻¹} with hS
  have cS : IsClosed S := by
    have c : Continuous fun x : SLn 𝕜 n => (x * a⁻¹).1 := continuous_subtype_val.comp (continuous_mul_const _)
    exact (hW.isClosed.preimage c).inter (((low_closed j r).preimage c).inter ((isClosed_low_inv j r).preimage c))
  have key := measure_mul_le_of_fubini μ ν (nbS j) (nbS_cont j) S K cS (closedBall 0 1) isClosed_closedBall (C₁ * r)
    (fun X hX x hx => ⟨(X, x * a⁻¹, a), ⟨hX, hx.1, ha⟩, by simp [mul_assoc]⟩)
    (fun X hX X' hX' x hx x' hx' e => by
      have e' : nb j X * (x * a⁻¹).1 = nb j X' * (x' * a⁻¹).1 := by
        have := congrArg Subtype.val (congrArg (· * a⁻¹) e)
        simpa [nbS, mul_assoc] using this
      have hX1 : ‖X‖ ≤ 1 := by simpa using hX
      have hX1' : ‖X'‖ ≤ 1 := by simpa using hX'
      exact fib e' hM r0.le hX1 hX1' (fun p q => (hWM _ hx.1 p q).1) (fun p q => (hWM _ hx.1 p q).2)
        hx.2.1 hx'.2.1 hx.2.2)
  have b1 : μ (closedBall 0 1) = μ (ball 0 1) := by
    rw [Measure.addHaar_closedBall μ _ zero_le_one]; simp
  have b2 : μ (closedBall 0 (C₁ * r)) = ENNReal.ofReal ((C₁ * r) ^ d) * μ (ball 0 1) :=
    Measure.addHaar_closedBall μ _ (by positivity)
  rw [b1, b2, ← mul_assoc] at key
  have β0 : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ _ one_pos).ne'
  have βt : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have := (ENNReal.mul_le_mul_iff_left β0 βt).1 key
  refine this.trans (le_of_eq ?_)
  rw [mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal fK, mul_pow]
end CyclicBaseChange.V.CoefficientHolderDecay
end
end
section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.V.CoefficientHolderDecay
open LocalHarmonicAnalysis (UnitaryContinuousRep)
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsMulLeftInvariant] [SFinite ν]
theorem swp {U : Set H} (hU : IsClosed U) (m : H) (B : ℝ≥0∞) (hB : ∀ h, ν {y | y ∈ U ∧ m⁻¹ * y * h ∈ U} ≤ B)
    {G : H → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y in U, ∫⁻ x in U, G (y⁻¹ * m * x) ∂ν ∂ν ≤ B * ∫⁻ h, G h ∂ν := by
  have mU := hU.measurableSet
  have i1 : ∀ y, ∫⁻ x in U, G (y⁻¹ * m * x) ∂ν = ∫⁻ h, U.indicator 1 (m⁻¹ * y * h) * G h ∂ν := by
    intro y
    rw [← lintegral_indicator mU, ← lintegral_mul_left_eq_self _ (m⁻¹ * y)]
    refine lintegral_congr fun h => ?_
    by_cases hh : m⁻¹ * y * h ∈ U
    · rw [indicator_of_mem hh, indicator_of_mem hh]
      simp [mul_assoc]
    · rw [indicator_of_notMem hh, indicator_of_notMem hh]; simp
  simp_rw [i1]
  have mP : Measurable fun p : H × H => U.indicator (1 : H → ℝ≥0∞) (m⁻¹ * p.1 * p.2) * G p.2 := by
    refine Measurable.mul ?_ (hG.comp measurable_snd)
    exact (measurable_one.indicator mU).comp
      (Continuous.measurable (by fun_prop : Continuous fun p : H × H => m⁻¹ * p.1 * p.2))
  rw [lintegral_lintegral_swap (f := fun y h => U.indicator (1 : H → ℝ≥0∞) (m⁻¹ * y * h) * G h) mP.aemeasurable]
  have i2 : ∀ h, ∫⁻ y in U, U.indicator (1 : H → ℝ≥0∞) (m⁻¹ * y * h) * G h ∂ν ≤ B * G h := by
    intro h
    have mI : Measurable fun y => U.indicator (1 : H → ℝ≥0∞) (m⁻¹ * y * h) := (measurable_one.indicator mU).comp
      (Continuous.measurable (by fun_prop : Continuous fun y : H => m⁻¹ * y * h))
    rw [lintegral_mul_const _ mI]
    gcongr
    have ms : MeasurableSet ((fun y => m⁻¹ * y * h) ⁻¹' U) :=
      (Continuous.measurable (by fun_prop : Continuous fun y : H => m⁻¹ * y * h)) mU
    have : (fun y => U.indicator (1 : H → ℝ≥0∞) (m⁻¹ * y * h)) = ((fun y => m⁻¹ * y * h) ⁻¹' U).indicator 1 := by
      ext y; rfl
    show ∫⁻ y in U, (fun y => U.indicator (1 : H → ℝ≥0∞) (m⁻¹ * y * h)) y ∂ν ≤ B
    rw [this, lintegral_indicator_one ms, Measure.restrict_apply ms]
    refine (measure_mono fun y hy => ?_).trans (hB h)
    exact ⟨hy.2, hy.1⟩
  calc _ ≤ ∫⁻ h, B * G h ∂ν := lintegral_mono i2
    _ = _ := lintegral_const_mul _ hG
theorem hld {U : Set H} {p : ℝ} (hp : 1 < p) {F : H → H → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ y in U, ∫⁻ x in U, F y x ∂ν ∂ν ≤
      (∫⁻ y in U, ∫⁻ x in U, F y x ^ p ∂ν ∂ν) ^ (1 / p) * (ν U * ν U) ^ (1 - 1 / p) := by
  set μ := (ν.restrict U).prod (ν.restrict U) with hμ
  have hq := Real.HolderConjugate.conjExponent hp
  set q := Real.conjExponent p
  have h1q : 1 / q = 1 - 1 / p := by
    have := hq.inv_add_inv_eq_one
    simp only [one_div]; linarith
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq hF.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have e1 : ∫⁻ y in U, ∫⁻ x in U, F y x ∂ν ∂ν = ∫⁻ a, ((Function.uncurry F * fun _ : H × H => (1 : ℝ≥0∞)) : H × H → ℝ≥0∞) a ∂μ := by
    rw [hμ, lintegral_prod _ (by exact (hF.mul (measurable_const (a := (1 : ℝ≥0∞)))).aemeasurable)]
    simp [Function.uncurry, Pi.mul_apply]
  have e2 : ∫⁻ y in U, ∫⁻ x in U, F y x ^ p ∂ν ∂ν = ∫⁻ a, Function.uncurry F a ^ p ∂μ := by
    rw [hμ, lintegral_prod _ (hF.pow_const p).aemeasurable]
    simp [Function.uncurry]
  have e3 : ∫⁻ a, (1 : ℝ≥0∞) ^ q ∂μ = ν U * ν U := by
    rw [ENNReal.one_rpow, lintegral_one, hμ, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
  rw [e1, e2, ← e3, ← h1q]
  exact this
section
variable (R : UnitaryContinuousRep H) (x : R.E)
def sm (U : Set H) : R.E := ∫ y in U, R.ρ y x ∂ν
def cc (h : H) : ℂ := ⟪x, R.ρ h x⟫_ℂ
theorem cc_cont : Continuous (cc R x) := continuous_const.inner (R.cont x)
theorem ρ_mul (g h : H) (v : R.E) : R.ρ (g * h) v = R.ρ g (R.ρ h v) := by rw [map_mul]; rfl
theorem inner_ρ (g h : H) : ⟪R.ρ g x, R.ρ h x⟫_ℂ = cc R x (g⁻¹ * h) := by
  have e : R.ρ h x = R.ρ g (R.ρ (g⁻¹ * h) x) := by rw [← ρ_mul]; simp
  rw [e, (R.ρ g).inner_map_map]; rfl
variable [T2Space H] [IsFiniteMeasureOnCompacts ν] {U : Set H} (hU : IsCompact U)
include hU
theorem int_ρ (v : R.E) : IntegrableOn (fun y => R.ρ y v) U ν := (R.cont v).continuousOn.integrableOn_compact hU
theorem in_r (u : R.E) : ⟪u, sm ν R x U⟫_ℂ = ∫ y in U, ⟪u, R.ρ y x⟫_ℂ ∂ν :=
  (integral_inner (int_ρ ν R hU x) u).symm
theorem in_l (v : R.E) : ⟪sm ν R x U, v⟫_ℂ = ∫ y in U, ⟪R.ρ y x, v⟫_ℂ ∂ν := by
  rw [← inner_conj_symm, in_r ν R x hU, ← integral_conj]
  simp only [inner_conj_symm]
theorem inner_average_eq_double_integral (m : H) : ⟪sm ν R x U, R.ρ m (sm ν R x U)⟫_ℂ = ∫ y in U, ∫ z in U, cc R x (y⁻¹ * m * z) ∂ν ∂ν := by
  rw [in_l ν R x hU]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show ⟪R.ρ y x, R.ρ m (sm ν R x U)⟫_ℂ = _
  have : R.ρ y x = R.ρ m (R.ρ (m⁻¹ * y) x) := by rw [← ρ_mul]; simp
  rw [this, (R.ρ m).inner_map_map, in_r ν R x hU]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show ⟪R.ρ (m⁻¹ * y) x, R.ρ z x⟫_ℂ = _
  rw [inner_ρ]; congr 1; group
theorem enorm_inner_average_le {p : ℝ} (hp : 1 < p) (m : H) (B : ℝ≥0∞) (hB : ∀ h, ν {y | y ∈ U ∧ m⁻¹ * y * h ∈ U} ≤ B) (hc : IsClosed U) :
    ‖⟪sm ν R x U, R.ρ m (sm ν R x U)⟫_ℂ‖ₑ ≤ (B * ∫⁻ h, ‖cc R x h‖ₑ ^ p ∂ν) ^ (1 / p) * (ν U * ν U) ^ (1 - 1 / p) := by
  have cP : Continuous fun q : H × H => cc R x (q.1⁻¹ * m * q.2) :=
    (cc_cont R x).comp (by fun_prop)
  have mF : Measurable (Function.uncurry fun y z => ‖cc R x (y⁻¹ * m * z)‖ₑ) := cP.enorm.measurable
  have mG : Measurable fun h => ‖cc R x h‖ₑ ^ p := (cc_cont R x).enorm.measurable.pow_const p
  rw [inner_average_eq_double_integral ν R x hU]
  calc _ ≤ ∫⁻ y in U, ‖∫ z in U, cc R x (y⁻¹ * m * z) ∂ν‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ y in U, ∫⁻ z in U, ‖cc R x (y⁻¹ * m * z)‖ₑ ∂ν ∂ν := lintegral_mono fun y => enorm_integral_le_lintegral_enorm _
    _ ≤ _ := hld ν hp mF
    _ ≤ _ := by
      gcongr
      exact swp ν hc m B hB mG
theorem average_ne_zero_of_re_ge {κ : ℝ} (κ0 : 0 < κ) (h : ∀ y ∈ U, κ ≤ (cc R x y).re) (hc : IsClosed U) (hν : 0 < ν U) :
    sm ν R x U ≠ 0 := by
  intro h0
  have e := in_r ν R x hU x
  rw [h0, inner_zero_right] at e
  have hi : IntegrableOn (cc R x) U ν := (cc_cont R x).continuousOn.integrableOn_compact hU
  have e2 : ∫ y in U, (cc R x y).re ∂ν = 0 := by
    have := Complex.reCLM.integral_comp_comm hi
    simp only [Complex.reCLM_apply] at this
    rw [this]
    show (∫ y in U, cc R x y ∂ν).re = 0
    simp only [cc]; rw [← e]; simp
  have hr : IntegrableOn (fun y => (cc R x y).re) U ν := hi.re
  have := setIntegral_mono_on (integrableOn_const hU.measure_lt_top.ne) hr hc.measurableSet h
  rw [e2, setIntegral_const, smul_eq_mul] at this
  have p : 0 < ν.real U := ENNReal.toReal_pos hν.ne' hU.measure_lt_top.ne
  have := mul_pos p κ0
  linarith
end
end CyclicBaseChange.V.CoefficientHolderDecay
end
end
section
open MeasureTheory Matrix Set
open scoped ENNReal InnerProductSpace ComplexConjugate Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.V.CoefficientHolderDecay
open LocalHarmonicAnalysis (UnitaryContinuousRep)
open LocalHarmonicAnalysis.Lr (dk)
open LocalHarmonicAnalysis.Lr.L (at' at_val)
open RamanujanSelberg (GLFin L2e)
open RamanujanSelberg.HarishChandraXiIntegrability (SLn)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem at_eq {t : ℝ} (ht : 0 < t) {j : ℕ} {e w : GLFin n 𝕜} (h : at' 𝕜 n j t * e = w * at' 𝕜 n j t) {a b : Fin n}
    (hb : b.val < j) (ha : j ≤ a.val) : e.val a b = t * w.val a b := by
  have h2 : (at' 𝕜 n j t * e).val a b = (w * at' 𝕜 n j t).val a b := by rw [h]
  rw [Units.val_mul, Units.val_mul, at_val ht, diagonal_mul, mul_diagonal, if_neg (by omega), if_pos hb, one_mul] at h2
  rw [h2, mul_comm]
theorem at_conj {t : ℝ} (ht : 0 < t) {j : ℕ} (w : GLFin n 𝕜) {a b : Fin n} (hb : b.val < j) (ha : j ≤ a.val) :
    ((at' 𝕜 n j t)⁻¹ * w * at' 𝕜 n j t).val a b = t * w.val a b :=
  at_eq ht (by simp [mul_assoc]) hb ha
theorem ray_conj {j : ℕ} {t : ℝ} {b : GLFin n 𝕜} (hR : Ray j t b) (w : GLFin n 𝕜) :
    b * w * b⁻¹ = (at' 𝕜 n j t)⁻¹ * w * at' 𝕜 n j t := by
  obtain ⟨-, z, rfl⟩ := hR
  set A := (at' 𝕜 n j t)⁻¹ * w * at' 𝕜 n j t with hA
  set s := GeneralLinearGroup.scalar (Fin n) z
  have hc : s * A = A * s := GeneralLinearGroup.scalar_commute z A
  calc s * (at' 𝕜 n j t)⁻¹ * w * (s * (at' 𝕜 n j t)⁻¹)⁻¹ = s * A * s⁻¹ := by rw [hA]; group
    _ = A := by rw [hc]; group
theorem ray_low {j : ℕ} {t M : ℝ} (ht : 0 < t) {b w : GLFin n 𝕜} (hR : Ray j t b)
    (hw : ∀ a c, ‖w.val a c‖ ≤ M ∧ ‖(w⁻¹).val a c‖ ≤ M) :
    Low j (t * M) (b * w * b⁻¹) ∧ Low j (t * M) (b * w * b⁻¹)⁻¹ := by
  have nt : ‖(t : 𝕜)‖ = t := by rw [RCLike.norm_ofReal, abs_of_pos ht]
  constructor
  · intro a c hc ha
    rw [ray_conj hR, at_conj ht _ hc ha, norm_mul, nt]
    exact mul_le_mul_of_nonneg_left (hw a c).1 ht.le
  · intro a c hc ha
    have e : (b * w * b⁻¹)⁻¹ = b * w⁻¹ * b⁻¹ := by group
    rw [e, ray_conj hR, at_conj ht _ hc ha, norm_mul, nt]
    exact mul_le_mul_of_nonneg_left (hw a c).2 ht.le
theorem continuous_mul_mul_inv_mul_inv {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] :
    Continuous fun p : H × H × H => p.1 * p.2.1 * p.2.2⁻¹ * p.1⁻¹ := by fun_prop
theorem cpt {Ω U : Set (SLn 𝕜 n)} (hΩ : IsCompact Ω) (hU : IsCompact U) :
    IsCompact ((fun p : SLn 𝕜 n × SLn 𝕜 n × SLn 𝕜 n => (p.1 * p.2.1 * p.2.2⁻¹ * p.1⁻¹).1) '' (Ω ×ˢ U ×ˢ U)) :=
  (hΩ.prod (hU.prod hU)).image (continuous_subtype_val.comp continuous_mul_mul_inv_mul_inv)
theorem gid {H : Type} [Group H] (g b g' y y₀ h : H) :
    g⁻¹ * y * (g⁻¹ * y₀)⁻¹ = b * (g' * ((g * b * g')⁻¹ * y * h) * ((g * b * g')⁻¹ * y₀ * h)⁻¹ * g'⁻¹) * b⁻¹ := by group
theorem inv_mul_mul_inv_mul_inv_inv_eq {H : Type} [Group H] (g y y₀ : H) : g⁻¹ * y * y₀⁻¹ * g⁻¹⁻¹ = g⁻¹ * y * (g⁻¹ * y₀)⁻¹ := by group
theorem step {j : ℕ} {M t : ℝ} (ht : 0 < t) (M0 : 0 ≤ M) {v b w : SLn 𝕜 n} (hb : Ray j t b.1)
    (e : v = b * w * b⁻¹) (hw : ∀ a c, ‖w.1.val a c‖ ≤ M ∧ ‖(w.1⁻¹).val a c‖ ≤ M) :
    Low j (t * (M + 1)) v.1 ∧ Low j (t * (M + 1)) v.1⁻¹ := by
  have hlow := ray_low ht hb hw
  have e1 : v.1 = b.1 * w.1 * b.1⁻¹ := by rw [e]; rfl
  have mono : ∀ z : GLFin n 𝕜, Low j (t * M) z → Low j (t * (M + 1)) z := fun z hz a c hc ha =>
    (hz a c hc ha).trans (by nlinarith)
  rw [e1]
  exact ⟨mono _ hlow.1, mono _ hlow.2⟩
theorem geom (j : ℕ) [MeasurableSpace (SLn 𝕜 n)] [BorelSpace (SLn 𝕜 n)] (ν : Measure (SLn 𝕜 n)) [ν.IsHaarMeasure]
    (hj : j ≤ n) {U Ω : Set (SLn 𝕜 n)} (hU : IsCompact U) (hΩ : IsCompact Ω) :
    ∃ C : ℝ, ∀ g ∈ Ω, ∀ g' ∈ Ω, ∀ t : ℝ, 0 < t → ∀ b : SLn 𝕜 n, Ray j t b.1 → ∀ h,
      ν {y | y ∈ U ∧ (g * b * g')⁻¹ * y * h ∈ U} ≤ ENNReal.ofReal (C * t ^ (dk 𝕜 * (j * (n - j)) : ℕ)) := by
  obtain ⟨M, hM, hWM⟩ := ent (cpt hΩ hU)
  obtain ⟨C₀, hC₀⟩ := core j ν hj (cpt hΩ.inv hU) (hΩ.inv.mul hU)
  refine ⟨C₀ * (M + 1) ^ (dk 𝕜 * (j * (n - j)) : ℕ), fun g hg g' hg' t ht b hb h => ?_⟩
  by_cases hne : {y | y ∈ U ∧ (g * b * g')⁻¹ * y * h ∈ U}.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne, measure_empty]; exact zero_le
  obtain ⟨y₀, hy₀, hu₀⟩ := hne
  have ha : g⁻¹ * y₀ ∈ Ω⁻¹ * U := Set.mul_mem_mul (Set.inv_mem_inv.2 hg) hy₀
  have r0 : 0 < t * (M + 1) := by positivity
  have main := hC₀ (t * (M + 1)) r0 _ ha
  have en : C₀ * (t * (M + 1)) ^ (dk 𝕜 * (j * (n - j)) : ℕ) =
      C₀ * (M + 1) ^ (dk 𝕜 * (j * (n - j)) : ℕ) * t ^ (dk 𝕜 * (j * (n - j)) : ℕ) := by
    rw [mul_pow]; ring
  rw [en] at main
  refine le_trans (le_trans (measure_mono ?_) (measure_preimage_mul ν g⁻¹ _).le) main
  rintro y ⟨hy, hu⟩
  have hwM := hWM _ ⟨(g', _, _), ⟨hg', hu, hu₀⟩, rfl⟩
  have st := step ht hM hb (gid g b g' y y₀ h) hwM
  refine ⟨⟨(g⁻¹, y, y₀), ⟨Set.inv_mem_inv.2 hg, hy, hy₀⟩, ?_⟩, st.1, st.2⟩
  exact congrArg Subtype.val (inv_mul_mul_inv_mul_inv_inv_eq g y y₀)
abbrev res (R : UnitaryContinuousRep (GLFin n 𝕜)) : UnitaryContinuousRep (SLn 𝕜 n) :=
  { E := R.E, ρ := R.ρ.comp (SLn 𝕜 n).subtype, cont := fun x => (R.cont x).comp continuous_subtype_val }
theorem fin_real {C I Q t p : ℝ} {d : ℕ} (hC : 0 ≤ C) (hI : 0 ≤ I) (hQ : 0 ≤ Q) (ht : 0 < t) (hp : 1 < p) {v : ℝ} (hv : 0 ≤ v)
    (h : ENNReal.ofReal v ≤ (ENNReal.ofReal (C * t ^ d) * ENNReal.ofReal I) ^ (1 / p) * ENNReal.ofReal Q ^ (1 - 1 / p)) :
    v ≤ ((C * I) ^ (1 / p) * Q ^ (1 - 1 / p)) * t ^ ((d : ℝ) / p) := by
  have p0 : 0 < p := by linarith
  have e0 : 0 ≤ 1 / p := by positivity
  have e1 : 0 ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one p0]; exact hp.le
  have tn : 0 ≤ t ^ d := by positivity
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) e0,
    ENNReal.ofReal_rpow_of_nonneg hQ e1, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  refine h.trans (le_of_eq ?_)
  rw [show C * t ^ d * I = (C * I) * t ^ d by ring, Real.mul_rpow (by positivity) tn, ← Real.rpow_natCast,
    ← Real.rpow_mul ht.le, mul_one_div]
  ring
end CyclicBaseChange.V.CoefficientHolderDecay
end
end
section
open MeasureTheory Matrix Set
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.V
open LocalHarmonicAnalysis (UnitaryContinuousRep)
open LocalHarmonicAnalysis.Lr (dk)
open RamanujanSelberg (GLFin L2e)
open RamanujanSelberg.HarishChandraXiIntegrability (SLn)
namespace CoefficientHolderDecay
variable {𝕜 : Type} [RCLike 𝕜]
theorem hold_aux (n : ℕ) [MeasurableSpace (SLn 𝕜 n)] [BorelSpace (SLn 𝕜 n)] (ν : Measure (SLn 𝕜 n)) [ν.IsHaarMeasure]
    (R : UnitaryContinuousRep (GLFin n 𝕜)) (x : R.E) (hx : x ≠ 0)
    (hL : ∀ p : ℝ, 2 < p → MemLp (fun y : SLn 𝕜 n => ⟪x, R.ρ y.1 x⟫_ℂ) (ENNReal.ofReal p) ν) :
    ∃ x₀ : R.E, x₀ ≠ 0 ∧ Dec fun h => ⟪x₀, R.ρ h x₀⟫_ℂ := by
  have c1 : Continuous fun y : SLn 𝕜 n => (cc (res R) x y).re := Complex.continuous_re.comp (cc_cont _ _)
  set κ : ℝ := ‖x‖ ^ 2 / 2 with hκ
  have x0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have κ0 : 0 < κ := by positivity
  have h1 : κ < (cc (res R) x 1).re := by
    have : (cc (res R) x 1).re = ‖x‖ ^ 2 := by
      have := inner_self_eq_norm_sq (𝕜 := ℂ) x
      simpa [cc] using this
    rw [this, hκ]; nlinarith
  have hO : IsOpen {y : SLn 𝕜 n | κ < (cc (res R) x y).re} := isOpen_lt continuous_const c1
  obtain ⟨U, hU, h1U, hUO⟩ := exists_compact_subset hO h1
  have hν : 0 < ν U := (isOpen_interior.measure_pos ν ⟨1, h1U⟩).trans_le (measure_mono interior_subset)
  refine ⟨sm ν (res R) x U, average_ne_zero_of_re_ge ν (res R) x hU κ0 (fun y hy => (hUO hy).le) hU.isClosed hν, ?_⟩
  intro Ω hΩ hdet j hj p hp
  have hΩs : IsCompact (Subtype.val ⁻¹' Ω : Set (SLn 𝕜 n)) := sl_emb.isCompact_preimage hΩ
  obtain ⟨C, hC⟩ := geom j ν hj hU hΩs
  have p0 : 0 < p := by linarith
  have hI : ∫⁻ h, ‖cc (res R) x h‖ₑ ^ p ∂ν ≠ ⊤ := by
    have h2 := (hL p hp).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using p0) ENNReal.ofReal_ne_top (hL p hp).aestronglyMeasurable,
      ENNReal.toReal_ofReal p0.le, ENNReal.rpow_lt_top_iff_of_pos (by positivity)] at h2
    exact h2.ne
  have hQ : ν U * ν U ≠ ⊤ := ENNReal.mul_ne_top hU.measure_lt_top.ne hU.measure_lt_top.ne
  set I := ∫⁻ h, ‖cc (res R) x h‖ₑ ^ p ∂ν with hIdef
  set Q := ν U * ν U with hQdef
  refine ⟨(max C 0 * I.toReal) ^ (1 / p) * Q.toReal ^ (1 - 1 / p), fun g hg g' hg' t t0 t1 b hb => ?_⟩
  let gs : SLn 𝕜 n := ⟨g, mem_SL.2 (hdet g hg)⟩
  let gs' : SLn 𝕜 n := ⟨g', mem_SL.2 (hdet g' hg')⟩
  let bs : SLn 𝕜 n := ⟨b, mem_SL.2 hb.1⟩
  have B : ∀ h, ν {y | y ∈ U ∧ (gs * bs * gs')⁻¹ * y * h ∈ U} ≤
      ENNReal.ofReal (max C 0 * t ^ (dk 𝕜 * (j * (n - j)) : ℕ)) := fun h =>
    (hC gs hg gs' hg' t t0 bs hb h).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have bd := enorm_inner_average_le ν (res R) x hU (p := p) (by linarith) (gs * bs * gs') _ B hU.isClosed
  rw [← hIdef, ← hQdef, ← ENNReal.ofReal_toReal hI, ← ENNReal.ofReal_toReal hQ, ← ofReal_norm] at bd
  have fr := fin_real (le_max_right _ _) ENNReal.toReal_nonneg ENNReal.toReal_nonneg t0 (by linarith) (norm_nonneg _) bd
  have hex : (((dk 𝕜 * (j * (n - j)) : ℕ) : ℝ)) / p = ex 𝕜 n j p := by
    simp [ex, Nat.cast_sub hj]
  rw [hex] at fr
  exact fr
end CoefficientHolderDecay
theorem smallLowerBlockVolume_holds (𝕜 : Type) [RCLike 𝕜] : SmallLowerBlockVolume 𝕜 := by
  intro n j _ _ ν hν hj W hW
  obtain ⟨C, hC⟩ := CoefficientHolderDecay.core j ν hj hW (isCompact_singleton (x := 1))
  exact ⟨C, fun r r0 => by simpa using hC r r0 1 rfl⟩
theorem hold (𝕜 : Type) [RCLike 𝕜] : Hold 𝕜 := by
  intro _ n R x hx hL
  let _ : MeasurableSpace (SLn 𝕜 n) := borel _
  have : BorelSpace (SLn 𝕜 n) := ⟨rfl⟩
  exact CoefficientHolderDecay.hold_aux n Measure.haar R x hx (fun p hp => hL _ inferInstance p hp)
end CyclicBaseChange.V
end
end
section
open MeasureTheory Filter
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.V.CoefficientExponentVanishing
section erg
variable {H X : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H] [MeasurableSpace X] [MulAction H X]
  [MeasurableSMul₂ H X] [MulAction.IsPretransitive H X]
  (l : Measure H) [SigmaFinite l] [l.IsMulLeftInvariant] [NeZero l] (m : Measure X) [IsFiniteMeasure m] [NeZero m]
  [SMulInvariantMeasure H X m]
include l in
theorem all_mem {C : Set X} (hC : MeasurableSet C) (x0 : X) (h : ∀ᵐ g ∂l, g • x0 ∈ C) : ∀ᵐ x ∂m, x ∈ C := by
  have h1 : ∀ x : X, ∀ᵐ g ∂l, g • x ∈ C := fun x => by
    obtain ⟨y, rfl⟩ := MulAction.exists_smul_eq H x0 x
    have := (quasiMeasurePreserving_mul_right l y).ae h
    filter_upwards [this] with g hg
    rwa [smul_smul]
  have mC : MeasurableSet {p : X × H | p.2 • p.1 ∈ C} :=
    (measurable_snd.smul measurable_fst) hC
  have h2 := (Measure.ae_ae_comm (μ := m) (ν := l) (p := fun x g => g • x ∈ C) mC).1 (ae_of_all _ h1)
  have : (ae l).NeBot := ae_neBot.2 (NeZero.ne l)
  obtain ⟨g, hg⟩ := h2.exists
  have := (measurePreserving_smul g⁻¹ m).quasiMeasurePreserving.ae hg
  simpa using this
include l in
theorem ae_mem_or_ae_notMem_of_invariant {A : Set X} (hA : MeasurableSet A) (inv : ∀ g : H, ∀ᵐ x ∂m, (g • x ∈ A ↔ x ∈ A)) :
    (∀ᵐ x ∂m, x ∈ A) ∨ ∀ᵐ x ∂m, x ∉ A := by
  have mE : MeasurableSet {p : H × X | p.1 • p.2 ∈ A ↔ p.2 ∈ A} :=
    measurableSet_setOfPred.2 (Measurable.iff (measurableSet_setOfPred.1 ((measurable_fst.smul measurable_snd) hA))
      (measurableSet_setOfPred.1 (measurable_snd hA)))
  have h := (Measure.ae_ae_comm (μ := l) (ν := m) (p := fun g x => g • x ∈ A ↔ x ∈ A) mE).1 (ae_of_all _ inv)
  have : (ae m).NeBot := ae_neBot.2 (NeZero.ne m)
  obtain ⟨x0, hx⟩ := h.exists
  by_cases c : x0 ∈ A
  · exact .inl (all_mem l m hA x0 (hx.mono fun g e => e.2 c))
  · exact .inr (all_mem l m hA.compl x0 (hx.mono fun g e => mt e.1 c))
theorem rn_inv (μ : Measure X) [IsFiniteMeasure μ] [SMulInvariantMeasure H X μ] (hac : μ ≪ m) (g : H) :
    (fun x => μ.rnDeriv m (g • x)) =ᵐ[m] μ.rnDeriv m := by
  have mr := Measure.measurable_rnDeriv μ m
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (mr.comp (measurable_const_smul g)) mr fun s hs _ => ?_
  have ms : MeasurableSet ((g⁻¹ • ·) ⁻¹' s : Set X) := measurable_const_smul g⁻¹ hs
  have e : s = (g • ·) ⁻¹' ((g⁻¹ • ·) ⁻¹' s : Set X) := by ext x; simp
  have h1 := (measurePreserving_smul g m).setLIntegral_comp_preimage ms mr
  rw [← e] at h1
  rw [h1, Measure.setLIntegral_rnDeriv hac, Measure.setLIntegral_rnDeriv hac, measure_preimage_smul]
include l in
theorem half (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure H X μ] (hac : μ ≪ m) (h2 : m Set.univ = 2) :
    μ = (2⁻¹ : ℝ≥0∞) • m := by
  have mr := Measure.measurable_rnDeriv μ m
  have tot : ∫⁻ x, μ.rnDeriv m x ∂m = 1 := by rw [Measure.lintegral_rnDeriv hac, measure_univ]
  have cst : ∫⁻ x, (2⁻¹ : ℝ≥0∞) ∂m = 1 := by
    rw [lintegral_const, h2]; exact ENNReal.inv_mul_cancel (by simp) (by simp)
  have m0 : m ≠ 0 := NeZero.ne m
  have iv : ∀ (R : ℝ≥0∞ → ℝ≥0∞ → Prop) (g : H), ∀ᵐ x ∂m,
      (g • x ∈ {y | R (μ.rnDeriv m y) 2⁻¹} ↔ x ∈ {y | R (μ.rnDeriv m y) 2⁻¹}) := fun R g => by
    filter_upwards [rn_inv m μ hac g] with x hx
    simp only [Set.mem_ofPred_eq, hx]
  have lo : ∀ᵐ x ∂m, ¬ μ.rnDeriv m x < 2⁻¹ := by
    rcases ae_mem_or_ae_notMem_of_invariant l m (measurableSet_lt mr measurable_const) (iv (· < ·)) with h | h
    · have := lintegral_strict_mono m0 measurable_const.aemeasurable (by rw [tot]; simp) h
      rw [tot, cst] at this
      exact absurd this (lt_irrefl _)
    · exact h
  have hi : ∀ᵐ x ∂m, ¬ (2⁻¹ : ℝ≥0∞) < μ.rnDeriv m x := by
    rcases ae_mem_or_ae_notMem_of_invariant l m (measurableSet_lt measurable_const mr) (iv (fun a b => b < a)) with h | h
    · have := lintegral_strict_mono m0 mr.aemeasurable (by rw [cst]; simp) h
      rw [tot, cst] at this
      exact absurd this (lt_irrefl _)
    · exact h
  have e : μ.rnDeriv m =ᵐ[m] fun _ => 2⁻¹ := by
    filter_upwards [lo, hi] with x a b
    exact le_antisymm (not_lt.1 b) (not_lt.1 a)
  rw [← Measure.withDensity_rnDeriv_eq μ m hac, withDensity_congr_ae e, withDensity_const]
end erg
end CyclicBaseChange.V.CoefficientExponentVanishing
open MeasureTheory in
theorem CyclicBaseChange.V.invariantProbMeasureUnique_holds : CyclicBaseChange.V.InvariantProbMeasureUnique := by
  intro H _ _ _ _ _ Z _ _ μ μ' h1 h2 h3 h4
  borelize H
  let l : Measure H := Measure.haar
  let m := μ + μ'
  have ms : m Set.univ = 2 := by simp [m]; norm_num
  have : NeZero l := ⟨fun e => by have := isOpen_univ.measure_pos l Set.univ_nonempty; simp [e] at this⟩
  have : NeZero m := ⟨fun e => by simp [e] at ms⟩
  have : IsFiniteMeasure m := by dsimp only [m]; infer_instance
  have : SMulInvariantMeasure H (H ⧸ Z) m := ⟨fun c s hs => by
    simp only [m, Measure.add_apply]
    rw [SMulInvariantMeasure.measure_preimage_smul c hs, SMulInvariantMeasure.measure_preimage_smul c hs]⟩
  rw [CyclicBaseChange.V.CoefficientExponentVanishing.half l m μ (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)) ms,
    CyclicBaseChange.V.CoefficientExponentVanishing.half l m μ' (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)) ms]
end
end
section
open Matrix MeasureTheory Finset Topology Filter
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.V.CoefficientExponentVanishing
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L RankinSelbergTheory.UnitaryExponents
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ} {χ : Fin n → 𝕜 → ℂ} {ν : Fin n → ℝ}
  {P : Submodule ℂ (G 𝕜 n → ℂ)} {S : Subgroup (G 𝕜 n)}

theorem sj_re_rhoB_eq (n : ℕ) {j : ℕ} (h : j ≤ n) : sj j (fun a : Fin n => (rhoB n a).re) = j * (n - j : ℝ) / 2 := by
  induction j with
  | zero => simp [sj]
  | succ j ih =>
    have e : (Finset.univ.filter fun a : Fin n => a.val < j + 1) =
        insert (⟨j, h⟩ : Fin n) (Finset.univ.filter fun a : Fin n => a.val < j) := by
      ext a; simp [Fin.ext_iff]; omega
    have := ih (by omega)
    simp only [sj] at this ⊢
    rw [e, Finset.sum_insert (by simp), this]
    simp [rhoB]
    ring

theorem part_dec (A : Adm χ ν P S) {p} (hp : p ∈ P) (p0 : p ≠ 0) (dec : ∀ f ∈ P, CyclicBaseChange.V.DecaysAlongTorusInverse (Lr.pr p f))
    (b : Brk ν j) {q : ℝ} (hq : 2 < q) : sj j ν ≤ (1 - 2 / q) * (j * (n - j : ℝ) / 2) := by
  have hE : Ext 𝕜 := ext
  have hM : Mon 𝕜 := mon
  have hG : LocalHarmonicAnalysis.Lr.GK 𝕜 := gk
  have hP : Psi 𝕜 := psi
  have hI : Lr.Inv 𝕜 := Lr.inv
  have hB : Big 𝕜 := big
  obtain ⟨k0, hk, h2⟩ : ∃ k ∈ MaximalCompactGL 𝕜 n, p k ≠ 0 := by
    by_contra! z
    refine p0 (funext fun g => ?_)
    obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
    rw [fe A hp b k hb, z k hk, mul_zero]; rfl
  have tr : ∀ a f : G 𝕜 n → ℂ, Lr.pr (rt k0 a) f = fun g => Lr.pr a f (k0⁻¹ * g) := fun a f => funext fun g => by
    have := integral_mul_right_eq_self (μ := hm (MaximalCompactGL 𝕜 n)) (fun k => conj (a k) * f (k * (k0⁻¹ * g))) ⟨k0, hk⟩
    simp only [Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left] at this
    exact this
  have g0 := (A.gk _ hp).2.2.1 k0 hk
  let μ : Measure (LowerLeftBlockIndex n j → 𝕜) := Measure.addHaar
  obtain ⟨c, c0, hc⟩ := hB n j μ inferInstance
  have hc : CompactUnipotentIntegralFormula μ c := fun F a b => (hc F a b).2
  obtain ⟨v, x⟩ := ex_v hE A g0
  obtain ⟨f, hf, nz⟩ := exists_intertwining_integral_ne_zero hE hM hG hP μ A b g0 x (by simpa [rt] using h2)
  obtain ⟨B, hB'⟩ := dec f hf k0 hk j b.1 q (by linarith)
  obtain ⟨C, db⟩ := exists_dominating_bound hE A b g0 x hf
  have L := lim hE hM hG μ A.anti b (fc A hf) x.c db
  have F := fun t (ht : 0 < t) => form hc (fc A hf) x.c (inDualPrincipalSeries_of_eqv_inv A.qc (fe A hf) x.e) ht fun y => x.e _ y (at_tri ht)
  by_contra! lt
  have R := sj_re_rhoB_eq n b.1
  set s := sj j (fun a : Fin n => (rhoB n a).re) with hs
  set w := sj j ν
  have q0 : 0 < q := by linarith
  have d0 : (0 : ℝ) < dk 𝕜 := by exact_mod_cast realDegree_pos₁₁
  set e := CyclicBaseChange.V.ex 𝕜 n j q + dk 𝕜 * (w - s) with he
  have ee : CyclicBaseChange.V.ex 𝕜 n j q = dk 𝕜 * (2 / q * s) := by
    rw [CyclicBaseChange.V.ex, R]; field_simp
  have e0 : 0 < e := by
    rw [he, ee, ← mul_add]
    refine mul_pos d0 ?_
    rw [R] at *
    nlinarith
  have I0 := norm_pos_iff.2 nz
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → c * ‖∫ X, inn f v X (nb j (t • X) * 1) ∂μ‖ ≤ B * t ^ e := fun t ht t1 => by
    have h1 := F t ht 1
    have h2 := hB' t ht t1
    have h3 := coefficient_inv_eq_integral_compact hI A x hf (at' 𝕜 n j t * 1)
    rw [tr] at h3
    rw [h1] at h3
    simp only at h3
    rw [mul_one] at h3
    rw [h3, norm_mul, norm_mul, nrm A b ht, Complex.norm_real, Real.norm_of_nonneg c0.le] at h2
    have q' : t ^ (dk 𝕜 * (s - w)) * t ^ (dk 𝕜 * (w - s)) = 1 := by
      rw [← Real.rpow_add ht]; ring_nf; simp
    have p0 := Real.rpow_pos_of_pos ht (dk 𝕜 * (w - s))
    calc c * ‖∫ X, inn f v X (nb j (t • X) * 1) ∂μ‖
        = c * t ^ (dk 𝕜 * (s - w)) * ‖∫ X, inn f v X (nb j (t • X) * 1) ∂μ‖ * t ^ (dk 𝕜 * (w - s)) := by
          rw [mul_right_comm, mul_assoc c, q', mul_one]
      _ ≤ B * t ^ CyclicBaseChange.V.ex 𝕜 n j q * t ^ (dk 𝕜 * (w - s)) := mul_le_mul_of_nonneg_right h2 p0.le
      _ = B * t ^ e := by rw [mul_assoc, ← Real.rpow_add ht]
  have t0 : Tendsto (fun t : ℝ => B * t ^ e) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow e0.ne'] using (((Real.continuousAt_rpow_const 0 e (.inr e0.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul B)
  refine absurd (le_of_tendsto_of_tendsto ((L 1).2.norm.const_mul c) t0 ?_) (not_le.2 (mul_pos c0 I0))
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact key t ht.1 ht.2

theorem sj_nonpos_of_decA (A : Adm χ ν P S) {p} (hp : p ∈ P) (p0 : p ≠ 0) (dec : ∀ f ∈ P, CyclicBaseChange.V.DecaysAlongTorusInverse (Lr.pr p f))
    (b : Brk ν j) : sj j ν ≤ 0 := by
  by_contra! s
  set w := sj j ν
  have hj : (0 : ℝ) ≤ j * (n - j : ℝ) / 2 := by
    have : (j : ℝ) ≤ n := by exact_mod_cast b.1
    have : (0 : ℝ) ≤ j := by positivity
    have : (0 : ℝ) ≤ n - j := by linarith
    positivity
  set R : ℝ := j * (n - j : ℝ) / 2
  have h := part_dec A hp p0 dec b (q := 2 * (R + 1 + w) / (R + 1)) (by
    rw [lt_div_iff₀ (by positivity)]; nlinarith)
  have e : 1 - 2 / (2 * (R + 1 + w) / (R + 1)) = w / (R + 1 + w) := by
    field_simp; ring
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  change w * (R + 1 + w) ≤ w * R at h
  have h3 : 0 < w * (1 + w) := mul_pos s (by linarith)
  have h4 : w * (R + 1 + w) = w * R + w * (1 + w) := by ring
  linarith

theorem nu_zero (an : Antitone ν) (s0 : sj n ν = 0) (h : ∀ j, Brk ν j → sj j ν ≤ 0) : ν = 0 := by
  classical
  have tot : ∑ a, ν a = 0 := by
    rw [← s0]; simp only [sj]; rw [Finset.filter_true_of_mem (fun a _ => a.2)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact funext fun a => a.elim0
  let i : Fin n := ⟨0, hn⟩
  have top : ∀ c, ν c ≤ ν i := fun c => an (Fin.mk_le_of_le_val (Nat.zero_le _))
  let j := (Finset.univ.filter fun c => ν i ≤ ν c).card
  have hj : ∀ c : Fin n, c.val < j ↔ ν i ≤ ν c := fun c =>
    Fin.lt_card_filter_univ_iff_apply_of_imp _ fun x y l hx => hx.trans (an l)
  have b : Brk ν j := ⟨by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _, fun x y h1 h2 =>
    (not_le.1 (mt (hj y).2 (not_lt.2 h2))).trans_le ((hj x).1 h1)⟩
  have H := h j b
  have ne : (Finset.univ.filter fun a : Fin n => a.val < j).Nonempty := ⟨i, by simp [hj]⟩
  have le : ν i ≤ 0 := by
    by_contra! c
    have : 0 < sj j ν := Finset.sum_pos (fun a ha => c.trans_le ((hj a).1 (Finset.mem_filter.1 ha).2)) ne
    linarith
  funext c
  simpa using (Finset.sum_eq_zero_iff_of_nonpos (fun a _ => (top a).trans le)).1 tot c (Finset.mem_univ c)
end CyclicBaseChange.V.CoefficientExponentVanishing
theorem CyclicBaseChange.V.langlandsLimitAgainstDecay_holds (𝕜 : Type) [RCLike 𝕜] : CyclicBaseChange.V.LanglandsLimitAgainstDecay 𝕜 := fun n χ ν P S A s0 f₀ h0 n0 dec =>
  CyclicBaseChange.V.CoefficientExponentVanishing.nu_zero A.anti s0 fun j b => CyclicBaseChange.V.CoefficientExponentVanishing.sj_nonpos_of_decA A h0 n0 dec b
end
end
section
open NumberField Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.V.CoefficientExponentVanishing
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr.F
open LocalHarmonicAnalysis.Lr (MaximalCompactGL Adm)
open LocalHarmonicAnalysis (UnitaryContinuousRep)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (IsKFiniteVector₂)
open LocalHarmonicAnalysis.Lr.L (sj)
open RamanujanSelberg (GLFin GK)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {K : Type} [Field K] [NumberField K] {π : Cusp K (Fin n)} {j : GLFin n 𝕜 →* GK K n}

theorem isLieCompactModuleMap_rightTranslate_comp₂ {P T} (hT : IsGKModuleMap j P π.1 T) {b : GK K n} (hb : ∀ h, j h * b = b * j h) :
    IsGKModuleMap j P π.1 (rtL b ∘ₗ T) := fun f hf => by
  obtain ⟨h1, h2, h3⟩ := hT f hf
  refine ⟨π.rinv _ _ h1, fun k hk => ?_, fun X g => ?_⟩
  · funext x
    show T (rt k f) (x * b) = T f (x * j k * b)
    rw [h2 k hk]
    show T f (x * b * j k) = _
    rw [mul_assoc, mul_assoc, hb]
  · have := h3 X (g * b)
    show HasDerivAt (fun t => T f (g * j (matrixExpGL X t) * b)) (T (lieDerivativeAlong (MonoidHom.id _) X f) (g * b)) 0
    refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
    show T f (g * j (matrixExpGL X t) * b) = T f (g * b * j (matrixExpGL X t))
    rw [mul_assoc, mul_assoc, hb]

theorem exponent_eq_zero_of_coefficient (hL : CyclicBaseChange.V.LanglandsLimitAgainstDecay 𝕜) (D : CyclicBaseChange.V.ArchimedeanHilbertRepresentation π j) {u : D.R.E} (u0 : u ≠ 0) (uK : IsKFiniteVector₂ D.R (MaximalCompactGL 𝕜 n) u)
    (dec : ∀ y, IsKFiniteVector₂ D.R (MaximalCompactGL 𝕜 n) y → CyclicBaseChange.V.DecaysAlongTorusInverse fun h => ⟪u, D.R.ρ h y⟫_ℂ)
    {χ : Fin n → 𝕜 → ℂ} {ν : Fin n → ℝ} {P S} (A : Adm χ ν P S) (s0 : sj n ν = 0) (hm : Maps j P π.1) : ν = 0 := by
  obtain ⟨T, hT, f, hf, f0⟩ := hm
  have fne : (⟨T f, (hT f hf).1⟩ : π.1) ≠ 0 := fun e => f0 (congrArg Subtype.val e)
  obtain ⟨a, b, hb, hab⟩ := D.tot u u0 _ fne
  have hT' := isLieCompactModuleMap_rightTranslate_comp₂ hT hb
  have h : Gd χ P := ⟨A.le, A.gk⟩
  let T₀ : PrincipalSubmoduleCarrier h →ₗ[ℂ] D.R.E := D.i ∘ₗ LinearMap.codRestrict π.1 ((rtL b ∘ₗ T) ∘ₗ vl h) fun f => (hT' _ f.2).1
  let ρ : GLFin n 𝕜 →* Module.End ℂ D.R.E :=
    { toFun := fun g => (D.R.ρ g).toLinearEquiv.toLinearMap
      map_one' := LinearMap.ext fun x => D.R.one x
      map_mul' := fun a b => LinearMap.ext fun x => D.R.mul a b x }
  have tK : ∀ (k : MaximalCompactGL 𝕜 n) f, T₀ (rK h k f) = ρ k (T₀ f) := fun k f => by
    refine Eq.trans ?_ (D.eqv k.1 ⟨(rtL b ∘ₗ T) f.1, (hT' _ f.2).1⟩)
    exact congrArg D.i (Subtype.ext ((hT' _ f.2).2.1 k k.2))
  obtain ⟨f₀, h0⟩ := RamanujanSelberg.StandardModuleCoefficientBound.exists_inner_eq_standardModule_pairing h A.qc ρ (fun g a b => D.R.adj g a b) T₀ tK
    (fun X a f => D.der P _ A.gk hT' f.1 f.2 X ((A.gk _ f.2).2.2.2 X) a) u (by
      have := uK
      rw [IsKFiniteVector₂, image_eq_range] at this
      exact this)
  have ne : vl h f₀ ≠ 0 := fun e => hab (by
    have := h0 a ⟨f, hf⟩
    rw [e] at this
    exact this.trans (by simp [LocalHarmonicAnalysis.Lr.pr]))
  refine hL n χ ν P S A s0 (vl h f₀) f₀.2 ne fun f' hf' => ?_
  have e : LocalHarmonicAnalysis.Lr.pr (vl h f₀) f' = fun g => ⟪u, D.R.ρ g (T₀ ⟨f', hf'⟩)⟫_ℂ := funext fun g => (h0 g ⟨f', hf'⟩).symm
  rw [e]
  refine dec _ ?_
  have := rK_fin h (⟨f', hf'⟩ : PrincipalSubmoduleCarrier h)
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (range fun k => rK h k (⟨f', hf'⟩ : PrincipalSubmoduleCarrier h))).map T₀)
    (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨_, Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩, tK ⟨k, hk⟩ _⟩
end CyclicBaseChange.V.CoefficientExponentVanishing
theorem CyclicBaseChange.V.zer (𝕜 : Type) [RCLike 𝕜] : CyclicBaseChange.V.Zer 𝕜 := fun hL K _ _ n π j D u u0 uK dec χ ν P S A s0 hm =>
  CyclicBaseChange.V.CoefficientExponentVanishing.exponent_eq_zero_of_coefficient hL D u0 uK dec A s0 hm
end
end
section
end
section
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.V.HilbertDerivativeAdmissibility
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors ContinuousLinearMap
open AutomorphicRepresentationsGL (Cusp IdeleGroup₃ scA tG res1 Γ1 G1 Cen matrixExpGL lieDerivativeAlong IsGK IsGKModuleMap UnitaryMaximalCompact 𝒩)
open AutomorphicRepresentationsGL.Loc (isCompact_adelicMaximalCompact₄ isCompact_unitaryMaximalCompact expG_add expG_zero continuous_expG)
open RamanujanSelberg (TranslateSpanSup ipK)
def sU {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (c : ℂ) (h : ‖c‖ = 1) : E ≃ₗᵢ[ℂ] E :=
  ⟨LinearEquiv.smulOfNeZero ℂ E c (by intro e; simp [e] at h), fun x => by
    show ‖c • x‖ = _
    rw [norm_smul, h, one_mul]⟩
abbrev twU {G : Type} [Group G] [TopologicalSpace G] (σ : UnitaryContinuousRep G) (c : G →* ℂˣ) (h1 : ∀ g, ‖(c g : ℂ)‖ = 1)
    (hc : Continuous fun g => (c g : ℂ)) : UnitaryContinuousRep G :=
  { E := σ.E
    ρ := { toFun := fun g => (σ.ρ g).trans (sU (c g : ℂ) (h1 g))
           map_one' := LinearIsometryEquiv.ext fun x => by
             show ((c 1 : ℂˣ) : ℂ) • σ.ρ 1 x = x
             rw [map_one, σ.one]; simp
           map_mul' := fun g h => LinearIsometryEquiv.ext fun x => by
             show ((c (g * h) : ℂˣ) : ℂ) • σ.ρ (g * h) x = (c g : ℂ) • σ.ρ g ((c h : ℂ) • σ.ρ h x)
             rw [map_mul c, σ.mul, map_smul, smul_smul]; simp }
    cont := fun x => hc.smul (σ.cont x) }
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (D : Dat π) (hs : D.s.re = 0)
  {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)) (cj : Continuous j)
abbrev RR : UnitaryContinuousRep (GL (Fin n) 𝕜) := twU ((ur D.E).comp j cj) (D.ch j)
  (fun g => by
    rw [D.twistCharacter_val_eq_exp, Complex.norm_exp]
    simp [hs])
  (by
    have := AutomorphicRepresentationsGL.continuous_logNormDet (K := K) (ι := Fin n)
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (this.comp cj))))
theorem twistedRep_apply₂ (g) (x : D.E.E) : (RR D hs j cj).ρ g x = Complex.exp (D.s * tG (j g)) • D.E.ρ (j g) x := rfl
theorem RR_rho_i_eq_i_rt (g) (φ : π.1) : (RR D hs j cj).ρ g (D.i φ) = D.i ⟨rt (j g) φ.1, π.rinv _ _ φ.2⟩ := (D.eqv _ _).symm
theorem RR_rho_eq_of_mem_KA {k} (hk : j k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (x : D.E.E) : (RR D hs j cj).ρ k x = D.E.ρ (j k) x := by
  rw [twistedRep_apply₂, tG_eq_zero_of_mem_KA hk]; simp
theorem RR_rho_eq_smul_of_scalar {z} {a : IdeleGroup₃ K} (e : j z = scA a) : ∃ c : ℂ, ∀ x, (RR D hs j cj).ρ z x = c • x := by
  obtain ⟨c, hc⟩ := π.scalar a
  refine ⟨c, fun x => D.dense.induction_on x
    (isClosed_eq ((RR D hs j cj).ρ z).continuous (continuous_const_smul c)) fun φ => ?_⟩
  rw [RR_rho_i_eq_i_rt, ← map_smul]
  refine congrArg D.i (Subtype.ext (funext fun x => ?_))
  show φ.1 (x * j z) = c * φ.1 x
  rw [e, ← AutomorphicRepresentationsGL.adelicScalar_comm, hc _ φ.2]
theorem exists_KF_RR_inner_ne_zero (jK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (x : D.E.E) (x0 : x ≠ 0) :
    ∃ a, IsKFiniteVector₂ (RR D hs j cj) (UnitaryMaximalCompact 𝕜 (Fin n)) a ∧ ⟪a, x⟫_ℂ ≠ 0 := by
  have cK : IsCompact (((UnitaryMaximalCompact 𝕜 (Fin n)).map j : Subgroup _) : Set (AutomorphicRepresentationsGL.GA K (Fin n))) := by
    rw [Subgroup.coe_map]; exact isCompact_unitaryMaximalCompact.image cj
  obtain ⟨a, h1, h2⟩ := (WhittakerFunctionals.dense_kFinite_vectors D.E _ cK).inter_open_nonempty {a | ⟪a, x⟫_ℂ ≠ 0}
    (isOpen_ne_fun (by fun_prop) continuous_const) ⟨x, by simpa using x0⟩
  refine ⟨a, IsKFiniteVector₂.map (π := ur D.E) (π' := RR D hs j cj) h2 LinearMap.id fun k hk => ⟨j k, ⟨k, hk, rfl⟩, RR_rho_eq_of_mem_KA D hs j cj (jK k hk) a⟩, h1⟩
theorem exists_inner_RR_rho_ne_zero (C : Subgroup (AutomorphicRepresentationsGL.GA K (Fin n))) (cmm : ∀ a (b : C), j a * b.1 = b.1 * j a)
    (dec : ∀ k, ∃ a, ∃ c : C, k = j a * c.1) (u : D.E.E) (u0 : u ≠ 0) (φ : π.1) (φ0 : φ ≠ 0) :
    ∃ (a : GL (Fin n) 𝕜) (b : AutomorphicRepresentationsGL.GA K (Fin n)), (∀ h, j h * b = b * j h) ∧
      ⟪u, (RR D hs j cj).ρ a (D.i ⟨rt b φ.1, π.rinv _ _ φ.2⟩)⟫_ℂ ≠ 0 := by
  by_contra hh
  push Not at hh
  have e : ∀ g h x, D.E.ρ (g * h) x = D.E.ρ g (D.E.ρ h x) := fun g h x => (ur D.E).mul g h x
  have i0 : D.i φ ≠ 0 := fun z => φ0 (D.inj (by rw [z, map_zero]))
  refine u0 (total D.E {y | ∃ a, ∃ c : C, y = D.E.ρ (j a) (D.E.ρ c.1 (D.i φ))} ?_ ⟨1, 1, ?_⟩ i0 ?_)
  · rintro g _ ⟨a, c, rfl⟩
    obtain ⟨a', c', rfl⟩ := dec g
    refine Submodule.subset_span ⟨a' * a, c' * c, ?_⟩
    have : j a' * c'.1 * j a * c.1 = j (a' * a) * (c' * c).1 := by
      rw [map_mul]
      show _ = _ * _ * (c'.1 * c.1)
      rw [mul_assoc (j a') c'.1, ← cmm a c']
      group
    rw [← e, ← e, ← e, this]
  · simp
  · rintro _ ⟨a, c, rfl⟩
    refine inner_eq_zero_symm.1 ?_
    have := hh a c.1 fun h => cmm h c
    rw [twistedRep_apply₂, D.eqv, map_smul, inner_smul_right, inner_smul_right] at this
    simpa [Complex.exp_ne_zero] using this
theorem hasDerivAt_inner_RR_expG (hc : Cen π.1 D.s) (hn : 0 < n) (T : Tp K n) {μ : Measure (G1 K (Fin n))} {Dm : Set (G1 K (Fin n))}
    (hμ : μ.IsHaarMeasure) (hF : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) Dm μ)
    (hR : SymplecticTransfer.CuspRep (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ Dm (π.1.map res1))
    (ip : ∀ a b : π.1, ⟪D.i b, D.i a⟫_ℂ = ipK μ Dm a.1 b.1) (P Tm) (hP : IsGK P) (hT : IsGKModuleMap j P π.1 Tm) (f) (hf : f ∈ P) (X)
    (hX : lieDerivativeAlong (MonoidHom.id _) X f ∈ P) (a : D.E.E) :
    HasDerivAt (fun t : ℝ => ⟪a, (RR D hs j cj).ρ (matrixExpGL X t) (D.i ⟨Tm f, (hT f hf).1⟩)⟫_ℂ)
      ⟪a, D.i ⟨Tm (lieDerivativeAlong (MonoidHom.id _) X f), (hT _ hX).1⟩⟫_ℂ 0 := by
  obtain ⟨φ₀, h₀, n₀⟩ := D.ex T
  have c₀ := RamanujanSelberg.bdd K n π hn ⟨D.s, hs, hc⟩ φ₀.1 h₀ fun e => n₀ (Subtype.ext e)
  have p₀ : RamanujanSelberg.PairsWithCuspidal φ₀.1 π μ Dm := ⟨hμ, hF, hR, D.s, hs, hc, fun a ha t g => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hc φ₀.1 h₀.1 t g, mul_left_comm]⟩
  obtain ⟨B, hB, hi⟩ := RamanujanSelberg.FlathPullbackForm.exists_peterssonProductProperties_eq_inner c₀ p₀
  have h := derAll (fun t => (RR D hs j cj).ρ (matrixExpGL X t)) (fun s t x => by rw [expG_add]; exact (RR D hs j cj).mul _ _ _)
    (fun x => by rw [expG_zero]; exact (RR D hs j cj).one x) (fun x => ((RR D hs j cj).cont x).comp (continuous_expG X))
    (S := Set.range D.i) D.dense (fun t => by
      rintro _ ⟨ψ, rfl⟩
      exact ⟨_, (RR_rho_i_eq_i_rt D hs j cj _ ψ).symm⟩)
    (v := D.i ⟨Tm f, (hT f hf).1⟩) (v' := D.i ⟨Tm (lieDerivativeAlong (MonoidHom.id _) X f), (hT _ hX).1⟩) (by
      rintro _ ⟨ψ, rfl⟩
      have mV : ψ.1 ∈ TranslateSpanSup φ₀.1 π := Submodule.mem_sup_right ψ.2
      have d := (hB.der 𝕜 j P Tm cj hP hT f hf X ψ.1 mV).star
      have m2 : ∀ t, rt (j (matrixExpGL X t)) (Tm f) ∈ TranslateSpanSup φ₀.1 π := fun t =>
        Submodule.mem_sup_right (π.rinv _ _ (hT f hf).1)
      have e : (fun t : ℝ => ⟪D.i ψ, (RR D hs j cj).ρ (matrixExpGL X t) (D.i ⟨Tm f, (hT f hf).1⟩)⟫_ℂ) =
          fun t => star (B ψ.1 (rt (j (matrixExpGL X t)) (Tm f))) := funext fun t => by
        rw [hi _ mV _ (m2 t), RR_rho_i_eq_i_rt, ← ip ψ ⟨_, π.rinv _ _ (hT f hf).1⟩, Complex.star_def, inner_conj_symm]
      have e2 : ⟪D.i ψ, D.i ⟨Tm (lieDerivativeAlong (MonoidHom.id _) X f), (hT _ hX).1⟩⟫_ℂ =
          star (B ψ.1 (Tm (lieDerivativeAlong (MonoidHom.id _) X f))) := by
        rw [hi _ mV _ (Submodule.mem_sup_right (hT _ hX).1), ← ip ψ ⟨_, (hT _ hX).1⟩, Complex.star_def, inner_conj_symm]
      rw [e, e2]
      exact d)
  exact ((innerSL ℂ a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
end CyclicBaseChange.V.HilbertDerivativeAdmissibility
end
end
section
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.V.HilbertDerivativeAdmissibility
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.HarishChandraAdmissibility LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors ContinuousLinearMap
open AutomorphicRepresentationsGL (Cusp IdeleGroup₃ scA tG res1 Γ1 G1 Cen matrixExpGL lieDerivativeAlong IsGK IsGKModuleMap UnitaryMaximalCompact 𝒩)
open AutomorphicRepresentationsGL.Loc (isCompact_adelicMaximalCompact₄ isCompact_unitaryMaximalCompact expG_add expG_zero continuous_expG)
open RamanujanSelberg (TranslateSpanSup ipK)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (D : Dat π)
  {𝕜 : Type} [RCLike 𝕜]
set_option maxHeartbeats 1000000 in
theorem exA (T : Tp K n) (j0 : GL (Fin n) 𝕜 →* LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear K n) (p : LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear K n →* GL (Fin n) 𝕜) (cj : Continuous j0)
    (cp : Continuous p) (pj : ∀ a, p (j0 a) = a) (cm : ∀ a b, p b = 1 → j0 a * b = b * j0 a)
    (k1 : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j0 k ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n) (k2 : ∀ k ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n, p k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) :
    ∃ A : URep (GL (Fin n) 𝕜), BoundedIntertwiners A (ur D.E) ((MonoidHom.inl _ _).comp j0) ≠ ⊥ := by
  obtain ⟨E, ip, hE, P⟩ := D.pk (flI T)
  obtain ⟨B, S, b, s1, s2, -⟩ := factor (archimedeanMatrixGroup K n).cpt (adm_of (archimedeanMatrixGroup K n)) E j0 cj _ isCompact_unitaryMaximalCompact (LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n ⊓ p.ker)
    ((archimedeanMatrixGroup K n).cpt.inter_right (isClosed_singleton.preimage cp)) (fun a b => cm a b.1 b.2.2) fun k hk =>
      ⟨p k, k2 k hk, (j0 (p k))⁻¹ * k, Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (k1 _ (k2 k hk))) hk,
        by simp [MonoidHom.mem_ker, pj]⟩, by simp⟩
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 hE
  refine ⟨B, (Submodule.ne_bot_iff _).2 ⟨y ∘L S, fun g u => (congrArg y (s1 g u)).trans (hy.1 _ _), fun z => ?_⟩⟩
  have := P.inner_eq ⟨y, hy⟩ ⟨y, hy⟩ (S b) (S b)
  rw [show y (S b) = 0 from DFunLike.congr_fun z b, inner_zero_left, eq_comm, mul_eq_zero, inner_self_eq_zero] at this
  refine s2 (this.resolve_left fun h => ?_)
  simpa [h] using P.pd.1 ⟨y, hy⟩ fun e => y0 (congrArg Subtype.val e)
set_option maxHeartbeats 1000000 in
theorem nonempty_hilbert_model (hs : D.s.re = 0) (hc : Cen π.1 D.s) (hn : 0 < n) (T : Tp K n) {μ : Measure (G1 K (Fin n))}
    {Dm : Set (G1 K (Fin n))} (hμ : μ.IsHaarMeasure) (hF : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) Dm μ)
    (hR : SymplecticTransfer.CuspRep (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ Dm (π.1.map res1))
    (ip : ∀ a b : π.1, ⟪D.i b, D.i a⟫_ℂ = ipK μ Dm a.1 b.1)
    (j0 : GL (Fin n) 𝕜 →* LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear K n) (p : LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear K n →* GL (Fin n) 𝕜) (cj : Continuous j0)
    (cp : Continuous p) (pj : ∀ a, p (j0 a) = a) (cm : ∀ a b, p b = 1 → j0 a * b = b * j0 a)
    (k1 : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j0 k ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n) (k2 : ∀ k ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n, p k ∈ UnitaryMaximalCompact 𝕜 (Fin n))
    (j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)) (hj : j = (MonoidHom.inl _ _).comp j0)
    (sc : ∀ z, ∃ a : IdeleGroup₃ K, j (GeneralLinearGroup.scalar (Fin n) z) = scA a) : Nonempty (ArchimedeanHilbertRepresentation π j) := by
  subst hj
  set j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n) := (MonoidHom.inl _ _).comp j0 with hj
  have cj' : Continuous j := (Continuous.prodMk_left 1).comp cj
  have jK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun k hk => mem_KA'.2 ⟨k1 k hk, one_mem _⟩
  obtain ⟨A, hA⟩ := exA D T j0 p cj cp pj cm k1 k2
  let C : Subgroup (AutomorphicRepresentationsGL.GA K (Fin n)) := (p.comp (MonoidHom.fst _ _)).ker
  have dec : ∀ k : AutomorphicRepresentationsGL.GA K (Fin n), (j (p k.1))⁻¹ * k ∈ C := fun k => by simp [C, hj, MonoidHom.mem_ker, pj]
  have cmm : ∀ a (b : C), j a * b.1 = b.1 * j a := fun a b => Prod.ext (cm a b.1.1 b.2) (by simp [hj])
  obtain ⟨B, Φ, h1, h2⟩ := multiplicitySpaceIrreducible_holds _ C j C.subtype ⟨cj', continuous_subtype_val, cmm,
    fun k => ⟨p k.1, ⟨_, dec k⟩, by simp⟩⟩ D.E A hA
  have dec' : ∀ k, ∃ a, ∃ c : C, k = j a * c.1 := fun k => ⟨p k.1, ⟨_, dec k⟩, by simp⟩
  refine ⟨{ R := RR D hs j cj', i := D.i, inj := D.inj, eqv := fun g φ => D.eqv _ _, ip := ⟨μ, Dm, hμ, hF, ip⟩,
            auxiliaryProperty₄ := ⟨fun z => ?_, fun x x0 => exists_KF_RR_inner_ne_zero D hs j cj' jK x x0, fun x kx L hL => ?_⟩,
            tot := fun u u0 φ φ0 => exists_inner_RR_rho_ne_zero D hs j cj' C cmm dec' u u0 φ φ0,
            der := fun P Tm hP hT f hf X hX a => hasDerivAt_inner_RR_expG D hs j cj' hc hn T hμ hF hR ip P Tm hP hT f hf X hX a }⟩
  · obtain ⟨a, e⟩ := sc z
    exact RR_rho_eq_smul_of_scalar D hs j cj' e
  · have kx' : IsKFiniteVector₂ (ur D.E) (j '' UnitaryMaximalCompact 𝕜 (Fin n)) x := IsKFiniteVector₂.map (π := RR D hs j cj') (π' := ur D.E) kx LinearMap.id (by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨k, hk, (RR_rho_eq_of_mem_KA D hs j cj' (jK k hk) x).symm⟩)
    obtain ⟨W, fW, hW⟩ := admAbs (generalLinearMatrixGroup₂ 𝕜 n) D.E A j C.subtype B Φ h1 h2 hA (fun k => dec' k) kx' L
    refine ⟨W, fW, fun y hy hL => hW y (Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_) hy) fun z => ?_⟩
    · rintro _ ⟨g, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
    · convert hL z using 1
      funext k
      rw [RR_rho_eq_of_mem_KA D hs j cj' (jK _ k.2)]
end CyclicBaseChange.V.HilbertDerivativeAdmissibility
end
end
section
open NumberField Matrix Set Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.V
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open LocalHarmonicAnalysis.NumberFieldFlath (tp continuous_realPlaceEmbedding₂ continuous_complexPlaceEmbedding)
open AutomorphicRepresentationsGL.Loc (jR_scalar_eq_scA_detA jC_scalar_eq_scA_detA)
open HilbertDerivativeAdmissibility (dat' nonempty_hilbert_model)
theorem hilEx : HilbertModelExists := fun K _ _ n π hn hu => by
  classical
  obtain ⟨D, hc, μ, Dm, hμ, hF, hR, ip⟩ := dat' π
  have hs : D.s.re = 0 := by
    obtain ⟨s', s0, hs'⟩ := hu
    obtain ⟨φ, p, g, q⟩ := π.exists_ne
    have a := mul_right_cancel₀ q ((hc φ p 1 g).symm.trans (hs' φ p 1 g))
    have : ‖Complex.exp (D.s * ((1 : ℝ) : ℂ))‖ = ‖Complex.exp (s' * ((1 : ℝ) : ℂ))‖ := by rw [a]
    rw [Complex.norm_exp, Complex.norm_exp] at this
    simpa [s0] using this
  refine ⟨fun w => ?_, fun w => ?_⟩
  · refine nonempty_hilbert_model D hs hc hn tp hμ hF hR ip ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℝ) w))
      ((Pi.evalMonoidHom _ w).comp (MonoidHom.fst _ _)) (continuous_fst.comp (continuous_realPlaceEmbedding₂ w))
      ((continuous_apply w).comp continuous_fst) (by simp)
      (fun a b h => Prod.ext (funext fun u => ?_) (by simp)) (fun k hk => ⟨fun u _ => ?_, one_mem _⟩)
      (fun k hk => hk.1 w trivial) (jR w) rfl fun z => ⟨_, jR_scalar_eq_scA_detA w z⟩
    · by_cases e : u = w
      · subst e; simp [show b.1 u = 1 from h]
      · simp [e]
    · by_cases e : u = w
      · subst e; simpa using hk
      · simp [e]
  · refine nonempty_hilbert_model D hs hc hn tp hμ hF hR ip ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w))
      ((Pi.evalMonoidHom _ w).comp (MonoidHom.snd _ _)) (continuous_fst.comp (continuous_complexPlaceEmbedding w))
      ((continuous_apply w).comp continuous_snd) (by simp)
      (fun a b h => Prod.ext (by simp) (funext fun u => ?_)) (fun k hk => ⟨one_mem _, fun u _ => ?_⟩)
      (fun k hk => hk.2 w trivial) (jC w) rfl fun z => ⟨_, jC_scalar_eq_scA_detA w z⟩
    · by_cases e : u = w
      · subst e; simp [show b.2 u = 1 from h]
      · simp [e]
    · by_cases e : u = w
      · subst e; simpa using hk
      · simp [e]
end CyclicBaseChange.V
end
end
