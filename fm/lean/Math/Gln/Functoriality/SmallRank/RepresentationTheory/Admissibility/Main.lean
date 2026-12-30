import Gln.Functoriality.SmallRank.RepresentationTheory.Admissibility.PolynomialIdentity
import Gln.Functoriality.SmallRank.HarmonicAnalysis.HarishChandraXi.LowerBound
open Set Filter Topology Function MeasureTheory Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer WhittakerFunctionals AdelicSymplecticBasics HarishChandraAdmissibility
theorem inKFin (n : ℕ) : InKFin n := fun σ u hu => ⟨derivK (symplecticMatrixGroup n) σ hu, fun μ _ =>
  let ⟨α, a, a1, a2, a3, _, _, a4⟩ := exists_smooth_conjInvariant_fixing_kFinite μ (symplecticMatrixGroup n) σ (fun _ : Unit => u) (fun _ => hu) univ_mem
  ⟨α, ⟨a3, a, a1, a2⟩, a4 ()⟩⟩
theorem xiLow (n : ℕ) : AutomorphicComparison.XiLow n := HarishChandraAdmissibility.xiLow n
def Adm (G : Type) [Group G] [TopologicalSpace G] (K : Subgroup G) : Prop := ∀ σ : URep G,
  (∀ [MeasurableSpace K] [BorelSpace K] (κ : Measure K), κ.IsHaarMeasure → ∀ e : K → ℂ, Continuous e →
    FiniteDimensional ℂ (Submodule.span ℂ (range fun p : K × K => fun k => e (p.1 * k * p.2))) →
    FiniteDimensional ℂ (Submodule.span ℂ (range fun v => ∫ k : K, e k • σ.ρ k v ∂κ))) ∧
  (∀ T : Submodule ℂ (K → ℂ), FiniteDimensional ℂ T → ∃ W : Submodule ℂ σ.E, FiniteDimensional ℂ W ∧
    ∀ v, (∀ y, (fun k : K => σ.co v y k) ∈ T) → v ∈ W) ∧
  ∀ u, σ.IsKFiniteVector K u → ∃ W : Submodule ℂ σ.E, FiniteDimensional ℂ W ∧
    ∀ c : σ.E →L[ℂ] σ.E, (∀ k ∈ K, ∀ x, c (σ.ρ k x) = σ.ρ k (c x)) → c u ∈ W
def Fix (G : Type) [Group G] [TopologicalSpace G] (K : Subgroup G) {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (ent : G → X) : Prop := ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G),
  μ.IsHaarMeasure → ∀ (σ : URep G) (I : Type) [Fintype I] (u : I → σ.E), (∀ i, σ.IsKFiniteVector K (u i)) →
  ∀ U ∈ 𝓝 (1 : G), ∃ (α : G → ℂ) (a : X → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a ∧ (∀ g, α g = a (ent g)) ∧
    HasCompactSupport α ∧ support α ⊆ U ∧ (∀ k ∈ K, ∀ g, α (k * g * k⁻¹) = α g) ∧
    ∀ i, ∫ g, α g • σ.ρ g (u i) ∂μ = u i
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] {K : Subgroup G}
theorem adm_of (M : IwasawaMatrixGroup G K) : Adm G K := fun σ => ⟨fun κ _ e he h => by
    have : CompactSpace K := isCompact_iff_compactSpace.1 M.cpt
    have := M.emb.secondCountableTopology
    have := finiteDimensional_translateSpan ⟨e, he⟩ h
    have := finiteDimensional_range_compactOperator κ M σ ⟨e, he⟩
    exact Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (eOp κ σ ⟨e, he⟩).toLinearMap)
      (Submodule.span_le.2 (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)),
  fun T _ => exists_finiteDimensional_of_coefficient_mem M σ T, fun _ hu => exists_finiteDimensional_commutant_orbit M σ hu⟩
theorem fix_of (M : IwasawaMatrixGroup G K) {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (ent : G → X)
    (L : X → M.ι → M.ι → ℝ) (hL : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) L) (h : ∀ g, L (ent g) = fun i j => M.r g i j) :
    Fix G K ent := fun μ _ σ _ _ u hu _ hU =>
  let ⟨α, a, a1, a2, a3⟩ := exists_smooth_conjInvariant_fixing_kFinite μ M σ u hu hU
  ⟨α, a ∘ L, a1.comp hL, fun g => by rw [a2, Function.comp_apply, h], a3⟩
end
theorem HarishChandraAdmissibility.blk_smooth {W : Type} [Fintype W] [DecidableEq W] {ι : W → Type} [∀ w, Fintype (ι w)] :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun (x : ∀ w, ι w → ι w → ℝ) (i j : Σ w, ι w) =>
      blockDiagonal' (fun w => Matrix.of (x w)) i j := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  simp only [blockDiagonal'_apply, of_apply]
  split_ifs
  · exact contDiff_pi.1 (contDiff_pi.1 (contDiff_pi.1 contDiff_id _) _) _
  · exact contDiff_const
variable (W : Type) [Fintype W]
open Classical in
theorem admissible_symplectic_real_pi (n : ℕ) : Adm (W → Sp n ℝ) (Subgroup.pi univ fun _ => Kre n) := adm_of (IwasawaMatrixGroup.pi fun _ => symplecticMatrixGroup n)
open Classical in
theorem fixed_symplectic_real_pi (n : ℕ) : Fix (W → Sp n ℝ) (Subgroup.pi univ fun _ => Kre n) fun g w i j => (g w).val i j :=
  fix_of (IwasawaMatrixGroup.pi fun _ => symplecticMatrixGroup n) _ _ blk_smooth fun _ => rfl
variable (ι : Type) [Fintype ι] [DecidableEq ι]
open Classical in
theorem admissible_pi_generalLinear_real : Adm (W → GL ι ℝ) (Subgroup.pi univ fun _ => RealOrthogonalSubgroup ι) := adm_of (IwasawaMatrixGroup.pi fun _ => generalLinearMatrixGroup ι)
open Classical in
theorem fixing_testFunction_pi_GL : Fix (W → GL ι ℝ) (Subgroup.pi univ fun _ => RealOrthogonalSubgroup ι) fun g w i j => (g w).val i j :=
  fix_of (IwasawaMatrixGroup.pi fun _ => generalLinearMatrixGroup ι) _ _ blk_smooth fun _ => rfl
open Classical in
theorem admissible_generalLinear_pi_real : Adm (GL ι (W → ℝ)) ((Subgroup.pi univ fun _ => RealOrthogonalSubgroup ι).comap (glPi ι W)) := adm_of (piGeneralLinearMatrixGroup ι W)
open Classical in
theorem fixed_generalLinear_pi_real : Fix (GL ι (W → ℝ)) ((Subgroup.pi univ fun _ => RealOrthogonalSubgroup ι).comap (glPi ι W)) fun g w i j => g.val i j w :=
  fix_of (piGeneralLinearMatrixGroup ι W) _ _ blk_smooth fun _ => rfl
def NormOneDetSubgroup : Subgroup (GL ι (W → ℝ)) where
  carrier := {g | ∏ w, |g.val.det w| = 1}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    simp only [mem_setOf_eq, Units.val_mul, det_mul, Pi.mul_apply, abs_mul, Finset.prod_mul_distrib] at *
    rw [ha, hb, one_mul]
  inv_mem' := fun {a} ha => by
    have : ∏ w, |((a⁻¹).val * a.val).det w| = 1 := by simp
    simp only [mem_setOf_eq, det_mul, Pi.mul_apply, abs_mul, Finset.prod_mul_distrib] at *
    rwa [ha, mul_one] at this
theorem HarishChandraAdmissibility.isClosed_normOneDetSubgroup : IsClosed (NormOneDetSubgroup W ι : Set (GL ι (W → ℝ))) :=
  isClosed_eq (continuous_finsetProd _ fun w _ => ((continuous_apply w).comp Units.continuous_val.matrix_det).abs)
    continuous_const
open Classical in
def HarishChandraAdmissibility.matrixGroupNormOneGL : IwasawaMatrixGroup (NormOneDetSubgroup W ι) (((Subgroup.pi univ fun _ => RealOrthogonalSubgroup ι).comap (glPi ι W)).comap (NormOneDetSubgroup W ι).subtype) :=
  (piGeneralLinearMatrixGroup ι W).comap _ IsEmbedding.subtypeVal (fun k hk => ⟨⟨k, Finset.prod_eq_one fun w _ => by
      have h : (k.val.map (Pi.evalRingHom _ w)) * (k.val.map (Pi.evalRingHom _ w))ᵀ = 1 := hk w trivial
      have h2 := congrArg det h
      rw [det_mul, det_transpose, det_one, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h2
      exact abs_eq_abs.2 (mul_self_eq_one_iff.1 h2) |>.trans abs_one⟩, rfl⟩) fun g =>
    ⟨⟨⟨g.1.valᵀ, (g.1⁻¹).valᵀ, by rw [← transpose_mul]; simp, by rw [← transpose_mul]; simp⟩, by
      change ∏ w, |(g.1.valᵀ).det w| = 1
      rw [det_transpose]; exact g.2⟩, (blockDiagonal'_transpose fun w => (glPi ι W g.1 w).val).symm⟩
theorem admGL1 : Adm (NormOneDetSubgroup W ι) (((Subgroup.pi univ fun _ => RealOrthogonalSubgroup ι).comap (glPi ι W)).comap (NormOneDetSubgroup W ι).subtype) :=
  have := (isClosed_normOneDetSubgroup W ι).locallyCompactSpace
  adm_of (matrixGroupNormOneGL W ι)
open Classical in
theorem fixGL1 : Fix (NormOneDetSubgroup W ι) (((Subgroup.pi univ fun _ => RealOrthogonalSubgroup ι).comap (glPi ι W)).comap (NormOneDetSubgroup W ι).subtype)
    fun g w i j => g.1.val i j w :=
  have := (isClosed_normOneDetSubgroup W ι).locallyCompactSpace
  fix_of (matrixGroupNormOneGL W ι) _ _ blk_smooth fun _ => rfl
end LocalHarmonicAnalysis
