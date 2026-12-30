import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.ArchimedeanDecay
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.LocalComponentsAction
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralProjection
open NumberField DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AsaiFamilyMasses ArtinGalois.AdelicMeasuresSpectralDensities

section kf
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem archimedeanEmbedding_snd₂ (w : InfinitePlace k) (u : GL (Fin N) ℂ) (a b : Fin N) :
    ((complexPlaceInclusion₂ w u : RamanujanSelberg.G k N).val a b).2 = ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) a b).2 := by
  simp only [ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂, RamanujanSelberg.infinitePlaceEmbedding, RamanujanSelberg.emb, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.add_apply,
    Matrix.map_apply, Matrix.sub_apply]
  have hR : ∀ p q : RamanujanSelberg.Ad k, (p + q).2 = p.2 + q.2 := fun p q => rfl
  rw [hR]
  change _ + 0 = _
  rw [add_zero]

theorem localComponent_archimedeanEmbedding (v : RamanujanSelberg.Pl k) (w : InfinitePlace k) (u : GL (Fin N) ℂ) : cpt v (complexPlaceInclusion₂ w u : RamanujanSelberg.G k N) = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [ArtinGaloisProofs.ThetaSpectralExpansion.cpt_apply, archimedeanEmbedding_snd₂]
  simp only [Matrix.one_apply, Units.val_one]
  split_ifs <;> rfl
theorem bar_snd (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (y : RamanujanSelberg.G k N)
    (hy : ∀ a b, (y.val a b).2 = ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) a b).2) (v : RamanujanSelberg.Pl k) :
    cpt v (g.bar y) = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [ArtinGaloisProofs.ThetaSpectralExpansion.cpt_apply]
  show (g.c (y.val a b)).2 v = _
  have e : y.val a b = (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) a b +
      (y.val a b - (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) a b) := by ring
  have h0 : (y.val a b - (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) a b).2 = 0 := by
    show (y.val a b).2 - ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) a b).2 = 0
    rw [hy, sub_self]
  have hR : ∀ p q : RamanujanSelberg.Ad k, (p + q).2 = p.2 + q.2 := fun p q => rfl
  rw [e, map_add, hR, ArtinGaloisProofs.ArchimedeanLieRegularity.hc0_of hCS g.c g.hc _ h0, add_zero]
  simp only [Matrix.one_apply, Units.val_one]
  split_ifs
  · rw [map_one]; rfl
  · rw [map_zero]; rfl

theorem localComponent_act_archimedeanEmbedding (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : InfinitePlace k) (u : GL (Fin N) ℂ) (s : RamanujanSelberg.G k N)
    (v : RamanujanSelberg.Pl k) : cpt v (g.act s (complexPlaceInclusion₂ w u)) = cpt v s := by
  rw [ArtinGaloisProofs.ThetaSpectralExpansion.act_cpt, localComponent_archimedeanEmbedding, bar_snd hCS g _ (archimedeanEmbedding_snd₂ w u), inv_one, one_mul, mul_one]
open ArtinGaloisProofs.ArchimedeanLieRegularity in
theorem archimedeanComponent_act_same_place (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : InfinitePlace k) (u : GL (Fin N) ℂ) (s : RamanujanSelberg.G k N) :
    cI w (g.act s (complexPlaceInclusion₂ w u)) = (u : Matrix (Fin N) (Fin N) ℂ)⁻¹ * cI w s * (u : Matrix (Fin N) (Fin N) ℂ).map star := by
  unfold ArtinGalois.SliceCentralCharacter.GlobalChoices.act
  rw [archComponent_map_mul, archComponent_map_mul, archComponent_map_inv, archComponent_bar_eq_map_star hCS, archComponent_archInclusion, if_pos rfl]

open ArtinGaloisProofs.ArchimedeanLieRegularity in
theorem archimedeanComponent_act_other_place (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w w' : InfinitePlace k) (h : w ≠ w') (u : GL (Fin N) ℂ)
    (s : RamanujanSelberg.G k N) : cI w' (g.act s (complexPlaceInclusion₂ w u)) = cI w' s := by
  unfold ArtinGalois.SliceCentralCharacter.GlobalChoices.act
  rw [archComponent_map_mul, archComponent_map_mul, archComponent_map_inv, archComponent_bar_eq_map_star hCS, archComponent_archInclusion, if_neg h, inv_one, one_mul,
    Matrix.map_one _ (star_zero _) (star_one _), mul_one]

open ArtinGaloisProofs.ArchimedeanLieRegularity in
theorem archimedeanComponent_mul_conj_eq_one (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : InfinitePlace k) (s : RamanujanSelberg.G k N) (hs : g.InAdelicSymmetricSpace s) :
    cI w s * (cI w s).map star = 1 := by
  have h := congrArg (cI w) hs
  rw [archComponent_map_mul, archComponent_bar_eq_map_star hCS, archComponent_map_one] at h
  exact h
end kf

section lin
open scoped Matrix
variable {N : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem unit_of_unitary {M : Matrix (Fin N) (Fin N) ℂ} (hM : M ∈ Matrix.unitaryGroup (Fin N) ℂ) : IsUnit M.det := by
  have h := (Matrix.mem_unitaryGroup_iff).1 hM
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at h2
  exact IsUnit.of_mul_eq_one _ h2

open ArtinGaloisProofs.ArchimedeanLieRegularity in
theorem phi_lin (Φw v : Matrix (Fin N) (Fin N) ℂ → ℂ) (hUF : ArtinGalois.EllipticWhittakerLocal.IsUnitaryGroupFinite v)
    (hcd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {a | IsUnit a.det})
    (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) [IsProbabilityMeasure μ]
    (hint : ∀ a : Matrix (Fin N) (Fin N) ℂ, IsUnit a.det →
      Φw (a⁻¹ * a.map star) = ∫ o, v ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * a) ∂μ) :
    ∃ (ι : Type) (_ : Fintype ι) (kk : ι → Matrix (Fin N) (Fin N) ℂ),
      (∀ j, kk j ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧ ∀ u ∈ Matrix.unitaryGroup (Fin N) ℂ, ∃ c : ι → ℂ,
        ∀ M : Matrix (Fin N) (Fin N) ℂ, M * M.map star = 1 →
          Φw (u⁻¹ * M * u.map star) = ∑ j, c j * Φw ((kk j)⁻¹ * M * (kk j).map star) := by
  haveI := orthogonalGroup_compactSpace (N := N)
  let Sset : Set (Matrix (Fin N) (Fin N) ℂ → ℂ) :=
    {f | ∃ k ∈ Matrix.unitaryGroup (Fin N) ℂ, f = fun g => v (g * k)}
  haveI : FiniteDimensional ℂ (Submodule.span ℂ Sset) := hUF
  obtain ⟨B, hBS, hspan, hli⟩ := exists_linearIndependent ℂ Sset
  have hli' : LinearIndependent ℂ (fun b : B => (⟨b.1, Submodule.subset_span (hBS b.2)⟩ : Submodule.span ℂ Sset)) :=
    LinearIndependent.of_comp (Submodule.span ℂ Sset).subtype hli
  haveI : Finite B := hli'.finite
  haveI : Fintype B := Fintype.ofFinite B
  choose kk hkk hkkeq using fun b : B => hBS b.2
  refine ⟨B, inferInstance, kk, hkk, fun u hu => ?_⟩
  have hmem : (fun g => v (g * u)) ∈ Submodule.span ℂ (Set.range (Subtype.val : B → (Matrix (Fin N) (Fin N) ℂ → ℂ))) := by
    rw [Subtype.range_coe, hspan]
    exact Submodule.subset_span ⟨u, hu, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  refine ⟨c, fun M hM => ?_⟩
  have hvu : ∀ g, v (g * u) = ∑ j : B, c j * v (g * kk j) := by
    intro g
    have h1 := congrFun hc g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hkkeq j]
  obtain ⟨bb, hbb, hbbM⟩ := h90 M hM
  let oC : Matrix.orthogonalGroup (Fin N) ℝ → Matrix (Fin N) (Fin N) ℂ := fun o =>
    (o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ)
  have hoC : Continuous oC := continuous_subtype_val.matrix_map Complex.continuous_ofReal
  have hoU : ∀ o, IsUnit (oC o).det := fun o => by
    have h1 : (o : Matrix (Fin N) (Fin N) ℝ) * (o : Matrix (Fin N) (Fin N) ℝ)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 o.2
    have h2 : (oC o).det = algebraMap ℝ ℂ (o : Matrix (Fin N) (Fin N) ℝ).det :=
      ((algebraMap ℝ ℂ).map_det _).symm
    rw [h2]
    refine isUnit_iff_ne_zero.2 ?_
    rw [ne_eq, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]
    intro h0
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hI : ∀ P : Matrix (Fin N) (Fin N) ℂ, IsUnit P.det → Integrable (fun o => v (oC o * P)) μ := by
    intro P hP
    have hcont : Continuous fun o => v (oC o * P) :=
      hcd.continuousOn.comp_continuous (hoC.matrix_mul continuous_const) (fun o => by
        show IsUnit (oC o * P).det
        rw [Matrix.det_mul]; exact (hoU o).mul hP)
    exact integrableOn_univ.1 (hcont.continuousOn.integrableOn_compact isCompact_univ)
  have key : ∀ P : Matrix (Fin N) (Fin N) ℂ, IsUnit P.det →
      Φw (P⁻¹ * M * P.map star) = ∫ o, v (oC o * (bb * P)) ∂μ := by
    intro P hP
    have hbP : IsUnit (bb * P).det := by rw [Matrix.det_mul]; exact hbb.mul hP
    have e : P⁻¹ * M * P.map star = (bb * P)⁻¹ * (bb * P).map star := by
      rw [Matrix.mul_inv_rev, map_star_mul, ← hbbM]
      have : bb⁻¹ * (bb * M * P.map star) = M * P.map star := by
        rw [mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hbb]
      rw [mul_assoc P⁻¹ bb⁻¹, this, mul_assoc]
    rw [e, hint _ hbP]
  rw [key u (unit_of_unitary hu)]
  have e2 : ∀ o, v (oC o * (bb * u)) = ∑ j : B, c j * v (oC o * (bb * kk j)) := fun o => by
    rw [← mul_assoc, hvu]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc]
  simp_rw [e2]
  rw [integral_finset_sum _ (fun j _ => (hI _ (by rw [Matrix.det_mul]; exact hbb.mul (unit_of_unitary (hkk j)))).const_mul (c j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, key (kk j) (unit_of_unitary (hkk j))]
end lin

section phia
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem translationBySection_lin (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {l : (k →+* ℂ) → Multiset ℤ} {κ : ℕ} {Φa : RamanujanSelberg.G k N → ℂ}
    (harch : ArtinGalois.SliceCentralCharacter.Arch l κ Φa) (w : InfinitePlace k) :
    ∃ (ι : Type) (_ : Fintype ι) (kk : ι → GL (Fin N) ℂ), ∀ u : GL (Fin N) ℂ,
      (u : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ → ∃ c : ι → ℂ, ∀ s : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s →
        Φa (g.act s (complexPlaceInclusion₂ w u)) = ∑ j, c j * Φa (g.act s (complexPlaceInclusion₂ w (kk j))) := by
  obtain ⟨x, Φ, v, hΦ, hw⟩ := harch
  obtain ⟨-, hUF, hcd, ⟨μ, hμ, -, hint⟩, -⟩ := hw w
  obtain ⟨ι, _, km, hkm, hlin⟩ := phi_lin (Φ w) (v w) hUF hcd μ hint
  let kk : ι → GL (Fin N) ℂ := fun j => ⟨km j, star (km j), (Matrix.mem_unitaryGroup_iff).1 (hkm j),
    (Matrix.mem_unitaryGroup_iff').1 (hkm j)⟩
  have hkk : ∀ j, ((kk j : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = km j := fun j => rfl
  refine ⟨ι, inferInstance, kk, fun u hu => ?_⟩
  obtain ⟨c, hc⟩ := hlin u hu
  refine ⟨c, fun s hs => ?_⟩
  have hM := archimedeanComponent_mul_conj_eq_one hCS g w s hs
  have hexp : ∀ u' : GL (Fin N) ℂ, Φa (g.act s (complexPlaceInclusion₂ w u')) = x * (Φ w ((u' : Matrix (Fin N) (Fin N) ℂ)⁻¹ * cI w s *
      (u' : Matrix (Fin N) (Fin N) ℂ).map star) * ∏ w' ∈ Finset.univ.erase w, Φ w' (cI w' s)) := by
    intro u'
    rw [hΦ, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w), archimedeanComponent_act_same_place hCS g w u' s]
    congr 2
    exact Finset.prod_congr rfl fun w' hw' => by rw [archimedeanComponent_act_other_place hCS g w w' (Finset.ne_of_mem_erase hw').symm u' s]
  simp only [hexp, hkk]
  rw [hc _ hM, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
end phia

end ArtinGaloisProofs.HeckeSpectralProjection
