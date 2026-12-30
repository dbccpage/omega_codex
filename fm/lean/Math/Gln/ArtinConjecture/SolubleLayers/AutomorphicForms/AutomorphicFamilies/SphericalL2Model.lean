import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.ConvolutionCalculus
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.SphericalSpectralMeasures.Defs
open NumberField MeasureTheory ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinSoluble.X.A12 MulAction
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.X.Fr.CalcR
theorem mem_orb {G : Type} [Group G] {U : Subgroup G} {x y : G} :
    (x : G ⧸ U) ∈ orbit U (y : G ⧸ U) ↔ ∃ a ∈ U, ∃ b ∈ U, x = a * y * b := by
  constructor
  · rintro ⟨a, h⟩; exact ⟨a, a.2, (a.1 * y)⁻¹ * x, QuotientGroup.eq.1 h, (mul_inv_cancel_left _ _).symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨⟨a, ha⟩, (QuotientGroup.mk_mul_of_mem (a * y) hb).symm⟩
section gen
variable {G : Type} [MeasurableSpace G] (μ : Measure G) [TopologicalSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [Group G] [IsTopologicalGroup G] [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem ncard_inv (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {U : Subgroup G} (ho : IsOpen (U : Set G)) (hc : IsCompact (U : Set G)) (y : G) :
    (orbit U ((y⁻¹ : G) : G ⧸ U)).ncard = (orbit U (y : G ⧸ U)).ncard := by
  have n0 : μ U ≠ 0 := ho.measure_ne_zero μ ⟨1, U.one_mem⟩
  have n1 : μ U ≠ ⊤ := hc.measure_ne_top
  have inv : μ.inv = μ := by
    obtain ⟨z, hz⟩ : ∃ z : NNReal, μ.inv = z • μ := ⟨_, Measure.isMulLeftInvariant_eq_smul μ.inv μ⟩
    have : μ.inv U = z * μ U := by rw [hz]; rfl
    rw [Measure.inv_apply, inv_coe_set] at this
    rw [hz, ENNReal.coe_eq_one.1 ((ENNReal.mul_eq_right n0 n1).1 this.symm), one_smul]
  have fib (c : G ⧸ U) : QuotientGroup.mk ⁻¹' {c} = (c.out⁻¹ * ·) ⁻¹' (U : Set G) := by
    ext x
    change (x : G ⧸ U) = c ↔ c.out⁻¹ * x ∈ U
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm]
  have vol (s : Set (G ⧸ U)) (h : s.Finite) : μ (QuotientGroup.mk ⁻¹' s) = s.ncard * μ U := by
    lift s to Finset (G ⧸ U) using h
    rw [← sum_measure_preimage_singleton s fun c _ => by rw [fib]; exact (ho.preimage (by fun_prop)).measurableSet]
    simp [fib]
  refine Nat.cast_injective (R := ENNReal) ((ENNReal.mul_left_inj n0 n1).1 ?_)
  rw [← vol _ (CapelliOperator.orb_fin ho hc _), ← vol _ (CapelliOperator.orb_fin ho hc _)]
  conv_lhs => rw [← inv, Measure.inv_apply]
  congr 1; ext x
  simp only [Set.mem_inv, Set.mem_preimage, mem_orb]
  constructor <;> rintro ⟨a, ha, b, hb, e⟩ <;>
    exact ⟨_, inv_mem hb, _, inv_mem ha, by simpa [mul_assoc] using congrArg Inv.inv e⟩
theorem integral_eq_integral_mul_right {Γ : Subgroup G} [Countable Γ] {D : Set G} (fd : IsFundamentalDomain Γ D μ) (F : G → ℂ) (hF : ∀ (a : Γ) g, F (a.1 * g) = F g) (h : G) :
    ∫ g in D, F g ∂μ = ∫ g in D, F (g * h) ∂μ := by
  have mp := measurePreserving_mul_right μ h
  have fd' : IsFundamentalDomain Γ ((· * h) ⁻¹' D) μ :=
    fd.preimage_of_equiv mp.quasiMeasurePreserving Function.bijective_id fun a g => mul_assoc a.1 g h
  rw [← mp.setIntegral_preimage_emb (MeasurableEquiv.mulRight h).measurableEmbedding]
  exact fd'.setIntegral_eq fd fun a g => (congrArg F (mul_assoc a.1 g h)).trans (hF a _)
end gen
theorem exists_cl {S E : Type} [AddCommGroup S] [Module ℂ S] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (j : S →ₗ[ℂ] E) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (ι : S →ₗ[ℂ] H) (J : H →ₗᵢ[ℂ] E),
      DenseRange ι ∧ ∀ w, J (ι w) = j w := by
  refine ⟨(LinearMap.range j).topologicalClosure, inferInstance, inferInstance, inferInstance,
    j.codRestrict _ fun w => Submodule.le_topologicalClosure _ ⟨w, rfl⟩, Submodule.subtypeₗᵢ _, fun x => ?_, fun _ => rfl⟩
  rw [closure_subtype, ← Set.range_comp]
  exact x.2
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)} {w w' : RamanujanSelberg.G k r → ℂ} {v : RamanujanSelberg.Pl k}
attribute [local instance] Fix.h
open SymplecticTransfer in
theorem deg_inv (y : GL (Fin r) (v.adicCompletion k)) : SphericalSpectralMeasure.deg v y⁻¹ = SphericalSpectralMeasure.deg v y :=
  ncard_inv (G := GL (Fin r) (AdelicSymplecticBasics.Fv k v)) Measure.haar (CapelliOperator.isOpen_integralPoints v) (CapelliOperator.isCompact_integralPoints v) y
theorem hecke_sum' (y : GL (Fin r) (v.adicCompletion k)) : ∃ (ι : Type) (s : Finset ι) (x : ι → GL (Fin r) (v.adicCompletion k)),
    SphericalSpectralMeasure.deg v y = s.card ∧ (∀ i ∈ s, ∃ a ∈ RamanujanSelberg.KO v r, ∃ b ∈ RamanujanSelberg.KO v r, x i = a * y * b) ∧
    ∀ w, RamanujanSelberg.hecke v y w = fun g => ∑ i ∈ s, w (g * RamanujanSelberg.finitePlaceEmbedding v (x i)) := by
  have fin := CapelliOperator.orb_fin (CapelliOperator.isOpen_integralPoints v) (CapelliOperator.isCompact_integralPoints v) (QuotientGroup.mk y)
  exact ⟨_, fin.toFinset, Quotient.out, Set.ncard_eq_toFinset_card _ fin,
    fun c h => mem_orb.1 (by rw [QuotientGroup.out_eq']; exact fin.mem_toFinset.1 h),
    fun _ => funext fun _ => finsum_mem_eq_finite_toFinset_sum _ fin⟩
theorem memLp_rightTranslate (hw : Z.L2 Sg w) (a) : MemLp (fun g => w (g * a)) 2 (Z.μ.restrict Z.D) :=
  let ⟨_, _, e, _⟩ := P3.SmoothApproximation.exists_orbit hw; (Lp.memLp _).ae_eq (e a)
theorem hecke_le (hw : Z.L2 Sg w) (y) :
    eLpNorm (RamanujanSelberg.hecke v y w) 2 (Z.μ.restrict Z.D) ≤ SphericalSpectralMeasure.deg v y * eLpNorm w 2 (Z.μ.restrict Z.D) := by
  obtain ⟨ι, s, x, d, -, e⟩ := hecke_sum' y
  have := ArtinGaloisProofs.a12_unimod.g_right Z.μ
  have : SecondCountableTopology (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.scG
  rw [e, d, ← Finset.sum_fn, ← nsmul_eq_mul]
  exact (eLpNorm_sum_le one_le_two).trans
    (Finset.sum_eq_card_nsmul fun i _ => P3.SmoothApproximation.eLpNorm_mul Z.fd hw.2.1 _).le
theorem inner_rightTranslate (hw : Z.L2 Sg w) (hw' : Z.L2 Sg w') (x h) :
    ∫ g in Z.D, w (g * x) * star (w' g) ∂Z.μ = ∫ g in Z.D, w (g * h * x) * star (w' (g * h)) ∂Z.μ :=
  have := ArtinGaloisProofs.a12_unimod.g_right Z.μ
  have : T2Space (RamanujanSelberg.G k r) := by
    first
      | exact Units.instT2Space
      | exact
          have : T2Space (InfiniteAdeleRing k) := Pi.t2Space
          have : T2Space (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) := RestrictedProduct.instT2Space
          have : T2Space (AdeleRing (𝓞 k) k) := Prod.t2Space
          have : T2Space (Matrix (Fin r) (Fin r) (AdeleRing (𝓞 k) k)) := Pi.t2Space
          Units.instT2Space
  have : LocallyCompactSpace (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.lcG
  have : SecondCountableTopology (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.scG
  integral_eq_integral_mul_right Z.μ Z.fd (fun g => w (g * x) * star (w' g)) (fun a g => by simp only [mul_assoc, hw.2.1, hw'.2.1]) h
theorem hecke_inner (hw : Z.L2 Sg w) (hw' : Z.L2 Sg w') (hv : v ∉ Sg) (y) :
    ∫ g in Z.D, RamanujanSelberg.hecke v y w g * star (w' g) ∂Z.μ = SphericalSpectralMeasure.deg v y * ∫ g in Z.D, w (g * RamanujanSelberg.finitePlaceEmbedding v y) * star (w' g) ∂Z.μ := by
  obtain ⟨ι, s, x, d, m, e⟩ := hecke_sum' y
  simp only [e, d, Finset.sum_mul, ← nsmul_eq_mul]
  refine (integral_finsetSum _ fun i _ => ?_).trans (Finset.sum_eq_card_nsmul fun i hi => ?_)
  · exact (memLp_rightTranslate hw _).integrable_mul hw'.2.2.2.star
  obtain ⟨a, ha, b, hb, e⟩ := m i hi
  rw [inner_rightTranslate hw hw' (RamanujanSelberg.finitePlaceEmbedding v y) (RamanujanSelberg.finitePlaceEmbedding v a)]
  simp only [e, map_mul, ← mul_assoc, hw.2.2.1 v hv b hb, hw'.2.2.1 v hv a ha]
variable (Z Sg) in
set_option maxHeartbeats 600000 in
theorem exists_model : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (M : SphericalSpectralMeasure.Model Z Sg H)
    (J : H →ₗᵢ[ℂ] FundamentalDomainL2 Z), ∀ w : SphericalSpectralMeasure.V Z Sg, J (M.ι w) = MemLp.toLp w.1 (show Z.L2 Sg w.1 from w.2).2.2.2 := by
  have l2 (w : SphericalSpectralMeasure.V Z Sg) : Z.L2 Sg w.1 := w.2
  obtain ⟨H, _, _, _, ι, J, dense, hJ⟩ := exists_cl (S := SphericalSpectralMeasure.V Z Sg) (E := FundamentalDomainL2 Z)
    { toFun w := (l2 w).2.2.2.toLp w.1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  replace hJ w : J (ι w) = (l2 w).2.2.2.toLp w.1 := hJ w
  have inn w w' : inner ℂ (ι w') (ι w) = ∫ g in Z.D, w.1 g * star (w'.1 g) ∂Z.μ := by
    rw [← J.inner_map_map, hJ, hJ]; exact inner_eq (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)
  have hT v y : ∃ T : H →L[ℂ] H, ∀ hv : v ∉ Sg, (∀ w, T (ι w) = ι ⟨RamanujanSelberg.hecke v y w.1, l2_hecke (l2 w) hv y⟩) ∧ ‖T‖ ≤ SphericalSpectralMeasure.deg v y := by
    by_cases hv : v ∈ Sg
    · exact ⟨0, fun h => (h hv).elim⟩
    obtain ⟨_, s, x, e⟩ := hecke_sum y
    let A : SphericalSpectralMeasure.V Z Sg →ₗ[ℂ] SphericalSpectralMeasure.V Z Sg :=
      { toFun w := ⟨RamanujanSelberg.hecke v y w.1, l2_hecke (l2 w) hv y⟩
        map_add' a b := Subtype.ext (show RamanujanSelberg.hecke v y (a.1 + b.1) = RamanujanSelberg.hecke v y a.1 + RamanujanSelberg.hecke v y b.1 by
          simp only [e]; exact funext fun g => Finset.sum_add_distrib)
        map_smul' c a := Subtype.ext (show RamanujanSelberg.hecke v y (c • a.1) = c • RamanujanSelberg.hecke v y a.1 by
          simp only [e]; exact funext fun g => (Finset.mul_sum _ _ c).symm) }
    have bd w : ‖(ι ∘ₗ A) w‖ ≤ SphericalSpectralMeasure.deg v y * ‖ι w‖ := by
      rw [← J.norm_map, ← J.norm_map (ι w), LinearMap.comp_apply, hJ, hJ, Lp.norm_toLp, Lp.norm_toLp, ← ENNReal.toReal_natCast,
        ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (l2 w).2.2.2.eLpNorm_ne_top) (hecke_le (l2 w) y)
    exact ⟨_, fun _ => ⟨LinearMap.extendOfNorm_eq (f := ι ∘ₗ A) dense ⟨_, bd⟩, LinearMap.opNorm_extendOfNorm_le dense (Nat.cast_nonneg _) bd⟩⟩
  choose T hT nT using hT
  refine ⟨H, _, _, ‹_›, ⟨ι, dense, inn, T, fun v hv y w => ⟨⟨_, l2_hecke (l2 w) hv y⟩, rfl, hT v y hv w⟩, fun v hv y => nT v y hv, fun v hv y => ?_⟩, J, hJ⟩
  refine DFunLike.coe_injective (dense.equalizer (map_continuous _) (map_continuous _) (funext fun u => ext_inner_left ℂ fun x =>
    dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u' => ?_))
  simp only [Function.comp_apply, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hT v _ hv]
  rw [← inner_conj_symm, inn, inn, hecke_inner (l2 u') (l2 u) hv, hecke_inner (l2 u) (l2 u') hv, deg_inv, map_mul, map_natCast,
    ← integral_conj, inner_rightTranslate (l2 u) (l2 u') _ (RamanujanSelberg.finitePlaceEmbedding v y)]
  refine congrArg _ (congrArg _ (funext fun g => ?_))
  rw [map_inv, mul_inv_cancel_right]
  simp [mul_comm (u.1 g)]
end ArtinSoluble.X.Fr.CalcR
