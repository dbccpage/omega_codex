import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.SatakeTransport
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.CasimirEigenvalue
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Converse
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StatementComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.BoundedAndSmooth
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Determinant
import Gln.Functoriality.SmallRank.RealGroups.Capelli.DifferentialOperators
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Eigenfunctional
import Gln.Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
section
open scoped Classical
open NumberField IsDedekindDomain Matrix Complex
open NumberField.InfinitePlace.Completion
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.EllipticConductor.IntertwinerStabilizers
open AutomorphicRepresentationsGL (Cusp Hecke)
open SymplecticTransfer (IntegralGLSubgroup IsIntegralMatrix₃ mem_integralGL_iff_norm_det)
open AdelicSymplecticBasics (Fv)

theorem orbit_sum {H : Type} [Group H] {U : Subgroup H} {t : H} {ι : Type} [Fintype ι] (a : ι → H) (f : H → ℂ)
    (hf : ∀ x, ∀ k ∈ U, f (x * k) = f x) (hc : ∀ k ∈ U, ∃ i, (a i)⁻¹ * (k * t) ∈ U)
    (hi : ∀ i, ∃ k ∈ U, (a i)⁻¹ * (k * t) ∈ U) (hj : ∀ i i', (a i)⁻¹ * a i' ∈ U → i = i') :
    ∑ᶠ h ∈ MulAction.orbit U (t : H ⧸ U), f h.out = ∑ i, f (a i) := by
  have e : MulAction.orbit U (t : H ⧸ U) = ↑(Finset.univ.image fun i => ((a i : H) : H ⧸ U)) := by
    ext c
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨i, h⟩ := hc k.1 k.2
      exact ⟨i, QuotientGroup.eq.2 h⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨k, hk, h⟩ := hi i
      exact ⟨⟨k, hk⟩, (QuotientGroup.eq.2 h).symm⟩
  rw [e, finsum_mem_coe_finset, Finset.sum_image fun i _ i' _ h => hj i i' (QuotientGroup.eq.1 h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have m : (a i)⁻¹ * ((a i : H) : H ⧸ U).out ∈ U := QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
  have e2 : ((a i : H) : H ⧸ U).out = a i * ((a i)⁻¹ * ((a i : H) : H ⧸ U).out) := by group
  rw [e2, hf _ _ m]

variable {F : Type} [Field F] [NumberField F] {v : Pl F}

theorem diagonalOne_eq_diag (ϖ : (Fv F v)ˣ) : (RamanujanSelberg.blockScalarDiagonal 1 ϖ : GL (Fin 2) (Fv F v)) = GT.diag ϖ 1 := Units.ext (by
  ext a b; fin_cases a <;> fin_cases b <;> simp [RamanujanSelberg.blockScalarDiagonal, GT.diag])

def wm : GL (Fin 2) (Fv F v) := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [one_fin_two], by simp [one_fin_two]⟩

theorem wm_mem_integralGL2 : (wm : GL (Fin 2) (Fv F v)) ∈ IntegralGLSubgroup v (Fin 2) :=
  mem_integralGL_iff_norm_det.2 ⟨GT.HeckeCosetMatrices.int2 (by simp) (by simp) (by simp) (by simp), by simp [wm, det_fin_two]⟩

section
variable {ι : Type} [Fintype ι] {b : ι → Fv F v} {ϖ : (Fv F v)ˣ}
theorem cov (hr : GT.Reps b) (hϖ : GT.Unif ϖ) {k : GL (Fin 2) (Fv F v)} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) :
    ∃ o, (GT.HeckeCosetMatrices.al ϖ b o)⁻¹ * (k * GT.diag ϖ 1) ∈ IntegralGLSubgroup v (Fin 2) := by
  have ht : IsIntegralMatrix₃ v (GT.diag ϖ 1 : GL (Fin 2) (Fv F v)).val := by
    show IsIntegralMatrix₃ v !![(ϖ : Fv F v), 0; 0, ((1 : (Fv F v)ˣ) : Fv F v)]
    exact GT.HeckeCosetMatrices.int2 hϖ.1.le (by simp) (by simp) (by simp)
  have hd : ‖(GT.diag ϖ 1 : GL (Fin 2) (Fv F v)).val.det‖ = ‖(ϖ : Fv F v)‖ := by
    show ‖(!![(ϖ : Fv F v), 0; 0, ((1 : (Fv F v)ˣ) : Fv F v)]).det‖ = _
    simp [det_fin_two]
  refine GT.HeckeCosetMatrices.cex hr hϖ _ ?_ ?_
  · rw [Units.val_mul]; exact (mem_integralGL_iff_norm_det.1 hk).1.mul ht
  · rw [Units.val_mul, det_mul, norm_mul, (mem_integralGL_iff_norm_det.1 hk).2, hd, one_mul]
theorem ins (hr : GT.Reps b) (o : Option ι) :
    ∃ k ∈ IntegralGLSubgroup v (Fin 2), (GT.HeckeCosetMatrices.al ϖ b o)⁻¹ * (k * GT.diag ϖ 1) ∈ IntegralGLSubgroup v (Fin 2) := by
  cases o with
  | none =>
    refine ⟨wm, wm_mem_integralGL2, ?_⟩
    have : (GT.HeckeCosetMatrices.al ϖ b none)⁻¹ * (wm * GT.diag ϖ 1) = wm := by
      refine Units.ext ?_
      rw [GT.HeckeCosetMatrices.al_none_inv_mul_val]
      ext i j; fin_cases i <;> fin_cases j <;> simp [wm, GT.diag, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this]; exact wm_mem_integralGL2
  | some i =>
    refine ⟨GT.n (b i), GT.Loc.n_mem_K (hr.1 i), ?_⟩
    have : GT.HeckeCosetMatrices.al ϖ b (some i) = GT.n (b i) * GT.diag ϖ 1 := rfl
    rw [this, inv_mul_cancel]
    exact one_mem _
end

theorem jFin_eq : (RamanujanSelberg.finitePlaceEmbedding v : GL (Fin 2) (Fv F v) →* RamanujanSelberg.G F 2) = GT.jFin v := rfl

theorem hecke_sum {ι : Type} [Fintype ι] {b : ι → Fv F v} (hr : GT.Reps b) {ϖ : (Fv F v)ˣ} (hϖ : GT.Unif ϖ) {φ : GT.G F → ℂ}
    (hf : ∀ k ∈ IntegralGLSubgroup v (Fin 2), ∀ g, φ (g * GT.jFin v k) = φ g) (g : GT.G F) :
    RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal 1 ϖ) φ g = ∑ o, φ (g * GT.jFin v (GT.HeckeCosetMatrices.al ϖ b o)) := by
  have hK : RamanujanSelberg.KO v 2 = IntegralGLSubgroup v (Fin 2) := RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL
  rw [RamanujanSelberg.hecke, diagonalOne_eq_diag, jFin_eq]
  refine orbit_sum (U := RamanujanSelberg.KO v 2) (t := GT.diag ϖ 1) (GT.HeckeCosetMatrices.al ϖ b) (fun x => φ (g * GT.jFin v x)) ?_ ?_ ?_ ?_
  · intro x k hk
    show φ (g * GT.jFin v (x * k)) = _
    rw [map_mul, ← mul_assoc]
    exact hf k (hK ▸ hk) _
  · intro k hk
    rw [hK] at hk ⊢
    exact cov hr hϖ hk
  · intro o
    rw [hK]
    exact ins hr o
  · intro i i' h
    rw [hK] at h
    exact GT.HeckeCosetMatrices.eq_of_heckeMatrix_coset_eq hr hϖ h

theorem hecke_eq {ϖ : (Fv F v)ˣ} (hϖ : GT.Unif ϖ) {φ : GT.G F → ℂ}
    (hf : ∀ k ∈ IntegralGLSubgroup v (Fin 2), ∀ g, φ (g * GT.jFin v k) = φ g) (g : GT.G F) :
    RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal 1 ϖ) φ g = GT.heckeT v ϖ φ g := by
  obtain ⟨-, -, -, ⟨hfin, hr⟩, -⟩ := GT.locF F v
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have hr' := hr
  rw [hecke_sum hr' hϖ hf, Fintype.sum_option]
  simp only [GT.heckeT, GT.heckeU, finsum_eq_sum_of_fintype]
  rw [add_comm]
  rfl

theorem inf_wt (π : Cusp F (Fin 2)) (hW : QuaternionJacquetLanglands.IsWeightTwo π) (τ : F →+* ℂ) (h : (InfinitePlace.mk τ).IsReal) :
    π.inf τ = {1 / 2, -1 / 2} := by
  rw [AutomorphicRepresentationsGL.Cusp.inf, dif_pos h, hW.2 ⟨_, h⟩]
  simp [AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.restrictRealParameterToComplex]

theorem esymm_one (s : Multiset ℂ) : s.esymm 1 = s.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map]

theorem lev_open {e : GT.G F ≃ₜ* GT.AdelicGLTwo₄ F} (hE : GT.IsE e) {π : Cusp F (Fin 2)} {ψ : GT.AdelicGLTwo₄ F → ℂ} (h : ψ ∈ π.fin) :
    IsOpen {k | ∀ g, (fun g => ψ (e g)) (g * GT.jAf k) = (fun g => ψ (e g)) g} := by
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨U, hU, hf⟩ := GT.Bd.lev D LocalHarmonicAnalysis.NumberFieldFlath.tp (φ := ⟨ψ, h.1⟩) h
  exact Subgroup.isOpen_mono (H₁ := U) (H₂ := GT.ModerateCuspFormSmoothing.lv fun g => ψ (e g)) (fun u hu g => by
    show ψ (e (g * GT.jAf u)) = ψ (e g)
    rw [map_mul, GT.ModerateCuspFormSmoothing.e_jAf hE]
    exact hf u hu _) hU

theorem keep_U {φ ψ : GT.G F → ℂ} (h : Keep φ ψ) {v : Pl F} {c : ℂ} (he : EigU φ v c) : EigU ψ v c := by
  intro ϖ hϖ g
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  let X : 𝓞 F ⧸ v.asIdeal → GL (Fin 2) (v.adicCompletion F) := fun b =>
    GT.n (algebraMap (𝓞 F) _ b.out) * GT.diag ϖ 1
  have e : ∀ (f : GT.G F → ℂ) g, GT.heckeU v ϖ f g = ∑ b, f (g * TotallyRealEllipticStatement.jAf (ModularityStatementComparison.kk v (X b))) := fun f g => by
    simp only [GT.heckeU, finsum_eq_sum_of_fintype, ← ModularityStatementComparison.jFin_eq, X]
  have := h (Option (𝓞 F ⧸ v.asIdeal)) (fun i => i.elim (-c) fun _ => 1)
    (fun i => i.elim 1 fun b => ModularityStatementComparison.kk v (X b)) (fun g => by
      have := he ϖ hϖ g
      rw [e] at this
      simp only [Fintype.sum_option, Option.elim, map_one, mul_one, one_mul]
      linear_combination this) g
  simp only [Fintype.sum_option, Option.elim, map_one, mul_one, one_mul] at this
  rw [e]
  linear_combination this

theorem keep_K0 {φ ψ : GT.G F → ℂ} (h : Keep φ ψ) {v : Pl F} {m : ℕ} (he : IsFixedByK0 φ v m) : IsFixedByK0 ψ v m := fun k hk g => by
  rw [ModularityStatementComparison.jFin_eq]
  exact ModularityStatementComparison.keep_fix h (fun g => by rw [← ModularityStatementComparison.jFin_eq]; exact he k hk g) g
end TotallyRealModularity.EllipticConductor.IntertwinerStabilizers
end
end
section
open scoped Classical
open NumberField IsDedekindDomain Matrix Complex
open NumberField.InfinitePlace.Completion
open RamanujanSelberg.FiniteVectorLocalAveraging (tv IsFixedByIntegralGL)
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.EllipticConductor
open AutomorphicRepresentationsGL (Cusp Hecke)
namespace IntertwinerStabilizers
variable {F : Type} [Field F] [NumberField F]
theorem infA_of_mem_fin (n : ℕ) (π : Cusp F (Fin n)) : ∀ ψ ∈ π.fin, ∀ τ, RamanujanSelberg.HasInfCharProductModel τ ψ (π.inf τ) :=
  RamanujanSelberg.kFiniteVectorInfChar RamanujanSelberg.capAlg RamanujanSelberg.capCalc RamanujanSelberg.capelliOnPrincipalSeries_holds RamanujanSelberg.stdS RamanujanSelberg.smT F n π
theorem hasCasimirZero_of_mem_fin [IsTotallyReal F] (π : Cusp F (Fin 2)) (hW : QuaternionJacquetLanglands.IsWeightTwo π) (hC : π.IsCC (Hecke.one F)) {e : GT.G F ≃ₜ* GT.AdelicGLTwo₄ F}
    (hE : GT.IsE e) {ψ : GT.AdelicGLTwo₄ F → ℂ} (hψ : ψ ∈ π.fin) (h0 : ψ ≠ 0) : HasCasimirZero fun g => ψ (e g) := by
  have hE' : RamanujanSelberg.IsAdelicModelComparison (n := 2) e := hE
  have hcb := GT.bdd F π hW.1 ψ hψ h0
  obtain ⟨-, -, -, -, -, hz⟩ := RamanujanSelberg.isoB F 2 e hE'
  refine ⟨GT.isoD GT.isoB GT.sanDom F e ψ hE hcb, ?_, ?_⟩
  · intro z g
    obtain ⟨z', hz'⟩ := hz z
    have d : (RamanujanSelberg.blockScalarDiagonal 2 z : GL (Fin 2) (GT.Ad F)) = GT.diag z z := Units.ext (by
      ext a b; fin_cases a <;> fin_cases b <;> simp [RamanujanSelberg.blockScalarDiagonal, GT.diag])
    show ψ (e (GT.diag z z * g)) = ψ (e g)
    rw [map_mul, ← d, hz', hC ψ hψ.1 z' (e g)]
    simp [Hecke.one]
  · intro w hw
    obtain ⟨τ, rfl⟩ : ∃ τ, w = InfinitePlace.mk τ := ⟨w.embedding, (InfinitePlace.mk_embedding w).symm⟩
    have hI := (RamanujanSelberg.infE RamanujanSelberg.isoB F 2 e ψ τ _ hE').2 (infA_of_mem_fin 2 π ψ hψ τ)
    rw [inf_wt π hW τ hw] at hI
    have h1 := hI.1 (ringEquivRealOfIsReal hw)
    exact ⟨h1.2.1, TotallyRealModularity.Up.casimir_eq_zero_of_infinitesimalCharacter _ h1⟩
theorem isSphericalHeckeEigenvector_of_fixed (π : Cusp F (Fin 2)) {e : GT.G F ≃ₜ* GT.AdelicGLTwo₄ F} (hE : GT.IsE e) {ψ : GT.AdelicGLTwo₄ F → ℂ} (hψ : ψ ∈ π.fin) {v : Pl F}
    (hs : (π.loc v).Sph) (hx : IsFixedByIntegralGL v ψ) : IsSphericalHeckeEigenvector (fun g => ψ (e g)) v ((√(q v) : ℝ) * (RamanujanSelberg.satR π v).sum) := by
  obtain ⟨-, hjF, -, -, -⟩ := GT.isoB F e hE
  obtain ⟨-, hu, -, -, hK⟩ := GT.locF F v
  have hfix : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ∀ g, (fun g => ψ (e g)) (g * GT.jFin v k) = ψ (e g) := fun k hk' g => by
    show ψ (e (g * GT.jFin v k)) = ψ (e g)
    rw [map_mul, hjF]
    exact congrFun (hx k hk') (e g)
  refine ⟨fun k g => hfix _ ((hK _).2 ⟨k, rfl⟩) g, fun ϖ hϖ g => ?_⟩
  rw [← hecke_eq ((hu ϖ).2.2 hϖ) hfix g]
  obtain ⟨-, -, hsph, hsat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F 2 π v
  obtain ⟨α, hα⟩ := hsph.1 hs
  have h := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F 2 π v α hα ψ hψ hx ϖ hϖ 1 (by norm_num) (e g)
  rw [hsat α hα, ← esymm_one]
  have e1 : ∀ k, e (g * RamanujanSelberg.finitePlaceEmbedding v k) = e g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k := fun k => by
    rw [map_mul]; exact congrArg _ (hjF v k)
  simp only [RamanujanSelberg.hecke, e1]
  rw [h]
  have q1 : RamanujanSelberg.q v = (TotallyRealModularity.q v : ℝ) := rfl
  rw [q1]
  simp
theorem fixed_and_eigen_of_mem_levelFixedUEigenspace {e : GT.G F ≃ₜ* GT.AdelicGLTwo₄ F} (hjF : ∀ v k, e (GT.jFin v k) = AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k) {ψ : GT.AdelicGLTwo₄ F → ℂ} {v : Pl F} {m : ℕ}
    {c : ℂ} (h : ψ ∈ levelFixedUEigenspace v m c) : IsFixedByK0 (fun g => ψ (e g)) v m ∧ EigU (fun g => ψ (e g)) v c := by
  refine ⟨fun k hk g => ?_, fun ϖ hϖ g => ?_⟩
  · show ψ (e (g * GT.jFin v _)) = ψ (e g)
    rw [map_mul, hjF]
    exact congrFun (h.1 k hk) (e g)
  · have e1 : GT.heckeU v ϖ (fun g => ψ (e g)) g =
        ∑ᶠ b : 𝓞 F ⧸ v.asIdeal, (tv v (GT.n (algebraMap (𝓞 F) _ b.out) * GT.diag ϖ 1) ψ) (e g) :=
      finsum_congr fun b => by
        show ψ (e (g * GT.jFin v _)) = _
        rw [map_mul, hjF]
        rfl
    have e2 := AddMonoidHom.map_finsum (Pi.evalAddMonoidHom (fun _ : GT.AdelicGLTwo₄ F => ℂ) (e g))
      (f := fun b : 𝓞 F ⧸ v.asIdeal => tv v (GT.n (algebraMap (𝓞 F) _ b.out) * GT.diag ϖ 1) ψ) (Set.toFinite _)
    have e3 := congrFun (h.2 ϖ hϖ) (e g)
    rw [e1]
    exact e2.symm.trans e3
end IntertwinerStabilizers
theorem prescribedLocalVectorsImplication_holds : PrescribedLocalVectorsImplication := by
  intro hT F _ _ _ π S n c hW hC hy
  obtain ⟨e, hE⟩ := GT.isoA F
  obtain ⟨ψ, hψ, h0, hA, hk⟩ := IntertwinerStabilizers.exV π S n c hy
  obtain ⟨ψ', h1, hkp, hw⟩ := hT F _ (IntertwinerStabilizers.hasCasimirZero_of_mem_fin π hW hC hE hψ h0)
  have hlev := ModularityStatementComparison.keep_open hkp (IntertwinerStabilizers.lev_open hE hψ)
  obtain ⟨-, hjF, -, -, -⟩ := GT.isoB F e hE
  refine ⟨ψ', ⟨h1.1, h1.2.1, hw, fun v => ?_⟩, fun v hv => ?_, fun v hv hs => ?_⟩
  · simp only [ModularityStatementComparison.jFin_eq]
    exact hlev.preimage (ModularityStatementComparison.continuous_kk v)
  · obtain ⟨a, b⟩ := IntertwinerStabilizers.fixed_and_eigen_of_mem_levelFixedUEigenspace hjF (hA v hv)
    exact ⟨IntertwinerStabilizers.keep_K0 hkp a, IntertwinerStabilizers.keep_U hkp b⟩
  · have h := IntertwinerStabilizers.isSphericalHeckeEigenvector_of_fixed π hE hψ hs (hk v hv hs)
    exact ⟨ModularityStatementComparison.keep_unr hkp h.1, ModularityStatementComparison.keep_hecke hkp h.2⟩
end TotallyRealModularity.EllipticConductor
end
end
