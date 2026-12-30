import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.SpectralPairing
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.PeterssonProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Computation
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.IntegrationByParts
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StandardModule
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.SelbergRealPlace
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.Statement
open NumberField MeasureTheory Matrix Complex
open scoped ComplexConjugate Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.RotationCasimirLemmas
open AutomorphicRepresentationsGL hiding IsCusp
open GT
open SymplecticTransfer (rt)
section
variable {K : Type} [Field K] [NumberField K]
theorem exists_sesquilinear_petersson {φ : AdelicGLTwo₄ K → ℂ} {π : Cusp K (Fin 2)} {μ : Measure (G1 K (Fin 2))} {D : Set (G1 K (Fin 2))}
    (cont : Continuous φ) (inv : ∀ γ g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g) (bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C)
    (cen : ∀ (t : ℝ) g, φ (scA (aI t) * g) = φ g) (hs : Cen π.1 0) (hμ : μ.IsHaarMeasure) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K _) D μ)
    (hc : SymplecticTransfer.CuspRep (Γ1 K _) (𝒩 K _) μ D (π.1.map res1)) :
    ∃ B, Ses φ π B ∧ ∀ ψ ∈ π.1, B φ ψ = ipK μ D φ ψ := by
  have := GT.PeterssonProductUnitary.fin_nu hD
  obtain ⟨C, hC⟩ := bdd
  have h : GT.PeterssonProductUnitary.IsSquareIntegrableAutomorphicSpace₂ μ D (TranslateSpanSup₂ φ π) 0 := by
    refine GT.PeterssonProductUnitary.wd_of rfl (sup_le (Submodule.span_le.2 ?_) (GT.PeterssonProductUnitary.pi_le hs hc)) fun x => ?_
    · rintro _ ⟨y, rfl⟩
      refine ⟨fun t g => ?_, cont.comp (continuous_id.mul continuous_const), fun γ g => ?_, ?_⟩
      · simp only [rt]
        rw [mul_assoc, cen]; simp
      · simp only [rt]
        rw [mul_assoc, inv]
      · exact MemLp.of_bound (cont.comp (continuous_id.mul continuous_const)).aestronglyMeasurable C
          (.of_forall fun g => hC _)
    · refine fun a ha => (show TranslateSpanSup₂ φ π ≤ (TranslateSpanSup₂ φ π).comap (SymplecticTransfer.rtL x) from sup_le (Submodule.span_le.2 ?_) fun f hf =>
        Submodule.mem_sup_right (π.rinv x f hf)) ha
      rintro _ ⟨y, rfl⟩
      refine Submodule.mem_sup_left (Submodule.subset_span ⟨x * y, ?_⟩)
      ext g; simp [rt, mul_assoc]
  obtain ⟨τ, hτ⟩ := h.ex_tau
  have m : ∀ x, rt x φ ∈ TranslateSpanSup₂ φ π := fun x => Submodule.mem_sup_left (Submodule.subset_span ⟨x, rfl⟩)
  have l : π.1 ≤ TranslateSpanSup₂ φ π := le_sup_right
  refine ⟨GT.PeterssonProductUnitary.PeterssonSesquilinearForm τ, ⟨fun x a ha b hb => ?_, fun a ha b hb => ?_, fun b hb b0 => ?_, fun b hb => ?_, ?_, ?_⟩, fun ψ hψ => ?_⟩
  · exact h.iv hD hτ x (l hb) ha
  · exact (inner_conj_symm (τ b) (τ a)).symm
  · exact h.pos hD hτ (l hb) b0
  · exact h.continuous_inner_rightTranslate hD hτ m cont hC (l hb)
  · intro 𝕜 _ j P T cj hP hT f hf X x
    exact h.hasDerivAt_inner_rightTranslate_exp₂ hD hτ cj hP l hT hf X (m x)
  · intro Z _ _ _ _ ν _ α j hα hj h0 b hb
    exact h.fubini_integral_inner_rightTranslate_eq_zero hD hτ m cont hC ν hα hj h0 (l hb)
  · have e : rt 1 φ = φ := by ext; simp [rt]
    have := hτ.inner (e ▸ m 1) (l hψ)
    rw [GT.PeterssonProductUnitary.int_nu] at this
    exact this
end
section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
theorem dg_two_mul_eq_expG_one (t : ℝ) : dg (2 * t) 0 = matrixExpGL (1 : Matrix (Fin 2) (Fin 2) ℝ) t := Units.ext (by
  rw [exp_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg])
theorem dg_zero_zero_eq_one : dg 0 0 = 1 := Units.ext (by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg])
theorem scA_aI_eq_zI (t : ℝ) : scA (aI t : IdeleGroup₃ F) = (zI fun _ => 2 * t : AdelicGL2₂ F) := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
  · show GeneralLinearGroup.scalar _ _ = dg (2 * t) 0
    refine Units.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [aI, dg]
  · exact absurd (IsTotallyReal.isReal w.1) (InfinitePlace.not_isReal_iff_isComplex.2 w.2)
  · simp [scA, aI, zI]
theorem jR_expG_one_eq_zI (w : RP F) (t : ℝ) : jR w (matrixExpGL (1 : Matrix (Fin 2) (Fin 2) ℝ) t) = (zI (Function.update 0 w (2 * t)) : AdelicGL2₂ F) := by
  refine Prod.ext (Prod.ext (funext fun u => ?_) rfl) rfl
  by_cases h : u = w
  · subst h; simp [jR, zI, dg_two_mul_eq_expG_one]
  · simp [jR, zI, h, dg_zero_zero_eq_one]
theorem j_comm (w : RP F) (t : ℝ) (g : AdelicGL2₂ F) :
    g * jR w (matrixExpGL (1 : Matrix (Fin 2) (Fin 2) ℝ) t) = jR w (matrixExpGL 1 t) * g := by
  refine Prod.ext (Prod.ext (funext fun u => ?_) ?_) ?_
  · by_cases h : u = w
    · subst h
      simp only [jR, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.inl_apply, Prod.mul_def, Pi.mul_apply,
        MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
      exact Units.ext (by simp [exp_one])
    · simp [jR, h]
  · simp [jR]
  · simp [jR]
theorem s_zero {s : ℂ} (h : ∀ t : ℝ, Complex.exp (s * t) = 1) : s = 0 := by
  have d := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul s).cexp
  rw [show (fun y : ℝ => Complex.exp (s * Complex.ofRealCLM y)) = fun _ => 1 from funext h] at d
  simpa using d.unique (hasDerivAt_const _ _)
theorem central_zero_of_holomorphic_vector (π : Cusp F (Fin 2)) {φ} (hφ : Hol φ) (h0 : φ ≠ 0) (hm : φ ∈ π.1) : Cen π.1 0 := by
  obtain ⟨⟨s, hs⟩, -⟩ := π.2
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  have e : s = 0 := s_zero fun t => by
    have a := hs φ hm t g
    rw [scA_aI_eq_zI, hφ.cen] at a
    exact (mul_right_cancel₀ hg (a.symm.trans (one_mul _).symm))
  exact e ▸ hs
theorem conj_mul {z b : ℂ} (hb : b ≠ 0) (h : conj z * b = 0 * b) : z = 0 :=
  (map_eq_zero _).1 (mul_right_cancel₀ hb h)
end
open GT.RealPlaceSelbergFunctional in
theorem weightTwoOfHolomorphic_holds (hM : RankinSelbergTheory.ArchimedeanComponentProperty) : WeightTwoOfHolomorphic := by
  intro F _ _ _ π φ hφ h0 hm
  have hs := central_zero_of_holomorphic_vector π hφ h0 hm
  obtain ⟨-, μ, D, hμ, hD, hc⟩ := π.2
  have ca (t : ℝ) (g) : φ (scA (aI t) * g) = φ g := by rw [scA_aI_eq_zI, hφ.cen]
  obtain ⟨B, hS, hB⟩ := exists_sesquilinear_petersson hφ.cont hφ.inv hφ.bdd ca hs hμ hD hc
  have hpos := hS.pos φ hm h0
  have cA : MemLp (res1 φ) 2 (μ.restrict D) := (hc.1.1 ⟨φ, hm, rfl⟩).2.2.1
  have ne : UnitaryTraceComparison.CuspidalHeckePairing.ip μ D (res1 φ) (res1 φ) ≠ 0 := by
    have e : UnitaryTraceComparison.CuspidalHeckePairing.ip μ D (res1 φ) (res1 φ) = B φ φ := (hB φ hm).symm
    rw [e]
    intro z
    rw [z] at hpos
    simp at hpos
  obtain ⟨ψ, hψ, hne⟩ := GT.Spa.fin_ne π hs hμ hD hc cA hm ne
  have h1 : B φ ψ ≠ 0 := by rw [hB ψ hψ.1]; exact hne
  have hU : π.Unitary := ⟨0, rfl, hs⟩
  refine ⟨hU, fun w => ?_⟩
  obtain ⟨β, a, ε, T, hc', hpar, hgk, hTm, f, hf, hne'⟩ := GT.stdR F π (B φ) w ⟨ψ, hψ, h1⟩
  obtain ⟨u, hu, hfin⟩ := std_ev β a ε hc'
  obtain ⟨ι, _, c, X, Y, hAd, hDD, hL⟩ := realCasimir_invariantTensor
  have hsm : ContDiffTwoAlong (jR w) φ := fun g => by
    obtain ⟨Fn, h, e⟩ := hφ.sm w g
    have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    exact ⟨Fn, h.of_le h2, e⟩
  have e := pass weak GT.calc F φ π B ℝ (jR w) _ T ι c X Y 0 hS (LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w) hgk hTm hAd hsm
    (fun g => by rw [← hDD, casimir_zero _ (hφ.sm w) (hφ.wt w) (hφ.hol w), zero_mul]) f hf
  rw [hL, (hu f hf).1, map_smul, map_smulₛₗ, smul_eq_mul] at e
  have c0 := conj_mul hne' e
  have cst (t : ℝ) : B φ (rt (jR w (matrixExpGL 1 t)) (T f)) = B φ (T f) := by
    have := eig hS (x := jR w (matrixExpGL (1 : Matrix (Fin 2) (Fin 2) ℝ) t)) (c := 1)
      (fun g => by rw [j_comm, jR_expG_one_eq_zI, hφ.cen, one_mul]) (hTm f hf).1
    rwa [one_mul] at this
  have der := hS.der ℝ (jR w) _ T (LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w) hgk hTm f hf 1 1
  have r1 : rt (1 : AdelicGL2₂ F) φ = φ := by ext; simp [rt]
  simp only [r1, cst] at der
  have d0 := der.unique (hasDerivAt_const _ _)
  have l1 : lieDerivativeAlong (MonoidHom.id _) (1 : Matrix (Fin 2) (Fin 2) ℝ) f = (u 0 + u 1) • f := (hu f hf).2
  rw [l1, map_smul, map_smulₛₗ, smul_eq_mul] at d0
  have s0 : u 0 + u 1 = 0 := conj_mul hne' (d0.trans (zero_mul _).symm)
  have hx : ∀ i, |(a i).2| < 1 / 2 := fun i =>
    (hM F 2 π two_pos hU).1 w _ hpar _ (Multiset.mem_map_of_mem a (Finset.mem_univ_val i))
  have := hfin hx c0 s0
  rw [this] at hpar
  exact ((LocalHarmonicAnalysis.parR_iff π w _).1 hpar).symm
end QuaternionJacquetLanglands.RotationCasimirLemmas
