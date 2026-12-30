import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RadialAverage
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.BoundedAndSmooth
import Gln.Functoriality.SmallRank.RepresentationTheory.Admissibility.Main
section
open NumberField Set Filter Topology Function MeasureTheory Matrix
open scoped ContDiff Matrix.Norms.Operator Manifold
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.TestFunctions₂
open AutomorphicRepresentationsGL LocalHarmonicAnalysis
open LocalHarmonicAnalysis.NumberFieldFlath hiding ArchimedeanGeneralLinear
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ rI)
open RankinSelbergTheory.A1 (isEmbedding_rI isOpen_range_rI)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open Classical in
def ArchimedeanMatrixMap (K : Type) [Field K] [NumberField K] (n : ℕ) (X : ArchimedeanMatrixAlgebra₂ K n) : (archimedeanMatrixGroup K n).ι → (archimedeanMatrixGroup K n).ι → ℝ :=
  fromBlocks (blockDiagonal' fun w => of (rl (X.1 w))) 0 0 (blockDiagonal' fun w => of (rl (X.2 w)))
theorem Lm_r (g : ArchimedeanGL₃ K n) : ArchimedeanMatrixMap K n (rI g) = fun i j => (archimedeanMatrixGroup K n).r g i j := rfl
theorem contDiff_rl_entry {𝕜 : Type} [RCLike 𝕜] (p q : Fin n × RealBasisIndex 𝕜) :
    ContDiff ℝ ∞ fun X : Matrix (Fin n) (Fin n) 𝕜 => rl X p q := by
  let l : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] ℝ :=
    (LinearMap.proj q ∘ₗ LinearMap.proj p) ∘ₗ (rl : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] _)
  exact (LinearMap.toContinuousLinearMap l).contDiff
theorem contDiff_realComponent (w : RP K) : ContDiff ℝ ∞ fun X : ArchimedeanMatrixAlgebra₂ K n => X.1 w := (contDiff_apply ℝ _ w).comp contDiff_fst
theorem contDiff_complexComponent (w : CP K) : ContDiff ℝ ∞ fun X : ArchimedeanMatrixAlgebra₂ K n => X.2 w := (contDiff_apply ℝ _ w).comp contDiff_snd
open Classical in
theorem contDiff_archimedeanMatrixMap : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ArchimedeanMatrixMap K n) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  rcases i with ⟨w, p⟩ | ⟨w, p⟩ <;> rcases j with ⟨w', q⟩ | ⟨w', q⟩
  · by_cases h : w = w'
    · subst h
      have : (fun X => ArchimedeanMatrixMap K n X (Sum.inl ⟨w, p⟩) (Sum.inl ⟨w, q⟩)) = fun X => rl (X.1 w) p q := by
        funext X; exact blockDiagonal'_apply_eq (fun w => of (rl (X.1 w))) w p q
      rw [this]; exact (contDiff_rl_entry p q).comp (contDiff_realComponent w)
    · have : (fun X => ArchimedeanMatrixMap K n X (Sum.inl ⟨w, p⟩) (Sum.inl ⟨w', q⟩)) = fun X => 0 := by
        funext X; exact blockDiagonal'_apply_ne (fun w => of (rl (X.1 w))) p q h
      rw [this]; exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · by_cases h : w = w'
    · subst h
      have : (fun X => ArchimedeanMatrixMap K n X (Sum.inr ⟨w, p⟩) (Sum.inr ⟨w, q⟩)) = fun X => rl (X.2 w) p q := by
        funext X; exact blockDiagonal'_apply_eq (fun w => of (rl (X.2 w))) w p q
      rw [this]; exact (contDiff_rl_entry p q).comp (contDiff_complexComponent w)
    · have : (fun X => ArchimedeanMatrixMap K n X (Sum.inr ⟨w, p⟩) (Sum.inr ⟨w', q⟩)) = fun X => 0 := by
        funext X; exact blockDiagonal'_apply_ne (fun w => of (rl (X.2 w))) p q h
      rw [this]; exact contDiff_const
theorem archimedean_fixed_by_testFunction : LocalHarmonicAnalysis.Fix (ArchimedeanGL₃ K n) (ArchimedeanMaximalCompactGL K n) (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) := LocalHarmonicAnalysis.fix_of (archimedeanMatrixGroup K n) rI (ArchimedeanMatrixMap K n) contDiff_archimedeanMatrixMap Lm_r
def ArchimedeanLogAbsDet (M : ArchimedeanMatrixAlgebra₂ K n) : ℝ := ∑ w, Real.log ‖(M.1 w).det‖ + ∑ w, 2 * Real.log ‖(M.2 w).det‖
theorem det_realComponent_ne_zero (x : ArchimedeanGL₃ K n) (w) : ((rI x).1 w).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 (x.1 w).isUnit).ne_zero
theorem det_complexComponent_ne_zero (x : ArchimedeanGL₃ K n) (w) : ((rI x).2 w).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 (x.2 w).isUnit).ne_zero
theorem tG_mk_one_eq_Lg_rI_div (x : ArchimedeanGL₃ K n) : AutomorphicRepresentationsGL.tG ((x, 1) : GA K (Fin n)) = ArchimedeanLogAbsDet (rI x) / (n * dK K) := by
  have e : abI (adelicDet ((x, 1) : GA K (Fin n))) =
      (∏ w, ‖((rI x).1 w).det‖) * ∏ w, ‖((rI x).2 w).det‖ ^ 2 := by
    simp [abI, adelicDet]
    rfl
  rw [AutomorphicRepresentationsGL.tG, Fintype.card_fin, e, Real.log_mul, Real.log_prod, Real.log_prod]
  · simp only [Real.log_pow]; rfl
  · exact fun w _ => pow_ne_zero _ (norm_ne_zero_iff.2 (det_complexComponent_ne_zero x w))
  · exact fun w _ => norm_ne_zero_iff.2 (det_realComponent_ne_zero x w)
  · exact Finset.prod_ne_zero_iff.2 fun w _ => norm_ne_zero_iff.2 (det_realComponent_ne_zero x w)
  · exact Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (norm_ne_zero_iff.2 (det_complexComponent_ne_zero x w))
theorem contDiff_matrix_entry₂ {𝕜 : Type} [RCLike 𝕜] (a b : Fin n) : ContDiff ℝ ∞ fun X : Matrix (Fin n) (Fin n) 𝕜 => X a b :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ 𝕜 a b)).contDiff
theorem bump {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s t : Set E} (hs : IsOpen s)
    (ht : IsClosed t) (h : t ⊆ s) : ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ support f = s ∧ ∀ x, x ∈ t ↔ f x = 1 := by
  have := FiniteDimensional.proper ℝ E
  obtain ⟨f, c, -, h1, h2⟩ := exists_contMDiff_support_eq_eq_one_iff (I := 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) hs ht h
  exact ⟨f, contMDiff_iff_contDiff.1 c, h1, h2⟩
theorem contDiffAt_Lg (x : ArchimedeanGL₃ K n) : ContDiffAt ℝ ∞ (ArchimedeanLogAbsDet (K := K) (n := n)) (rI x) := by
  refine ContDiffAt.add (ContDiffAt.sum fun w _ => ?_) (ContDiffAt.sum fun w _ => ?_)
  · have d : ContDiff ℝ ∞ fun M : ArchimedeanMatrixAlgebra₂ K n => (M.1 w).det := AutomorphicRepresentationsGL.Loc.contDiff_det_of_entries fun a b => (contDiff_matrix_entry₂ a b).comp (contDiff_realComponent w)
    exact (d.contDiffAt.norm ℝ (det_realComponent_ne_zero x w)).log (norm_ne_zero_iff.2 (det_realComponent_ne_zero x w))
  · have d : ContDiff ℝ ∞ fun M : ArchimedeanMatrixAlgebra₂ K n => (M.2 w).det := AutomorphicRepresentationsGL.Loc.contDiff_det_of_entries fun a b => (contDiff_matrix_entry₂ a b).comp (contDiff_complexComponent w)
    exact contDiffAt_const.mul ((d.contDiffAt.norm ℂ (det_complexComponent_ne_zero x w)).log (norm_ne_zero_iff.2 (det_complexComponent_ne_zero x w)))
theorem twist (c : ℂ) {a0 : ArchimedeanMatrixAlgebra₂ K n → ℂ} (h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a0)
    (hs : HasCompactSupport fun x : ArchimedeanGL₃ K n => a0 (rI x)) :
    ∃ a, (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a ∧ ∀ x, a (rI x) = a0 (rI x) * Complex.exp (c * ArchimedeanLogAbsDet (rI x)) := by
  have hS : IsCompact (rI '' tsupport fun x : ArchimedeanGL₃ K n => a0 (rI x)) := IsCompact.image hs isEmbedding_rI.continuous
  obtain ⟨L, Lc, L1, L2⟩ := exists_compact_between hS isOpen_range_rI (image_subset_range _ _)
  obtain ⟨b, bd, bs, b1⟩ := bump isOpen_interior hS.isClosed L1
  have bz : ∀ M, M ∉ L → b M = 0 := fun M hM => by
    by_contra c'
    exact hM (interior_subset (bs ▸ (mem_support.2 c')))
  have val : ∀ x : ArchimedeanGL₃ K n, a0 (rI x) * (b (rI x) : ℂ) = a0 (rI x) := fun x => by
    by_cases z : a0 (rI x) = 0
    · simp [z]
    · rw [(b1 _).1 ⟨x, subset_tsupport _ z, rfl⟩]; simp
  refine ⟨fun M => a0 M * (b M : ℂ) * Complex.exp (c * ArchimedeanLogAbsDet M), ⟨contDiff_iff_contDiffAt.2 fun M => ?_, ?_⟩, fun x => ?_⟩
  · by_cases hM : M ∈ range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n)
    · obtain ⟨x, rfl⟩ := hM
      exact (h.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ bd.contDiffAt)).mul
        ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_Lg x))).cexp)
    · have : M ∉ L := fun c' => hM (L2 c')
      refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [Lc.isClosed.isOpen_compl.mem_nhds this] with M' hM'
      simp [bz M' hM']
  · exact HasCompactSupport.intro hs fun x hx => by
      have : a0 (rI x) = 0 := image_eq_zero_of_notMem_tsupport (f := fun x : ArchimedeanGL₃ K n => a0 (rI x)) hx
      show a0 (rI x) * _ * _ = 0
      rw [this]; simp
  · simp only [val]
end AutomorphicRepComparison.TestFunctions₂
end
end
section
open NumberField Set Filter Topology Function MeasureTheory Matrix
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.TestFunctions₂
open AutomorphicRepresentationsGL LocalHarmonicAnalysis SymplecticTransfer
open LocalHarmonicAnalysis.NumberFieldFlath hiding ArchimedeanGeneralLinear
open LocalHarmonicAnalysis.GlobalFlathSymplectic hiding ArchimedeanSymplecticGroup ArchimedeanMaximalCompactSp
open AutomorphicRepresentationsGL.Loc (Kf)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ rI)
open RankinSelbergTheory.A1 (isEmbedding_rI)
open RankinSelbergTheory.S1 (tcc tcs)
open ContinuousLinearMap (adjoint)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
theorem fix_vec (D : Dat π) (T : Tp K n) (ν : Measure (ArchimedeanGL₃ K n)) [ν.IsHaarMeasure] {x : D.E.E}
    (hx : IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) x) : ∃ a0 : ArchimedeanMatrixAlgebra₂ K n → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a0 ∧
      (HasCompactSupport fun g : ArchimedeanGL₃ K n => a0 (rI g)) ∧
      ∫ g : ArchimedeanGL₃ K n, a0 (rI g) • D.E.ρ (g, 1) x ∂ν = x := by
  obtain ⟨E, ip, -, P⟩ := D.pk (flI T)
  have k2 : ∀ b ∈ Kf K (Fin n), MonoidHom.inr (ArchimedeanGL₃ K n) _ b ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun b hb => mem_KA'.2 ⟨one_mem _, hb⟩
  have k1 : ∀ b ∈ ArchimedeanMaximalCompactGL K n, MonoidHom.inl _ (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) b ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun b hb => mem_KA'.2 ⟨hb, one_mem _⟩
  obtain ⟨J, Jo, -, hJ⟩ := T.1 _ (inter_mem (D.sm (flI T) (T.2.mem_nhds (one_mem _)) k2 hx) (T.2.mem_nhds (one_mem _)))
  obtain ⟨m, e, -, -, -, h⟩ := P.basis J Jo
  have hu : ∀ b, E.IsKFiniteVector (ArchimedeanMaximalCompactGL K n) (adjoint (e b).1 x) := fun b => hx.map (π' := ur E)
    (adjoint (e b).1).toLinearMap fun k hk => ⟨_, k1 k hk, (adj_tw _ _ _ ((e b).2.1 k) _).symm⟩
  obtain ⟨α, a0, c0, e0, cs, -, -, fx⟩ := TestFunctions₂.archimedean_fixed_by_testFunction (K := K) (n := n) ν inferInstance E (Fin m) _ hu univ univ_mem
  obtain rfl : α = _ := funext e0
  refine ⟨a0, c0, cs, ?_⟩
  have ic : ∀ b, Integrable (fun g : ArchimedeanGL₃ K n => a0 (rI g) • E.ρ g (adjoint (e b).1 x)) ν := fun b =>
    ((c0.continuous.comp isEmbedding_rI.continuous).smul (E.cont _)).integrable_of_hasCompactSupport cs.smul_right
  have key : ∀ g : ArchimedeanGL₃ K n, a0 (rI g) • D.E.ρ (g, 1) x = ∑ b, (e b).1 (a0 (rI g) • E.ρ g (adjoint (e b).1 x)) := fun g => by
    conv_lhs => rw [← h x fun k hk => (hJ hk).1]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul]
    exact congrArg _ ((e b).2.1 g _).symm
  simp only [key]
  rw [integral_finsetSum _ fun b _ => ((e b).1.integrable_comp (ic b))]
  conv_rhs => rw [← h x fun k hk => (hJ hk).1]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ContinuousLinearMap.integral_comp_comm _ (ic b), fx b]
theorem fin_conv (D : Dat π) (T : Tp K n) (ν : Measure (ArchimedeanGL₃ K n)) [ν.IsHaarMeasure] (φ : π.1) (hφ : φ.1 ∈ π.fin) :
    ∃ a, (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a ∧ φ.1 = fun g => ∫ x, a (rI x) * φ.1 (g * (x, 1)) ∂ν := by
  obtain ⟨a0, c0, cs, fx⟩ := fix_vec D T ν ((D.fin_iff φ).1 hφ)
  obtain ⟨a, ta, ha⟩ := twist (K := K) (n := n) (-(D.s / (n * dK K))) c0 cs
  have hh : ∀ x : ArchimedeanGL₃ K n, a (rI x) * Complex.exp (D.s * AutomorphicRepresentationsGL.tG ((x, 1) : GA K (Fin n))) = a0 (rI x) := fun x => by
    rw [ha, tG_mk_one_eq_Lg_rI_div, mul_assoc, ← Complex.exp_add]
    push_cast
    have : -(D.s / (n * dK K)) * (ArchimedeanLogAbsDet (rI x) : ℂ) + D.s * ((ArchimedeanLogAbsDet (rI x) : ℂ) / (n * dK K)) = 0 := by ring
    rw [this]; simp
  let S := tsupport fun x : ArchimedeanGL₃ K n => a (rI x)
  have hS : IsCompact S := tcs ta
  have := isCompact_iff_compactSpace.1 hS
  let ν' := Measure.comap (Subtype.val : S → ArchimedeanGL₃ K n) ν
  have : IsFiniteMeasure ν' := ⟨by
    rw [comap_subtype_coe_apply hS.measurableSet, image_univ, Subtype.range_coe]
    exact hS.measure_lt_top⟩
  obtain ⟨ψ, e, i⟩ := D.conv S ν' (fun x => (x.1, 1)) (by fun_prop) (fun x => a (rI x.1))
    ((tcc ta).comp continuous_subtype_val) φ
  have e2 : ψ.1 = fun g => ∫ x, a (rI x) * φ.1 (g * (x, 1)) ∂ν := by
    rw [e]
    funext g
    rw [integral_subtype_comap hS.measurableSet (fun x => a (rI x) * φ.1 (g * (x, 1)))]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have : a (rI x) = 0 := image_eq_zero_of_notMem_tsupport (f := fun x : ArchimedeanGL₃ K n => a (rI x)) hx
      rw [this, zero_mul]
  have e3 : D.i ψ = D.i φ := by
    rw [i, integral_subtype_comap hS.measurableSet (fun x => (a (rI x) * Complex.exp (D.s * AutomorphicRepresentationsGL.tG ((x, 1) : GA K (Fin n)))) •
      D.E.ρ ((x, 1) : GA K (Fin n)) (D.i φ))]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have : a (rI x) = 0 := image_eq_zero_of_notMem_tsupport (f := fun x : ArchimedeanGL₃ K n => a (rI x)) hx
      rw [this, zero_mul, zero_smul]]
    simp only [hh]
    exact fx
  exact ⟨a, ta, (congrArg Subtype.val (D.inj e3)).symm.trans e2⟩
end AutomorphicRepComparison.TestFunctions₂
namespace AutomorphicRepComparison
open RankinSelbergTheory.S1 in
theorem u2 : U2 := fun K _ _ n hn π hu ψ hψ => by
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  have T : LocalHarmonicAnalysis.NumberFieldFlath.Tp K n := LocalHarmonicAnalysis.NumberFieldFlath.tp
  let φ : π.1 := ⟨ψ, hψ.1⟩
  obtain ⟨U, hU, hf⟩ := GT.Bd.lev D T (φ := φ) hψ
  let ν : MeasureTheory.Measure (RankinSelbergTheory.ArchimedeanGL₃ K n) := MeasureTheory.Measure.haar
  obtain ⟨a, ta, e⟩ := TestFunctions₂.fin_conv D T ν φ hψ
  have := scOf K n π hn hu ν inferInstance ψ hψ.1 U hU hf a ta
  have e' : ψ = _ := e
  rwa [← e'] at this
end AutomorphicRepComparison
end
end
