import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.SmoothApproximation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.IntegralFunctional
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.InnerProductTranslation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.ClosureUnderTranslation
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SatakeParameters.Uniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.TranslateLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.ClassIntegralFunctional GeneralLinearForms.Proofs₂.InnerProductTranslation

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem unit_ae (Bs : AdeleComponentProperties k) (M : (Ad k)ˣ) : ∀ᶠ v in cofinite, ‖pv v M.val‖ = 1 := by
  filter_upwards [Bs.ae M.val, Bs.ae M⁻¹.val] with v h1 h2
  have e : pv v M.val * pv v M⁻¹.val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have := congrArg norm e
  rw [norm_mul, norm_one] at this
  nlinarith [norm_nonneg (pv v M.val), norm_nonneg (pv v M⁻¹.val)]

theorem exists_level_translate₂ (C : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {M₀ : (Ad k)ˣ} (hM₀ : IsModulus₂ S M₀) {x : G k n} (hx : IsTrivialOff S x) : ∃ M, IsModulus₂ S M ∧ ∀ F : G k n → ℂ, Lev Set.univ M₀ F → Lev Set.univ M fun g => F (g * x) := by
  have hN := C.opn 1 M₀ one_pos
  have c : Continuous fun κ : G k n => x⁻¹ * κ * x := (continuous_const.mul continuous_id).mul continuous_const
  have hU : {κ : G k n | x⁻¹ * κ * x ∈ {z : G k n | Near Set.univ 1 M₀ z}} ∈ 𝓝 (1 : G k n) := c.continuousAt.preimage_mem_nhds (by simpa using hN)
  obtain ⟨ε₁, M, hε, hM, h⟩ := C.nhd _ hU S
  refine ⟨M, hM, fun F hF κ g hκ => ?_⟩
  obtain ⟨κS, k1, k2⟩ := C.ex 1 (fun v => if v ∈ S then gv v κ else 1) (.of_forall fun v => by
    split_ifs; exacts [(hκ.2.2 v).1, one_mem _])
  have nS : Near S ε₁ M κS := ⟨by rw [k1]; simpa using hε.le, fun v hv => by rw [k2, if_neg (fun e => hv (Finset.mem_coe.2 e))], fun v => by
    rw [k2]; split_ifs
    · exact hκ.2.2 v
    · exact ⟨one_mem _, fun a b => by simp⟩⟩
  have m : Near Set.univ 1 M₀ (x⁻¹ * κS * x) := h κS nS
  have z : Near Set.univ 0 M₀ (x⁻¹ * κ * x) := by
    refine ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
    · rw [map_mul, map_mul, infinitePart_eq_one_of_near_zero hκ, mul_one, map_inv, inv_mul_cancel]; simp
    · by_cases hv : v ∈ S
      · have := m.2.2 v
        rw [map_mul, map_mul, k2, if_pos hv] at this
        rw [map_mul, map_mul]; exact this
      · have hv' : v ∉ (S : Set (Pl k)) := fun e => hv (Finset.mem_coe.1 e)
        rw [map_mul, map_mul, map_inv, hx v hv', inv_one, one_mul, mul_one, hM₀.2.2 v hv', ← hM.2.2 v hv']
        exact hκ.2.2 v
  have := hF _ (g * x) z
  beta_reduce
  rw [← this]
  congr 1
  group

theorem lev_mul {M M' : (Ad k)ˣ} (hM' : IsIntegralAdele₂ M'.val) {F : G k n → ℂ} (h : Lev Set.univ M F) : Lev Set.univ (M * M') F ∧ Lev Set.univ (M' * M) F := by
  have le : ∀ v, ‖pv v (M * M').val‖ ≤ ‖pv v M.val‖ := fun v => by
    rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hM' v)
  have a : Lev Set.univ (M * M') F := fun y g hy => h y g ⟨hy.1, hy.2.1, fun v => ⟨(hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans (le v)⟩⟩
  exact ⟨a, by rw [mul_comm]; exact a⟩

theorem levelModulus_mul {S : Set (Pl k)} {M M' : (Ad k)ˣ} (h : IsModulus₂ S M) (h' : IsModulus₂ S M') : IsModulus₂ S (M * M') :=
  ⟨by rw [Units.val_mul, map_mul, h.1, h'.1, one_mul], fun v => by
    rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_one₀ (h.2.1 v) (norm_nonneg _) (h'.2.1 v), fun v hv => by
    rw [Units.val_mul, map_mul, norm_mul, h.2.2 v hv, h'.2.2 v hv, one_mul]⟩

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → NumberFieldPlaces.St_q1 → AdelicAnalysis.St_dif → AdelicAnalysis.CharacterWeakApproximation → SymmetricFunctions.St_cos → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_vol →
    MirabolicExpansion.CoefficientFourierRelation → MirabolicExpansion.St_base → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.LevelEigenspaceClosed → ConverseTheoremPreliminaries.SliceMeasureIntegration → ClassRightTranslate → ClassInnerProductProperties → OrthogonalTranslatesConsequence := by
  intro hb hc havg hpsi _ hchar cusp _ co1 _ hq1 dif wa cos om vol _ base hrt hsp hslz clX ipT k _ _ _ _ f φ ψ hφ hψ horth
  have Bs := hb k
  have C := hc k f.n
  have R := hrt k f.n
  have A1 := co1 k f.n 1
  have inf : Infinite (Pl k) := (hq1 k).2.1
  have fin := (hslz k f.n f.pos).1
  obtain ⟨D, hD⟩ := dif k
  obtain ⟨cfφ, sφ, Mφ, hMφ, Lφ⟩ := id hφ
  obtain ⟨cfψ, sψ, Mψ, hMψ, Lψ⟩ := id hψ
  have good : ∀ᶠ v in cofinite, (∃ a, Sat v f.φ a ∧ Sat v φ a) ∧ (∃ a, Sat v f.φ a ∧ Sat v ψ a) ∧ ‖pv v Mφ.val‖ = 1 ∧ ‖pv v Mψ.val‖ = 1 ∧ ‖pv v D.val‖ = 1 := by
    filter_upwards [sφ, sψ, unit_ae Bs Mφ, unit_ae Bs Mψ, unit_ae Bs D] with v h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have exists_finite_extension_eigenvalues_mem : {v : Pl k | ¬ ((∃ a, Sat v f.φ a ∧ Sat v φ a) ∧ (∃ a, Sat v f.φ a ∧ Sat v ψ a) ∧ ‖pv v Mφ.val‖ = 1 ∧ ‖pv v Mψ.val‖ = 1 ∧ ‖pv v D.val‖ = 1)}.Finite := good
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl k), S = exists_finite_extension_eigenvalues_mem.toFinset := ⟨_, rfl⟩
  have off : ∀ v ∉ S, (∃ a, Sat v f.φ a ∧ Sat v φ a) ∧ (∃ a, Sat v f.φ a ∧ Sat v ψ a) ∧ ‖pv v Mφ.val‖ = 1 ∧ ‖pv v Mψ.val‖ = 1 ∧ ‖pv v D.val‖ = 1 := fun v hv => by
    by_contra h; exact hv (by rw [hS]; exact exists_finite_extension_eigenvalues_mem.mem_toFinset.2 h)
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset S
  have cS : ∀ {u : Pl k}, u ∉ (S : Set (Pl k)) → u ∉ S := fun h e => h (Finset.mem_coe.2 e)
  obtain ⟨A, hA⟩ : ∃ A : Sys k, ∀ u ∉ S, Sat u φ (A u) ∧ Sat u ψ (A u) := by
    refine ⟨fun u => if h : u ∉ S then (off u h).1.choose else 0, fun u hu => ?_⟩
    simp only [dif_pos hu]
    obtain ⟨a1, a2⟩ := (off u hu).1.choose_spec
    obtain ⟨b, b1, b2⟩ := (off u hu).2.1
    rw [GeneralLinearForms.GodementJacquet.SatakeParameterUniqueness.sat_uniq f u a1 b1] at a2 ⊢
    exact ⟨a2, b2⟩
  obtain ⟨η, e1, e2, e3⟩ := (hchar k).1 ⟨f.n, f.pos, φ, cfφ⟩
  obtain ⟨η₂, d1, d2, d3⟩ := (hchar k).1 ⟨f.n, f.pos, ψ, cfψ⟩
  have ηe : η₂ = η := char_eq wa d1 e1 (by
    have : ∀ᶠ u in cofinite, u ∉ S := S.finite_toSet.compl_mem_cofinite
    filter_upwards [this] with u hu
    exact ⟨(A u).prod, (e3 u _ (hA u hu).1).2, (d3 u _ (hA u hu).2).1, (e3 u _ (hA u hu).1).1⟩)
  rw [ηe] at d2
  have prA : ∀ u ∉ S, (A u).prod ≠ 0 := fun u hu e => by
    have := (e3 u _ (hA u hu).1).2
    rw [e, norm_zero] at this; exact zero_ne_one this
  obtain ⟨φb, hφb⟩ := exists_boundedContinuous_of_class hφ
  obtain ⟨ψb, hψb⟩ := exists_boundedContinuous_of_class hψ
  have Inφ : In η S A φb := by rw [hφb]; exact ⟨(cusp k f.n _).1 cfφ, e2, fun u hu => (hA u (cS hu)).1⟩
  have Inψ : In η S A ψb := by rw [hψb]; exact ⟨(cusp k f.n _).1 cfψ, d2, fun u hu => (hA u (cS hu)).2⟩
  obtain ⟨⟨t', hlast, hBase⟩, hne⟩ := base k f.n 1 D (S : Set (Pl k)) one_ne_zero hD
  have B1 : Base 1 D (S : Set (Pl k)) t' := hBase _ subset_rfl fun u h1 h2 => absurd h1 h2
  have B2 : Base 1 D ((insert v S : Finset (Pl k)) : Set (Pl k)) t' := hBase _ (fun u hu => Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hu))) fun u h1 h2 => by
    have : u = v := (Finset.mem_insert.1 (Finset.mem_coe.1 h1)).resolve_right (cS h2)
    rw [this, (off v hv).2.2.2.2, map_one, map_one, norm_one]
  obtain ⟨gφ, aφ, nφ⟩ := hne η A t' φb Inφ (fun u hu => prA u (cS hu)) (fun e => cfφ.ne (by rw [← hφb, e]; rfl)) B1
  obtain ⟨gψ, aψ, nψ⟩ := hne η A t' ψb Inψ (fun u hu => prA u (cS hu)) (fun e => cfψ.ne (by rw [← hψb, e]; rfl)) B1
  have sp2 := fun w => ((hsp k f.n η (S : Set (Pl k)) Set.univ A 1 fun u hu => (hA u (cS hu)).1.1).2 w).1
  have In0 : In η S A (RightTranslationOperator₂ gφ φb) := sp2 φb gφ aφ Inφ
  have In1 : In η S A (RightTranslationOperator₂ gψ ψb) := sp2 ψb gψ aψ Inψ
  have W0 : co 1 0 (RightTranslationOperator₂ gφ φb) (dg t') ≠ 0 := by
    have : ⇑(RightTranslationOperator₂ gφ φb) = fun x => φb (x * gφ) := funext fun x => R.app _ _ _
    rw [this, A1.rt]; exact nφ
  have W1 : co 1 0 (RightTranslationOperator₂ gψ ψb) (dg t') ≠ 0 := by
    have : ⇑(RightTranslationOperator₂ gψ ψb) = fun x => ψb (x * gψ) := funext fun x => R.app _ _ _
    rw [this, A1.rt]; exact nψ
  have mdψ : IsModulus₂ S Mψ := ⟨hMψ.1, hMψ.2.1, fun u hu => (off u (cS hu)).2.2.2.1⟩
  obtain ⟨M₂, hM₂, L₂⟩ := exists_level_translate₂ C mdψ aψ
  have Lψ₁ : Lev Set.univ M₂ (RightTranslationOperator₂ gψ ψb) := by
    have : ⇑(RightTranslationOperator₂ gψ ψb) = fun x => ψ (x * gψ) := funext fun x => by rw [R.app, hψb]
    rw [this]; exact L₂ ψ Lψ
  have or0 : ∀ x, ∫ g, (RightTranslationOperator₂ gφ φb) (g * x) * (star (RightTranslationOperator₂ gψ ψb) : AdelicBoundedContinuous k f.n) g ∂mu0 k f.n = 0 := fun x => by
    have h1 := (ipT k f φ _ hφ (clX k f ψ gψ hψ)).2.1 (x * gφ)
    have h2 := (ipT k f φ ψ hφ hψ).2.1 (gψ⁻¹ * (x * gφ))
    rw [horth] at h2
    have e : (fun g => ψ (g * (gψ⁻¹ * (x * gφ))⁻¹)) = fun g => (fun g => ψ (g * gψ)) (g * (x * gφ)⁻¹) := by
      funext g; beta_reduce; congr 1; group
    rw [e, ← h1] at h2
    rw [h2]
    unfold ip
    refine integral_congr_ae (.of_forall fun g => ?_)
    show (RightTranslationOperator₂ gφ φb) (g * x) * conj ((RightTranslationOperator₂ gψ ψb) g) = _
    rw [R.app, R.app, hφb, hψb, mul_assoc]
  obtain ⟨O, hO⟩ : ∃ O : Submodule ℂ (AdelicBoundedContinuous k f.n), O = ⨅ x, LinearMap.ker (ell (mu0 k f.n) (star (RightTranslationOperator₂ gψ ψb)) x).toLinearMap := ⟨_, rfl⟩
  have memO : ∀ w, w ∈ O ↔ ∀ x, ∫ g, w (g * x) * (star (RightTranslationOperator₂ gψ ψb) : AdelicBoundedContinuous k f.n) g ∂mu0 k f.n = 0 := fun w => by
    rw [hO, Submodule.mem_iInf]
    refine forall_congr' fun x => ?_
    rw [LinearMap.mem_ker, ← ell_apply R]; rfl
  obtain ⟨M, φ₁, hM, In2, L1, Sm1, W2, O1⟩ := smoothO hc hpsi havg cos om vol co1 hsp k f.n 1 η S A (RightTranslationOperator₂ gφ φb) (dg t') In0 W0 O
    (by rw [hO, Submodule.coe_iInf]; exact isClosed_iInter fun x => (ell (mu0 k f.n) (star (RightTranslationOperator₂ gψ ψb)) x).isClosed_ker)
    (fun y w hw => (memO _).2 fun x => by
      have := (memO w).1 hw (x * jE y)
      simpa [R.app, mul_assoc] using this)
    (fun U mU _ => (memO _).2 fun x => by
      have sw := integral_integral_swap (μ := mu0 k f.n) (ν := Measure.haar.restrict U) (f := fun g y => (RightTranslationOperator₂ gφ φb) (g * x * y) * (star (RightTranslationOperator₂ gψ ψb) : AdelicBoundedContinuous k f.n) g)
        (Integrable.of_bound (((RightTranslationOperator₂ gφ φb).continuous.comp ((continuous_fst.mul continuous_const).mul continuous_snd)).mul ((star (RightTranslationOperator₂ gψ ψb) : AdelicBoundedContinuous k f.n).continuous.comp continuous_fst)).aestronglyMeasurable
          (‖RightTranslationOperator₂ gφ φb‖ * ‖(star (RightTranslationOperator₂ gψ ψb) : AdelicBoundedContinuous k f.n)‖) (.of_forall fun p => by
            rw [Function.uncurry, norm_mul]
            exact mul_le_mul ((RightTranslationOperator₂ gφ φb).norm_coe_le_norm _) ((star (RightTranslationOperator₂ gψ ψb) : AdelicBoundedContinuous k f.n).norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)))
      have e1 : ∀ g, (GeneralLinearForms.Proofs₂.SmoothVectorSmoothing.cv (Measure.haar.restrict U) (RightTranslationOperator₂ gφ φb)) (g * x) * (star (RightTranslationOperator₂ gψ ψb) : AdelicBoundedContinuous k f.n) g = ∫ y, (RightTranslationOperator₂ gφ φb) (g * x * y) * (star (RightTranslationOperator₂ gψ ψb) : AdelicBoundedContinuous k f.n) g ∂(Measure.haar.restrict U) := fun g => by
        rw [integral_mul_const]; rfl
      simp only [e1]
      rw [sw]
      have e2 : ∀ y, ∫ g, (RightTranslationOperator₂ gφ φb) (g * x * y) * (star (RightTranslationOperator₂ gψ ψb) : AdelicBoundedContinuous k f.n) g ∂mu0 k f.n = 0 := fun y => by
        have := or0 (x * y)
        simpa only [mul_assoc] using this
      simp only [e2, integral_zero])
  refine ⟨S, v, η, A, M * M₂, D, t', φ₁, RightTranslationOperator₂ gψ ψb, hv, e1, levelModulus_mul hM hM₂, hD, (off v hv).2.2.2.2, B1, B2, hlast, In2, In1, (lev_mul hM₂.2.1 L1).1, (lev_mul hM.2.1 Lψ₁).2, Sm1, W2, W1, prA,
    ⟨⟨f.n, f.pos, φ, cfφ⟩, fun u hu => (hA u hu).1⟩, fun x => ?_⟩
  have := (memO φ₁).1 O1 x
  unfold ip
  exact this

end GeneralLinearForms.Proofs₂.TranslateLevel
