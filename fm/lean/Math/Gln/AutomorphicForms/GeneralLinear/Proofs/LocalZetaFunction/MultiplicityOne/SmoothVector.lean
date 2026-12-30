import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.MultiplicityOne.InnerProductLevel
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.MultiplicityOneSmoothVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.ClassIntegralFunctional GeneralLinearForms.Proofs₂.InnerProductTranslation GeneralLinearForms.Proofs₂.TranslateLevel

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → AdelicAnalysis.St_dif → AdelicAnalysis.CharacterWeakApproximation → MirabolicExpansion.CoefficientFourierRelation → MirabolicExpansion.St_base → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.LevelEigenspaceClosed → SmoothVectors₃.St_smooth → TwistsAndSmoothing.SmoothingByConvolution → ReductionTheory.St_sl → ConverseTheoremPreliminaries.SliceMeasureIntegration → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassInnerProductProperties → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → LocalZetaFunction.LevelIffLocalLevel → SymmetricFunctions.St_cos → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_vol → TwistsAndConjugates.UniformiserAndDetCompatibility → SymmetricFunctions.LocalIwasawaDecomposition₃ → MirabolicExpansion.CoefficientSatakeParameters → MirabolicExpansion.St_fac → LocalZetaFunction.OrthogonalFormsNormalisation := by
  intro hb hc havg hpsi _ hchar cusp hmat co1 co2 dif wa _ base hrt hsp _ _ _ hslz clX ipT _ _ _ _ _ _ hmodv hlevj cos om vol hpl hiwa co5 fac
    k _ _ _ _ v f φ ψ Mv hφ hψ hMv Lvφ Lvψ ⟨yφ, yφ1, yφ2⟩ ⟨yψ, yψ1, yψ2⟩ horth
  have Bs := hb k
  have C := hc k f.n
  have R := hrt k f.n
  have A1 := co1 k f.n 1
  have fin := (hslz k f.n f.pos).1
  obtain ⟨D, hD⟩ := dif k
  obtain ⟨cfφ, sφ, Mφ, hMφ, Lφ⟩ := id hφ
  obtain ⟨cfψ, sψ, Mψ, hMψ, Lψ⟩ := id hψ
  have good : ∀ᶠ v in cofinite, (∃ a, Sat v f.φ a ∧ Sat v φ a) ∧ (∃ a, Sat v f.φ a ∧ Sat v ψ a) ∧ ‖pv v Mφ.val‖ = 1 ∧ ‖pv v Mψ.val‖ = 1 ∧ ‖pv v D.val‖ = 1 := by
    filter_upwards [sφ, sψ, unit_ae Bs Mφ, unit_ae Bs Mψ, unit_ae Bs D] with v h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have exists_finite_extension_eigenvalues_mem : {v : Pl k | ¬ ((∃ a, Sat v f.φ a ∧ Sat v φ a) ∧ (∃ a, Sat v f.φ a ∧ Sat v ψ a) ∧ ‖pv v Mφ.val‖ = 1 ∧ ‖pv v Mψ.val‖ = 1 ∧ ‖pv v D.val‖ = 1)}.Finite := good
  obtain ⟨S₀, hS₀⟩ : ∃ S : Finset (Pl k), S = exists_finite_extension_eigenvalues_mem.toFinset.erase v := ⟨_, rfl⟩
  have hvS : v ∉ S₀ := by rw [hS₀]; exact Finset.notMem_erase v _
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl k), S = insert v S₀ := ⟨_, rfl⟩
  have hvP : v ∈ S := by rw [hS]; exact Finset.mem_insert_self _ _
  have off : ∀ v ∉ S, (∃ a, Sat v f.φ a ∧ Sat v φ a) ∧ (∃ a, Sat v f.φ a ∧ Sat v ψ a) ∧ ‖pv v Mφ.val‖ = 1 ∧ ‖pv v Mψ.val‖ = 1 ∧ ‖pv v D.val‖ = 1 := fun u hu => by
    by_contra h
    apply hu
    rw [hS, hS₀, Finset.mem_insert, Finset.mem_erase]
    by_cases e : u = v
    · exact Or.inl e
    · exact Or.inr ⟨e, exists_finite_extension_eigenvalues_mem.mem_toFinset.2 h⟩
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
  obtain ⟨⟨t', hlast, hBase⟩, -⟩ := base k f.n 1 D (S : Set (Pl k)) one_ne_zero hD
  have B1 : Base 1 D (S : Set (Pl k)) t' := hBase _ subset_rfl fun u h1 h2 => absurd h1 h2
  obtain ⟨gφ, aφ, vφ, nφ⟩ := exists_fourierCoefficient_diagonal_mul_ne_zero hpl hiwa hb hc hpsi hmat co1 co2 co5 fac f.n 1 D (S : Set (Pl k)) hD η A t' φb Inφ (fun u hu => prA u (cS hu)) B1 yφ (by rw [hφb]; exact yφ2)
  obtain ⟨gψ, aψ, vψ, nψ⟩ := exists_fourierCoefficient_diagonal_mul_ne_zero hpl hiwa hb hc hpsi hmat co1 co2 co5 fac f.n 1 D (S : Set (Pl k)) hD η A t' ψb Inψ (fun u hu => prA u (cS hu)) B1 yψ (by rw [hψb]; exact yψ2)
  have gφ1 : gv v gφ = 1 := (vφ v (Finset.mem_coe.2 hvP)).trans yφ1
  have gψ1 : gv v gψ = 1 := (vψ v (Finset.mem_coe.2 hvP)).trans yψ1
  have sp2 := fun w => ((hsp k f.n η (S : Set (Pl k)) Set.univ A 1 fun u hu => (hA u (cS hu)).1.1).2 w).1
  have In0 : In η S A (RightTranslationOperator₂ gφ φb) := sp2 φb gφ aφ Inφ
  have In1 : In η S A (RightTranslationOperator₂ gψ ψb) := sp2 ψb gψ aψ Inψ
  have cφ : ⇑(RightTranslationOperator₂ gφ φb) = fun x => φ (x * gφ) := funext fun x => by rw [R.app, hφb]
  have cψ : ⇑(RightTranslationOperator₂ gψ ψb) = fun x => ψ (x * gψ) := funext fun x => by rw [R.app, hψb]
  have W0 : co 1 0 (RightTranslationOperator₂ gφ φb) (dg t') ≠ 0 := by
    rw [cφ, A1.rt, ← hφb]; exact nφ
  have W1 : co 1 0 (RightTranslationOperator₂ gψ ψb) (dg t') ≠ 0 := by
    rw [cψ, A1.rt, ← hψb]; exact nψ
  have mdψ : IsModulus₂ S Mψ := ⟨hMψ.1, hMψ.2.1, fun u hu => (off u (cS hu)).2.2.2.1⟩
  obtain ⟨M₂, hM₂, L₂⟩ := exists_level_translate₂ C mdψ aψ
  have Lψ₁ : Lev Set.univ M₂ (RightTranslationOperator₂ gψ ψb) := by
    rw [cψ]; exact L₂ ψ Lψ
  obtain ⟨Good, hGood⟩ : ∃ Good : Set (GL (Fin f.n) (v.adicCompletion k) × ℂ), Good = {p | ∀ z, gv v z = 1 → co 1 0 φ (z * finitePlaceEmbedding v p.1) = p.2 * co 1 0 φ z} := ⟨_, rfl⟩
  have or0 : ∀ x, gv v x = 1 → ∫ g, φ (g * x) * (star (RightTranslationOperator₂ gψ ψb) : AdelicBoundedContinuous k f.n) g ∂mu0 k f.n = 0 := fun x hx => by
    have h1 := (ipT k f φ _ hφ (clX k f ψ gψ hψ)).2.1 x
    have h2 := (ipT k f φ ψ hφ hψ).2.1 (gψ⁻¹ * x)
    rw [← matrixCoefficient_eq_inner_translate, horth _ (by rw [map_mul, map_inv, gψ1, hx, inv_one, one_mul])] at h2
    have e : (fun g => ψ (g * (gψ⁻¹ * x)⁻¹)) = fun g => (fun g => ψ (g * gψ)) (g * x⁻¹) := by
      funext g; beta_reduce; congr 1; group
    rw [e, ← h1] at h2
    rw [h2]
    unfold ip
    refine integral_congr_ae (.of_forall fun g => ?_)
    show φ (g * x) * conj ((RightTranslationOperator₂ gψ ψb) g) = _
    rw [R.app, hψb]
  have PP0 : PP v (pv v Mv.val) (RightTranslationOperator₂ gψ ψb) Good φ := ⟨(hlevj k v f.n Mv φ).1 Lvφ, or0, fun p hp => by rw [hGood] at hp; exact hp⟩
  have PP1 : PP v (pv v Mv.val) (RightTranslationOperator₂ gψ ψb) Good (RightTranslationOperator₂ gφ φb) := by rw [cφ]; exact stable_rightTranslate_of_component_eq_one C A1 PP0 gφ gφ1
  obtain ⟨O, clO, memO⟩ := exO R A1 v (pv v Mv.val) (RightTranslationOperator₂ gψ ψb) Good
  have hMvP : IsModulus₂ (S : Set (Pl k)) Mv := ⟨hMv.1, hMv.2.1, fun u hu => hMv.2.2 u fun e => hu (by rw [Set.mem_singleton_iff.1 e]; exact Finset.mem_coe.2 hvP)⟩
  obtain ⟨M, φ₁, hM, In2, L1, Sm1, W2, O1⟩ := smoothV hc hpsi havg cos om vol co1 hsp k f.n 1 η S A (RightTranslationOperator₂ gφ φb) (dg t') In0 W0 O clO
    (fun y w hw => (memO _).2 (by
      have := stable_rightTranslate_of_component_eq_one C A1 ((memO w).1 hw) (jE y) ((C.jE y).2 v)
      have e : ⇑(RightTranslationOperator₂ (jE y) w) = fun x => w (x * jE y) := funext fun x => R.app _ _ _
      rw [e]; exact this)) v Mv hMvP
    (fun U mU hU _ => (memO _).2 (PP_cv_haar_restrict C hpsi havg co1 _ PP1 U mU hU))
  have PP2 := (memO φ₁).1 O1
  have hMM : IsModulus₂ ((insert v S₀ : Finset (Pl k)) : Set (Pl k)) (M * M₂) := by rw [← hS]; exact levelModulus_mul hM hM₂
  obtain ⟨M₁, hM₁, hcut⟩ := exists_level_away_from_place (n := f.n) hmodv v S₀ (M * M₂) hMM
  have Ljψ : HasLevelAlong v (finitePlaceEmbedding v) (pv v Mv.val) (RightTranslationOperator₂ gψ ψb) := fun κ hκ x => by
    rw [R.app, R.app, hψb, mul_assoc, localEmbedding_commute_of_component_eq_one₂ C v κ gψ gψ1, ← mul_assoc]
    exact (hlevj k v f.n Mv ψ).1 Lvψ κ hκ _
  subst hS
  refine ⟨S₀, η, A, M₁, D, t', φ₁, RightTranslationOperator₂ gψ ψb, hvS, e1, hM₁, hD, B1, hlast, In2, In1, hcut _ (lev_mul hM₂.2.1 L1).1, hcut _ (lev_mul hM.2.1 Lψ₁).2,
    (hlevj k v f.n Mv φ₁).2 PP2.lj, (hlevj k v f.n Mv _).2 Ljψ, Sm1, W2, W1, prA, ⟨⟨f.n, f.pos, φ, cfφ⟩, fun u hu => (hA u hu).1⟩, fun x hx => ?_, fun x cx H z hz => ⟨?_, fun x' cx' H' z' hz' => ?_⟩⟩
  · rw [matrixCoefficient_eq_inner_translate]
    have := PP2.og x hx
    unfold ip
    exact this
  · exact PP2.id (x, cx) (by rw [hGood]; exact H) z hz
  · rw [cψ, A1.rt, A1.rt, mul_assoc, localEmbedding_commute_of_component_eq_one₂ C v x' gψ gψ1, ← mul_assoc]
    exact H' (z' * gψ) (by rw [map_mul, hz', gψ1, one_mul])

end GeneralLinearForms.Proofs₂.MultiplicityOneSmoothVector
