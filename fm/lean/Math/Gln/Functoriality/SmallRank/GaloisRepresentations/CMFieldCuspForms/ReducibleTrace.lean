import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.IsotypicRepresentations.PureVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.ThreeTermRecurrence
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.ChebotarevElement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.SubgroupsNormalizedBySL2
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.LocalNorms
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.NumberFields.CMFields.CMChainDegree
section
open Matrix
noncomputable section
namespace LocallySymmetricDeRham.HeckeIwahoriComparison.ReducibleFromTrace
variable {k : Type} [Field k] {Γ : Type} [Group Γ]

theorem mul_eq_zero_of_sq_zero_of_trace_mul_zero {p q r a b c : k} (hp : p ^ 2 + q * r = 0) (ha : a ^ 2 + b * c = 0)
    (hS : 2 * p * a + q * c + r * b = 0) :
    a * p + b * r = 0 ∧ c * p - a * r = 0 ∧ a * q - b * p = 0 ∧ c * q + a * p = 0 := by
  refine ⟨pow_eq_zero_iff (two_ne_zero) |>.1 ?_, pow_eq_zero_iff (two_ne_zero) |>.1 ?_,
    pow_eq_zero_iff (two_ne_zero) |>.1 ?_, pow_eq_zero_iff (two_ne_zero) |>.1 ?_⟩
  · linear_combination p ^ 2 * ha - b * c * hp + b * r * hS
  · linear_combination c ^ 2 * hp + r ^ 2 * ha - c * r * hS
  · linear_combination q ^ 2 * ha + b ^ 2 * hp - b * q * hS
  · linear_combination p ^ 2 * ha - b * c * hp + c * q * hS

theorem core (R : Γ →* GL (Fin 2) k) (m : Γ →* kˣ)
    (ht : ∀ h, (R h).val.trace = (m h : k) + ((m h)⁻¹ : kˣ)) (hd : ∀ h, (R h).val.det = 1)
    (hI : ∀ V : Submodule k (Fin 2 → k), (∀ h, ∀ v ∈ V, (R h).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) : False := by
  have tr2 : ∀ n, m n = 1 → (R n).val 0 0 + (R n).val 1 1 = 2 := fun n e => by
    have := ht n
    rw [trace_fin_two, e] at this
    simpa [one_add_one_eq_two] using this
  have dt : ∀ n, (R n).val 0 0 * (R n).val 1 1 - (R n).val 0 1 * (R n).val 1 0 = 1 := fun n => by
    have := hd n
    rwa [det_fin_two] at this
  have sq : ∀ n, m n = 1 → ((R n).val 0 0 - 1) ^ 2 + (R n).val 0 1 * (R n).val 1 0 = 0 := fun n e => by
    linear_combination ((R n).val 0 0) * tr2 n e - dt n
  have cr : ∀ n n', m n = 1 → m n' = 1 → 2 * ((R n).val 0 0 - 1) * ((R n').val 0 0 - 1) + (R n).val 0 1 * (R n').val 1 0
      + (R n).val 1 0 * (R n').val 0 1 = 0 := fun n n' e e' => by
    have h := tr2 (n * n') (by rw [map_mul, e, e', one_mul])
    rw [map_mul, Units.val_mul, mul_apply, mul_apply] at h
    simp only [Fin.sum_univ_two] at h
    have t := tr2 n e
    have t' := tr2 n' e'
    have w : (R n).val 1 1 = 2 - (R n).val 0 0 := by linear_combination t
    have w' : (R n').val 1 1 = 2 - (R n').val 0 0 := by linear_combination t'
    rw [w, w'] at h
    linear_combination h
  let W : Submodule k (Fin 2 → k) :=
    { carrier := {v | ∀ n, m n = 1 → (R n).val *ᵥ v = v}
      add_mem' := fun {a b} ha hb n e => by rw [mulVec_add, ha n e, hb n e]
      zero_mem' := fun n _ => mulVec_zero _
      smul_mem' := fun c x hx n e => by rw [mulVec_smul, hx n e] }
  have stab : ∀ h, ∀ v ∈ W, (R h).val *ᵥ v ∈ W := fun h v hv n e => by
    have e1 : m (h⁻¹ * n * h) = 1 := by simp [e]
    have e2 := hv _ e1
    have e3 : (R h).val * (R (h⁻¹ * n * h)).val = (R n).val * (R h).val := by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
      congr 2
      group
    rw [mulVec_mulVec, ← e3, ← mulVec_mulVec, e2]
  have nb : W ≠ ⊥ := by
    by_cases c : ∀ n, m n = 1 → (R n).val = 1
    · intro e
      have : (Pi.single 0 1 : Fin 2 → k) ∈ W := fun n h => by rw [c n h, one_mulVec]
      rw [e, Submodule.mem_bot] at this
      exact one_ne_zero (congrFun this 0 |>.symm.trans (by simp) |>.symm)
    · simp only [not_forall] at c
      obtain ⟨n, e, ne⟩ := c
      have bz := fun n' e' => mul_eq_zero_of_sq_zero_of_trace_mul_zero (sq n e) (sq n' e') (cr n n' e e')
      have w' : ∀ n', m n' = 1 → (R n').val 1 1 = 2 - (R n').val 0 0 := fun n' e' => by
        linear_combination tr2 n' e'
      have v1 : ![(R n).val 0 0 - 1, (R n).val 1 0] ∈ W := fun n' e' => by
        obtain ⟨b1, b2, -, -⟩ := bz n' e'
        ext i
        fin_cases i
        · simp [mulVec, dotProduct, Fin.sum_univ_two]
          linear_combination b1
        · simp [mulVec, dotProduct, Fin.sum_univ_two]
          rw [w' n' e']
          linear_combination b2
      have v2 : ![(R n).val 0 1, -((R n).val 0 0 - 1)] ∈ W := fun n' e' => by
        obtain ⟨-, -, b3, b4⟩ := bz n' e'
        ext i
        fin_cases i
        · simp [mulVec, dotProduct, Fin.sum_univ_two]
          linear_combination b3
        · simp [mulVec, dotProduct, Fin.sum_univ_two]
          rw [w' n' e']
          linear_combination b4
      intro e0
      rw [e0, Submodule.mem_bot] at v1 v2
      have p0 : (R n).val 0 0 - 1 = 0 := congrFun v1 0
      have r0 : (R n).val 1 0 = 0 := congrFun v1 1
      have q0 : (R n).val 0 1 = 0 := congrFun v2 0
      have hw := w' n e
      apply ne
      ext i j
      fin_cases i <;> fin_cases j
      · simpa using sub_eq_zero.1 p0
      · simpa using q0
      · simpa using r0
      · have : (R n).val 0 0 = 1 := sub_eq_zero.1 p0
        simp only [Fin.mk_one, Fin.isValue, one_apply_eq]
        rw [hw, this]
        norm_num
  have top : W = ⊤ := (hI W stab).resolve_left nb
  have inj : ∀ {A B : Matrix (Fin 2) (Fin 2) k}, (∀ v, A *ᵥ v = B *ᵥ v) → A = B := fun {A B} h => by
    ext i j
    have := congrFun (h (Pi.single j 1)) i
    simpa using this
  have one : ∀ n, m n = 1 → R n = 1 := fun n e => Units.ext (inj fun v => by
    have : v ∈ W := top ▸ Submodule.mem_top
    rw [this n e, Units.val_one, one_mulVec])
  have comm : ∀ g h, R g * R h = R h * R g := fun g h => by
    have hn := one (g * h * g⁻¹ * h⁻¹) (by simp)
    have e : g * h = (g * h * g⁻¹ * h⁻¹) * (h * g) := by group
    rw [← map_mul, e, map_mul, hn, one_mul, map_mul]
  have scal : ∀ h v, (R h).val *ᵥ v = (m h : k) • v := fun h => by
    let V : Submodule k (Fin 2 → k) :=
      { carrier := {v | (R h).val *ᵥ v = (m h : k) • v}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [mulVec_add, ha, hb, smul_add]
        zero_mem' := by simp
        smul_mem' := fun c x hx => by
          simp only [Set.mem_ofPred_eq] at hx ⊢
          rw [mulVec_smul, hx, smul_comm] }
    have st : ∀ g, ∀ v ∈ V, (R g).val *ᵥ v ∈ V := fun g v hv => by
      have e := congrArg Units.val (comm h g)
      simp only [Units.val_mul] at e
      show (R h).val *ᵥ ((R g).val *ᵥ v) = (m h : k) • ((R g).val *ᵥ v)
      have hv' : (R h).val *ᵥ v = (m h : k) • v := hv
      rw [mulVec_mulVec, e, ← mulVec_mulVec, hv', mulVec_smul]
    have nz : V ≠ ⊥ := by
      have d0 : ((R h).val - (m h : k) • (1 : Matrix (Fin 2) (Fin 2) k)).det = 0 := by
        have u : (m h : k) * ((m h)⁻¹ : kˣ) = 1 := by simp
        have t := ht h
        rw [trace_fin_two] at t
        rw [det_fin_two]
        simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, ne_eq, zero_ne_one, one_ne_zero,
          not_false_eq_true, one_apply_ne, mul_zero, sub_zero]
        linear_combination dt h - (m h : k) * t - u
      obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 d0
      intro e
      have : v ∈ V := by
        show (R h).val *ᵥ v = (m h : k) • v
        rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv
        exact hv
      rw [e, Submodule.mem_bot] at this
      exact v0 this
    have tp : V = ⊤ := (hI V st).resolve_left nz
    exact fun v => (tp ▸ Submodule.mem_top : v ∈ V)
  let L : Submodule k (Fin 2 → k) :=
    { carrier := {v | v 1 = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
        rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply] at hx ⊢
        rw [hx, smul_zero] }
  have e0 : (Pi.single 0 1 : Fin 2 → k) ∈ L := by
    show (Pi.single 0 1 : Fin 2 → k) 1 = 0
    simp
  rcases hI L fun h v hv => by
      rw [scal]
      exact L.smul_mem _ hv with e | e
  · rw [e, Submodule.mem_bot] at e0
    have := congrFun e0 0
    simp at this
  · have : (Pi.single 1 1 : Fin 2 → k) ∈ L := e ▸ Submodule.mem_top
    have h1 : (Pi.single 1 1 : Fin 2 → k) 1 = 0 := this
    simp at h1

theorem core1 (R : Γ →* GL (Fin 2) k) (S : Γ →* GL (Fin 1) k)
    (ht : ∀ h, (R h).val.trace = (S h).val 0 0 + ((S h)⁻¹).val 0 0) (hd : ∀ h, (R h).val.det = 1)
    (hI : ∀ V : Submodule k (Fin 2 → k), (∀ h, ∀ v ∈ V, (R h).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) : False := by
  refine core R (Matrix.GeneralLinearGroup.det.comp S) (fun h => ?_) hd hI
  have e1 : ((Matrix.GeneralLinearGroup.det.comp S h : kˣ) : k) = (S h).val 0 0 := by
    show ((S h).val).det = _
    rw [Matrix.det_fin_one]
  have e2 : (((Matrix.GeneralLinearGroup.det.comp S h)⁻¹ : kˣ) : k) = ((S h)⁻¹).val 0 0 := by
    have : (Matrix.GeneralLinearGroup.det.comp S h)⁻¹ = Matrix.GeneralLinearGroup.det (S h)⁻¹ := by
      rw [map_inv]; rfl
    rw [this]
    show (((S h)⁻¹).val).det = _
    rw [Matrix.det_fin_one]
  rw [e1, e2]
  exact ht h
end LocallySymmetricDeRham.HeckeIwahoriComparison.ReducibleFromTrace
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace UntemperedClassToCuspForm
open LevelFixedVectors
theorem a2outP : A2outPOf := by
  rintro ⟨hIn, hDeRh, hPoincareLemmaSymmetricSpace, hRes, hAcy, hInjC, hEx, hCmp, hCuspsExistGLTwo, hLevelAveragingGLTwo, hTemperedL2EigenfunctionIsCuspidal, hEis2, hDegreeRangeGLTwo, hWt2, hArch2, hCore2, hD1, hD2, -, -, -, -⟩
    hE3 hPH E _ _ J hJ T _ _ a θ k x x0 hx hne
  obtain ⟨hEP, hStar, hCalc, hFlow, hSmoo, -, -, hHRepC, -⟩ := id hIn
  obtain ⟨groupStructure₂, lgf, ⟨u⟩⟩ := hEx E
  obtain ⟨h, hH, -, -, -, -, -, -, -⟩ := hHRepC hEP hCalc hSmoo _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty u.δ u.w u.d.g 1 u.M u.i u.I u.w1 u.glTwoSmoothness u.harm
  obtain ⟨hO, hCp, hle, hleK, ⟨π, hQ⟩, pr, hpr⟩ := hLevelAveragingGLTwo hCalc E u J hJ
  obtain ⟨cl, hC⟩ := hDeRh hCalc hPoincareLemmaSymmetricSpace hRes hAcy _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty u.lie.star u.Γ _ u.z (PGq E) (PGa E) T (rationalToAdelicPGL E) (projPGLTwo E) π
    (ArithmeticGroupCohomology.Level.triv ℂ (prodSubgroupPGL J)) a hQ k
  obtain ⟨η, hF, hB, hD, hd, rfl⟩ := hC.surj x
  have hp := hQ.ps
  obtain ⟨a', ha'⟩ := act_lift _ hp a
  have hE : ∀ t, IsExactForm₂ u.S u.Γ (levelWithCentre J) (heckeAction₂ (a'.op t) η - θ t • η) := fun t =>
    eig_exact hCalc u hC hF hB hD hd (a'.mem t) (ha' t) (θ t) (hx t)
  have hNE : ¬ IsExactForm₂ u.S u.Γ (levelWithCentre J) η := by
    rintro ⟨β, hβ, e⟩
    obtain ⟨p1, p2, p3, -, -, -, -, -⟩ := hpr β (form_mono u hle hβ)
    obtain ⟨-, -, -, -, -, -, p7, -⟩ := hpr η (form_mono u hle hF)
    exact x0 ((hC.ker η hF hB hD hd).2 ⟨pr β, p1, p2, by rw [p3, e, p7 hF hB]⟩)
  have sph : ∀ {v : Pl E} {t : T}, SphTwo a v t → heckeT v ∈ (levelWithCentre J).hecke ∧ heckeT v - a'.op t ∈ (levelWithCentre J).ideal := fun {v t} hs => by
    have e : heckeT v - a'.op t ∈ (levelWithCentre J).ideal := mem_of_phi _ hp (by
      rw [map_sub, phi_heckeT, ha']
      have := (ArithmeticGroupCohomology.Level.triv ℂ (prodSubgroupPGL J)).ideal.neg_mem hs.2
      rwa [neg_sub] at this)
    refine ⟨?_, e⟩
    have := add_mem (ideal_hecke e) (a'.mem t)
    rwa [sub_add_cancel] at this
  have mk : ∀ (n : ℕ) (χ : Fin n → AutomorphicRepresentationsGL.Hecke E), (∀ j, IsAlgebraicHeckeChar (χ j) ∧ ∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → UnrAt (χ j) v) →
      ∃ (vj : Fin n → Pl E) (b : T), (∀ j, J (vj j) = SymplecticTransfer.IntegralGLSubgroup (vj j) (Fin 2)) ∧
        (List.ofFn fun j => heckeT (vj j) - algebraMap ℂ (MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (eisEv (χ j) (vj j))).prod ∈ (levelWithCentre J).hecke ∧
        (List.ofFn fun j => heckeT (vj j) - algebraMap ℂ (MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (eisEv (χ j) (vj j))).prod - a'.op b ∈ (levelWithCentre J).ideal ∧
        θ b ≠ 0 := by
    intro n χ hχ
    have hj : ∀ j, ∃ v t, SphTwo a v t ∧ θ t ≠ eisEv (χ j) v := fun j => hne (χ j) (hχ j).1 (hχ j).2
    choose vj tj hsj hθj using hj
    let A : Fin n → MonoidAlgebra ℂ (GLTwoFiniteAdelic E) := fun j => heckeT (vj j) - algebraMap ℂ _ (eisEv (χ j) (vj j))
    let B : Fin n → T := fun j => tj j + algebraMap ℂ T (-eisEv (χ j) (vj j))
    have hAB : ∀ j, A j ∈ (levelWithCentre J).hecke ∧ A j - a'.op (B j) ∈ (levelWithCentre J).ideal := fun j => by
      obtain ⟨s1, s2⟩ := sph (hsj j)
      refine ⟨sub_mem s1 ((levelWithCentre J).hecke.algebraMap_mem _), ?_⟩
      have e : A j - a'.op (B j) = (heckeT (vj j) - a'.op (tj j)) - (a'.op (B j) - (a'.op (tj j) + a'.op (algebraMap ℂ T (-eisEv (χ j) (vj j))))) -
          (a'.op (algebraMap ℂ T (-eisEv (χ j) (vj j))) - algebraMap ℂ _ (-eisEv (χ j) (vj j))) := by
        simp only [A, map_neg]; abel
      rw [e]
      exact sub_mem (sub_mem s2 (a'.add _ _)) (a'.alg _)
    obtain ⟨τ1, τ2⟩ := act_prod a' A B hAB
    refine ⟨vj, (List.ofFn B).prod, fun j => (hsj j).1, τ1, τ2, theta_prod θ B fun j => ?_⟩
    simp only [B, map_add, AlgHom.commutes]
    exact sub_ne_zero.2 (hθj j)
  have hid : ∀ {c} , Form u.S u.Γ (levelWithCentre J) c → ∀ {p q : MonoidAlgebra ℂ (GLTwoFiniteAdelic E)}, p - q ∈ (levelWithCentre J).ideal → heckeAction₂ p c = heckeAction₂ q c := by
    intro c hc p q hpq
    obtain ⟨-, c2, -, -⟩ := hCalc _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty u.Γ (levelWithCentre J)
    obtain ⟨-, -, -, -, -, -, -, -, hid, -⟩ := c2 c hc
    have := hid _ hpq
    rwa [heckeAction_sub₂, sub_eq_zero] at this
  obtain ⟨C, hCu⟩ := hCuspsExistGLTwo hD1 hD2 E u
  obtain ⟨n, χ, hχ, hEis⟩ := hEis2 hCalc hFlow hAcy hRes E u C hCu J hJ
  obtain ⟨vj, b, hvj, τ1, τ2, sne⟩ := mk n χ hχ
  have hEx2 : IsExactForm₂ u.S u.Γ (levelWithCentre J) (heckeAction₂ (List.ofFn fun j => heckeT (vj j) - algebraMap ℂ (MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (eisEv (χ j) (vj j))).prod η - θ b • η) := by
    rw [hid hF τ2]; exact hE _
  obtain ⟨c, c', hc, hcb, hcd, hcc, hcC, hc', hc'd, hc'C, hc'c, hcc', hcev⟩ :=
    CuspidalClassReduction.red_holds hIn hPoincareLemmaSymmetricSpace hCmp hAcy hLevelAveragingGLTwo E u u.lie.star J hJ T a'.op θ _ (θ b) η k
      (fun x => ⟨a'.mem x, comm_act a' x _ τ2⟩) τ1 sne (hEis vj hvj) hF hB hD hd hNE hE hEx2
  obtain ⟨n', χ', hχ', hK⟩ := hE3 E u J hJ
  obtain ⟨vj', b', hvj', -, τ2', sne'⟩ := mk n' χ' hχ'
  have hK' : AnnihilatesConstantTerm u J (a'.op b') := fun f hf hfb hfp P => by
    have := hK vj' hvj' f hf hfb hfp P
    rwa [hid hf τ2'] at this
  obtain ⟨y, y0, yI, yD, yB, yE⟩ := hPH hIn hLevelAveragingGLTwo E u h hH J hJ T a'.op θ b' k c c' a'.mem sne' hK'
    hc hcb hcd hcc hcC hc' hc'd hc'C hc'c hcc' hcev
  have hr := hDegreeRangeGLTwo hEP hStar hCalc hHRepC E u h hH y k y0 yD yB
  obtain ⟨Z, hZ, N, hN, hNZ, e, ea, y', hy', y'0, ee, inj⟩ := ex_N u y0
  obtain ⟨Pi, hc⟩ := u.glTwoCompatibility.ex Z hZ
  have yI' : IsIsotypicVector (levelWithCentre J) u.M y' := fun g => by
    have := inherit hN.2.1 ea hy' ee inj (MonoidAlgebra.single g.1 1) ((levelWithCentre J).χ g : ℂ) (by simpa using yI g)
    simpa using this
  have hW := hWt2 E u h hH J hJ Z Pi y' hc y'0 (fun p => hNZ hy' p trivial) yI'
  refine ⟨hr, Pi, hW, fun w => ?_⟩
  obtain ⟨yw, a1, a2, a3⟩ := loc_vec u hN (hasLocalComponentMaps_of_irreducible₂ u hc hN hNZ) hy' y'0 yI' w
  refine ⟨yw, a1, a2, fun t z hz => a3 z (θ t) ?_⟩
  rw [← iso_congr yI' (x := a'.op t) (x' := MonoidAlgebra.mapDomain (inc w) z) (mem_of_phi _ hp (by rw [map_sub, ha', phi_inc]; exact hz))]
  exact inherit hN.2.1 ea hy' ee inj _ _ (yE t)
end UntemperedClassToCuspForm
end LocallySymmetricDeRham
end
end
section
open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
noncomputable section
namespace LocallySymmetricDeRham.HeckeIwahoriComparison

theorem exists_frobenius_chebotarev {F S : Fld} (fd : FiniteDimensional ℚ F) (fS : FiniteDimensional ℚ S) {g : G} (hg : g ∈ Gal F) (B : Finset ℕ) :
    ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ (∀ p ∈ B, p.Prime → (p : Zb) ∉ P) ∧ Dec P ≤ Gal F ∧ IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal S := by
  obtain ⟨L, fL, hL, nL⟩ := @exists_normal (F ⊔ S) (fd_sup fd fS)
  simp only [sup_le_iff] at hL
  obtain ⟨a1, a2⟩ := hL
  obtain ⟨w, hw, off, ine, φ, hφ, hgg⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ ⊥ L fL
    ⟨bot_le, fun x _ h hh => nL x h hh⟩ g (Gal_bot g) (B.filter Nat.Prime) (by simp)
  have cF := Gal_anti a1 hgg
  have φF : φ ∈ Gal F := by
    have e : φ = g * (φ⁻¹ * g)⁻¹ := by group
    rw [e]
    exact mul_mem hg (inv_mem cF)
  have IL : Ine w ≤ Gal L := fun x hx => ine ⟨hx, Gal_bot x⟩
  refine ⟨w, φ, hw, fun p hp pp => off p (by simp [hp, pp]), dec_le fd hw (IL.trans (Gal_anti a1)) hφ φF,
    (DworkFamily.M.MonodromyResidueSums.frob_down F w hw φ φF hφ).2, Gal_anti a2 hgg⟩

theorem cyclotomicChar_eq_one_of_mem_gal {l : ℕ} [Fact l.Prime] {h : G} (m : h ∈ Gal (cyc l)) : ModularityOverCMFields.eb l h = 1 :=
  (TotallyRealModularity.H.r.residue_cyclotomic_eq_zmodEmbedding h).trans (by rw [TotallyRealModularity.SLTwoPerfect.eb_eq_one_of_mem_Gal_cyc m, map_one])

theorem q_one {l : ℕ} [Fact l.Prime] {F : Fld} {P : Ideal Zb} {φ : G} (hP : P.IsMaximal) (lP : (l : Zb) ∉ P)
    (hφ : IsFrob F P φ) (m : φ ∈ Gal (cyc l)) : ((GaloisComparison.qq F P : ℕ) : kl l) = 1 := by
  have e1 := modCyclotomicCharacter_frob hP lP hφ
  rw [modCyclotomicCharacter_one m] at e1
  have e2 := congrArg (ZMod.castHom (dvd_refl l) (kl l)) e1
  rw [map_natCast] at e2
  simpa [GaloisComparison.qq] using e2.symm

theorem charpoly_one {A : Type} [CommRing A] (M : Matrix (Fin 1) (Fin 1) A) :
    M.charpoly = Polynomial.X - Polynomial.C (M 0 0) := by
  simp [Matrix.charpoly, Matrix.charmatrix]

theorem frob_rel {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {u a b : Ol l} {q : ℕ} {c : ℂ} (ab : a * b = 1)
    (ha : ι (a : Ql l) = c) (hu : ι (u : Ql l) = c + q / c) : u = a + q * b := by
  have ab' : (a : Ql l) * (b : Ql l) = 1 := by exact_mod_cast congrArg (fun t : Ol l => (t : Ql l)) ab
  have hb : ι (a : Ql l) * ι (b : Ql l) = 1 := by rw [← map_mul, ab', map_one]
  have c0 : c ≠ 0 := fun e => by rw [ha, e, zero_mul] at hb; exact zero_ne_one hb
  have hb' : ι (b : Ql l) = 1 / c := by rw [ha] at hb; field_simp; linear_combination hb
  apply Subtype.ext
  apply ι.injective
  have : ((a + q * b : Ol l) : Ql l) = (a : Ql l) + q * (b : Ql l) := by push_cast; rfl
  rw [this, map_add, map_mul, map_natCast, ha, hb', hu]
  ring
end LocallySymmetricDeRham.HeckeIwahoriComparison
end
end
section
open scoped Classical NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
noncomputable section
namespace LocallySymmetricDeRham.HeckeIwahoriComparison
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F]

theorem cmp_of {B B₀ : Finset ℕ} {U : Set (Ideal Zb)} {P : Ideal Zb} (hP : P.IsMaximal)
    (hB₀ : ∀ P ∈ U, ¬ Off B₀ P) (off : ∀ p ∈ B ∪ B₀ ∪ {l}, p.Prime → (p : Zb) ∉ P) (dP : Dec P ≤ Gal F) :
    (PolarisedDeformation.pt F P hP).v ∈ DerivedPatching.HeckePolynomialComparisonPlaces l F B U := by
  intro P' hO'
  have sm := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hP) hO'
  have off' : ∀ p ∈ B ∪ B₀ ∪ {l}, p.Prime → (p : Zb) ∉ P' := fun p hp pp m => off p hp pp ((TameTaylorWilesSystems.UnitaryFormTowers.same_nat sm p).2 m)
  refine ⟨fun p hp pp => off' p (by simp [hp]) pp, fun m => hB₀ P' m fun p hp pp => off' p (by simp [hp]) pp,
    off' l (by simp) Fact.out, ?_⟩
  obtain ⟨s, hs, rfl⟩ := sm
  intro d hd
  have e : s⁻¹ * d * s ∈ Dec P := by
    rw [CharactersWithLocalConditions.mem_Dec, mul_smul, mul_smul, CharactersWithLocalConditions.mem_Dec.1 hd.1, inv_smul_smul]
  have := (Gal F).mul_mem ((Gal F).mul_mem hs (dP e)) ((Gal F).inv_mem hs)
  simpa [mul_assoc] using this

theorem key_tr (ι : Ql l ≃+* ℂ) {B : Finset ℕ} {U : Set (Ideal Zb)} (hLv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U)
    (ρb : Rep 2 (kl l)) (u : DerivedPatching.HeckePolynomialComparisonPlaces l F B U → Ol l) (hhom : IsHom (Gal F) ρb) (hsm : LocalLiftingRing.Sm (Gal F) ρb)
    (htr : ∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → IsLocalRing.residue _ (u w) = (ρb φ⁻¹).val.trace)
    (r : Rep 1 (Ol l)) (hr : IsRep (Gal F) r) (χ : AutomorphicRepresentationsGL.Hecke F)
    (hFr : ∀ (w : AdelicSymplecticBasics.Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ UnitaryTraceFormula.ovP F l →
      (∀ x : (AdelicSymplecticBasics.Fv F w)ˣ, ‖x.val‖ = 1 → χ.loc w x = 1) → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P r (Polynomial.X - Polynomial.C (χ.loc w (SymplecticTransfer.unif w) : ℂ)))
    (unr : ∀ w ∈ DerivedPatching.HeckePolynomialComparisonPlaces l F B U, LocallySymmetricDeRham.UnrAt χ w)
    (ev : ∀ w : DerivedPatching.HeckePolynomialComparisonPlaces l F B U, ι (u w) = LocallySymmetricDeRham.eisEv χ w.1) {h : G} (h1 : h ∈ Gal F) (h2 : h ∈ Gal (cyc l)) :
    (ρb h).val.trace = (red r h).val 0 0 + ((red r h)⁻¹).val 0 0 := by
  have tp : l.Prime := Fact.out
  have fd : FiniteDimensional ℚ F := inferInstance
  obtain ⟨Nρ, fρ, kρ⟩ := hsm
  obtain ⟨Nr, fr, kr⟩ := exists_ker fd hr
  obtain ⟨B₀, hB₀⟩ := hLv.fin
  have fS : FiniteDimensional ℚ ↥(Nρ ⊔ Nr ⊔ cyc l) := fd_sup (fd_sup fρ fr) (fd_cyc tp.pos)
  obtain ⟨P, φ, hP, off, dP, fP, cS⟩ := exists_frobenius_chebotarev fd fS ((Gal F).inv_mem h1) (B ∪ B₀ ∪ {l})
  have hwI := cmp_of hP hB₀ off dP
  have hO := TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ (K := F) hP
  have lP : (l : Zb) ∉ P := off l (by simp) tp
  set c := φ⁻¹ * h⁻¹ with hc
  have cρ : c ∈ Gal Nρ := Gal_anti (le_sup_left.trans le_sup_left) cS
  have cr : c ∈ Gal Nr := Gal_anti (le_sup_right.trans le_sup_left) cS
  have cc : c ∈ Gal (cyc l) := Gal_anti le_sup_right cS
  have φF := fP.1
  have cF : c ∈ Gal F := mul_mem (inv_mem φF) (inv_mem h1)
  have e : h = c⁻¹ * φ⁻¹ := by rw [hc]; group
  have ρe : ρb h = ρb φ⁻¹ := by
    have k1 : ρb c⁻¹ = 1 := kρ _ (inv_mem cF) (inv_mem cρ)
    rw [e, hhom _ (inv_mem cF) _ (inv_mem φF), k1, one_mul]
  have re : red r h = red r φ⁻¹ := by
    have k1 : red r c⁻¹ = 1 := (kr _ (inv_mem cr)).2
    rw [e, hr.1.red _ (inv_mem cF) _ (inv_mem φF), k1, one_mul]
  have φc : φ ∈ Gal (cyc l) := by
    have e2 : φ = h⁻¹ * c⁻¹ := by rw [hc]; group
    rw [e2]
    exact mul_mem (inv_mem h2) (inv_mem cc)
  have q1 := q_one hP lP fP φc
  obtain ⟨w, hw⟩ : ∃ w : AdelicSymplecticBasics.Pl F, (PolarisedDeformation.pt F P hP).v = w := ⟨_, rfl⟩
  rw [hw] at hwI hO
  have ov : w.asIdeal = P.comap (algebraMap (𝓞 F) Zb) := hO.2.symm
  have nov : w ∉ UnitaryTraceFormula.ovP F l := fun m => lP (by
    have m' : (l : 𝓞 F) ∈ w.asIdeal := m
    rw [ov, Ideal.mem_comap, map_natCast] at m'
    exact m')
  have fh := (hFr w ⟨P, hP, ov⟩ nov (unr w hwI)).2 φ fP
  rw [charpoly_one, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at fh
  have fc : ι ((r φ⁻¹).val 0 0 : Ql l) = (χ.loc w (SymplecticTransfer.unif w) : ℂ) := by
    have := congrArg (fun p => p.coeff 0) fh
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub, neg_inj] at this
    exact this
  have ab : (r φ⁻¹).val 0 0 * ((r φ⁻¹)⁻¹).val 0 0 = 1 := by
    have := congrFun (congrFun (Units.mul_inv (r φ⁻¹)) 0) 0
    simpa [Matrix.mul_apply] using this
  have qe : ((GaloisComparison.qq F P : ℕ) : ℂ) = (SymplecticTransfer.qv w : ℂ) := TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.residueCard_cast_eq_of_over (K := F) hO
  have hu : ι (u ⟨w, hwI⟩ : Ql l) = (χ.loc w (SymplecticTransfer.unif w) : ℂ) + ((GaloisComparison.qq F P : ℕ) : ℂ) / (χ.loc w (SymplecticTransfer.unif w) : ℂ) := by
    rw [qe]
    exact ev ⟨w, hwI⟩
  have rel := frob_rel ι ab fc hu
  have t := htr ⟨w, hwI⟩ P φ hO fP
  rw [rel, map_add, map_mul, map_natCast, q1, one_mul] at t
  rw [ρe, re, ← t]
  have e3 : (red r φ⁻¹)⁻¹ = Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) ((r φ⁻¹)⁻¹) := by
    rw [map_inv]
    rfl
  rw [e3]
  rfl

theorem no_eis (ga : UnitaryTraceFormula.GaloisAlgebraicCharacter) [NumberField.IsCMField F] (ι : Ql l ≃+* ℂ) {B : Finset ℕ} {U : Set (Ideal Zb)} (hLv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U)
    (ρb : Rep 2 (kl l)) (u : DerivedPatching.HeckePolynomialComparisonPlaces l F B U → Ol l) (hhom : IsHom (Gal F) ρb) (hsm : LocalLiftingRing.Sm (Gal F) ρb)
    (hirr : Irr (Gal F ⊓ Gal (cyc l)) ρb) (hdet : ∀ g ∈ Gal F, ModularityOverCMFields.eb l g * (ρb g).val.det = 1)
    (htr : ∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → IsLocalRing.residue _ (u w) = (ρb φ⁻¹).val.trace)
    (χ : AutomorphicRepresentationsGL.Hecke F) (hχ : LocallySymmetricDeRham.IsAlgebraicHeckeChar χ) (unr : ∀ w ∈ DerivedPatching.HeckePolynomialComparisonPlaces l F B U, LocallySymmetricDeRham.UnrAt χ w)
    (ev : ∀ w : DerivedPatching.HeckePolynomialComparisonPlaces l F B U, ι (u w) = LocallySymmetricDeRham.eisEv χ w.1) : False := by
  obtain ⟨m, m', hm⟩ := hχ
  obtain ⟨r, hr, hFr⟩ := ga F l ι χ m m' hm
  let R : ↥(Gal F ⊓ Gal (cyc l)) →* GL (Fin 2) (kl l) := MonoidHom.mk' (fun h => ρb h) fun a b => hhom _ a.2.1 _ b.2.1
  let S : ↥(Gal F ⊓ Gal (cyc l)) →* GL (Fin 1) (kl l) := MonoidHom.mk' (fun h => red r h) fun a b => hr.1.red _ a.2.1 _ b.2.1
  refine ReducibleFromTrace.core1 R S (fun h => key_tr ι hLv ρb u hhom hsm htr r hr χ hFr unr ev h.2.1 h.2.2) (fun h => ?_)
    fun V hV => hirr V fun h hh v hv => hV ⟨h, hh⟩ v hv
  have := hdet h.1 h.2.1
  rwa [cyclotomicChar_eq_one_of_mem_gal h.2.2, one_mul] at this
end LocallySymmetricDeRham.HeckeIwahoriComparison
end
end
section
open scoped Classical
open TameTaylorWilesSystems MvPolynomial
noncomputable section
namespace LocallySymmetricDeRham
theorem parabolicStepImplication_holds₃ : CohomologyStatementOfInputs := fun ha o hh lo F _ U D I ϖ Y π u hB _ _ hUnd hϖ hLev hH => by
  have hcm : NumberField.IsCMField F := HeckeIwahoriComparison.cm_of hB.1.1
  have hL := HeckeIwahoriComparison.triv_L Y
  obtain ⟨L, hK, hχ, a, hop⟩ := Y
  have hL' : L = ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D)) := hL
  subst hL'
  have ex := HeckeIwahoriComparison.ex_y o hh lo hUnd hϖ hLev hH
  choose y y0 yf ye using ex
  obtain ⟨k, x, x0, hx⟩ := ha F (DerivedPatching.IwahoriLevelOn D) (HeckeIwahoriComparison.lev_J D) (MvPolynomial I ℂ) a π y hLev.1 fun w => ⟨y0 w, yf w⟩
  refine ⟨k, x, x0, fun w => ?_⟩
  have hf := HeckeIwahoriComparison.fin_J D w.1 (diagonalPowerOnSet (ϖ w.1) (firstS 2 1))
  refine hx (X w) w.1 (HeckeIwahoriComparison.localHeckeElement₂ (DerivedPatching.IwahoriLevelOn D w.1) 1 (diagonalPowerOnSet (ϖ w.1) (firstS 2 1))) (u w) ?_ ?_
  · have := hop w
    simp only [Pi.one_apply, HeckeIwahoriComparison.psi_fun, ite_self] at this
    rwa [HeckeIwahoriComparison.heckeElement_eq_mapDomain] at this
  · rw [HeckeIwahoriComparison.asAlgebraHom_zL_eq_heckeOperator]
    exact ye w.1 w.2

theorem classToCuspFormTransfer_holds : ClassToCuspFormTransfer := fun ha ga o hh lo l _ F _ ι B U D ϖ Y ρb u j hB hLv hUnd hϖ hhom hsm hirr hdet htr htempered heig => by
  have hcm : NumberField.IsCMField F := HeckeIwahoriComparison.cm_of hB.1.1
  have hL := HeckeIwahoriComparison.triv_L Y
  obtain ⟨L, hK, hχ, a, hop⟩ := Y
  have hL' : L = ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D)) := hL
  subst hL'
  obtain ⟨x, x0, hx⟩ := heig
  let θ : MvPolynomial (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) ℂ →ₐ[ℂ] ℂ := aeval fun w => ι (u w)
  have hnD : ∀ w ∈ DerivedPatching.HeckePolynomialComparisonPlaces l F B U, w ∉ D := fun w hw m => by
    obtain ⟨P, hPU, hO⟩ := (hUnd w).1 m
    exact (hw P hO).2.1 hPU
  have hJ : ∀ w, w ∉ D → DerivedPatching.IwahoriLevelOn D w = SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := fun w h => (if_neg h).trans UnitaryFormTowers.maximalCompact_eq_integralGL₃
  have hθ : ∀ w, θ (X w) = ι (u w) := fun w => aeval_X _ _
  have all : ∀ t : MvPolynomial (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) ℂ, t • x = algebraMap ℂ (MvPolynomial (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) ℂ) (θ t) • x := by
    intro t
    induction t using MvPolynomial.induction_on with
    | C c => simp [θ]
    | add p q hp hq => rw [add_smul, hp, hq, map_add, map_add, add_smul]
    | mul_X p i hp =>
      have e : algebraMap ℂ (MvPolynomial (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) ℂ) (θ (p * X i)) =
          C (ι (u i)) * algebraMap ℂ (MvPolynomial (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) ℂ) (θ p) := by
        rw [map_mul, hθ, map_mul, mul_comm]
        rfl
      rw [e, mul_smul, hx i, smul_comm, hp, mul_smul]
  have hopw : ∀ w : DerivedPatching.HeckePolynomialComparisonPlaces l F B U, a.op (X w) - DerivedPatching.hkE w.1 (DerivedPatching.IwahoriLevelOn D w.1) 1 (diagonalPowerOnSet (ϖ w.1) (firstS 2 1)) ∈
      (ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D))).ideal := fun w => by
    have := hop w
    simpa only [Pi.one_apply, HeckeIwahoriComparison.psi_fun, ite_self] using this
  have sph : ∀ w : DerivedPatching.HeckePolynomialComparisonPlaces l F B U, SphTwo a w.1 (X w) := fun w =>
    ⟨hJ _ (hnD _ w.2), HeckeIwahoriComparison.sph_mem (hnD _ w.2) (hϖ _) (hopw w)⟩
  have temp : ∃ v t, ∃ s : ℝ, SphTwo a v t ∧ θ t = s ∧ s ^ 2 ≤ 4 * SymplecticTransfer.qv v := by
    obtain ⟨w, -, t, ht, hle⟩ := htempered
    exact ⟨w.1, X w, t, sph w, (hθ w).trans ht, hle⟩
  have noe : ∀ χ, IsAlgebraicHeckeChar χ → (∀ v, DerivedPatching.IwahoriLevelOn D v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → UnrAt χ v) → ∃ v t, SphTwo a v t ∧ θ t ≠ eisEv χ v := by
    intro χ hχ hun
    by_contra hc
    refine HeckeIwahoriComparison.no_eis ga ι hLv ρb u hhom hsm hirr hdet htr χ hχ (fun w hw => hun w (hJ w (hnD w hw))) fun w => ?_
    by_contra hn
    exact hc ⟨w.1, X w, sph w, fun e => hn ((hθ w).symm.trans e)⟩
  obtain ⟨⟨r1, r2⟩, π, hW, hy⟩ := ha F (DerivedPatching.IwahoriLevelOn D) (HeckeIwahoriComparison.lev_J D) (MvPolynomial (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) ℂ) a θ j x x0 all temp noe
  have hrk := HeckeIwahoriComparison.rank_of hB.1.1
  refine ⟨⟨hrk ▸ r1, hrk ▸ r2⟩, π, ⟨hW, fun P hP hPU => ?_, fun P hPU => ?_⟩, fun w P hO => ?_⟩
  · have hw : (PolarisedDeformation.pt F P hP).v ∉ D := fun m => by
      obtain ⟨P', hP'U, hO'⟩ := (hUnd _).1 m
      obtain ⟨s, hs, e⟩ := UnitaryFormTowers.same_place_of_liesOver hO' (UnitaryFormTowers.liesOver_place₂ hP)
      exact hPU (e ▸ hLv.inv P' hP'U s (CharactersWithLocalConditions.Gal_anti hB.1.1.le hs))
    obtain ⟨y, y0, yf, -⟩ := hy (PolarisedDeformation.pt F P hP).v
    exact ⟨hP, y, y0, fun k hk => yf k (by rw [hJ _ hw]; exact hk)⟩
  · have hP := hLv.max P hPU
    have hw : (PolarisedDeformation.pt F P hP).v ∈ D := (hUnd _).2 ⟨P, hPU, UnitaryFormTowers.liesOver_place₂ hP⟩
    have e : DerivedPatching.IwahoriLevelOn D (PolarisedDeformation.pt F P hP).v = IwahoriSubgroup₃ (PolarisedDeformation.pt F P hP).v 2 := if_pos hw
    obtain ⟨y, y0, yf, -⟩ := hy (PolarisedDeformation.pt F P hP).v
    exact ⟨hP, y, y0, fun k hk => yf k (by rw [e]; exact HeckeIwahoriComparison.iwahori_le_iwahori₂ _ hk)⟩
  · have hw := hnD _ w.2
    rw [if_neg hw]
    obtain ⟨y, y0, yf, ye⟩ := hy w.1
    have hf := HeckeIwahoriComparison.fin_J D w.1 (diagonalPowerOnSet (ϖ w.1) (firstS 2 1))
    have h1 := ye (X w) (HeckeIwahoriComparison.localHeckeElement₂ (DerivedPatching.IwahoriLevelOn D w.1) 1 (diagonalPowerOnSet (ϖ w.1) (firstS 2 1))) (by
      have := hopw w
      rwa [HeckeIwahoriComparison.heckeElement_eq_mapDomain] at this)
    rw [HeckeIwahoriComparison.asAlgebraHom_zL_eq_heckeOperator, hθ] at h1
    have hK : DerivedPatching.IwahoriLevelOn D w.1 = Kx w.1 2 := if_neg hw
    rw [hK] at h1 yf
    exact HeckeIwahoriComparison.hecke_poly_coeff_one_eq_neg o hh lo hO (hϖ _) y0 yf h1
end LocallySymmetricDeRham
end
end
section
open scoped Classical
open TameTaylorWilesSystems MvPolynomial
noncomputable section
namespace LocallySymmetricDeRham
theorem a2outPOf_holds : A2outPOf := UntemperedClassToCuspForm.a2outP
theorem classToCuspFormWithoutTemperedOfInputs_holds : ClassToCuspFormWithoutTemperedOfInputs := fun ha ga o hh lo l _ F _ ι B U D ϖ Y ρb u j hB hLv hUnd hϖ hhom hsm hirr hdet htr heig => by
  have hcm : NumberField.IsCMField F := HeckeIwahoriComparison.cm_of hB.1.1
  have hL := HeckeIwahoriComparison.triv_L Y
  obtain ⟨L, hK, hχ, a, hop⟩ := Y
  have hL' : L = ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D)) := hL
  subst hL'
  obtain ⟨x, x0, hx⟩ := heig
  let θ : MvPolynomial (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) ℂ →ₐ[ℂ] ℂ := aeval fun w => ι (u w)
  have hnD : ∀ w ∈ DerivedPatching.HeckePolynomialComparisonPlaces l F B U, w ∉ D := fun w hw m => by
    obtain ⟨P, hPU, hO⟩ := (hUnd w).1 m
    exact (hw P hO).2.1 hPU
  have hJ : ∀ w, w ∉ D → DerivedPatching.IwahoriLevelOn D w = SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := fun w h => (if_neg h).trans UnitaryFormTowers.maximalCompact_eq_integralGL₃
  have hθ : ∀ w, θ (X w) = ι (u w) := fun w => aeval_X _ _
  have all : ∀ t : MvPolynomial (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) ℂ, t • x = algebraMap ℂ (MvPolynomial (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) ℂ) (θ t) • x := by
    intro t
    induction t using MvPolynomial.induction_on with
    | C c => simp [θ]
    | add p q hp hq => rw [add_smul, hp, hq, map_add, map_add, add_smul]
    | mul_X p i hp =>
      have e : algebraMap ℂ (MvPolynomial (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) ℂ) (θ (p * X i)) =
          C (ι (u i)) * algebraMap ℂ (MvPolynomial (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) ℂ) (θ p) := by
        rw [map_mul, hθ, map_mul, mul_comm]
        rfl
      rw [e, mul_smul, hx i, smul_comm, hp, mul_smul]
  have hopw : ∀ w : DerivedPatching.HeckePolynomialComparisonPlaces l F B U, a.op (X w) - DerivedPatching.hkE w.1 (DerivedPatching.IwahoriLevelOn D w.1) 1 (diagonalPowerOnSet (ϖ w.1) (firstS 2 1)) ∈
      (ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D))).ideal := fun w => by
    have := hop w
    simpa only [Pi.one_apply, HeckeIwahoriComparison.psi_fun, ite_self] using this
  have sph : ∀ w : DerivedPatching.HeckePolynomialComparisonPlaces l F B U, SphTwo a w.1 (X w) := fun w =>
    ⟨hJ _ (hnD _ w.2), HeckeIwahoriComparison.sph_mem (hnD _ w.2) (hϖ _) (hopw w)⟩
  have noe : ∀ χ, IsAlgebraicHeckeChar χ → (∀ v, DerivedPatching.IwahoriLevelOn D v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → UnrAt χ v) → ∃ v t, SphTwo a v t ∧ θ t ≠ eisEv χ v := by
    intro χ hχ hun
    by_contra hc
    refine HeckeIwahoriComparison.no_eis ga ι hLv ρb u hhom hsm hirr hdet htr χ hχ (fun w hw => hun w (hJ w (hnD w hw))) fun w => ?_
    by_contra hn
    exact hc ⟨w.1, X w, sph w, fun e => hn ((hθ w).symm.trans e)⟩
  obtain ⟨⟨r1, r2⟩, π, hW, hy⟩ := ha F (DerivedPatching.IwahoriLevelOn D) (HeckeIwahoriComparison.lev_J D) (MvPolynomial (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) ℂ) a θ j x x0 all noe
  have hrk := HeckeIwahoriComparison.rank_of hB.1.1
  refine ⟨⟨hrk ▸ r1, hrk ▸ r2⟩, π, ⟨hW, fun P hP hPU => ?_, fun P hPU => ?_⟩, fun w P hO => ?_⟩
  · have hw : (PolarisedDeformation.pt F P hP).v ∉ D := fun m => by
      obtain ⟨P', hP'U, hO'⟩ := (hUnd _).1 m
      obtain ⟨s, hs, e⟩ := UnitaryFormTowers.same_place_of_liesOver hO' (UnitaryFormTowers.liesOver_place₂ hP)
      exact hPU (e ▸ hLv.inv P' hP'U s (CharactersWithLocalConditions.Gal_anti hB.1.1.le hs))
    obtain ⟨y, y0, yf, -⟩ := hy (PolarisedDeformation.pt F P hP).v
    exact ⟨hP, y, y0, fun k hk => yf k (by rw [hJ _ hw]; exact hk)⟩
  · have hP := hLv.max P hPU
    have hw : (PolarisedDeformation.pt F P hP).v ∈ D := (hUnd _).2 ⟨P, hPU, UnitaryFormTowers.liesOver_place₂ hP⟩
    have e : DerivedPatching.IwahoriLevelOn D (PolarisedDeformation.pt F P hP).v = IwahoriSubgroup₃ (PolarisedDeformation.pt F P hP).v 2 := if_pos hw
    obtain ⟨y, y0, yf, -⟩ := hy (PolarisedDeformation.pt F P hP).v
    exact ⟨hP, y, y0, fun k hk => yf k (by rw [e]; exact HeckeIwahoriComparison.iwahori_le_iwahori₂ _ hk)⟩
  · have hw := hnD _ w.2
    rw [if_neg hw]
    obtain ⟨y, y0, yf, ye⟩ := hy w.1
    have hf := HeckeIwahoriComparison.fin_J D w.1 (diagonalPowerOnSet (ϖ w.1) (firstS 2 1))
    have h1 := ye (X w) (HeckeIwahoriComparison.localHeckeElement₂ (DerivedPatching.IwahoriLevelOn D w.1) 1 (diagonalPowerOnSet (ϖ w.1) (firstS 2 1))) (by
      have := hopw w
      rwa [HeckeIwahoriComparison.heckeElement_eq_mapDomain] at this)
    rw [HeckeIwahoriComparison.asAlgebraHom_zL_eq_heckeOperator, hθ] at h1
    have hK : DerivedPatching.IwahoriLevelOn D w.1 = Kx w.1 2 := if_neg hw
    rw [hK] at h1 yf
    exact HeckeIwahoriComparison.hecke_poly_coeff_one_eq_neg o hh lo hO (hϖ _) y0 yf h1
end LocallySymmetricDeRham
end
end
