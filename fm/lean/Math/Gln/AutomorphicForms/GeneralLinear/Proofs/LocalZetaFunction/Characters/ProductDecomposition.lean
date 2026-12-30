import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Characters.LocalComponent
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CharacterLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CharacterProductDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.CuspFormsOnGL1

variable {k : Type} [Field k] [NumberField k]

theorem localComponent_det_eq_det_GL1 (w : Pl k) (g : G k 1) : pv w (GeneralLinearGroup.det g).val = (GeneralLinearGroup.det (gv w g)).val := by
  show pv w (Matrix.det g.val) = Matrix.det ((pv w).mapMatrix g.val)
  rw [RingHom.map_det]

theorem norm_det_eq_one_of_mem_integralGL1 (C : AdelicGLComponentProperties k 1) {u : Pl k} {κ : GL (Fin 1) (u.adicCompletion k)} (h : κ ∈ KO u 1) : ‖(GeneralLinearGroup.det κ).val‖ = 1 := by
  have h1 := ((C.ko u κ).1 h 0 0).1
  have h2 := ((C.ko u κ).1 h 0 0).2
  have e : κ.val 0 0 * κ.inv 0 0 = 1 := by
    have := congrFun (congrFun κ.val_inv 0) 0
    rwa [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] at this
  have e2 : ‖κ.val 0 0‖ * ‖κ.inv 0 0‖ = 1 := by rw [← norm_mul, e, norm_one]
  show ‖Matrix.det κ.val‖ = 1
  rw [Matrix.det_fin_one]
  nlinarith [norm_nonneg (κ.val 0 0), norm_nonneg (κ.inv 0 0)]

theorem sub (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k 1) (χ : (Ad k)ˣ →* ℂ) (hχ : IsChar χ) : ∃ F : Finset (Pl k), ∀ y : G k 1, glInfiniteComponent y = 1 → (∀ v ∈ F, gv v y = 1) →
    (∀ v, gv v y ∈ KO v 1) → χ (GeneralLinearGroup.det y) = 1 := by
  have hU : {y : G k 1 | ‖χ (GeneralLinearGroup.det y) - 1‖ < 1 / 2} ∈ 𝓝 (1 : G k 1) := by
    refine (isOpen_lt (((hχ.cont.comp Matrix.GeneralLinearGroup.continuous_det).sub continuous_const).norm) continuous_const).mem_nhds ?_
    simp
  obtain ⟨ε, M, hε, -, hN⟩ := C.nhd' _ hU
  have hfin := Filter.eventually_cofinite.1 (Bs.ae M⁻¹.val)
  refine ⟨hfin.toFinset, ?_⟩
  have near : ∀ y : G k 1, glInfiniteComponent y = 1 → (∀ v ∈ hfin.toFinset, gv v y = 1) → (∀ v, gv v y ∈ KO v 1) → Near Set.univ ε M y := fun y h1 h2 h3 => by
    refine ⟨by rw [h1, Units.val_one, sub_self, norm_zero]; exact hε.le, fun v hv => absurd (Set.mem_univ v) hv, fun v => ⟨h3 v, fun a b => ?_⟩⟩
    by_cases hv : v ∈ hfin.toFinset
    · rw [h2 v hv]; simp
    · have hv' : ‖pv v M⁻¹.val‖ ≤ 1 := by
        by_contra hh; exact hv (hfin.mem_toFinset.2 hh)
      have e2 : ‖pv v M.val‖ * ‖pv v M⁻¹.val‖ = 1 := by rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
      have hM : 1 ≤ ‖pv v M.val‖ := by nlinarith [norm_nonneg (pv v M.val), norm_nonneg (pv v M⁻¹.val)]
      refine le_trans ?_ hM
      have ha : a = 0 := Subsingleton.elim _ _
      have hb : b = 0 := Subsingleton.elim _ _
      subst ha; subst hb
      rw [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_add_neg]
      refine (((Bs.nrm v _).2.2 _).2).trans (max_le ((C.ko v _).1 (h3 v) 0 0).1 (by simp))
  intro y h1 h2 h3
  refine no_small fun m => ?_
  have := hN (y ^ m) (near _ (by rw [map_pow, h1, one_pow]) (fun v hv => by rw [map_pow, h2 v hv, one_pow]) fun v => by rw [map_pow]; exact Subgroup.pow_mem _ (h3 v) m)
  rw [← map_pow, ← map_pow]
  exact le_of_lt this

def IsUnitUnramifiedOff (χ : (Ad k)ˣ →* ℂ) (R : Finset (Pl k)) (e : Pl k → ℂ) (y : G k 1) : Prop := ∀ u ∉ R, gv u y ∈ KO u 1 ∧ (IsUnramifiedWithValueAt χ u (e u) ∨ gv u y = 1)

theorem tr (χ : (Ad k)ˣ →* ℂ) (R : Finset (Pl k)) (h : IsTrivialAtInfinityAndOn₂ R χ) (y : G k 1) (hy : ∀ u ∉ R, gv u y = 1) : χ (GeneralLinearGroup.det y) = 1 :=
  h _ fun u hu => by rw [localComponent_det_eq_det_GL1, hy u hu, map_one, Units.val_one]

theorem base (C : AdelicGLComponentProperties k 1) (χ : (Ad k)ˣ →* ℂ) (R F : Finset (Pl k)) (e : Pl k → ℂ) (hT : IsTrivialAtInfinityAndOn₂ R χ)
    (hF : ∀ y : G k 1, glInfiniteComponent y = 1 → (∀ v ∈ F, gv v y = 1) → (∀ v, gv v y ∈ KO v 1) → χ (GeneralLinearGroup.det y) = 1)
    (y : G k 1) (hy : IsUnitUnramifiedOff χ R e y) (h : ∀ u ∈ F, u ∉ R → gv u y = 1) : χ (GeneralLinearGroup.det y) = 1 := by
  have hko : ∀ v : Pl k, (if v ∈ R then 1 else gv v y) ∈ KO v 1 := fun v => by
    split_ifs with hv
    · exact one_mem _
    · exact (hy v hv).1
  obtain ⟨y₁, a1, a2⟩ := C.ex 1 (fun v => if v ∈ R then 1 else gv v y) (Filter.Eventually.of_forall hko)
  have x1 : χ (GeneralLinearGroup.det y₁) = 1 := hF y₁ a1 (fun v hv => by
    rw [a2]; split_ifs with hR
    · rfl
    · exact h v hv hR) fun v => by rw [a2]; exact hko v
  have x2 : χ (GeneralLinearGroup.det (y * y₁⁻¹)) = 1 := tr χ R hT _ fun u hu => by
    rw [map_mul, map_inv, a2, if_neg hu, mul_inv_cancel]
  have : y = y * y₁⁻¹ * y₁ := by group
  rw [this, map_mul, map_mul, x1, x2, one_mul]

theorem step (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k 1) (χ : (Ad k)ˣ →* ℂ) (R F : Finset (Pl k)) (e : Pl k → ℂ) (hT : IsTrivialAtInfinityAndOn₂ R χ)
    (hF : ∀ y : G k 1, glInfiniteComponent y = 1 → (∀ v ∈ F, gv v y = 1) → (∀ v, gv v y ∈ KO v 1) → χ (GeneralLinearGroup.det y) = 1) (T : Finset (Pl k)) :
    ∀ y : G k 1, IsUnitUnramifiedOff χ R e y → (∀ u ∈ F, u ∉ T → u ∉ R → gv u y = 1) → χ (GeneralLinearGroup.det y) = 1 := by
  induction T using Finset.induction_on with
  | empty => exact fun y hy h => base C χ R F e hT hF y hy fun u hu hR => h u hu (by simp) hR
  | insert a T _ ih =>
    intro y hy h
    by_cases ha : a ∈ R ∨ gv a y = 1
    · refine ih y hy fun u hu hT' hR => ?_
      by_cases hua : u = a
      · subst hua; exact ha.resolve_left hR
      · exact h u hu (by simp [hua, hT']) hR
    · push Not at ha
      obtain ⟨hko, hch⟩ := hy a ha.1
      have hch' := hch.resolve_right ha.2
      have xs : χ (GeneralLinearGroup.det (finitePlaceEmbedding a (gv a y) : G k 1)) = 1 := by
        have := hch' (GeneralLinearGroup.det (gv a y)) 0 (by rw [neg_zero, WithZero.exp_zero]; exact (val_one Bs _).2 (norm_det_eq_one_of_mem_integralGL1 C hko))
        rwa [scalar_det_eq_self_GL1, zpow_zero] at this
      have g1 : ∀ u, u ≠ a → gv u (y * (finitePlaceEmbedding a (gv a y))⁻¹) = gv u y := fun u hu => by
        rw [map_mul, map_inv, (C.jF a _).2.2 u hu, inv_one, mul_one]
      have g2 : gv a (y * (finitePlaceEmbedding a (gv a y))⁻¹) = 1 := by
        rw [map_mul, map_inv, (C.jF a _).2.1, mul_inv_cancel]
      have x2 : χ (GeneralLinearGroup.det (y * (finitePlaceEmbedding a (gv a y))⁻¹)) = 1 := by
        refine ih _ (fun u hu => ?_) fun u hu hT' hR => ?_
        · by_cases hua : u = a
          · subst hua; rw [g2]; exact ⟨one_mem _, Or.inr rfl⟩
          · rw [g1 u hua]; exact hy u hu
        · by_cases hua : u = a
          · subst hua; exact g2
          · rw [g1 u hua]; exact h u hu (by simp [hua, hT']) hR
      have : y = y * (finitePlaceEmbedding a (gv a y))⁻¹ * finitePlaceEmbedding a (gv a y) := by group
      rw [this, map_mul, map_mul, xs, x2, one_mul]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → CharacterTrivialOnUnitIdeles := by
  intro hb hc k _ _ χ R e hχ hT z hz
  have Bs := hb k
  have C := hc k 1
  obtain ⟨F, hF⟩ := sub Bs C χ hχ
  have v0 : ∀ u : Pl k, (gv u (blockScalarDiagonal 1 z : G k 1)).val 0 0 = pv u z.val := fun u => by
    show pv u ((blockScalarDiagonal 1 z : G k 1).val 0 0) = _
    simp [blockScalarDiagonal]
  have i0 : ∀ u : Pl k, (gv u (blockScalarDiagonal 1 z : G k 1)).inv 0 0 = pv u z⁻¹.val := fun u => by
    show pv u ((blockScalarDiagonal 1 z : G k 1).inv 0 0) = _
    simp [blockScalarDiagonal]
  have := step Bs C χ R F e hT hF F (blockScalarDiagonal 1 z) (fun u hu => ?_) fun u hu h => absurd hu h
  · rwa [det_scalar_eq_self_GL1] at this
  · obtain ⟨n1, h2⟩ := hz u hu
    have e2 : ‖pv u z.val‖ * ‖pv u z⁻¹.val‖ = 1 := by rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    rw [n1, one_mul] at e2
    refine ⟨(C.ko u _).2 fun a b => ?_, h2.imp id fun h => ?_⟩
    · have ha : a = 0 := Subsingleton.elim _ _
      have hb : b = 0 := Subsingleton.elim _ _
      subst ha; subst hb
      rw [v0, i0, n1, e2]; exact ⟨le_rfl, le_rfl⟩
    · refine Units.ext ?_
      ext a b
      have ha : a = 0 := Subsingleton.elim _ _
      have hb : b = 0 := Subsingleton.elim _ _
      subst ha; subst hb
      rw [v0, h]; simp

end GeneralLinearForms.Proofs₂.CharacterProductDecomposition
