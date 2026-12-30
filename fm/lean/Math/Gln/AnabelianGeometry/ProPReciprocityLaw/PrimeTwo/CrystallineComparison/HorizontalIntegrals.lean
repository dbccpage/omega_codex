import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.Statements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.ThetaCoordinates
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Frames
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Periods.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Comparison
open Matrix MvPowerSeries ProP.Family Two.Model Filter Topology ProP.Comparison.Analytic
open ProP.Comparison (BoundedBy IsBounded HasTaylor ThetaLaw integers)
open ProP.Comparison.Fontaine (IsSimilitude)
open ProP.Count (Mat firstKind)
open scoped WithPiTopology

section general
variable {I J σ K K' : Type} [Fintype J]

section map
variable [Field K] [Field K'] (φ : K →+* K')

theorem map_smul_series (c : K) (f : MvPowerSeries σ K) : (c • f).map φ = φ c • f.map φ := by
  ext
  simp

theorem map_act_series (M : Matrix I J K) (x : J → MvPowerSeries σ K) (i : I) :
    (act M x i).map φ = act (M.map φ) (fun j => (x j).map φ) i := by
  simp [act_apply, map_smul_series]

theorem map_weyl (E : Matrix J J K) (j : J) (f : MvPowerSeries J K) :
    (weyl E j f).map φ = weyl (E.map φ) j (f.map φ) := by
  simp [weyl_apply, map_act_series, ProP.Comparison.Model.map_pderiv]

end map

variable [NormedField K]

theorem AreIntegrals.smul {E : Matrix J J K} {V : Matrix I J K} {s : Option σ → MvPowerSeries J K} {x}
    (h : AreIntegrals E V s x) {c : K} (hc : c ≠ 0) : AreIntegrals E V (c • s) x :=
  { h with
    mem a := Submodule.smul_mem _ c (h.mem a)
    ne_zero := by simp [hc, h.ne_zero]
    parameter a := by simp [subst_smul h.hasSubst, h.parameter]
    critical j := by simp [subst_smul h.hasSubst, h.critical] }

theorem boundedBy_of_mulVec [IsUltrametricDist K] [DecidableEq J] {A : Matrix J J (MvPowerSeries σ K)}
    (hA : ∀ i j, BoundedBy 1 (A i j)) (one : A.map constantCoeff = 1) {ξ : J → MvPowerSeries σ K} {m : ℝ}
    (h : ∀ i, BoundedBy m ((A *ᵥ ξ) i)) (j : J) : BoundedBy m (ξ j) := by
  let O : Subring (MvPowerSeries σ K) :=
    { carrier := {f | BoundedBy 1 f}
      zero_mem' := boundedBy_zero zero_le_one
      one_mem' := boundedBy_one
      neg_mem' := boundedBy_neg
      add_mem' := BoundedBy.add
      mul_mem' h k := by simpa using BoundedBy.mul h k }
  let B : Matrix J J O := .of fun i j => ⟨A i j, hA i j⟩
  have det : constantCoeff B.det.1 = 1 :=
    ((constantCoeff.comp O.subtype).map_det B).trans ((congrArg det one).trans det_one)
  have unit : IsUnit B.det := .of_mul_eq_one (⟨_, boundedBy_inv B.det.2 (by simp [det])⟩ : O)
    (Subtype.ext (MvPowerSeries.mul_inv_cancel _ (by simp [det])))
  have : O.subtype.mapMatrix B⁻¹ *ᵥ O.subtype.mapMatrix B *ᵥ ξ = ξ := by
    rw [mulVec_mulVec, ← _root_.map_mul, nonsing_inv_mul _ unit, _root_.map_one, one_mulVec]
  rw [← this]
  exact boundedBy_sum (nonneg_of_boundedBy (h j)) fun i _ => one_mul m ▸ BoundedBy.mul (B⁻¹ j i).2 (h i)

end general

variable {g : ℕ} {ι : ℂ ≃+* ℂ_[2]} {Ω : Mat g ℂ} (M : Model ι Ω)

theorem isSimilitude_periodMatrix : IsSimilitude M.per := ⟨_, Complex.two_pi_I_ne_zero, M.frame.legendre⟩

theorem integrals_eq_act_quasiLog : M.integrals = act (M.per⁻¹.map ι) M.law.quasiLog :=
  funext fun i => (act_apply (M.per⁻¹.map ι) _ i).symm

theorem quasiLog_eq : M.law.quasiLog = act (M.per.map ι) M.integrals := by
  rw [integrals_eq_act_quasiLog, act_act, ← Matrix.map_mul, mul_nonsing_inv _ (isSimilitude_periodMatrix M).isUnit_det]
  simp

theorem law_isOver_top (law : LawIsIntegral ι) : M.law.IsOver (integers ⊤) :=
  law _ _ M ⊤ ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩

theorem isBounded_pderiv_integrals (law : LawIsIntegral ι) (j a) : IsBounded (pderiv a (M.integrals j)) := by
  rw [integrals_eq_act_quasiLog, pderiv_act_eq_act_pderiv, act_apply]
  exact (boundedSeries _ _).sum_mem fun k _ => Subalgebra.smul_mem _
    (show IsBounded _ from ⟨1, fun d => ((law_isOver_top M law).pderiv_mem k a d).2⟩) _

variable (ι Ω) in
def thetaJetsAtOrigin (β : Quarter g) : MvPowerSeries (Fin (g + g)) ℂ_[2] := (thetaJet Ω 1 1 0 β).map (ι : ℂ →+* ℂ_[2])

def hodgeBasis : Matrix (Fin g) (Fin (g + g)) ℂ := .of fun b j => M.per⁻¹ j (b.natAdd g)

theorem thetaJetsAtOrigin_mem_holomorphic (β) : thetaJetsAtOrigin ι Ω β ∈ holomorphic ((heisenberg g).map ι) ((hodgeBasis M).map ι) := by
  obtain ⟨A, hA, e⟩ := M.frame.filtration
  have hV (b) : periods Ω *ᵥ hodgeBasis M b = 0 := mulVec_injective_of_isUnit hA <| by
    rw [mulVec_mulVec, ← e, mulVec_zero]
    exact funext fun a => (congrFun₂ (mul_nonsing_inv _ (isSimilitude_periodMatrix M).isUnit_det) (a.castAdd g)
      (b.natAdd g)).trans (one_apply_ne (by simp [Fin.ext_iff]; omega))
  refine mem_holomorphic.2 fun b => ?_
  simpa [map_act_series, map_weyl, thetaJetsAtOrigin] using congrArg (MvPowerSeries.map (ι : ℂ →+* ℂ_[2]))
    (mem_holomorphic.1 (thetaJet_mem_holomorphic M.isPeriodMatrix hV 1 0 β) b)

theorem hasTaylor_form (j) : HasTaylor (M.form j) (act (of M.r) (thetaJet Ω 1 1 0) j) := by
  simp only [form, thetaForm_eq, act_apply, smul_eq_C_mul]
  exact .sum _ fun β => (hasTaylor_thetaGerm M.isPeriodMatrix 1 0 β).const_mul _

theorem act_thetaJetsAtOrigin (j) : act ((of M.r).map ι) (thetaJetsAtOrigin ι Ω) j = (MumfordTateTateForms.tc (M.form j)).map (ι : ℂ →+* ℂ_[2]) := by
  rw [(hasTaylor_form M j).tc_eq, map_act_series]
  rfl

theorem form_none_zero : M.form none 0 = 1 := M.parameters.value none

theorem areIntegrals (law : LawIsIntegral ι) (critical : IntegralsAreCritical ι) :
    AreIntegrals ((heisenberg g).map ι) ((hodgeBasis M).map ι) (act ((of M.r).map ι) (thetaJetsAtOrigin ι Ω))
      M.integrals := by
  have F := law_isOver_top M law
  have zero : ∀ j, constantCoeff (M.integrals j) = 0 :=
    integrals_eq_act_quasiLog M ▸ constantCoeff_act_eq_zero _ F.constantCoeff_quasiLog
  have sub := hasSubst_of_constantCoeff_zero zero
  have mem (j) : M.form j ∈ _ := thetaForm_mem_thetaFunctions M.isPeriodMatrix (M.r j)
  obtain ⟨parameter, quotient, critical⟩ := critical g Ω M
  refine ⟨fun a => ?_, ?_, zero, fun a => ?_, fun j => ?_, isBounded_pderiv_integrals M law, ?_⟩
  · rw [act_apply]
    exact sum_mem fun β _ => Submodule.smul_mem _ _ (thetaJetsAtOrigin_mem_holomorphic M β)
  · simp [act_thetaJetsAtOrigin, (hasTaylor_form M _).tc_eq, (hasTaylor_form M _).constantCoeff_eq, form_none_zero]
  · rw [act_thetaJetsAtOrigin, act_thetaJetsAtOrigin, ← parameter]
    exact quotient _ _ (mem _) _ (mem _) (by simp [form_none_zero])
  · rw [act_thetaJetsAtOrigin, weyl_apply, subst_add sub, subst_mul sub, subst_act sub]
    refine (congrArg (· + _) (critical j)).trans ?_
    simp [act_apply, subst_X sub, heisenberg]
  obtain ⟨C, hC⟩ := Finite.exists_le fun v : _ × _ => ‖ι (M.per v.1 v.2)‖
  refine ⟨C, fun ξ m hm tangent hodge j => ?_⟩
  set η := act (M.per⁻¹.map ι)ᵀ ξ with hη
  have second (b : Fin g) : BoundedBy m (η (b.natAdd g)) := hodge b
  have integral (k a) : BoundedBy 1 (pderiv a (M.law.quasiLog k)) := fun d => (F.pderiv_mem k a d).2
  have first := boundedBy_of_mulVec (A := .of fun a k : Fin g => pderiv a (M.law.quasiLog (k.castAdd g)))
    (ξ := fun k => η (k.castAdd g)) (m := m) (fun _ _ => integral _ _)
    (by ext; simp [ProP.Comparison.Model.constantCoeff_pderiv, ThetaLaw.quasiLog, F.coeff_log,
      one_apply, eq_comm]) fun a => by
    have : ∑ j, ξ j * pderiv a (M.integrals j) = ∑ k, pderiv a (M.law.quasiLog k) * η k := by
      simp only [integrals_eq_act_quasiLog, pderiv_act_eq_act_pderiv]
      simp only [hη, act_apply, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_comm (ξ _)]
      rw [Finset.sum_comm]
      rfl
    have H := (tangent a).sub (boundedBy_sum (s := .univ) hm fun b _ =>
      one_mul m ▸ (integral (Fin.natAdd g b) a).mul (second b))
    rwa [this, Fin.sum_univ_add, add_sub_cancel_right] at H
  have : ξ = act (M.per.map ι)ᵀ η := by
    rw [hη, act_act, ← transpose_mul, ← Matrix.map_mul, nonsing_inv_mul _ (isSimilitude_periodMatrix M).isUnit_det]
    simp
  rw [this, act_apply]
  exact boundedBy_sum (mul_nonneg ((norm_nonneg _).trans (hC (j, j))) hm) fun k _ =>
    boundedBy_smul (hC (k, j)) (Fin.addCases first second k)

theorem exists_hasSum_jets (h : IsPeriodMatrix Ω) {ε : ℝ} (hε : 0 ≤ ε) {Ω' : Mat g ℂ}
    (t : Transport ι ε Ω Ω') : ∃ S : Mat (g + g) ℂ_[2], (∀ i j, ‖S i j‖ ≤ ε / ‖ι (4 * Real.pi * .I)‖) ∧
      ∀ β, HasSum (fun n => (n.factorial : ℂ_[2])⁻¹ • (laplacian ((heisenberg g).map ι) S ^ n) (thetaJetsAtOrigin ι Ω β))
        (ι t.scalar • subst (act (t.deRham.map ι) X) (thetaJetsAtOrigin ι Ω' β)) := by
  let S : Mat (g + g) ℂ_[2] :=
    .of (Fin.append 0 fun k => Fin.append 0 fun l => ι (t.step k l / (4 * Real.pi * .I)))
  have step : Function.Semiconj (MvPowerSeries.map (ι : ℂ →+* ℂ_[2])) (heatOperator t.step)
      (laplacian ((heisenberg g).map ι) S) := fun f => by
    simp [heatOperator, laplacian, Fin.sum_univ_add, S, map_smul_series, map_weyl, -Fin.natAdd_eq_addNat]
  refine ⟨S, fun i j => ?_, fun β => WithPiTopology.hasSum_iff_hasSum_coeff.2 fun d => ?_⟩
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [S, of_apply, Fin.append_left, Fin.append_right, Pi.zero_apply, norm_zero, map_div₀, norm_div]
    any_goals positivity
    grw [t.small]
  have H := t.jets 1 odd_one 0 β d
  have target : subst (act (t.deRham.map ι) X) (thetaJetsAtOrigin ι Ω' β) =
      (thetaJet Ω' t.deRham 1 0 β).map (ι : ℂ →+* ℂ_[2]) := by
    rw [thetaJet_eq_subst t.isPeriodMatrix,
      map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_act_eq_zero _ constantCoeff_X))]
    simp [map_act_series, thetaJetsAtOrigin]
  simp only [HasTaylorSum, iteratedDeriv_thetaJet h, mulVec_zero, Module.End.pow_apply] at H
  rw [target]
  simpa [thetaJetsAtOrigin, Module.End.pow_apply, ← (step.iterate_right _).eq, div_eq_inv_mul] using H

theorem exists_recentre_near {ε : ℝ} (hε : 0 < ε) : ∃ δ > (0 : ℝ), ∀ (Ω' : Mat g ℂ) (c : ℂ),
    (∀ β, ‖ι (c * null Ω' β - null Ω β)‖ ≤ δ) →
      c ≠ 0 ∧ ∀ j β, ‖(ι c)⁻¹ * ι (recentre Ω' M.r j β) - ι (M.r j β)‖ ≤ ε := by
  have cast (j) (ν : Quarter g → ℂ) : ι ∘ M.r j ⬝ᵥ ι ∘ ν = ι (M.r j ⬝ᵥ ν) := by simp [dotProduct]
  have value (j) : M.r j ⬝ᵥ null Ω = if j = none then 1 else 0 := by
    simp only [← M.parameters.value, thetaForm_eq, thetaGerm_origin_zero, dotProduct]
  have limit (j) : Tendsto (ι ∘ M.r j ⬝ᵥ ·) (𝓝 (ι ∘ null Ω)) (𝓝 (if j = none then 1 else 0)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp [cast, value])
  have one := limit none
  simp only [↓reduceIte] at one
  have near (j : Option (Fin g)) (β) : Tendsto (fun ν => (ι ∘ M.r none ⬝ᵥ ν)⁻¹ * j.elim (ι (M.r none β))
      fun a => ι (M.r a β) - ι ∘ M.r a ⬝ᵥ ν / ι ∘ M.r none ⬝ᵥ ν * ι (M.r none β)) (𝓝 (ι ∘ null Ω))
      (𝓝 (ι (M.r j β))) := by
    cases j with
    | none => simpa using (one.inv₀ one_ne_zero).mul_const (ι (M.r none β))
    | some a => simpa using (one.inv₀ one_ne_zero).mul <|
        (((limit a).div one one_ne_zero).mul_const (ι (M.r none β))).const_sub (ι (M.r a β))
  obtain ⟨δ, hδ, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((one.eventually_ne one_ne_zero).and
    (eventually_all.2 fun j => eventually_all.2 fun β => Metric.tendsto_nhds.1 (near j β) ε hε))
  refine ⟨δ, hδ, fun Ω' c h => ?_⟩
  obtain ⟨ne, H⟩ := H (x := ι ∘ (c • null Ω')) ((dist_pi_le_iff hδ.le).2 fun β => by
    simpa [dist_eq_norm] using h β)
  simp only [cast, dotProduct_smul, smul_eq_mul, _root_.map_mul] at ne H
  refine ⟨by simpa using left_ne_zero_of_mul ne, fun j β => le_of_eq_of_le ?_ (H j β).le⟩
  rw [dist_eq_norm, mul_inv, mul_assoc]
  cases j <;> simp [recentre, mul_div_mul_left _ _ (left_ne_zero_of_mul ne)]

theorem horizontal (law : LawIsIntegral ι) (critical : IntegralsAreCritical ι)
    (bounded : CoordinatesAreBounded ι) (near : TransportsAreNear ι) : Horizontal ι := by
  intro g Ω M hg
  have h := areIntegrals M law critical
  have unit : IsUnit ((heisenberg g).map ι - ((heisenberg g).map ι)ᵀ) := by
    rw [← transpose_map, ← Matrix.map_sub _ (map_sub ι)]
    refine IsUnit.map ι.mapMatrix (.of_mul_eq_one ((2 * Real.pi * .I : ℂ)⁻¹ • riemannForm ℂ g) ?_)
    rw [heisenberg, transpose_smul, ProP.Comparison.Transport.transpose_riemannForm, smul_neg,
      sub_neg_eq_add, ← add_smul, smul_mul_smul_comm, ProP.Comparison.Transport.riemannForm_mul_self]
    match_scalars
    field_simp
    ring
  obtain ⟨ε, hε, H⟩ := h.horizontal 2 unit (thetaJetsAtOrigin_mem_holomorphic M) fun β => by
    have e : thetaForm Ω (Pi.single β 1) = thetaGerm Ω 1 0 β := by simp [thetaForm]
    have := (critical g Ω M).2.1 _ _ (thetaGerm_mem M.isPeriodMatrix β) (M.form none)
      (thetaForm_mem_thetaFunctions M.isPeriodMatrix _) (by simp [form_none_zero])
    simp only [← act_thetaJetsAtOrigin, ← thetaJet_one] at this
    rw [h.expand_apply, subst_mul h.hasSubst, thetaJetsAtOrigin, this, mul_assoc, ← subst_mul h.hasSubst,
      ← h.expand_apply, h.expand_none, mul_one, ← e]
    exact bounded ..
  obtain ⟨δ, hδ, forms⟩ := exists_recentre_near M hε
  obtain ⟨C, near⟩ := near g Ω hg M.isPeriodMatrix
  obtain ⟨ε', hε', near⟩ := near δ hδ
  have pos : 0 < ‖ι (4 * Real.pi * .I)‖ := by simp
  refine ⟨min ε' (ε * ‖ι (4 * Real.pi * .I)‖), by positivity, fun Ω' t M' hr => ?_⟩
  obtain ⟨S, hS, flow⟩ := exists_hasSum_jets M.isPeriodMatrix (by positivity) t
  have constant {Ω : Mat g ℂ} (h : IsPeriodMatrix Ω) (T β) : coeff 0 (thetaJet Ω T 1 0 β) = null Ω β := by
    rw [thetaJet_eq_subst h, coeff_zero_eq_constantCoeff_apply,
      ProP.Comparison.Analytic.constantCoeff_subst (constantCoeff_act_eq_zero _ constantCoeff_X),
      (hasTaylor_thetaGerm h ..).constantCoeff_eq, thetaGerm_origin_zero]
  obtain ⟨ne, forms⟩ := forms Ω' t.scalar fun β => by
    have := near Ω' (t.mono (min_le_left ..)) 1 odd_one 0 β 0
    rwa [mulVec_zero, constant M.isPeriodMatrix, constant t.isPeriodMatrix, _root_.map_zero, pow_zero,
      mul_one] at this
  refine H S _ _ ((hodgeBasis M').map ι) ((ι t.scalar)⁻¹ • (of M'.r).map ι) _ _
    (fun i j => (hS i j).trans ((div_le_iff₀ pos).2 (min_le_right ..))) (hr ▸ forms) ?_ flow ?_
  · rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, heisenberg, Matrix.mul_smul, Matrix.smul_mul,
      t.symplectic]
  · rw [smul_act]
    exact (areIntegrals M' law critical).smul (by simpa)

end MainClauses.AnabelianReciprocity.ProP.Two.Comparison
