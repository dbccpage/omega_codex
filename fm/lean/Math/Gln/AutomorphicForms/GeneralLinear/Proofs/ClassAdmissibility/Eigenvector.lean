import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.LevelSplitting
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.TranslateLevel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.ClassEigenvector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.ClassClosureUnderAction GeneralLinearForms.Proofs₂.RecurrenceExistence

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem logNorm_pow (hl : IdeleLogNormProperties k) (z : (Ad k)ˣ) (m : ℕ) : ln (z ^ m) = m * ln z := by
  induction m with
  | zero => simp [GeneralLinearForms.Proofs₂.LogNormDetLemmas.ideleLogNorm_one₆ hl]
  | succ m ih => rw [pow_succ, hl.mul, ih]; push_cast; ring

theorem logNormDet_scalar (hl : IdeleLogNormProperties k) (z : (Ad k)ˣ) : lnd (blockScalarDiagonal n z : G k n) = n * ln z := by
  unfold lnd
  rw [GeneralLinearForms.Proofs₂.TwistsOfForms.det_partialScalar₄ le_rfl, logNorm_pow hl]

noncomputable def chU (hl : IdeleLogNormProperties k) (u : ℝ) : (Ad k)ˣ →* ℂ where
  toFun z := exp (u * ln z * I)
  map_one' := by rw [GeneralLinearForms.Proofs₂.LogNormDetLemmas.ideleLogNorm_one₆ hl]; simp
  map_mul' a b := by rw [hl.mul, ← Complex.exp_add]; congr 1; push_cast; ring

theorem residueCardPow_mul_neg (v : Pl k) (u : ℝ) : qs v (u * I) * qs v (((-u : ℝ) : ℂ) * I) = 1 := by
  have q0 : (q v : ℂ) ≠ 0 := by
    unfold q
    exact_mod_cast (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
  unfold qs
  rw [← Complex.cpow_add _ _ q0]
  simp

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → SymmetricFunctions.St_cos → ReductionTheory.ReductionTheoryDef3 → AdelicAnalysis.CharacterWeakApproximation → SmoothVectors₃.LevelEigenspaceClosed →
    KernelsHeckeCharacters.KernelConvolutionProperties → KernelsHeckeCharacters.St_nz → ClassRightTranslate → ClassFiniteTranslateCombination → ExistsCommutingConvolutionKernel → ConvolutionEigenspaceExists → ClassVectorFiniteLevelSpan := by
  intro hb hc havg _ hln hchar cusp _ _ _ hq1 hp cos om _ _ _ nz _ _ kerC eig0 k _ _ _ _ f φ S M hφ
  have Bs := hb k
  have C := hc k f.n
  have C1 := hc k 1
  have hl := hln k
  have ho := om k f.n
  have ho1 := om k 1
  obtain ⟨cf, same, Mφ, hMφ, Lφ⟩ := id hφ
  obtain ⟨η, e1, e2, e3⟩ := (hchar k).1 ⟨f.n, f.pos, φ, cf⟩
  obtain ⟨u₀, hu₀⟩ := (hchar k).2 η e1
  have nn : (f.n : ℂ) ≠ 0 := by exact_mod_cast f.pos.ne'
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = u₀ / f.n := ⟨_, rfl⟩
  have un : (u : ℂ) * f.n = u₀ := by rw [hu]; push_cast; field_simp
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, φ g₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact cf.ne (funext h)
  have cE : ∀ t : ℝ, Continuous fun g : G k f.n => exp (t * lnd g * I) := fun t =>
    Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp ho.lnd.1)).mul continuous_const)
  have cT : Continuous (tI u φ) := cf.cont.mul (cE u)
  obtain ⟨U₁, hU₁, hnz⟩ := nz k f.n (tI u φ) g₀ cT (mul_ne_zero hg₀ (Complex.exp_ne_zero _))
  obtain ⟨M', α, hM', hK, hs, comm⟩ := kerC k f.n (U₁ ∩ ({y | Near Set.univ 1 Mφ y} ∩ {y | Near Set.univ 1 M y})) (inter_mem hU₁ (inter_mem (C.opn 1 Mφ one_pos) (C.opn 1 M one_pos)))
  have deep : ∀ z, Near Set.univ 0 M' z → z ∈ U₁ ∩ ({y | Near Set.univ 1 Mφ y} ∩ {y | Near Set.univ 1 M y}) := fun z hz => hs (by
    have := hK.lev z 1 hz
    rw [mul_one] at this
    show α z ≠ 0
    rw [this]; exact hK.pos.1.ne')
  have up : ∀ {T : Set (Pl k)} {y : G k f.n}, Near T 0 M' y → Near Set.univ 0 M' y := fun hy => ⟨hy.1, fun v hv => absurd (Set.mem_univ v) hv, hy.2.2⟩
  have LS : ∀ F : G k f.n → ℂ, Lev S M F → Lev S M' F := fun F hF y g hy => hF y g ⟨hy.1, hy.2.1, ((deep y (up hy)).2.2 : Near Set.univ 1 M y).2.2⟩
  have Lφ' : Lev Set.univ M' φ := fun y g hy => Lφ y g ⟨hy.1, hy.2.1, ((deep y hy).2.1 : Near Set.univ 1 Mφ y).2.2⟩
  have good : ∀ᶠ v in cofinite, (∃ a, Sat v f.φ a ∧ Sat v φ a) ∧ ‖pv v M'.val‖ = 1 ∧ v ∉ S := by
    filter_upwards [same, GeneralLinearForms.Proofs₂.TranslateLevel.unit_ae Bs M', S.finite_toSet.compl_mem_cofinite] with v h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have exists_finite_extension_eigenvalues_mem : {v : Pl k | ¬ ((∃ a, Sat v f.φ a ∧ Sat v φ a) ∧ ‖pv v M'.val‖ = 1 ∧ v ∉ S)}.Finite := good
  obtain ⟨S', hS'⟩ : ∃ S' : Finset (Pl k), S' = exists_finite_extension_eigenvalues_mem.toFinset := ⟨_, rfl⟩
  have off : ∀ v ∉ (S' : Set (Pl k)), (∃ a, Sat v f.φ a ∧ Sat v φ a) ∧ ‖pv v M'.val‖ = 1 ∧ v ∉ S := fun v hv => by
    by_contra h; exact hv (Finset.mem_coe.2 (by rw [hS']; exact exists_finite_extension_eigenvalues_mem.mem_toFinset.2 h))
  obtain ⟨a, hA⟩ : ∃ a : Sys k, ∀ v ∉ (S' : Set (Pl k)), Sat v f.φ (a v) ∧ Sat v φ (a v) :=
    ⟨fun v => if h : v ∉ (S' : Set (Pl k)) then (off v h).1.choose else 0, fun v hv => by simp only [dif_pos hv]; exact (off v hv).1.choose_spec⟩
  obtain ⟨B, hB⟩ := cf.bdd
  have hηc : IsChar (η * chU hl u₀) := ⟨e1.cont.mul (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp hl.cont)).mul continuous_const)), fun z => by
      show ‖η z * exp (u₀ * ln z * I)‖ = 1
      rw [norm_mul, e1.abs, one_mul, show (u₀ : ℂ) * ln z * I = ((u₀ * ln z : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I], fun x => by
      show η _ * exp (u₀ * ln _ * I) = 1
      rw [e1.triv, hl.rat]; simp⟩
  have cen : ∀ (t : ℝ) (F : G k f.n → ℂ) (c' : ℂ) z, (∀ g, F (blockScalarDiagonal f.n z * g) = c' * F g) → ∀ g, tI t F (blockScalarDiagonal f.n z * g) = c' * exp (t * f.n * ln z * I) * tI t F g := fun t F c' z h g => by
    simp only [tI]
    rw [h, ho.lnd.2.1, logNormDet_scalar hl]
    have : exp (t * ((f.n * ln z + lnd g : ℝ) : ℂ) * I) = exp (t * f.n * ln z * I) * exp (t * lnd g * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : AdelicBoundedContinuous k f.n, ⇑w₀ = tI u φ := ⟨BoundedContinuousFunction.ofNormedAddCommGroup (tI u φ) cT B fun g => by rw [norm_unitaryTwist]; exact hB g, rfl⟩
  have In0 : In (η * chU hl u₀) (S' : Set (Pl k)) (fun v => (a v).map (· * qs v (u * I))) w₀ := by
    rw [hw₀]
    refine ⟨cu_tI_of_cu hl ho φ u ((cusp k f.n _).1 cf), fun z g => ?_, fun v hv => satake_unitaryTwist hq1 hp Bs C1 hl ho1 v u (hA v hv).2⟩
    rw [cen u φ (η z) z (e2 z) g, un]; rfl
  obtain ⟨c, E, c0, fd, Ene, mem⟩ := eig0 k f.n (η * chU hl u₀) (S' : Set (Pl k)) (fun v => (a v).map (· * qs v (u * I))) M' α w₀ f.pos hηc (fun x => by
      show η _ * exp (u₀ * ln _ * I) = 1
      rw [hu₀, (hl.zr x).1, ← Complex.exp_add]; simp) (fun v hv => by rw [Multiset.card_map]; exact (hA v hv).2.1) ⟨hM'.1, hM'.2.1, fun v hv => (off v hv).2.1⟩ hK In0
    (by rw [hw₀]; exact level_unitaryTwist Bs hl ho u Lφ') (fun e => hnz M' α hK (hs.trans Set.inter_subset_left) (by rw [← hw₀, e]; rfl))
  obtain ⟨e, heE, he0⟩ := (Submodule.ne_bot_iff E).1 Ene
  obtain ⟨ie, le, ce⟩ := (mem e).1 heE
  have back : tI u (tI (-u) ⇑e) = ⇑e := by
    have := unitaryTwist_neg_unitaryTwist (-u) ⇑e
    rwa [neg_neg] at this
  have le₀ : Lev Set.univ M' (tI (-u) ⇑e) := level_unitaryTwist Bs hl ho (-u) le
  have cl₀ : InCuspidalClass f (tI (-u) ⇑e) := by
    refine ⟨(cusp k f.n _).2 (e.continuous.mul (cE (-u))) (cu_tI_of_cu hl ho _ (-u) ie.1) (fun z => ⟨_, cen (-u) ⇑e _ z (ie.2.1 z)⟩) ⟨‖e‖, fun g => by rw [norm_unitaryTwist]; exact e.norm_coe_le_norm g⟩ (fun z => he0 ?_), ?_, M', hM', le₀⟩
    · refine DFunLike.coe_injective ?_
      rw [← back, z]
      funext g; simp [tI]
    · have : ∀ᶠ v in cofinite, v ∉ (S' : Set (Pl k)) := S'.finite_toSet.compl_mem_cofinite
      filter_upwards [this] with v hv
      refine ⟨a v, (hA v hv).1, ?_⟩
      have := satake_unitaryTwist hq1 hp Bs C1 hl ho1 v (-u) (ie.2.2 v hv)
      rw [Multiset.map_map] at this
      have e' : ((fun x => x * qs v (((-u : ℝ) : ℂ) * I)) ∘ fun x => x * qs v (u * I)) = id := funext fun x => by
        show x * _ * _ = x
        rw [mul_assoc, residueCardPow_mul_neg, mul_one]
      rwa [e', Multiset.map_id] at this
  refine ⟨tI (-u) ⇑e, M', cl₀, LS, fun y g hy => Lφ' y g (up hy), ?_⟩
  let cfm : AdelicBoundedContinuous k f.n →ₗ[ℂ] (G k f.n → ℂ) := { toFun := fun ψ => ⇑ψ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Tm : (G k f.n → ℂ) →ₗ[ℂ] (G k f.n → ℂ) :=
    { toFun := tI (-u)
      map_add' := fun x y => funext fun g => by simp only [tI, Pi.add_apply]; ring
      map_smul' := fun r x => funext fun g => by simp only [tI, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ : _ ≤ (E.map cfm).map Tm)
  rintro ψ ⟨hψ, hψL⟩
  obtain ⟨ν, νon, rfl⟩ := exists_eq_act_of_mem_spn hψ
  have Lall := lev_split C le₀ νon hψL
  have coe : ⇑(GroupAlgebraOperator₂ (nuT u ν) e) = tI u (act ν (tI (-u) ⇑e)) := by rw [coe_Tb_eq_act, tI_act_eq_act_nuT ho, back]
  have ν1 : ∀ y ∈ (nuT u ν).support, IsTrivialOffPlaces S y := fun y hy => νon y (mem_support_of_mem_support_twist u ν hy)
  have Lw : Lev Set.univ M' (act (nuT u ν) ⇑e) := by
    rw [← coe_Tb_eq_act, coe]; exact level_unitaryTwist Bs hl ho u Lall
  refine ⟨_, ⟨GroupAlgebraOperator₂ (nuT u ν) e, (mem _).2 ⟨in_act C havg cos (fun v hv => (off v hv).2.2) ie ν1, by rw [coe_Tb_eq_act]; exact Lw, ?_⟩, rfl⟩, ?_⟩
  · rw [coe_Tb_eq_act, comm _ _ (fun h hh => (ν1 h hh).1) e.continuous le Lw, ce, act_smul_right₂]
  · show tI (-u) ⇑(GroupAlgebraOperator₂ (nuT u ν) e) = _
    rw [coe, unitaryTwist_neg_unitaryTwist]

end GeneralLinearForms.Proofs₂.ClassEigenvector
