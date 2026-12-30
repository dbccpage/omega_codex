import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Admissibility.Twists

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology nonZeroDivisors Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnramifiedCharacterClassNumber
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.TwistAdmissibility

variable {k : Type} [Field k] [NumberField k]

theorem gen (u : Pl k) : ∃ ξ : 𝓞 k, ξ ≠ 0 ∧ u.intValuation ξ = WithZero.exp (-(classNumber k : ℤ)) ∧ ∀ w : Pl k, w ≠ u → w.intValuation ξ = 1 := by
  have h1 : ClassGroup.mk0 (⟨u.asIdeal, mem_nonZeroDivisors_of_ne_zero u.ne_bot⟩ ^ classNumber k : (Ideal (𝓞 k))⁰) = 1 := by
    rw [map_pow]; exact pow_card_eq_one
  obtain ⟨ξ, hξ⟩ := ((ClassGroup.mk0_eq_one_iff _).1 h1).principal
  have hξ' : Ideal.span {ξ} = u.asIdeal ^ classNumber k := hξ.symm
  have h0 : ξ ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.2 rfl] at hξ'
    exact pow_ne_zero _ u.ne_bot hξ'.symm
  refine ⟨ξ, h0, ?_, fun w hw => ?_⟩
  · rw [u.intValuation_eq_exp_neg_multiplicity h0, hξ', multiplicity_pow_self u.ne_bot u.prime.not_isUnit]
  · rw [HeightOneSpectrum.intValuation_eq_one_iff]
    intro hm
    have h2 : u.asIdeal ^ classNumber k ≤ w.asIdeal := by rw [← hξ']; exact (Ideal.span_singleton_le_iff_mem _).2 hm
    have h3 : u.asIdeal ≤ w.asIdeal := w.isPrime.le_of_pow_le h2
    exact hw (HeightOneSpectrum.ext (u.isMaximal.eq_of_le w.isPrime.ne_top h3).symm)

theorem tv (Bs : AdeleComponentProperties k) (x : kˣ) (w : Pl k) : (GeneralLinearGroup.det (gv w (rat (blockScalarDiagonal 1 x) : G k 1))).val = algebraMap k (w.adicCompletion k) x.val := by
  show Matrix.det ((pv w).mapMatrix ((algebraMap k (Ad k)).mapMatrix (blockScalarDiagonal 1 x : GL (Fin 1) k).val)) = _
  rw [det_fin_one]
  show pv w (algebraMap k (Ad k) ((blockScalarDiagonal 1 x : GL (Fin 1) k).val 0 0)) = _
  rw [scalar_GL1_val, (Bs.alg x.val).2.1 w]

theorem kk (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k 1) {w : Pl k} (y : GL (Fin 1) (w.adicCompletion k)) (h : ‖(GeneralLinearGroup.det y).val‖ = 1) :
    y ∈ KO w 1 ∧ ∀ a b, ‖(y.val - 1) a b‖ ≤ 1 := by
  rw [← scalar_det_GL1 y]
  refine ⟨(C.ko w _).2 fun a b => ⟨by rw [scalar_GL1_val, h], by rw [scalar_GL1_inv_apply, inv_norm _ h]⟩, fun a b => ?_⟩
  rw [Matrix.sub_apply, scalar_GL1_val, Subsingleton.elim a b, one_apply_eq, sub_eq_add_neg]
  exact (((Bs.nrm w _).2.2 _).2).trans (by rw [h, norm_neg, norm_one, max_self])

theorem localComponent_det_GL1 (w : Pl k) (g : G k 1) : pv w (GeneralLinearGroup.det g).val = (GeneralLinearGroup.det (gv w g)).val := by
  show pv w (Matrix.det g.val) = Matrix.det ((pv w).mapMatrix g.val)
  rw [RingHom.map_det]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → St_ch2 := by
  intro hb hc _ _ _ _ _ _ _ _ k _ _
  have Bs := hb k
  have C := hc k 1
  refine ⟨classNumber k, classNumber_pos k, fun χ e hχ hch hinf u => ?_⟩
  obtain ⟨ξ, h0, hu, hw⟩ := gen u
  obtain ⟨M, hM, hL⟩ := lev Bs C hχ ∅ e fun u _ => hch u
  set x : kˣ := Units.mk0 (ξ : k) (by simpa using h0) with hx
  set X : G k 1 := rat (blockScalarDiagonal 1 x) with hX
  have val : ∀ w : Pl k, Valued.v (GeneralLinearGroup.det (gv w X)).val = w.intValuation ξ := fun w => by
    rw [tv Bs x w, ← HeightOneSpectrum.valuation_of_algebraMap (K := k)]
    exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (ξ : k)
  set A : G k 1 := finitePlaceEmbedding u (gv u X) with hA
  set B : G k 1 := jE (glInfiniteComponent X) with hB
  have e1 : th1 χ X = 1 := by unfold th1; rw [hX, det_rat]; exact hχ.triv _
  have e2 : th1 χ B = 1 := hinf _ fun w => by rw [localComponent_det_GL1, hB, (C.jE _).2 w]; simp
  have e3 : th1 χ A = e u ^ classNumber k := by
    have := hch u (GeneralLinearGroup.det (gv u X)) (classNumber k) (by rw [val u, hu])
    rw [scalar_det_GL1, zpow_natCast] at this
    exact this
  have e4 : th1 χ (X * A⁻¹ * B⁻¹) = 1 := by
    have := hL (X * A⁻¹ * B⁻¹) 1 ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
    · rw [one_mul] at this; rw [this]; unfold th1; simp
    · have g1 : glInfiniteComponent (X * A⁻¹ * B⁻¹) = 1 := by
        rw [map_mul, map_mul, map_inv, map_inv, hA, hB, (C.jF u _).1, (C.jE _).1]; simp
      rw [g1, Units.val_one, sub_self, norm_zero]
    · rw [hM.2.2 v (by simp)]
      refine kk Bs C _ ?_
      have g2 : gv v (X * A⁻¹ * B⁻¹) = gv v X * (gv v A)⁻¹ * (gv v B)⁻¹ := by simp only [map_mul, map_inv]
      rw [g2]
      by_cases hv : v = u
      · subst hv
        rw [hA, hB, (C.jF v _).2.1, (C.jE _).2 v]; simp
      · rw [hA, hB, (C.jF u _).2.2 v hv, (C.jE _).2 v, inv_one, mul_one, mul_one]
        have := ((Bs.nrm v (GeneralLinearGroup.det (gv v X)).val).2.1 0).1 (by rw [val v, hw v hv]; simp)
        simpa using this
  have e5 : X = X * A⁻¹ * B⁻¹ * B * A := by group
  rw [e5, th_mul, th_mul, e4, e2, e3, one_mul, one_mul] at e1
  exact e1

end GeneralLinearForms.Proofs₂.UnramifiedCharacterClassNumber
