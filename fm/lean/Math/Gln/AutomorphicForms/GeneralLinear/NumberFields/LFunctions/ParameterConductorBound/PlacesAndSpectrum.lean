import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Steps

open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms QuaternionForms.Cone QuaternionForms.Translations LanglandsGroupTheory Filter MeasureTheory

theorem GeneralLinearForms.B.s_sig : GeneralLinearForms.B.St_sig := by
  intro L _ _ Z Θ N h a
  obtain ⟨L', _, _, _, S, -, m, -⟩ := FiniteCoverTheory.Join.exists_stage h a
  haveI := S.ground.large
  obtain ⟨K, _, α, φ, hφ⟩ := exists_presentsCover S.Θ.cover
  haveI := hφ.integral
  have H := hφ.hypothesis S.ground.mainTheorems
  obtain ⟨X, ψ, hψ⟩ := hφ.exists_extension S.E.toCover
  obtain ⟨L'', _, R, κ, cr, A⟩ := FiniteCoverTheory.Infinity.exists_arithmetic hψ
  obtain ⟨I⟩ := FiniteCoverTheory.Infinity.nonempty_atInfinity H X
  have loc : ∀ p : Nat.Primes, haveI := Fact.mk p.2
      ∃ (j : WeilGroup p × Lie.S3 →ₜ* Z) (o : X.β.Place), o.IsOver (some p) ∧
        (∀ g, Z.pos (j g) = WeilGroup.deg g.1 * Real.log p) ∧ (∀ g, j g ∈ o.D) ∧
        ∀ (ρ : URep Z) (b : ℝ → ℂ) (M : ℂ → ℂ), IsTerms κ ρ b → FactorOf (WeilGroup.Basic p) (fun x => ρ.char (j x)) M →
          ∀ s : ℂ, 0 < s.re → M s = GaussianFoundations.Statement.factorAt b p s := by
    intro p
    haveI := Fact.mk p.2
    obtain ⟨-, -, h3, h4, -⟩ := H.localGroups
    obtain ⟨o₀, ho⟩ := h3 p
    have ov : o₀.IsOver (some p) := (ho o₀).2 ⟨1, one_smul _ _⟩
    obtain ⟨C⟩ := h4 o₀
    obtain ⟨T⟩ := H.largest C ov
    obtain ⟨w, hw⟩ := H.exists_product T ov
    have hp : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
    have hpos : ∀ σ, QuaternionForms.pos σ = WeilGroup.deg (w σ).1 * Real.log p := by
      intro σ
      have e := (hw σ).2
      simp only [WeilGroup.weilToQuaternion, Shape.u, (hw σ).1] at e
      have n : ((T.Y.rot σ : Lie.S3) : Quaternion ℝ) ≠ 0 := by
        intro z; have := (T.Y.rot σ).2; simp [z] at this
      have e2 := smul_left_injective ℝ n e
      have e3 := congrArg Real.log e2
      rw [Real.log_rpow hp, Real.log_exp] at e3
      linarith
    let l := T.localisation X
    let i := (Cocompact.incl l.o.D).comp l.r
    have ov' : l.o.IsOver (some p) := l.above.isOver.2 ov
    refine ⟨i.toContinuousMonoidHom.comp (w.symm : _ →ₜ* _), l.o, ov', fun g => ?_, fun g => (l.r (w.symm g)).2, ?_⟩
    · have := (i.pos_map' (w.symm g)).trans (hpos _)
      rw [w.apply_symm_apply] at this; exact this
    · intro ρ b M hb hM s hs
      obtain ⟨D, μ, sp, -, hμ⟩ := A.exists_splits ov' l.B
      have lo := l.local ov T.obeys
      rw [← hμ] at lo
      refine Factors.factor_prime hb sp A.full T.bot lo w (fun σ => (hw σ).1) hpos hM (fun σ => ?_) hs
      show _ = ρ.char (i (w.symm (w σ)))
      rw [w.symm_apply_apply]
  choose j o ov pos_j_eq_deg_mul_log jD jL using loc
  obtain ⟨Sp, cS⟩ := A.crossing
  refine ⟨I.ι, j, κ, Sp, cS, pos_j_eq_deg_mul_log, ?_, fun ρ b hb => ⟨fun G hG => ?_, fun p M => jL p ρ b M hb⟩⟩
  · intro M _ _ _ _ _ f nM
    filter_upwards [FiniteCoverTheory.Infinity.ae_slice R cr f nM, m.frobenius f nM] with p h1 h2
    obtain ⟨k, θ, θD, θp, c⟩ := A.stabiliser f h1 (ov p)
    refine ⟨fun g d => k _ (jD p g) (by rw [pos_j_eq_deg_mul_log, d]; simp), fun g d => ?_⟩
    obtain ⟨x, hx⟩ := h2 _ _ (isFrobenius_frob N p) (isFrobenius_frob S.E.toCover p)
    have c1 : IsConj (f (frob N p)) (f (frob S.E.toCover p)) :=
      isConj_iff.2 ⟨f x, by rw [← map_inv, ← map_mul, ← map_mul]; exact hx.symm⟩
    have z : Z.pos (θ⁻¹ * j p g) = 0 := by
      have := Z.pos_mul θ (θ⁻¹ * j p g)
      rw [mul_inv_cancel_left, pos_j_eq_deg_mul_log, d, θp] at this
      rw [Int.cast_one, one_mul] at this; linarith
    have e := k _ (mul_mem (inv_mem θD) (jD p g)) z
    rw [map_mul, map_inv, inv_mul_eq_one] at e
    exact c1.trans (e ▸ c)
  · obtain ⟨D, μ, sp, -, hμ⟩ := A.exists_splits I.above I.l.B
    have lo := I.l.local I.2 I.T.obeys
    rw [← hμ] at lo
    exact Factors.arch_real hb sp A.full I.T.bot lo I.6 I.image_inertia hG fun σ => by rw [I.ι_w]; rfl
