import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.WeilTotallyComplexCharacters

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem mixedEmbedding GaussianFoundations.Ideles Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Unique.WeilP
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

def lg (x : (mixedSpace E)ˣ) (w : InfinitePlace E) : ℝ := Real.log ‖co w x‖

theorem logAbs_exp_eq_re (z : InfinitePlace E → ℂ) : lg (ex z) = fun w => (z w).re := funext fun w => by simp [lg, co_ex, norm_exp]

def ab (l : (InfinitePlace E → ℝ) →ₗ[ℝ] ℝ) : (mixedSpace E)ˣ →ₜ* Circle where
  toFun x := Circle.exp (l (lg x))
  map_one' := by rw [show lg (E := E) 1 = 0 from funext fun w => by simp [lg]]; simp
  map_mul' x y := by
    rw [show lg (x * y) = lg x + lg y from funext fun w => by simp [lg, Real.log_mul, co_ne], map_add, Circle.exp_add]
  continuous_toFun := Circle.exp.continuous.comp (l.continuous_of_finiteDimensional.comp (continuous_pi fun w =>
    ((continuous_co w).comp Units.continuous_val).norm.log fun x => norm_ne_zero_iff.2 (co_ne w x)))

theorem ab_apply (l : (InfinitePlace E → ℝ) →ₗ[ℝ] ℝ) (x) : ab l x = Circle.exp (l (lg x)) := rfl

theorem continuous_component_div_norm (w : InfinitePlace E) : Continuous fun x : (mixedSpace E)ˣ => co w x / (‖co w x‖ : ℂ) :=
  ((continuous_co w).comp Units.continuous_val).div
    (continuous_ofReal.comp ((continuous_co w).comp Units.continuous_val).norm) fun x => by simp [co_ne]

theorem component_div_norm_mem_unitSphere (w : InfinitePlace E) (x : (mixedSpace E)ˣ) : co w x / (‖co w x‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
  simp [Submonoid.unitSphere, co_ne]

def ag (w : InfinitePlace E) : (mixedSpace E)ˣ →ₜ* Circle where
  toFun x := ⟨co w x / ‖co w x‖, component_div_norm_mem_unitSphere w x⟩
  map_one' := Circle.ext (by simp)
  map_mul' x y := Circle.ext (by
    show co w (x * y).1 / (‖co w (x * y).1‖ : ℂ) = co w x / ‖co w x‖ * (co w y / ‖co w y‖)
    simp [mul_div_mul_comm])
  continuous_toFun := Continuous.subtype_mk (continuous_component_div_norm w) _

theorem arg_exp_eq_circleExp_im (w) (z : InfinitePlace E → ℂ) : ag w (ex z) = Circle.exp (z w).im := Circle.ext (by
  show co w (ex z) / ‖co w (ex z)‖ = _
  rw [co_ex, norm_exp, Circle.coe_exp, ofReal_exp, ← exp_sub]
  congr 1; apply Complex.ext <;> simp)

theorem flat (χ : HCh E) (h : ∀ w, tp w χ = 0) : ∃ l, ∀ x : (mixedSpace E)ˣ, χ (archIdele x : Class E) = ab l x := by
  obtain ⟨l, hl⟩ := exists_lin χ
  have z (w) : l (Pi.single w I) = 0 := real_uniq fun s => by
    rw [← smul_eq_mul, ← map_smul, ← single_smul, ← hl, infinityType_spec, h]; simp
  refine ⟨l.toLinearMap.comp (LinearMap.pi fun w => ofRealAm.toLinearMap.comp (LinearMap.proj w)), fun x => ?_⟩
  obtain ⟨y, rfl⟩ := ex_surj x
  have : y = (fun w => ((y w).re : ℂ)) + ∑ w, (y w).im • Pi.single w I := by
    funext v; simp [Finset.sum_apply, Pi.single_apply]
  refine (hl y).trans ?_
  rw [ab_apply, logAbs_exp_eq_re]
  conv_lhs => rw [this]
  simp only [map_add, map_sum, map_smul, z, smul_zero, Finset.sum_const_zero, add_zero]
  rfl

theorem divide (h65 : St_crit) (χ : HCh E) {n : ℕ} (hn : 0 < n) (h : ∀ w, tp w χ = 0) : ∃ ψ, IsOfFinOrder (ψ ^ n / χ) := by
  obtain ⟨l, hl⟩ := flat χ h
  have p (x) : ab ((n : ℝ)⁻¹ • l) x ^ n = ab l x := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [ab_apply, ab_apply, ← Circle.exp_natCast_mul, LinearMap.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ this]
  obtain ⟨k, hk, hu⟩ := ((h65 E).2 _).1 ⟨χ, hl⟩
  obtain ⟨ψ, hψ⟩ := ((h65 E).2 (ab ((n : ℝ)⁻¹ • l))).2 ⟨n * k, by positivity, fun u x e => by rw [pow_mul, p, hu u x e]⟩
  refine ⟨ψ, (h65 E).1 _ fun x => ?_⟩
  have : (ψ ^ n / χ) (archIdele x : Class E) * χ (archIdele x : Class E) = (ψ ^ n / χ * χ) (archIdele x : Class E) := rfl
  rw [div_mul_cancel, CritP.hpow, hψ, p, hl] at this
  simpa using this

theorem basic (h65 : St_crit) (w : InfinitePlace E) : ∃ η : HCh E, ∀ v, tp v η = if v = w then 1 else 0 := by
  let j : (𝓞 E)ˣ →* (mixedSpace E)ˣ := CritP.aU.comp CritP.du
  let P : (InfinitePlace E → ℝ) →ₗ[ℝ] logSpace E := LinearMap.pi fun v => (mult v.1 : ℝ) • LinearMap.proj v.1
  have hP (u) : P (lg (j u)) = logEmbedding E (Additive.ofMul u) := funext fun v => by
    rw [logEmbedding_component, ← norm_embedding_eq, ← co_emb, ← CritP.aU_du_eq_mixedEmbedding]; rfl
  let b := (basisUnitLattice E).ofZLatticeBasis ℝ
  let l := (b.constr ℝ fun i => -arg (ag w (j (fundSystem E i)))).comp P
  have k (i) : (ag w * ab l) (j (fundSystem E i)) = 1 := by
    show ag w _ * ab l _ = 1
    rw [ab_apply, LinearMap.comp_apply, hP, logEmbedding_fundSystem, ← Module.Basis.ofZLatticeBasis_apply ℝ,
      Module.Basis.constr_basis, Circle.exp_neg, Circle.exp_arg, mul_inv_cancel]
  obtain ⟨η, hη⟩ := ((h65 E).2 (ag w * ab l)).2 ⟨_, torsionOrder_pos E, fun u x e => by
    obtain rfl : x = j u := Units.ext (e.trans (CritP.aU_du_eq_mixedEmbedding u).symm)
    obtain ⟨⟨ζ, m⟩, rfl, -⟩ := exist_unique_eq_mul_prod E u
    simp only [map_mul, map_prod, map_zpow, k, one_zpow, Finset.prod_const_one, mul_one]
    rw [← map_pow, ← map_pow, pow_torsionOrder_eq_one E ζ.2, map_one, map_one]⟩
  refine ⟨η, fun v => infinityType_eq_of_forall fun s => (hη _).trans ?_⟩
  show ag w _ * ab l _ = _
  rw [arg_exp_eq_circleExp_im, ab_apply, logAbs_exp_eq_re, show (fun u => ((Pi.single v (s * I) : InfinitePlace E → ℂ) u).re) = 0 from
    funext fun u => by rw [Pi.single_apply]; split_ifs <;> simp, map_zero]
  by_cases h : v = w
  · simp [h]
  · simp [h, Ne.symm h]

end GeneralLinearForms.Unique.WeilP

open GeneralLinearForms.Unique GeneralLinearForms.Unique.WeilP in
theorem GeneralLinearForms.Unique.s_weil (h65 : St_crit) : St_weil := by
  intro E _ _ _ _
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  obtain ⟨c, hc⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) w.embedding (ComplexEmbedding.conjugate w.embedding) (Subsingleton.elim _ _)
  have cc : ComplexEmbedding.IsConj w.embedding c := ComplexEmbedding.isConj_symm.1 hc.symm
  have st (δ : Gal(E/ℚ)) : δ • w = w ↔ δ = 1 ∨ c = δ := by
    rw [cc.ext_iff, ← mem_stabilizer_mk_iff, mk_embedding]; rfl
  refine ⟨c, tp w, ?_, fun χ ψ => ⟨infinityType_mul .., ?_⟩, fun χ n hn h => divide h65 χ hn fun v => ?_, ?_⟩
  · ext x; rw [sq]; exact ComplexEmbedding.isConj_apply_apply cc x
  · have := tp_smul_mv_eq_ite c χ w
    rw [(st c).2 (.inr rfl), hc, if_neg] at this
    · exact this
    · exact fun e => isComplex_iff.1 (IsTotallyComplex.isComplex w) (ComplexEmbedding.isReal_iff.2 e.symm)
  · obtain ⟨δ, rfl⟩ := exists_smul_eq_of_comap_eq (k := ℚ) (w := v) (w' := w) (Subsingleton.elim _ _)
    have := (tp_smul_mv_eq_ite δ χ v).symm.trans (h δ)
    split_ifs at this <;> omega
  · obtain ⟨η, h⟩ := basic h65 w
    refine ⟨η, by simp [h], fun δ n => ?_⟩
    have := tp_smul_mv_eq_ite δ η (δ⁻¹ • w)
    rw [smul_inv_smul, h, if_neg (c := δ⁻¹ • w = w)] at this
    · simpa using this
    · rw [inv_smul_eq_iff, eq_comm, st]
      rintro (rfl | rfl)
      · exact n (one_mem _)
      · exact n (Subgroup.mem_zpowers _)
