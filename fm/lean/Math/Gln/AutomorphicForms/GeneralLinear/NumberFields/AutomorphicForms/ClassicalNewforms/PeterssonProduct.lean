import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.InvariantMean
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Space

open Filter Complex CongruenceSubgroup MeasureTheory ModularGroup
open UpperHalfPlane hiding I
open scoped MatrixGroups Classical ComplexConjugate ModularForm

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace PeterssonInnerProduct
open Mean
variable {κ : ArchimedeanType} {Γ : Subgroup SL(2, ℤ)} {f g h : ℍ → ℂ}

theorem per (c : IsCongruenceSubgroup Γ) (hg : g ∈ V κ) (hf : f ∈ V κ) (xg : Fix κ Γ g) (xf : Fix κ Γ f) : Per Γ (petersson κ.k g f) := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := (Space.inV_iff κ).1 hg
  obtain ⟨-, ⟨D, hD⟩, -⟩ := (Space.inV_iff κ).1 hf
  refine ⟨c, petersson_continuous _ (Space.cont κ hg) (Space.cont κ hf), ⟨C * D, fun z => ?_⟩, fun γ hγ z => by rw [← petersson_slash_SL, xg γ hγ, xf γ hγ]⟩
  refine le_of_eq_of_le ?_ (mul_le_mul (hC z) (hD z) (by positivity) (le_trans (by positivity) (hC z)))
  rw [mul_mul_mul_comm, ← mul_zpow, Real.mul_self_sqrt z.im_pos.le]
  simp [petersson, abs_of_pos z.im_pos]

theorem common (hf : f ∈ V κ) (hg : g ∈ V κ) (hh : h ∈ V κ) : ∃ Γ, IsCongruenceSubgroup Γ ∧ Fix κ Γ f ∧ Fix κ Γ g ∧ Fix κ Γ h := by
  obtain ⟨-, -, A, a, xa⟩ := (Space.inV_iff κ).1 hf
  obtain ⟨-, -, B, b, xb⟩ := (Space.inV_iff κ).1 hg
  obtain ⟨-, -, C, c, xc⟩ := (Space.inV_iff κ).1 hh
  exact ⟨Gamma (A * B * C), ⟨_, by positivity, le_rfl⟩, fun γ hγ => xa γ (Space.Gamma_le ⟨B * C, by ring⟩ hγ),
    fun γ hγ => xb γ (Space.Gamma_le ⟨A * C, by ring⟩ hγ), fun γ hγ => xc γ (Space.Gamma_le ⟨A * B, by ring⟩ hγ)⟩

theorem peterssonInner_eq_avg (p : Per Γ (petersson κ.k g f)) : ip κ g f = avg Γ (petersson κ.k g f) := by
  have := s_mean.2 Γ (Classical.epsilon fun Γ => Per Γ (petersson κ.k g f)) _ 1 p
  simp only [gl_one, one_smul] at this
  exact this (Classical.epsilon_spec (p := fun Γ => Per Γ (petersson κ.k g f)) ⟨Γ, p⟩)

theorem peterssonInner_eq_integral_div_index (p : Per Γ (petersson κ.k g f)) : ip κ g f = (∫ z, petersson κ.k g f z ∂ν Γ 1) / Γ.index := by
  have := p.1.finiteIndex
  rw [peterssonInner_eq_avg p, avg_one p.2.1 p.2.2.1.choose_spec]

theorem int {Φ : ℍ → ℂ} (p : Per Γ Φ) : Integrable Φ (ν Γ 1) := by
  have := p.1.finiteIndex
  have := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ)
  rw [ν, Measure.sum_fintype]
  exact integrable_finsetSum_measure.2 fun q _ => .of_bound p.2.1.aestronglyMeasurable _ (.of_forall p.2.2.1.choose_spec)

theorem ip_eq_of_petersson_comp {g' f' : ℍ → ℂ} (hg : g ∈ V κ) (hf : f ∈ V κ) (hg' : g' ∈ V κ) (hf' : f' ∈ V κ) (x : M2)
    (e : petersson κ.k g' f' = fun z => petersson κ.k g f (gl x • z)) : ip κ g' f' = ip κ g f := by
  obtain ⟨Γ, c, a, b, -⟩ := common hg hf hf
  obtain ⟨Γ', c', a', b', -⟩ := common hg' hf' hf'
  have p' := per c' hg' hf' a' b'
  rw [peterssonInner_eq_avg (per c hg hf a b), peterssonInner_eq_avg p', e]
  exact s_mean.2 _ _ _ x (per c hg hf a b) (e ▸ p')

theorem self (z : ℍ) : petersson κ.k f f z = ‖petersson κ.k f f z‖ := by
  simp [petersson, abs_of_pos z.im_pos, conj_mul', sq]

theorem peterssonInner_self_eq_integral_norm (p : Per Γ (petersson κ.k f f)) : ip κ f f = ((∫ z, ‖petersson κ.k f f z‖ ∂ν Γ 1) / Γ.index : ℝ) := by
  rw [peterssonInner_eq_integral_div_index p, ofReal_div, ← integral_complex_ofReal, ofReal_natCast]
  simp only [← self]

theorem definite (hf : f ∈ V κ) (e : ip κ f f = 0) : f = 0 := by
  obtain ⟨Γ, c, a, -⟩ := common hf hf hf
  have p := per c hf hf a a
  have := c.finiteIndex
  rw [peterssonInner_self_eq_integral_norm p, ofReal_eq_zero, div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.2 this.index_ne_zero),
    integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) (int p).norm, EventuallyEq, ν, Measure.ae_sum_iff] at e
  funext z
  obtain ⟨γ, hγ⟩ := exists_smul_mem_fd z
  obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul Γ γ
  have := eq_zero_of_ae (F := fun z => ‖petersson κ.k f f ((1 : G) • (γ : SL(2, ℤ) ⧸ Γ).out⁻¹ • z)‖)
    (p.2.1.comp ((continuous_const_smul _).comp (continuous_const_smul (((γ : SL(2, ℤ) ⧸ Γ).out⁻¹ : SL(2, ℤ)) : G)))).norm
    (ae_of_ae_map ((measurable_const_smul _).fun_comp (ms _)).aemeasurable (e γ)) _ hγ
  simp only [hδ, mul_inv_rev, mul_smul, one_smul, inv_smul_smul, p.2.2.2 _ (Γ.inv_mem δ.2)] at this
  simpa [petersson, zpow_ne_zero, z.im_ne_zero] using this

@[instance_reducible] def core (κ : ArchimedeanType) : InnerProductSpace.Core ℂ (V κ) where
  inner g f := ip κ g f
  conj_inner_symm := fun ⟨g, hg⟩ ⟨f, hf⟩ => by
    obtain ⟨Γ, c, a, b, -⟩ := common hg hf hf
    simp only [peterssonInner_eq_integral_div_index (per c hg hf a b), peterssonInner_eq_integral_div_index (per c hf hg b a), map_div₀, map_natCast, ← integral_conj, ← petersson_symm]
  re_inner_nonneg := fun ⟨f, hf⟩ => by
    obtain ⟨Γ, c, a, -⟩ := common hf hf hf
    simp only [peterssonInner_self_eq_integral_norm (per c hf hf a a), RCLike.re_to_complex, ofReal_re]
    positivity
  add_left := fun ⟨g, hg⟩ ⟨h, hh⟩ ⟨f, hf⟩ => by
    obtain ⟨Γ, c, a, b, d⟩ := common hg hh hf
    change ip κ (g + h) f = ip κ g f + ip κ h f
    rw [peterssonInner_eq_integral_div_index (per c hg hf a d), peterssonInner_eq_integral_div_index (per c hh hf b d), peterssonInner_eq_integral_div_index (per c (add_mem hg hh) hf (fun γ hγ => by rw [SlashAction.add_slash, a γ hγ, b γ hγ]) d),
      ← add_div, ← integral_add (int (per c hg hf a d)) (int (per c hh hf b d))]
    simp only [petersson, Pi.add_apply, map_add, add_mul]
  smul_left := fun ⟨g, hg⟩ ⟨f, hf⟩ r => by
    obtain ⟨Γ, c, a, b, d⟩ := common hg hf ((V κ).smul_mem r hg)
    change ip κ (r • g) f = conj r * ip κ g f
    rw [peterssonInner_eq_integral_div_index (per c hg hf a b), peterssonInner_eq_integral_div_index (per c ((V κ).smul_mem r hg) hf d b), ← mul_div_assoc, ← integral_const_mul]
    simp only [petersson, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  definite f e := Subtype.ext (definite f.2 e)

end PeterssonInnerProduct

open PeterssonInnerProduct in
theorem peterssonInnerProductCore_holds : ∀ κ, PeterssonInnerProductCore κ := fun κ => ⟨⟨core κ, fun _ _ => rfl⟩, fun g hg f hf => ⟨by
  cases κ with
  | hol w => rfl
  | maass t => exact ip_eq_of_petersson_comp hg hf (Space.refl_mem _ hg) (Space.refl_mem _ hf) (dg (-1) 1) (funext fun z => by simp [gl_J, petersson, ArchimedeanType.refl, ArchimedeanType.k]),
  fun x hx => ip_eq_of_petersson_comp hg hf (Space.act_mem κ hx.ne' hg) (Space.act_mem κ hx.ne' hf) x (funext fun z => by
    have e := petersson_slash κ.k g f (gl x) z
    have n : (0 : ℝ) < |(x.det : ℝ)| := abs_pos.2 (by exact_mod_cast hx.ne')
    have o : (√|(x.det : ℝ)| : ℂ) ^ (2 - κ.k) * (√|(x.det : ℝ)| : ℂ) ^ (2 - κ.k) * (|(x.det : ℝ)| : ℝ) ^ (κ.k - 2) = 1 := by
      rw [← mul_zpow, ← ofReal_mul, Real.mul_self_sqrt n.le, ← zpow_add₀ (ofReal_ne_zero.2 n.ne')]; simp
    rw [σ_pos hx, gl_det hx.ne', petersson] at e
    rw [petersson, act, act, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_zpow₀, conj_ofReal]
    linear_combination (√|(x.det : ℝ)| : ℂ) ^ (2 - κ.k) * (√|(x.det : ℝ)| : ℂ) ^ (2 - κ.k) * e + petersson κ.k g f (gl x • z) * o),
  fun N hN a b => by
    have : NeZero N := ⟨hN.ne'⟩
    rw [peterssonInner_eq_avg (per (Gamma1_is_congruence N) hg hf a b), avg, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero), peterssonIntegral]⟩⟩

end GeneralLinearForms.ClassicalNewforms
