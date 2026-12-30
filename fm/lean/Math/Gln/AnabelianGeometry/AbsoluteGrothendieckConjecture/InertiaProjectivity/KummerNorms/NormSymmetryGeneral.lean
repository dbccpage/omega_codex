import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.KummerNorms.SemilinearOperator

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.KummerNormSymmetry
open Polynomial
noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem irreducible_X_pow_sub_C_of_not_mem_range {p : ℕ} (hp : p.Prime) {ζ : F} (hζ : IsPrimitiveRoot ζ p) {a : F} {α : E}
    (ha : α ^ p = algebraMap F E a) (hα : α ∉ Set.range (algebraMap F E)) :
    Irreducible (X ^ p - C a) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  apply X_pow_sub_C_irreducible_of_prime hp
  intro c hc
  apply hα
  by_cases hc0 : c = 0
  · subst hc0
    refine ⟨0, ?_⟩
    rw [← hc, zero_pow hp.ne_zero, map_zero] at ha
    rw [map_zero, pow_eq_zero_iff hp.ne_zero |>.1 ha]
  have hc0' : algebraMap F E c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have h1 : (α / algebraMap F E c) ^ p = 1 := by
    rw [div_pow, ha, ← hc, map_pow, div_self (pow_ne_zero _ hc0')]
  have hζE := hζ.map_of_injective (algebraMap F E).injective
  obtain ⟨i, -, hi⟩ := hζE.eq_pow_of_pow_eq_one h1
  refine ⟨ζ ^ i * c, ?_⟩
  rw [map_mul, map_pow, hi, div_mul_cancel₀ _ hc0']

theorem kummer_norm_symm {p : ℕ} (hp : p.Prime) {ζ : F} (hζ : IsPrimitiveRoot ζ p) {a b : F}
    {α β : E} (ha : α ^ p = algebraMap F E a) (hb : β ^ p = algebraMap F E b)
    (hα : α ∉ Set.range (algebraMap F E)) (hβ : β ∉ Set.range (algebraMap F E)) (g : F[X])
    (hg : ∏ j ∈ Finset.range p, aeval (algebraMap F E ζ ^ j * α) g = algebraMap F E b) :
    ∃ h : F[X], ∏ j ∈ Finset.range p, aeval (algebraMap F E ζ ^ j * β) h = algebraMap F E a := by
  have hfirr := irreducible_X_pow_sub_C_of_not_mem_range hp hζ ha hα
  have hqirr := irreducible_X_pow_sub_C_of_not_mem_range hp hζ hb hβ
  obtain ⟨f, hf_def⟩ : ∃ f : F[X], f = X ^ p - C a := ⟨_, rfl⟩
  rw [← hf_def] at hfirr
  have : Fact (Irreducible f) := ⟨hfirr⟩
  have hfe : ∀ x : AdjoinRoot f, aeval x f = x ^ p - algebraMap F (AdjoinRoot f) a := by
    intro x
    rw [congrArg (fun P => aeval x P) hf_def]
    simp
  have hf0 : f ≠ 0 := hfirr.ne_zero
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne_zero
  set r := AdjoinRoot.root f with hr_def
  have hr : r ^ p = algebraMap F (AdjoinRoot f) a := by
    have h0 := AdjoinRoot.aeval_eq (f := f) f
    rw [AdjoinRoot.mk_self, hfe, sub_eq_zero] at h0
    exact h0
  have hσ0 : aeval (algebraMap F (AdjoinRoot f) ζ * r) f = 0 := by
    rw [hfe, mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul, hr, sub_self]
  set σ : AdjoinRoot f →ₐ[F] AdjoinRoot f := AdjoinRoot.liftAlgHom f (Algebra.ofId F _) _ hσ0 with hσ_def
  have hσr : σ r = algebraMap F (AdjoinRoot f) ζ * r := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hσj : ∀ j : ℕ, (σ ^ j) r = algebraMap F (AdjoinRoot f) ζ ^ j * r := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', AlgHom.mul_apply, ih, map_mul, map_pow, AlgHom.commutes, hσr, pow_succ]
      ring
  have hσp : σ ^ p = 1 := by
    apply AdjoinRoot.algHom_ext
    rw [hσj, ← map_pow, hζ.pow_eq_one, map_one, one_mul, AlgHom.one_apply]
  have hι0 : aeval α f = 0 := by
    rw [congrArg (fun P => aeval α P) hf_def]
    simp only [map_sub, map_pow, aeval_X, aeval_C, ha, sub_self]
  set ι : AdjoinRoot f →ₐ[F] E := AdjoinRoot.liftAlgHom f (Algebra.ofId F E) α hι0 with hι_def
  have hιr : ι r = α := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hιinj : Function.Injective ι := ι.toRingHom.injective
  set γ : AdjoinRoot f := aeval r g with hγ_def
  have hιγ : ∀ j : ℕ, ι ((σ ^ j) γ) = aeval (algebraMap F E ζ ^ j * α) g := by
    intro j
    rw [hγ_def, ← aeval_algHom_apply, ← aeval_algHom_apply, hσj, map_mul, map_pow,
      AlgHom.commutes, hιr]
  have hN : ∏ j ∈ Finset.range p, (σ ^ j) γ = algebraMap F (AdjoinRoot f) b := by
    apply hιinj
    rw [map_prod, AlgHom.commutes]
    simp only [hιγ]
    exact hg
  set Y := twistedMulOperator F σ γ with hY_eq_gm_hM
  have hYp : ∀ v, (Y ^ p) v = algebraMap F (AdjoinRoot f) b * v := by
    intro v
    rw [hY_eq_gm_hM, twistedMulOperator_pow, hN, hσp, AlgHom.one_apply]
  set q : F[X] := X ^ p - C b with hq_def
  have hqY : aeval Y q 1 = 0 := by
    rw [hq_def, map_sub, map_pow, aeval_X, aeval_C, LinearMap.sub_apply, hYp,
      Module.algebraMap_end_apply, Algebra.smul_def, sub_self]
  have hdeg : q.degree = (p : ℕ) := by
    rw [hq_def]
    exact degree_X_pow_sub_C hp.pos b
  have : FiniteDimensional F (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
  have hdim : Module.finrank F (AdjoinRoot f) = p := by
    rw [(AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim, hf_def,
      natDegree_X_pow_sub_C]
  obtain ⟨h, hh⟩ := exists_aeval_apply_eq_of_finrank_eq_degree F Y one_ne_zero hqirr hqY hdeg hdim r
  set R : Module.End F (AdjoinRoot f) := LinearMap.mulLeft F r with hR_def
  have hsc : SemiconjBy R Y (ζ⁻¹ • Y) := by
    apply LinearMap.ext
    intro v
    show r * (γ * σ v) = ζ⁻¹ • (γ * σ (r * v))
    rw [map_mul, hσr, Algebra.smul_def, map_inv₀]
    have : algebraMap F (AdjoinRoot f) ζ ≠ 0 := (_root_.map_ne_zero _).2 hζ0
    field_simp
  have key : ∀ n : ℕ, ∃ H : F[X], aeval Y H 1 = r ^ n ∧
      ∀ x : E, aeval x H = ∏ j ∈ Finset.range n, aeval ((algebraMap F E ζ)⁻¹ ^ j * x) h := by
    intro n
    induction n with
    | zero => exact ⟨1, by simp, fun x => by simp⟩
    | succ n ih =>
      obtain ⟨H, hH1, hH2⟩ := ih
      refine ⟨H.comp (C ζ⁻¹ * X) * h, ?_, ?_⟩
      · have hc : aeval Y (C ζ⁻¹ * X) = ζ⁻¹ • Y := by
          rw [map_mul, aeval_C, aeval_X, Algebra.smul_def]
        rw [map_mul, Module.End.mul_apply, hh, aeval_comp, hc]
        have h2 := congrArg (fun T : Module.End F (AdjoinRoot f) => T 1)
          (mul_aeval_eq_aeval_mul_of_semiconjBy F hsc H)
        simp only [Module.End.mul_apply] at h2
        have hR1 : R 1 = r := by rw [hR_def, LinearMap.mulLeft_apply, mul_one]
        rw [hR1] at h2
        rw [← h2, hH1, hR_def, LinearMap.mulLeft_apply, pow_succ']
      · intro x
        rw [map_mul, aeval_comp, hH2, Finset.prod_range_succ']
        simp only [map_mul, aeval_C, aeval_X, pow_zero, one_mul, map_inv₀]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [pow_succ, mul_assoc]
  obtain ⟨Hp, hHp1, hHp2⟩ := key p
  have hdiv : q ∣ Hp - C a := by
    apply dvd_of_irreducible_of_aeval_apply_eq_zero F Y one_ne_zero hqirr hqY
    rw [map_sub, LinearMap.sub_apply, hHp1, hr, aeval_C, Module.algebraMap_end_apply,
      Algebra.smul_def, mul_one, sub_self]
  obtain ⟨k, hk⟩ := hdiv
  have hβq : aeval β q = 0 := by
    rw [hq_def]
    simp only [map_sub, map_pow, aeval_X, aeval_C, hb, sub_self]
  have hfin : aeval β (Hp - C a) = 0 := by
    rw [hk, map_mul, hβq, zero_mul]
  rw [map_sub, aeval_C, sub_eq_zero, hHp2] at hfin
  refine ⟨h, ?_⟩
  have hξ : (algebraMap F E ζ) ^ p = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  rw [← hfin]
  exact (prod_range_inv_pow_eq_prod_range_pow hξ (fun y => aeval (y * β) h)).symm

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.KummerNormSymmetry
