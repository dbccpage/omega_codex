import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Maximum

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
open Matrix Filter MumfordTateTateForms MumfordTateTateForms.LG Comparison
open MvPowerSeries

variable {K₀ : IntermediateField ℚ ℂ} {n g p d e : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ →+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y : Fin n → ℂ} {Z : LevelRing.Lin n g}
  {𝓖 : Filter (Fin g → ℂ)} {s f f' : (Fin g → ℂ) → ℂ} {M : ℝ} {F : ThetaLaw ℂ_[p] g}
  {U : Φ.ι → MvPowerSeries (Fin g) ℂ_[p]} {h : MvPowerSeries (Fin g) ℂ_[p]}

theorem eventually_exists_theta (G : IsGoodFibre Φ ι r y Z) (P : MvPolynomial Φ.ι ℂ) :
    ∀ᶠ e in atTop, ∃ s ∈ LevelRing.Th Φ y e, ∀ u, form Φ r y none u ≠ 0 →
      MvPolynomial.eval (fun i => ratio Φ r y i u) P = s u / form Φ r y none u ^ e := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact .of_forall fun e => ⟨_, const_mul_mem_theta c (pow_mem_theta (form_mem_theta G none) e),
      fun u h0 => by simp [h0]⟩
  | add P Q hP hQ =>
    filter_upwards [hP, hQ] with e ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    exact ⟨_, add_mem_theta hs hs', fun u h0 => by rw [map_add, h u h0, h' u h0, add_div]⟩
  | mul_X P i hP =>
    rw [← map_add_atTop_eq_nat 1, eventually_map]
    filter_upwards [hP] with e ⟨s, hs, h⟩
    exact ⟨_, mul_mem_theta hs (coordinate_mem_theta G i), fun u h0 => by
      rw [map_mul, h u h0, MvPolynomial.eval_X, ratio, div_mul_div_comm, pow_succ]⟩

theorem exists_polynomial (G : IsGoodFibre Φ ι r y Z) (hs : s ∈ LevelRing.Th Φ y e) :
    ∃ P : MvPolynomial Φ.ι ℂ, ∀ u, form Φ r y none u ≠ 0 →
      MvPolynomial.eval (fun i => ratio Φ r y i u) P = s u / form Φ r y none u ^ e := by
  obtain ⟨l, hl, hΦ⟩ := G.fam
  have := Fact.mk hl
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.lt_two_pow_self (n := e)).le
  have H := mul_mem_theta hs (pow_mem_theta (form_mem_theta G none) k)
  rw [← hk, PeriodBoundSiegelFamilies.span _ _ _ Φ Z 0 l G.std hΦ y G.integral.mem, hk] at H
  obtain ⟨P, hP, E⟩ := H
  refine ⟨P, fun u h0 => ?_⟩
  have : (fun i => ratio Φ r y i u) = (form Φ r y none u)⁻¹ • fun i => Φ.θ i y u := by
    ext; simp [ratio, div_eq_inv_mul]
  rw [this, LevelRing.D.eval_smul hP, show MvPolynomial.eval _ P = _ from congrFun E u, inv_pow, pow_add]
  field_simp

def double (F : ThetaLaw ℂ_[p] g) (a : Fin g) : MvPowerSeries (Fin g) ℂ_[p] :=
  subst (Sum.elim X X) (F.add a)

theorem constantCoeff_diagonal (i : Fin g ⊕ Fin g) :
    constantCoeff (Sum.elim X X i : MvPowerSeries (Fin g) ℂ_[p]) = 0 := by cases i <;> simp

theorem boundedBy_diagonal {q : MvPowerSeries (Fin g ⊕ Fin g) ℂ_[p]} (hq : BoundedBy M q) :
    BoundedBy M (subst (Sum.elim X X) q : MvPowerSeries (Fin g) ℂ_[p]) :=
  hq.subst constantCoeff_diagonal fun i d => by
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, coeff_X] <;> split_ifs <;> simp

theorem constantCoeff_double (hF : IsModel Φ ι r y F U) (a) : constantCoeff (double F a) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero constantCoeff_diagonal)
    constantCoeff_diagonal (hF.isOver_top.constantCoeff_add a)

theorem subst_coboundary (hF : IsModel Φ ι r y F U) (h : MvPowerSeries (Fin g) ℂ_[p]) :
    subst (Sum.elim X X) (F.coboundary h) = subst (double F) h - h - h := by
  have D := hasSubst_of_constantCoeff_zero (constantCoeff_diagonal (g := g) (p := p))
  rw [ThetaLaw.coboundary, subst_sub D, subst_sub D, left, right,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hF.isOver_top.constantCoeff_add) D,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (by simp)) D,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (by simp)) D]
  simp only [subst_X D, Sum.elim_inl, Sum.elim_inr, subst_self]
  rfl

theorem hasExpansion_double (G : IsGoodFibre Φ ι r y Z) (hF : IsModel Φ ι r y F U)
    (E : HasExpansion Φ ι r y f h) : HasExpansion Φ ι r y (fun u => f (u + u)) (subst (double F) h) := by
  have A : AnalyticAt ℂ (fun u : Fin g → ℂ => u + u) 0 := by fun_prop
  choose ψ hψ using fun a => G.exists_hasExpansion (f := fun u => parameter Φ r y a (u + u))
    ((G.hasExpansion_parameter a).analyticAt.comp_of_eq A (add_zero 0))
  suffices ψ = double F from this ▸ E.comp A (add_zero 0) hψ
  have L := hF.hasExpansion_log G
  have T : Comparison.IsTangent F.log :=
    ⟨fun a => by simp [(L a).constantCoeff_eq], hF.isOver_top.coeff_log⟩
  have h1 : HasSubst ψ := hasSubst_of_constantCoeff_zero fun a => by
    simp [(hψ a).constantCoeff_eq, parameter, G.form_zero]
  have h2 := hasSubst_of_constantCoeff_zero (constantCoeff_double hF)
  have h3 := hasSubst_of_constantCoeff_zero T.constantCoeff_eq
  funext a
  obtain ⟨q, hq⟩ := T.bijective.2 (X a)
  rw [← subst_X (R := ℂ_[p]) h1 a, ← subst_X (R := ℂ_[p]) h2 a, ← hq, subst_comp_subst_apply h3 h1,
    subst_comp_subst_apply h3 h2]
  congr 1
  funext k
  rw [((L k).comp A (add_zero 0) hψ).unique ((L k).add (L k)) (.of_forall fun _ => rfl)]
  have := subst_coboundary hF (F.log k)
  rw [ThetaLaw.coboundary, hF.isOver_top.log_add, add_sub_cancel_left,
    subst_sub (hasSubst_of_constantCoeff_zero constantCoeff_diagonal)] at this
  linear_combination this

theorem constantCoeff_pderiv_log (hF : IsModel Φ ι r y F U) (a k) :
    constantCoeff (pderiv k (F.log a)) = if a = k then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
  simp [hF.isOver_top.coeff_log]

theorem constantCoeff_pderiv_eq (G : IsGoodFibre Φ ι r y Z) (hF : IsModel Φ ι r y F U)
    (E : HasExpansion Φ ι r y f h) (k) : constantCoeff (pderiv k h) = ι (pd k f 0) := by
  choose q hq using fun a => G.exists_hasExpansion ((hasTaylor E.analyticAt).pd a).1
  simp [E.pderiv_eq hq (hF.hasExpansion_log G), constantCoeff_pderiv_log hF, (hq k).constantCoeff_eq]

variable (Φ ι r y) in
def GaussLE (M : ℝ) (f : (Fin g → ℂ) → ℂ) : Prop := ∃ h, HasExpansion Φ ι r y f h ∧ BoundedBy M h

namespace GaussLE

theorem congr (H : GaussLE Φ ι r y M f) (E : ∀ᶠ u in nhds 0, f u = f' u) : GaussLE Φ ι r y M f' :=
  H.imp fun _ h => ⟨h.1.congr E, h.2⟩

theorem mul : GaussLE Φ ι r y 1 f → GaussLE Φ ι r y M f' → GaussLE Φ ι r y M fun u => f u * f' u
  | ⟨_, E, B⟩, ⟨_, E', B'⟩ => ⟨_, E.mul E', one_mul M ▸ B.mul B'⟩

theorem pow (k : ℕ) : GaussLE Φ ι r y 1 f → GaussLE Φ ι r y 1 fun u => f u ^ k
  | ⟨_, E, B⟩ => ⟨_, E.pow k, Series.isBound_boundedBy.pow_of_one B k⟩

theorem combination (G : IsGoodFibre Φ ι r y Z) {J : Type} [Fintype J] {c : J → ℂ}
    {f : J → (Fin g → ℂ) → ℂ} (hc : ∀ j, ‖ι (c j)‖ ≤ 1) (H : ∀ j, GaussLE Φ ι r y 1 (f j)) :
    GaussLE Φ ι r y 1 fun u => ∑ j, c j * f j u := by
  choose h E B using H
  exact ⟨_, G.hasExpansion_sum _ fun j => (E j).const_mul _, Series.isBound_boundedBy.sum zero_le_one
    fun j _ d => by simpa using mul_le_mul (hc j) (B j d) (norm_nonneg _) zero_le_one⟩

theorem double (G : IsGoodFibre Φ ι r y Z) (hF : IsModel Φ ι r y F U) :
    GaussLE Φ ι r y M f → GaussLE Φ ι r y M fun u => f (u + u)
  | ⟨_, E, B⟩ => ⟨_, hasExpansion_double G hF E, B.subst (constantCoeff_double hF) fun a =>
    boundedBy_diagonal fun d => (hF.isOver_top.add_mem a d).2⟩

theorem form_double (G : IsGoodFibre Φ ι r y Z) (hF : IsModel Φ ι r y F U) :
    GaussLE Φ ι r y 1 fun u => form Φ r y none (u + u) / form Φ r y none u ^ 4 := by
  obtain ⟨l, -, hΦ⟩ := G.fam
  have R (i) : GaussLE Φ ι r y 1 (ratio Φ r y i) := ⟨_, hF.hasExpansion_ratio G i, hF.boundedBy i⟩
  have A (i j) : GaussLE Φ ι r y 1 fun u => Φ.θ i y (u + u) * Φ.θ j y (u - u) / form Φ r y none u ^ 4 := by
    obtain ⟨c, hc⟩ := hΦ.add i j
    refine (combination G (fun s => G.norm_le_one (c s).2) fun s =>
      ((R s.1).mul (R s.2.1)).mul ((R s.2.2.1).mul (R s.2.2.2))).congr (.of_forall fun u => ?_)
    rw [hc y G.integral.mem, Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by simp only [ratio]; ring
  have hr (i) := G.norm_const_le_one (r none i)
  refine (combination G hr fun i => combination G hr (A i)).congr (.of_forall fun u => ?_)
  simp only [← mul_div_assoc, ← Finset.sum_div, sub_self]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_left_comm _ (Φ.θ i y (u + u)), ← Finset.mul_sum, G.parameters.value y G.integral.mem]
  simp [mul_comm]

variable {ι : ℂ ≃+* ℂ_[p]}

theorem eventually (H : GaussLE Φ (ι : ℂ →+* ℂ_[p]) r y M fun u => s u / form Φ r y none u ^ e)
    (hK : GaussNormBound p) (G : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y Z)
    (hF : IsModel Φ (ι : ℂ →+* ℂ_[p]) r y F U) (h𝓖 : IsGenericFilter Φ (ι : ℂ →+* ℂ_[p]) y 𝓖)
    (hs : s ∈ LevelRing.Th Φ y e) : (∀ᶠ u in 𝓖, ‖ι (s u / form Φ r y none u ^ e)‖ ≤ M) ∧
      (M = 1 → s 0 = 1 → ∀ᶠ u in 𝓖, ‖ι (s u / form Φ r y none u ^ e)‖ = 1) := by
  obtain ⟨P, hP⟩ := exists_polynomial G hs
  obtain ⟨h, E, B⟩ := H
  obtain rfl := (G.hasExpansion_eval (hF.hasExpansion_ratio G) P).unique E
    (G.eventually_form_ne_zero.mono hP)
  obtain ⟨h1, h2⟩ := hK _ _ _ Φ ι r y Z G F U 𝓖 P hF h𝓖
  refine ⟨?_, fun hM h0 => ?_⟩
  · filter_upwards [h1 M B, eventually_form_ne_zero G h𝓖] with u hu h0 using hP u h0 ▸ hu
  · filter_upwards [h2 (hM ▸ B) (by rw [E.constantCoeff_eq]; simp [h0, G.form_zero]),
      eventually_form_ne_zero G h𝓖] with u hu h0 using hP u h0 ▸ hu

end GaussLE
end MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
