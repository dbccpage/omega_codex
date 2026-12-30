import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.GoodFibre
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Taylor

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open MvPowerSeries Topology MumfordTateTateForms.LG Family Model

variable {K₀ : IntermediateField ℚ ℂ} {n g p l : ℕ} [Fact p.Prime] {J : Type} {Φ : Raw K₀ n g}
  {ι : ℂ →+* ℂ_[p]} {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y y' z : Fin n → ℂ} {Z : LevelRing.Lin n g}

variable (Φ ι r y) in
structure HasExpansion (f : (Fin g → ℂ) → ℂ) (h : MvPowerSeries (Fin g) ℂ_[p]) : Prop where
  good : ∃ Z, IsGoodFibre Φ ι r y Z
  analyticAt : AnalyticAt ℂ f 0
  expands : Expands Φ ι r y h f

variable {f f' : (Fin g → ℂ) → ℂ} {h h' : MvPowerSeries (Fin g) ℂ_[p]} {P : MvPowerSeries (Fin g) ℂ}

theorem Model.hasTaylor_form (hΦ : Φ.Fam l) (hy : y ∈ Φ.T) (j) :
    HasTaylor (form Φ r y j) (∑ i, C (r j i : ℂ) * MumfordTateTateForms.tc (Φ.θ i y)) :=
  .sum _ fun i => (hasTaylor (analyticAt_theta hΦ hy i 0)).const_mul _

theorem Model.partialDeriv_form_zero (hΦ : Φ.Fam l) (hr : IsParameterSystem Φ r) (hy : y ∈ Φ.T) (j k) :
    MumfordTateTateForms.pd k (form Φ r y j) 0 = if j = some k then 1 else 0 := by
  have e (i) := ((hasTaylor (analyticAt_theta hΦ hy i 0)).pd k).constantCoeff_eq
  rw [← ((hasTaylor_form hΦ hy j).pd k).constantCoeff_eq, ← hr.deriv y hy]
  simp [e]

namespace IsGoodFibre

theorem analyticAt_div_form (G : IsGoodFibre Φ ι r y Z) (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (fun u => f u / form Φ r y none u) 0 :=
  hf.div (G.analyticAt_form _ _) (by simp [G.form_zero])

theorem analyticAt_parameter (G : IsGoodFibre Φ ι r y Z) (a) : AnalyticAt ℂ (parameter Φ r y a) 0 :=
  G.analyticAt_div_form (G.analyticAt_form _ _)

theorem isTangent (G : IsGoodFibre Φ ι r y Z) :
    IsTangent fun a => map ι (MumfordTateTateForms.tc (parameter Φ r y a)) := by
  have t (j) := hasTaylor (G.analyticAt_form j 0)
  have e (a) : MumfordTateTateForms.tc (parameter Φ r y a) = _ :=
    ((t (some a)).div (t none) (by simp [G.form_zero])).tc_eq
  have h0 (j) := (t j).constantCoeff_eq.trans (G.form_zero j)
  have h1 (j k) := ((t j).pd k).constantCoeff_eq.trans
    (partialDeriv_form_zero G.fam.choose_spec.2 G.parameters G.integral.mem j k)
  exact IsTangent.map ⟨by simp [e, h0], by simp [e, ← constantCoeff_pderiv, h0, h1]⟩ ι

def expansion (G : IsGoodFibre Φ ι r y Z) : MvPowerSeries (Fin g) ℂ →+* MvPowerSeries (Fin g) ℂ_[p] :=
  G.isTangent.expand.toRingHom.comp (map ι)

theorem expansion_apply (G : IsGoodFibre Φ ι r y Z) : G.expansion P = G.isTangent.expand (map ι P) := rfl

theorem hasExpansion (G : IsGoodFibre Φ ι r y Z) (t : HasTaylor f P) :
    HasExpansion Φ ι r y f (G.expansion P) :=
  ⟨⟨Z, G⟩, t.1, by rw [Expands, expansion_apply, IsTangent.subst_expand, t.2]⟩

theorem eq_of_expands (G : IsGoodFibre Φ ι r y Z) (e : Expands Φ ι r y h f)
    (e' : Expands Φ ι r y h' f) : h = h' := G.isTangent.bijective.1 (e.trans e'.symm)

theorem exists_hasTaylor (G : IsGoodFibre Φ ι r y Z) (e : HasExpansion Φ ι r y f h) :
    ∃ P, HasTaylor f P ∧ h = G.expansion P :=
  ⟨_, hasTaylor e.2, G.eq_of_expands e.3 (G.hasExpansion (hasTaylor e.2)).3⟩

theorem exists_hasExpansion (G : IsGoodFibre Φ ι r y Z) (hf : AnalyticAt ℂ f 0) :
    ∃ h, HasExpansion Φ ι r y f h := ⟨_, G.hasExpansion (hasTaylor hf)⟩

theorem hasExpansion_const (G : IsGoodFibre Φ ι r y Z) (c : ℂ) :
    HasExpansion Φ ι r y (fun _ => c) (C (ι c)) := by
  simpa only [expansion_apply, map_C, algHom_C] using G.hasExpansion (hasTaylor_const c)

theorem hasExpansion_parameter (G : IsGoodFibre Φ ι r y Z) (a : Fin g) :
    HasExpansion Φ ι r y (parameter Φ r y a) (X a) :=
  ⟨⟨Z, G⟩, G.analyticAt_parameter a, subst_X G.isTangent.hasSubst a⟩

theorem hasExpansion_sum (G : IsGoodFibre Φ ι r y Z) (s : Finset J) {f : J → (Fin g → ℂ) → ℂ}
    {h : J → MvPowerSeries (Fin g) ℂ_[p]} (e : ∀ j, HasExpansion Φ ι r y (f j) (h j)) :
    HasExpansion Φ ι r y (fun u => ∑ j ∈ s, f j u) (∑ j ∈ s, h j) := by
  choose P t hP using fun j => G.exists_hasTaylor (e j)
  simpa only [hP, map_sum] using G.hasExpansion (.sum s t)

theorem hasExpansion_prod (G : IsGoodFibre Φ ι r y Z) (s : Finset J) {f : J → (Fin g → ℂ) → ℂ}
    {h : J → MvPowerSeries (Fin g) ℂ_[p]} (e : ∀ j, HasExpansion Φ ι r y (f j) (h j)) :
    HasExpansion Φ ι r y (fun u => ∏ j ∈ s, f j u) (∏ j ∈ s, h j) := by
  choose P t hP using fun j => G.exists_hasTaylor (e j)
  simpa only [hP, map_prod] using G.hasExpansion (.prod s t)

end IsGoodFibre

namespace HasExpansion

theorem constantCoeff_eq (e : HasExpansion Φ ι r y f h) : constantCoeff h = ι (f 0) := by
  obtain ⟨Z, G⟩ := e.good
  obtain ⟨P, t, rfl⟩ := G.exists_hasTaylor e
  rw [G.expansion_apply, IsTangent.constantCoeff_expand, constantCoeff_map, t.constantCoeff_eq]

theorem congr (e : HasExpansion Φ ι r y f h) (hf : ∀ᶠ u in 𝓝 0, f u = f' u) :
    HasExpansion Φ ι r y f' h := ⟨e.1, e.2.congr hf, by rw [Expands, ← MumfordTateTateForms.taylorSeries_congr₂ hf]; exact e.3⟩

theorem unique (e : HasExpansion Φ ι r y f h) (e' : HasExpansion Φ ι r y f' h')
    (hf : ∀ᶠ u in 𝓝 0, f u = f' u) : h = h' := e.good.choose_spec.eq_of_expands (e.congr hf).3 e'.3

theorem eventuallyEq (e : HasExpansion Φ ι r y f h) (e' : HasExpansion Φ ι r y f' h) : f =ᶠ[𝓝 0] f' :=
  (hasTaylor e.2).eventuallyEq ⟨e'.2, ext fun d => ι.injective (congrArg (coeff d) (e'.3.symm.trans e.3))⟩

theorem add (e : HasExpansion Φ ι r y f h) (e' : HasExpansion Φ ι r y f' h') :
    HasExpansion Φ ι r y (fun u => f u + f' u) (h + h') := by
  obtain ⟨Z, G⟩ := e.good
  obtain ⟨P, t, rfl⟩ := G.exists_hasTaylor e
  obtain ⟨P', t', rfl⟩ := G.exists_hasTaylor e'
  simpa only [map_add] using G.hasExpansion (t.add t')

theorem mul (e : HasExpansion Φ ι r y f h) (e' : HasExpansion Φ ι r y f' h') :
    HasExpansion Φ ι r y (fun u => f u * f' u) (h * h') := by
  obtain ⟨Z, G⟩ := e.good
  obtain ⟨P, t, rfl⟩ := G.exists_hasTaylor e
  obtain ⟨P', t', rfl⟩ := G.exists_hasTaylor e'
  simpa only [map_mul] using G.hasExpansion (t.mul t')

theorem const_mul (e : HasExpansion Φ ι r y f h) (c : ℂ) :
    HasExpansion Φ ι r y (fun u => c * f u) (ι c • h) := by
  rw [smul_eq_C_mul]
  exact (e.good.choose_spec.hasExpansion_const c).mul e

theorem neg (e : HasExpansion Φ ι r y f h) : HasExpansion Φ ι r y (fun u => -f u) (-h) := by
  simpa [smul_eq_C_mul] using e.const_mul (-1)

theorem sub (e : HasExpansion Φ ι r y f h) (e' : HasExpansion Φ ι r y f' h') :
    HasExpansion Φ ι r y (fun u => f u - f' u) (h - h') := by
  simpa only [sub_eq_add_neg] using e.add e'.neg

theorem pow (e : HasExpansion Φ ι r y f h) (m : ℕ) :
    HasExpansion Φ ι r y (fun u => f u ^ m) (h ^ m) := by
  simpa using e.good.choose_spec.hasExpansion_prod (Finset.range m) fun _ => e

theorem inv (e : HasExpansion Φ ι r y f h) (h0 : f 0 ≠ 0) :
    HasExpansion Φ ι r y (fun u => (f u)⁻¹) h⁻¹ := by
  obtain ⟨Z, G⟩ := e.good
  obtain ⟨P, t, rfl⟩ := G.exists_hasTaylor e
  convert G.hasExpansion (t.inv h0)
  rw [MvPowerSeries.inv_eq_iff_mul_eq_one (by simpa [e.constantCoeff_eq]), ← map_mul,
    MvPowerSeries.inv_mul_cancel _ (t.constantCoeff_eq ▸ h0), map_one]

theorem div (e : HasExpansion Φ ι r y f h) (e' : HasExpansion Φ ι r y f' h') (h0 : f' 0 ≠ 0) :
    HasExpansion Φ ι r y (fun u => f u / f' u) (h * h'⁻¹) := e.mul (e'.inv h0)

theorem eq_expand (e : HasExpansion Φ ι r y f h) (G : IsGoodFibre Φ ι r y Z) (t : HasTaylor f P) :
    h = G.isTangent.expand (map ι P) := G.eq_of_expands e.3 (G.hasExpansion t).3

theorem pd (e : HasExpansion Φ ι r y f h) {k : Fin g} {M : Fin g → MvPowerSeries (Fin g) ℂ_[p]}
    (hM : ∀ a, HasExpansion Φ ι r y (MumfordTateTateForms.pd k (parameter Φ r y a)) (M a)) :
    HasExpansion Φ ι r y (MumfordTateTateForms.pd k f) (∑ a, pderiv a h * M a) := by
  obtain ⟨Z, G⟩ := e.good
  obtain ⟨P, t, rfl⟩ := G.exists_hasTaylor e
  have := G.hasExpansion (t.pd k)
  rw [G.expansion_apply, map_pderiv, IsTangent.expand_pderiv] at this
  simpa only [fun a => (hM a).eq_expand G ((hasTaylor (G.analyticAt_parameter a)).pd k),
    G.expansion_apply, map_pderiv] using this

theorem pderiv_eq (e : HasExpansion Φ ι r y f h) {d L : Fin g → MvPowerSeries (Fin g) ℂ_[p]}
    (hd : ∀ k, HasExpansion Φ ι r y (MumfordTateTateForms.pd k f) (d k))
    (hL : ∀ k, HasExpansion Φ ι r y (fun u => u k) (L k)) (a : Fin g) :
    pderiv a h = ∑ k, d k * pderiv a (L k) := by
  obtain ⟨Z, G⟩ := e.good
  obtain ⟨P, t, rfl⟩ := G.exists_hasTaylor e
  rw [G.expansion_apply, IsTangent.pderiv_expand]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hd k).eq_expand G (t.pd k), (hL k).eq_expand G (hasTaylor_apply k), map_pderiv, map_X,
    IsTangent.expand_X]

theorem comp (e : HasExpansion Φ ι r y f h) {φ : (Fin g → ℂ) → Fin g → ℂ}
    {ψ : Fin g → MvPowerSeries (Fin g) ℂ_[p]} (hφ : AnalyticAt ℂ φ 0) (h0 : φ 0 = 0)
    (hψ : ∀ a, HasExpansion Φ ι r y (fun u => parameter Φ r y a (φ u)) (ψ a)) :
    HasExpansion Φ ι r y (fun u => f (φ u)) (subst ψ h) := by
  obtain ⟨Z, G⟩ := e.good
  have t (i) := hasTaylor (analyticAt_pi_iff.1 hφ i)
  have sφ : HasSubst fun i => MumfordTateTateForms.tc fun u => φ u i :=
    hasSubst_of_constantCoeff_zero fun i => by simp [(t i).constantCoeff_eq, h0]
  have sψ : HasSubst ψ := hasSubst_of_constantCoeff_zero fun a => by
    simp [(hψ a).constantCoeff_eq, h0, parameter, G.form_zero]
  have c := (hasTaylor e.2).comp t h0
  refine ⟨e.1, c.1, ?_⟩
  rw [Expands, c.2, map_subst sφ, ← e.3, subst_comp_subst_apply sψ G.isTangent.hasSubst,
    subst_comp_subst_apply G.isTangent.hasSubst (sφ.map ι)]
  refine congrArg (subst · h) (funext fun a => ?_)
  rw [(hψ a).3, ((hasTaylor (G.analyticAt_parameter a)).comp t h0).2, map_subst sφ]

end HasExpansion

theorem IsGoodFibre.hasExpansion_eval (G : IsGoodFibre Φ ι r y Z) {f : J → (Fin g → ℂ) → ℂ}
    {h : J → MvPowerSeries (Fin g) ℂ_[p]} (e : ∀ j, HasExpansion Φ ι r y (f j) (h j))
    (q : MvPolynomial J ℂ) : HasExpansion Φ ι r y (fun u => MvPolynomial.eval (fun j => f j u) q)
      (MvPolynomial.aeval h (q.map ι)) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C, MvPolynomial.map_C, MvPolynomial.aeval_C]; exact G.hasExpansion_const c
  | add _ _ a b => simpa only [map_add] using a.add b
  | mul_X _ j a =>
    simpa only [map_mul, MvPolynomial.eval_X, MvPolynomial.map_X, MvPolynomial.aeval_X] using a.mul (e j)

variable (Φ ι r y Z) in
structure Model.IsCoordinates (U : Φ.ι → MvPowerSeries (Fin g) ℂ_[p]) : Prop where
  good : IsGoodFibre Φ ι r y Z
  expands : ∀ i, Expands Φ ι r y (U i) (ratio Φ r y i)

namespace Model.IsCoordinates
variable {U : Φ.ι → MvPowerSeries (Fin g) ℂ_[p]} (H : IsCoordinates Φ ι r y Z U)
include H

theorem hasExpansion (i) : HasExpansion Φ ι r y (ratio Φ r y i) (U i) :=
  ⟨⟨Z, H.good⟩, H.good.analyticAt_div_form (H.good.analyticAt_theta i 0), H.expands i⟩

theorem constantCoeff_eq (i) : constantCoeff (U i) = ι (Φ.θ i y 0) := by
  simp [(H.hasExpansion i).constantCoeff_eq, ratio, H.good.form_zero]

theorem sum_none : ∑ i, ι (r none i) • U i = 1 := by
  simpa only [map_one] using
    (H.good.hasExpansion_sum .univ fun i => (H.hasExpansion i).const_mul (r none i)).unique
      (H.good.hasExpansion_const 1)
      (H.good.eventually_form_ne_zero.mono fun u hu => by rw [sum_mul_ratio, div_self hu])

theorem sum_some (a) : ∑ i, ι (r (some a) i) • U i = X a :=
  (H.good.hasExpansion_sum .univ fun i => (H.hasExpansion i).const_mul _).unique
    (H.good.hasExpansion_parameter a) (.of_forall (sum_mul_ratio _))

theorem solves {E} (hE : IsQuadrics Φ r E) : E.Solves (C.comp (ι.comp (regularValue Φ y))) X U := by
  have G := H.good
  have c (f) := G.hasExpansion_const (regularValue Φ y f)
  have v (i) := (H.hasExpansion i).sub (c (E.origin i))
  exact fun i => (v i).unique
    ((G.hasExpansion_sum _ fun a => (c _).mul (G.hasExpansion_parameter a)).sub
      (G.hasExpansion_sum _ fun s : Φ.ι × Φ.ι => (c _).mul ((v s.1).mul (v s.2))))
    (G.eventually_form_ne_zero.mono fun u hu => hE.solves y G.integral.mem u hu i)

theorem boundedBy (i) : BoundedBy 1 (U i) := by
  obtain ⟨E, hE⟩ := exists_isQuadrics H.good.fam.choose_spec.2 H.good.parameters
  exact (H.solves hE).hasCoeffsIn (S := unitBall ℂ_[p])
    (by simp [H.constantCoeff_eq, hE.origin_eq y H.good.integral.mem])
    (fun f => H.good.norm_le_one f.2) hasCoeffsIn_X i

end Model.IsCoordinates

end MainClauses.AnabelianReciprocity.ProP.Comparison
