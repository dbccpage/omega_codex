import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.FibreSteps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Quadrics

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open MvPowerSeries Topology MumfordTateTateForms.LG Family Model

variable {K₀ : IntermediateField ℚ ℂ} {n g p l : ℕ} [Fact p.Prime] {J : Type} {Φ : Raw K₀ n g}
  {ι : ℂ →+* ℂ_[p]} {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y y' z : Fin n → ℂ} {Z : LevelRing.Lin n g}

variable (Φ y) in
def regularValue : Φ.Reg →+* ℂ := (Pi.evalRingHom _ y).comp Φ.Reg.val.toRingHom

@[simp] theorem regularValue_apply (f : Φ.Reg) : regularValue Φ y f = f.1 y := rfl

theorem inDisc_refl (h : y ∈ Φ.T) : InDisc Φ ι y y := ⟨h, by simp⟩

theorem inDisc_symm (hz : z ∈ Φ.T) (h : InDisc Φ ι z y) : InDisc Φ ι y z :=
  ⟨hz, fun f hf => by simpa only [map_sub, norm_sub_rev] using h.2 f hf⟩

theorem inDisc_trans (h : InDisc Φ ι z y) (h' : InDisc Φ ι y y') : InDisc Φ ι z y' :=
  ⟨h'.1, fun f hf => by
    rw [← sub_add_sub_cancel _ (f y), map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h'.2 f hf) (h.2 f hf))⟩

namespace Model

theorem norm_le_one_of_isIntegralElem {A : Type} [CommRing A] {φ : A →+* ℂ} {x : ℂ}
    (hx : φ.IsIntegralElem x) (hφ : ∀ a, ‖ι (φ a)‖ ≤ 1) : ‖ι x‖ ≤ 1 := by
  let v := (NormedField.valuation (K := ℂ_[p])).comap ι
  obtain ⟨P, hP, h0⟩ := hx
  exact (Valuation.integer.integers v).mem_of_integral (x := x)
    ⟨P.map (φ.codRestrict v.integer hφ), hP.map _, by rwa [Polynomial.eval₂_map]⟩

theorem coordinate_mem_reg (i : Fin n) : (fun τ => Φ.y τ i) ∈ Φ.Reg :=
  Algebra.subset_adjoin (.inr (.inr ⟨i, rfl⟩))

theorem aeval_mem_reg (P : MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)) :
    (fun τ => MvPolynomial.aeval (Φ.y τ) P) ∈ Φ.Reg := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C]; exact Φ.Reg.algebraMap_mem c
  | add _ _ a b => simp only [map_add]; exact add_mem a b
  | mul_X _ i a => simp only [map_mul, MvPolynomial.aeval_X]; exact mul_mem a (coordinate_mem_reg i)

theorem analyticAt_theta (hΦ : Φ.Fam l) (hy : y ∈ Φ.T) (i u) : AnalyticAt ℂ (Φ.θ i y) u :=
  (hΦ.an.2.2 i (y, u) ⟨hy, trivial⟩).curry_right

theorem analyticAt_form (hΦ : Φ.Fam l) (hy : y ∈ Φ.T) (j u) : AnalyticAt ℂ (form Φ r y j) u :=
  Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analyticAt_theta hΦ hy i u)

theorem eventually_form_ne_zero (hΦ : Φ.Fam l) (hr : IsParameterSystem Φ r) (hy : y ∈ Φ.T) :
    ∀ᶠ u in 𝓝 0, form Φ r y none u ≠ 0 :=
  (analyticAt_form hΦ hy none 0).continuousAt.eventually_ne (by simp [form, hr.value y hy])

theorem sum_mul_ratio (j u) :
    ∑ i, (r j i : ℂ) * ratio Φ r y i u = form Φ r y j u / form Φ r y none u := by
  simp only [ratio, ← mul_div_assoc, ← Finset.sum_div]
  rfl

theorem sum_mul_ratio_sub (hr : IsParameterSystem Φ r) (hy : y ∈ Φ.T) {u} (hu : form Φ r y none u ≠ 0)
    (j) : ∑ i, (r j i : ℂ) * (ratio Φ r y i u - Φ.θ i y 0) = j.elim 0 fun a => parameter Φ r y a u := by
  simp only [mul_sub, Finset.sum_sub_distrib, sum_mul_ratio, hr.value y hy]
  cases j <;> simp [hu, parameter]

end Model

namespace IsGoodFibre

theorem norm_const_le_one (G : IsGoodFibre Φ ι r y Z) (c : IntegersAwayFrom₂ K₀ Φ.b) : ‖ι c‖ ≤ 1 := by
  refine (Subring.closure_le (t := (unitBall ℂ_[p]).comap ι)).2 ?_ c.2
  rintro x (rfl | ⟨-, hx⟩)
  · have : ‖(Φ.b : ℂ_[p])‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
      exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 G.integral.not_dvd
    simp [mem_unitBall, this]
  · exact norm_le_one_of_isIntegralElem hx fun a => by simpa using IsUltrametricDist.norm_intCast_le_one _ a

theorem norm_le_one (G : IsGoodFibre Φ ι r y Z) {f : Fn n} (hf : f ∈ Φ.Reg) : ‖ι (f y)‖ ≤ 1 := by
  let B := (unitBall ℂ_[p]).comap ι
  induction hf using Algebra.adjoin_induction with
  | algebraMap c => exact G.norm_const_le_one c
  | add _ _ _ _ a b => exact B.add_mem a b
  | mul _ _ _ _ a b => exact B.mul_mem a b
  | mem f hf =>
    obtain rfl | rfl | ⟨i, rfl⟩ := hf
    · obtain ⟨l, -, hΦ⟩ := G.fam
      obtain ⟨A, -, -, hA, -, h0⟩ := hΦ.etale
      exact norm_le_one_of_isIntegralElem ⟨A, hA, h0 y G.integral.mem⟩ fun P =>
        MvPolynomial.eval₂_mem (s := B) (fun _ _ => G.norm_const_le_one _) G.integral.norm_y
    · rw [map_inv₀, norm_inv, G.integral.norm_d, inv_one]
    · exact G.integral.norm_y i

theorem ne_two (G : IsGoodFibre Φ ι r y Z) : p ≠ 2 := fun h =>
  let ⟨_, _, hΦ⟩ := G.fam
  G.integral.not_dvd (h ▸ dvd_of_mul_right_dvd hΦ.b_dvd.2.2)

theorem of_inDisc (G : IsGoodFibre Φ ι r z Z) (h : InDisc Φ ι z y) : IsGoodFibre Φ ι r y Z := by
  refine ⟨G.std, G.fam, G.parameters, h.1, G.integral.not_dvd, fun i => ?_, ?_⟩
  · rw [← sub_add_cancel (Φ.y y i) (Φ.y z i), map_add]
    exact (unitBall ℂ_[p]).add_mem (h.2 _ (coordinate_mem_reg i)).le (G.integral.norm_y i)
  · have := (h.2 _ (aeval_mem_reg Φ.d)).trans_eq G.integral.norm_d.symm
    have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne
    rwa [max_eq_right this.le, ← map_add, sub_add_cancel, G.integral.norm_d] at e

theorem exists_radius (G : IsGoodFibre Φ ι r z Z) (h : InDisc Φ ι z y) :
    ∃ ρ < 1, ∀ f ∈ Φ.Reg, ‖ι (f y - f z)‖ ≤ ρ := by
  obtain ⟨s, hs, e⟩ : ∃ s : Set (Fn n), s.Finite ∧ Φ.Reg = Algebra.adjoin _ s :=
    ⟨_, ((Set.finite_range _).insert _).insert _, rfl⟩
  have sub {f} (hf : f ∈ s) : f ∈ Φ.Reg := e ▸ Algebra.subset_adjoin hf
  obtain ⟨ρ, h1, h0, hρ⟩ := ((eventually_ge_nhds one_pos).and
    (hs.eventually_all.2 fun f hf => eventually_ge_nhds (h.2 f (sub hf)))).exists_lt
  let B : Subalgebra (IntegersAwayFrom₂ K₀ Φ.b) (Fn n) :=
    { (congruentPairs ℂ_[p] h0).comap
        ((ι.comp (Pi.evalRingHom (fun _ => ℂ) z)).prod (ι.comp (Pi.evalRingHom (fun _ => ℂ) y))) with
      algebraMap_mem' := fun c => ⟨⟨G.norm_const_le_one c, G.norm_const_le_one c⟩, by simpa⟩ }
  have le : Φ.Reg ≤ B := e ▸ Algebra.adjoin_le fun f hf =>
    ⟨⟨G.norm_le_one (sub hf), (G.of_inDisc h).norm_le_one (sub hf)⟩, by simpa using hρ f hf⟩
  exact ⟨ρ, h1, fun f hf => by simpa using (le hf).2⟩

theorem analyticAt_theta (G : IsGoodFibre Φ ι r y Z) (i u) : AnalyticAt ℂ (Φ.θ i y) u :=
  Model.analyticAt_theta G.fam.choose_spec.2 G.integral.mem i u

theorem analyticAt_form (G : IsGoodFibre Φ ι r y Z) (j u) : AnalyticAt ℂ (form Φ r y j) u :=
  Model.analyticAt_form G.fam.choose_spec.2 G.integral.mem j u

theorem form_zero (G : IsGoodFibre Φ ι r y Z) (j) : form Φ r y j 0 = if j = none then 1 else 0 :=
  G.parameters.value y G.integral.mem j

theorem eventually_form_ne_zero (G : IsGoodFibre Φ ι r y Z) : ∀ᶠ u in 𝓝 0, form Φ r y none u ≠ 0 :=
  Model.eventually_form_ne_zero G.fam.choose_spec.2 G.parameters G.integral.mem

end IsGoodFibre

variable (Φ r) in
structure IsQuadrics (E : Quadrics Φ.Reg Φ.ι g) : Prop where
  origin_eq : ∀ y ∈ Φ.T, ∀ i, (E.origin i).1 y = Φ.θ i y 0
  solves : ∀ y ∈ Φ.T, ∀ u, form Φ r y none u ≠ 0 →
    E.Solves (regularValue Φ y) (fun a => parameter Φ r y a u) fun i => ratio Φ r y i u

theorem exists_isQuadrics (hΦ : Φ.Fam l) (hr : IsParameterSystem Φ r) : ∃ E, IsQuadrics Φ r E := by
  obtain ⟨o, _, ho⟩ := hΦ.zero
  choose c m H using hr.quadric
  refine ⟨⟨o, fun i a => m i (some a), c⟩, fun y hy i => ((ho y hy).1 i).symm, fun y hy u hu i => ?_⟩
  obtain ⟨hq, hv⟩ := H i y hy
  have e := hv fun i => ratio Φ r y i u - Φ.θ i y 0
  simp only [sum_mul_ratio_sub hr hy hu, Fintype.sum_option, Option.elim, mul_zero, zero_add] at e
  have e' : ∑ s, (c i s).1 y * (ratio Φ r y s.1 u * ratio Φ r y s.2 u) = 0 := by
    simp only [ratio, div_mul_div_comm]
    simp only [← mul_div_assoc, ← Finset.sum_div, hq, zero_div]
  simp only [regularValue_apply, ← (ho y hy).1]
  rw [e, add_comm, sub_eq_add_neg, add_right_inj, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  refine Eq.trans ?_ (sub_eq_zero.2 (e'.trans (hq 0).symm))
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

end MainClauses.AnabelianReciprocity.ProP.Comparison
