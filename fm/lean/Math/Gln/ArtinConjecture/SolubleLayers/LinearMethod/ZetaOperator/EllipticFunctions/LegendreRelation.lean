import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.WeilPairing
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Filter Topology PowerSeries NumberField IsDedekindDomain
open scoped Real ComplexConjugate
namespace ArtinSoluble.L.Op.EllipticFunctions
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {s : Bool} {Ω : ℂ_[p]}

namespace Leg
open LazardHondaQuasiLogarithm
variable {ζ : ℂ → ℂ} {g : ℂ_[p]⟦X⟧}

theorem dLg : constantCoeff (CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0)) ≠ 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, show coeff (0 + 1) (HondaQuasiLog₂ p 0) = 1 by simpa using cLg (p := p) 0 0]
  simp

theorem exists_prim (b : ℂ_[p]⟦X⟧) (u : ℂ_[p]) : ∃ g, der 𝔈 s g = b ∧ constantCoeff g = u := by
  obtain ⟨g, d, c⟩ : ∃ g, CompatibilityTheory.PowerSeries.derivative ℂ_[p] g = (𝔈.per s s • b) * CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0) ∧ constantCoeff g = u := by
    generalize (𝔈.per s s • b) * _ = h
    exact ⟨.mk fun n => if n = 0 then u else coeff (n - 1) h / n, by ext n; simp [coeff_derivative, Nat.cast_add_one_ne_zero], by simp⟩
  exact ⟨g, by rw [der, d, mul_assoc, PowerSeries.mul_inv_cancel _ dLg, mul_one, inv_smul_smul₀ (𝔈.per_ne_zero s s)], c⟩

variable (𝔈 s) in
theorem le_lev (c : Conv g) {B} : SeriesBoundedBy g B ↔ ∀ x, ‖ev g (lev 𝔈 s x)‖ ≤ B :=
  c.le_iff.trans ⟨fun h x => h _ (norm_levelPoint_lt_one x), fun h _ hu => let ⟨x, e⟩ := (range_lev 𝔈 s).ge hu; e ▸ h x⟩

theorem mul_rule (P : IsParam Q s Ω) (n : Nice Q s 1 ζ) (cg : Conv g) {A} (l : SeriesBoundedBy (der 𝔈 s g) A) (g0 : constantCoeff g = -Q.ι (ζ 0))
    (dg : ∀ a ∈ pInt p k, Ω * ev (der 𝔈 s g) (tor 𝔈 s (Q.e a)) = Q.ι (deriv ζ (Q.emb s a))) {c : k} (hc : IsIntegral ℤ c) :
    let D x := ev g (lev 𝔈 s (Q.e c • x)) - Q.ι (conj (Q.emb s c)) * ev g (lev 𝔈 s x)
    (∃ B, ∀ x, ‖D x‖ ≤ B) ∧ ∀ a ∈ pInt p k, D (Q.e a • 𝔈.ξ s) = Q.ι (conj (Q.emb s c) * ζ (Q.emb s a) - ζ (Q.emb s c * Q.emb s a)) := by
  intro D
  have m := mem_pInt (p := p) hc
  have nf : Nice Q s 0 fun z => conj (Q.emb s c) * ζ z - ζ (Q.emb s c * z) :=
    ⟨fun z => .sub (.mul (.const _ _) (n.mero z)) ((n.mero _).comp_analyticAt (by fun_prop)),
      fun z r => (analyticAt_const.mul (n.an z r)).sub ((n.an _ (r.mul m)).comp (by fun_prop)), fun x hx z r => by
      rw [mul_add (Q.emb s c), ← map_mul, n.per x hx z r, n.per _ (hc.mul hx) _ (r.mul m), map_mul, map_mul]; ring⟩
  obtain ⟨b, w, r⟩ := P.rep _ _ nf.quasi
  obtain ⟨B, lb⟩ := w.bdd
  suffices e : ∀ x, ev b (lev 𝔈 s x) = D x from ⟨⟨B, fun x => e x ▸ (le_lev 𝔈 s lb.conv).1 lb x⟩, fun a ha => (e _).symm.trans (nf.val r ha)⟩
  obtain ⟨G, cG, e⟩ := exists_affine 𝔈 s cg (e_le (Q := Q) hc) 0
  have e0 (x) := e x 0
  have e1 (x) := e x 1
  simp only [Function.iterate_zero, Function.iterate_one, id, pow_zero, pow_one, one_mul, add_zero] at e0 e1
  set u := Q.ι (conj (Q.emb s c))
  suffices G - u • g - b = 0 from fun x => by rw [← sub_eq_zero.1 this, eval_series_sub cG (cg.smul _) (norm_levelPoint_lt_one x), e0, ev_smul]
  have lG : SeriesBoundedBy (der 𝔈 s G) _ := (le_lev 𝔈 s (cG.der 𝔈 s)).2 fun x =>
    (congrArg _ (e1 x)).trans_le (norm_mul_le_of_le le_rfl ((le_lev 𝔈 s l.conv).1 l _))
  have ld : SeriesBoundedBy (der 𝔈 s b) (B / ‖𝔈.per s s‖) := (le_der_iff 𝔈 s).2 fun i => by
    rw [mul_div_cancel₀ _ (norm_ne_zero_iff.2 (𝔈.per_ne_zero s s)), coeff_derivative, ← Nat.cast_succ]
    grw [norm_mul, IsUltrametricDist.norm_natCast_le_one, mul_one, lb _]
  have z : SeriesBoundedBy (der 𝔈 s G - u • der 𝔈 s g - der 𝔈 s b) 0 := by
    refine Bdd.le_of_tor 𝔈 s ⟨_, fun i => norm_sub_le_of_le (norm_sub_le_of_le (lG i) (l.smul u i)) (ld i)⟩ fun t => ?_
    obtain ⟨a, ha, d⟩ := approx Q t
    have v := nf.deriv.val r.deriv ha
    have hd {z} (r : Reg Q s z) := (n.an z r).differentiableAt.hasDerivAt
    have dv := (((hd (reg_emb ha)).const_mul (conj (Q.emb s c))).fun_sub
      ((hd ((reg_emb ha).mul m)).comp (Q.emb s a) ((hasDerivAt_id' _).const_mul (Q.emb s c)))).deriv
    simp only [Function.comp_apply] at dv
    have v1 := dg a ha
    have v2 := dg _ (mul_mem m ha)
    simp only [dv, ev_smul, tor, map_mul, map_sub, map_one, mul_smul] at v v1 v2
    rw [← tor_eq d, tor, eval_series_sub (convergent_sub₂ lG.conv (l.conv.smul _)) ld.conv (norm_levelPoint_lt_one _), eval_series_sub lG.conv (l.conv.smul _) (norm_levelPoint_lt_one _), ev_smul, e1, ← ι_emb,
      norm_le_zero_iff]
    exact mul_left_cancel₀ P.ne (by linear_combination v + Q.ι (Q.emb s c) * v2 - u * v1)
  refine PowerSeries.derivative.ext ?_ ?_
  · have : der 𝔈 s (G - u • g - b) = 0 := .trans (by simp [der, sub_mul, smul_sub, smul_comm u])
      (PowerSeries.ext fun i => (norm_le_zero_iff.1 (z i)).trans (map_zero _).symm)
    simpa [der, 𝔈.per_ne_zero, PowerSeries.inv_eq_zero, dLg] using this
  · have v := nf.val r (zero_mem _)
    have e := e0 0
    simp only [map_zero, tor_zero₂, smul_zero, lev_zero, ev0] at v e
    simp [v, e, g0, u]; ring

end Leg

open LazardHondaQuasiLogarithm in
theorem IsParam.exists_zeta (h : IsParam Q s Ω) : ∃ ζ g, IsQuasi Q s 1 1 ζ ∧ Bdd g ∧
    Rep Q s Ω (fun z' z => z' - ζ z) ((Q.per Ω 0 1)⁻¹ • Lam 𝔈 s + g) := by
  obtain ⟨δ, Θ, S⟩ := Leg.exists_sigma Q s
  obtain ⟨B, gr⟩ := S.growth h
  have n := S.nice
  generalize Leg.zeta Q s Θ δ = ζ at n gr
  generalize (Q.per Ω 0 1)⁻¹ = μ at gr ⊢
  obtain ⟨b, w, r⟩ := h.rep _ _ n.deriv.quasi
  obtain ⟨g, dg, g0⟩ := Leg.exists_prim (𝔈 := 𝔈) (s := s) (Ω⁻¹ • b) (-Q.ι (ζ 0))
  obtain ⟨A, l⟩ : Bdd (der 𝔈 s g) := dg ▸ ⟨_, w.bdd.choose_spec.smul _⟩
  obtain rfl := (eq_inv_smul_iff₀ h.ne).1 dg
  have l' := (le_der_iff 𝔈 s).1 l
  have cg := conv_derivative.1 l'.conv
  have rule {c} := Leg.mul_rule h n cg l g0 (fun a ha => (ev_smul ..).symm.trans (n.deriv.val r ha)) (c := c)
  have val (a) (ha : a ∈ Leg.pInt p k) : ev g (tor 𝔈 s (Q.e a)) = Q.ι (conj (Q.emb s a) - ζ (Q.emb s a)) := by
    obtain ⟨m, i⟩ := id ha
    have := (rule ((Leg.int_nat p).pow m)).2 a ha
    have per := n.per _ i _ (Leg.reg_emb (zero_mem _))
    rw [map_zero, zero_add] at per
    dsimp only at this
    rw [← map_mul, per, ← mul_smul, ← map_mul, ← tor, ← tor, Leg.tor_eq (b := 0) (by rw [sub_zero]; exact Leg.e_le i), Leg.tor_zero₂, Leg.ev0, g0] at this
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_one] at this ⊢
    exact mul_left_cancel₀ (pow_ne_zero m (p0 (p := p))) (by linear_combination -this)
  have cL : Conv (μ • Lam 𝔈 s) := ((converges_hondaLog 1).smul _).smul _
  have bar (a) : e2 (!s) (Q.e a) = Q.ι (conj (Q.emb s a)) := by rw [← ι_emb]; cases s <;> simp [Quad.emb]
  refine ⟨ζ, g - μ • Lam 𝔈 s, n.quasi, ?_, ?_⟩
  · obtain ⟨M, near⟩ := lam_near 𝔈 s
    have near (x) := norm_mul_le_of_le (le_refl ‖μ‖) (near x)
    obtain ⟨u, hu⟩ := exists_log (𝔈 := 𝔈) (s := s) (G := g - μ • Lam 𝔈 s) (B := B + ‖μ‖ * M) (by
      rw [map_sub, Lam, Derivation.map_smul, Derivation.map_smul]
      exact ⟨_, fun i => norm_sub_le_of_le (l' i) (((derivative_hondaLog_bound 1).smul _).smul _ i)⟩) fun t => by
      obtain ⟨c, hc, d⟩ := Leg.approx Q (t / Q.e δ)
      have d := norm_mul_le_of_le (Leg.e_le (Q := Q) S.int) d
      rw [mul_sub, mul_div_cancel₀ _ ((map_ne_zero _).2 S.ne), mul_one, ← map_mul] at d
      refine le_trans (le_of_eq (congrArg _ ?_)) (norm_sub_le_of_le (gr c hc) (near (Q.e (δ * c) • 𝔈.ξ s)))
      rw [← Leg.tor_eq d, ← val _ (mul_mem (Leg.mem_pInt S.int) hc), tor, eval_series_sub cg cL (norm_levelPoint_lt_one _), ev_smul, 𝔈.coord_smul_ξ, if_neg (by simp), bar]
      ring
    obtain ⟨C, hC⟩ := (rule S.int).1
    have d0 : Q.ι (Q.emb s δ) ≠ 0 := by simpa using S.ne
    have both (x) := norm_add_le_of_le (hu x) (near x)
    refine ⟨_, (Leg.le_lev 𝔈 s (convergent_sub₂ cg cL)).2 fun x => le_trans (le_of_eq (congrArg _ ?_)) <| norm_add_le_of_le (hu x) <|
      norm_mul_le_of_le (le_refl ‖(2 * Q.ι (Q.emb s δ))⁻¹‖) <| norm_sub_le_of_le (hC x) <|
        norm_add_le_of_le (both (Q.e δ • x)) (norm_mul_le_of_le (le_refl ‖Q.ι (Q.emb s δ)‖) (both x))⟩
    simp only [eval_series_sub cg cL (norm_levelPoint_lt_one _), ev_smul, Curve.coord, 𝔈.q_smul, bar, S.odd, map_neg, ← ι_emb Q s]
    field_simp; ring
  · rw [add_sub_cancel]
    obtain ⟨L, l, j⟩ := r.jets
    obtain ⟨L', l', m⟩ := Leg.exists_lat' (p := p) l
    refine ⟨cg, L', l', fun a ha => ⟨analyticAt_const.sub (n.an _ (Leg.reg_emb (m a ha).2)), fun i => ?_⟩⟩
    cases i with
    | zero => simp [jet, val a (m a ha).2]
    | succ i =>
      have : Function.Commute (der 𝔈 s) (Ω • ·) := fun g => by simp [der, smul_comm Ω]
      rw [iteratedDeriv_succ', deriv_const_sub', iteratedDeriv_fun_neg, map_neg, (j a (m a ha).1).2, jet, jet, this.iterate_left i _, ev_smul,
        Function.iterate_succ_apply]
      ring

end ArtinSoluble.L.Op.EllipticFunctions
