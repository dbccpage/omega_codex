import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.GammaFactors.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.GammaFactors.RealPlace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.Automorphy
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.CohomologyRepresentation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.AbsoluteCover
import Gln.GaussianModel.Arakelov.Places.Classification
import Gln.GaussianModel.Arakelov.Spectrum.BothHardnesses

open Filter Complex ComplexConjugate Arakelov.Statement GaussianFoundations GaussianFoundations.Integers GaussianVarieties GaussianVarieties.Statement GaussianVarieties.Setting

noncomputable section
namespace GeneralLinearForms.Link.VH

def quaternionJ : QuaternionForms.WeilReal := ⟨⟨⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, by ext <;> simp, by ext <;> simp⟩, .inr ⟨rfl, rfl⟩⟩

theorem val_toWeil (z : ℂˣ) : (FiniteCoverTheory.toWeil z).1.val = ⟨z.val.re, z.val.im, 0, 0⟩ := rfl
theorem val_toWeil_mul_quaternionJ (z : ℂˣ) : (FiniteCoverTheory.toWeil z * quaternionJ).1.val = ⟨0, 0, z.val.re, z.val.im⟩ := by
  change (FiniteCoverTheory.toWeil z).1.val * ⟨0, 0, 1, 0⟩ = _
  rw [val_toWeil]; ext <;> simp
theorem of_val {w : QuaternionForms.WeilReal} {z : ℂ} : (w.1.val = ⟨z.re, z.im, 0, 0⟩ → ∃ u : ℂˣ, u = z ∧ w = FiniteCoverTheory.toWeil u) ∧ (w.1.val = ⟨0, 0, z.re, z.im⟩ → ∃ u : ℂˣ, u = z ∧ w = FiniteCoverTheory.toWeil u * quaternionJ) := by
  constructor <;> intro h <;> refine ⟨.mk0 z fun e => w.1.ne_zero (by rw [h, e]; rfl), rfl, Subtype.ext (Units.ext ?_)⟩
  exacts [h, h.trans (val_toWeil_mul_quaternionJ (.mk0 z _)).symm]

theorem isWeil [Setting] {v} (a : QuaternionForms.WeilReal → Z) (c : Continuous a) (m : ∀ x y, a (x * y) = a y * a x) (i : Function.Injective a)
    (p : ∀ u : ℂˣ, modulus (a (FiniteCoverTheory.toWeil u)) = ‖u.val‖ ^ 2) (f : ∀ g, Fixes g v ↔ ∃ w, a w = g) :
    IsWeil v ⟨.mk' (fun u => a (FiniteCoverTheory.toWeil u)) fun x y => by rw [mul_comm, map_mul, m], c.comp FiniteCoverTheory.toWeil.continuous⟩ (a quaternionJ) := by
  refine ⟨fun x y e => ?_, p, (m ..).symm.trans (congrArg a ?_), fun z => (m ..).symm.trans (.trans (congrArg a ?_) (m ..)), fun g => (f g).trans ⟨?_, ?_⟩⟩
  · have := congrArg (·.1.val) (i e)
    exact Units.ext (Complex.ext (congrArg (·.re) this) (congrArg (·.imI) this))
  · refine Subtype.ext (Units.ext ?_)
    change (⟨0, 0, 1, 0⟩ * ⟨0, 0, 1, 0⟩ : Quaternion ℝ) = _
    rw [val_toWeil]; ext <;> simp
  · refine Subtype.ext (Units.ext ((val_toWeil_mul_quaternionJ z).trans ?_))
    change _ = (⟨0, 0, 1, 0⟩ * (FiniteCoverTheory.toWeil (star z)).1.val : Quaternion ℝ)
    rw [val_toWeil]; ext <;> simp
  · rintro ⟨w, rfl⟩
    obtain ⟨h, k⟩ | ⟨h, k⟩ := w.2
    · obtain ⟨u, -, rfl⟩ := (of_val (w := w) (z := ⟨w.1.val.re, w.1.val.imI⟩)).1 (by ext <;> simp [h, k])
      exact ⟨u, .inl rfl⟩
    · obtain ⟨u, -, rfl⟩ := (of_val (w := w) (z := ⟨w.1.val.imJ, w.1.val.imK⟩)).2 (by ext <;> simp [h, k])
      exact ⟨u, .inr (m ..)⟩
  · rintro ⟨z, rfl | rfl⟩
    exacts [⟨_, rfl⟩, ⟨_, m ..⟩]

theorem scale (z r : ℂ) (p q : ℕ) (h : conj r = r) : (r ^ (p + q))⁻¹ * (z ^ p * conj z ^ q) = (z / r) ^ p * conj (z / r) ^ q := by
  rw [map_div₀, h]; ring

theorem nz (u : ℂˣ) : ‖(FiniteCoverTheory.toWeil u).1.val‖ = ‖u.val‖ := by rw [val_toWeil, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self, Complex.sq_norm]; simp [Quaternion.normSq_def', normSq_apply, sq]

set_option maxHeartbeats 800000 in
theorem isHodge [Setting] {γ σ} {T : EquivariantWeilCohomology γ modulus σ fun z => actOp z} (c : Comparison T) {X j} {a : QuaternionForms.WeilReal → Z} (am : ∀ x y, a (x * y) = a y * a x)
    (h1 : ∀ {p q} {x : DiffForm X j}, IsPure p q x → ∀ u : ℂˣ, T.act (a (FiniteCoverTheory.toWeil u)) (c.cls x) = (u ^ p * conj (u : ℂ) ^ q) • c.cls x)
    (h2 : ∀ {p q} {x : DiffForm X j}, IsPure p q x → ∀ y : DiffForm X j, (∀ t v, y t v = x (star t) (star v)) → T.act (a quaternionJ) (c.cls x) = I ^ j • c.cls y) :
    IsHodge X j fun w => ((‖w.1.val‖ : ℂ) ^ j)⁻¹ * (T.spec X j (a w)).sum := by
  obtain ⟨P, hP⟩ := (T.deg X j).subtype.exists_leftInverse_of_injective (T.deg X j).ker_subtype
  have hP (x : T.deg X j) : P x = x := DFunLike.congr_fun hP x
  let b := (Module.finBasis ℂ (T.deg X j)).equivFun
  have mem {p q} {x : DiffForm X j} (h : IsPure p q x) : c.cls x ∈ T.deg X j := c.span X j ▸ Submodule.subset_span ⟨x, p, q, h, rfl⟩
  have on {p q} {x : DiffForm X j} (h : IsPure p q x) (z) : T.on X j z (P (c.cls x)) = P (T.act z (c.cls x)) :=
    (congrArg _ (hP ⟨_, mem h⟩)).trans (hP _).symm
  have ac {p q} {x y : DiffForm X j} (h : IsPure p q x) {z} {s t t' : ℂ} (k : T.act z (c.cls x) = t • c.cls y) (e : s * t = t') :
      b.conj (s • T.on X j z) (b (P (c.cls x))) = t' • b (P (c.cls y)) := by
    rw [LinearEquiv.conj_apply_apply, b.symm_apply_apply, LinearMap.smul_apply, on h, k, map_smul, map_smul, map_smul, smul_smul, e]
  refine ⟨_, b.toLinearMap ∘ₗ P ∘ₗ c.cls, fun w => b.conj (((‖w.1.val‖ : ℂ) ^ j)⁻¹ • T.on X j (a w)), eq_top_iff.2 fun y _ => ?_, fun x h k => by simp [c.restrict h k],
    fun _ e x h => by subst e; simp [c.exact h], fun w => ?_, fun p q x h (w : QuaternionForms.WeilReal) z => ⟨fun e => ?_, fun e y hy => ?_⟩⟩
  · obtain ⟨y, rfl⟩ := b.surjective y
    have := Submodule.mem_map_of_mem (f := b.toLinearMap ∘ₗ P) ((c.span X j).le y.2)
    rw [Submodule.map_span, LinearMap.comp_apply, hP] at this
    exact Submodule.span_mono (by rintro _ ⟨_, ⟨x, p, q, h, rfl⟩, rfl⟩; exact ⟨x, p, q, h, rfl⟩) this
  · have t := T.trace_pow X (j := j) (z := a w) 1
    rw [pow_one] at t
    refine .symm ((LinearMap.trace_conj' ..).trans ((map_smul ..).trans ?_))
    simp [t, GaussianCohomology.Weil.powerSum]
  · obtain ⟨u, rfl, rfl⟩ := (of_val (w := w) (z := z)).1 e
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine ac h (h1 h u) ?_
    rw [← scale _ _ _ _ (conj_ofReal _), h.1, nz]
  · obtain ⟨u, rfl, hw⟩ := (of_val (w := w) (z := z)).2 e
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have : T.act (a w) (c.cls x) = (u ^ p * conj (u : ℂ) ^ q * I ^ j) • c.cls y := by rw [congrArg a hw, am, map_mul, AlgHom.mul_apply, h1 h, map_smul, h2 h y hy, smul_smul]
    have n' : ‖w.1.val‖ = ‖u.val‖ := by
      rw [e, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self, Complex.sq_norm]; simp [Quaternion.normSq_def', normSq_apply, sq]
    refine ac h this ?_
    rw [← scale _ _ _ _ (conj_ofReal _), h.1, n', ← mul_assoc]

theorem hodgeFactors_of (C : ∀ [Ground], Ground.τ.base = Ground.τ.N → ∃ (γ : Germs F R) (σ : Z → Qbar ≃+* Qbar) (T : EquivariantWeilCohomology γ modulus σ fun z => actOp z), FrobeniusCountsPoints T ∧ HodgeTheoryAtInfinitePlaces T) :
    HodgeFactors := by
  intro X n α hα j hj
  obtain ⟨-, -, -, L₀, _, A₀, -, pl⟩ := Arakelov.Spectrum.exists_arith
  obtain ⟨_, Y, N, e, hτ, hE, hA, bij, fx⟩ := V.ground A₀
  obtain ⟨γ, σ, T, t2, ⟨v, hv⟩, tC⟩ := C (by rw [hτ]; exact pl)
  obtain ⟨m, π, r, fr⟩ := (V.rep (fun v u => (fx v u).1) t2 X (.of_forall fun _ _ _ _ => rfl)).2 n α hα j hj
  obtain ⟨K, _, β, φ, ι, k, ⟨Fr, hFr, hc⟩, inj, cj⟩ := exists_infinity hE hA
  have top : Arakelov.Places.periods v = ⊤ := eq_top_iff.2 fun t _ => let ⟨z, a, b⟩ := hv _ (Real.exp_pos t); Real.exp_injective a ▸ b.period
  obtain ⟨o, -, oD, oI⟩ := Arakelov.Places.exists_below k (top ▸ top_ne_bot : Arakelov.Places.periods v ≠ ⊥)
  obtain ⟨g, hg⟩ := cj o ((oI none).2 top)
  let ψ (u : Y) : Z := (.ofAdd (Y.pos u), (e u)⁻¹)
  have ψm (u v) : ψ (u * v) = ψ v * ψ u := Prod.ext (by simp [ψ, Y.pos_mul, mul_comm]) (by simp [ψ])
  let a (w) := ψ (g * ι w * g⁻¹)
  have am (x y) : a (x * y) = a y * a x := by simp only [a, ← ψm, map_mul]; congr 1; group
  have ps (w) : Y.pos (g * ι w * g⁻¹) = Real.log (‖w.1.val‖ ^ 2) := by simpa [Y.pos_mul, QuaternionForms.WeilReal.pos] using hc.pos w
  obtain ⟨c, hC⟩ := (tC v hv).2 _ _ (isWeil a (((continuous_ofAdd.comp Y.continuous_pos).prodMk e.continuous.inv).comp (by fun_prop)) am
    (fun x y h => inj (by simpa using bij.1 h)) (fun u => (congrArg Real.exp (ps _)).trans (by rw [nz, Real.exp_log (by simp)])) fun z => by
      obtain ⟨u, rfl⟩ := bij.2 z
      rw [← fx, ← oD]
      exact (hg u).trans (exists_congr fun w => bij.1.eq_iff.symm))
  obtain ⟨μ, s, ⟨cp⟩⟩ := hc.out π
  refine ⟨_, _, μ, fr.mono fun p h => h _ (hFr p), fun p => ⟨?_, LanglandsGroupStatements.s_uni _ _⟩, ?_, hasShifts s, ⟨Link.completion cp⟩⟩
  · rw [LanglandsGroupStatements.uni_card]
    change (π (ι 1)).val.trace = _
    simp
  have ex (w : QuaternionForms.WeilReal) : Complex.exp (Y.pos (g * ι w * g⁻¹) * (j / 2)) = ‖w.1.val‖ ^ j := by
    rw [ps, Real.log_pow, ← Real.exp_log (norm_pos_iff.2 w.1.ne_zero), Real.log_exp]
    push_cast
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have tr (w : QuaternionForms.WeilReal) : (π (ι w)).val.trace = ((‖w.1.val‖ : ℂ) ^ j)⁻¹ * (T.spec X j (a w)).sum := by
    have : (π (ι w)).val.trace = (π (g * ι w * g⁻¹)).val.trace := by
      rw [map_mul, map_mul, Submonoid.coe_mul, Matrix.trace_mul_comm, ← Submonoid.coe_mul, map_inv, inv_mul_cancel_left]
    rw [this, Matrix.trace_eq_sum_roots_charpoly, r, ex]
    simp only [div_eq_inv_mul]
    exact Multiset.sum_map_mul_left.trans (by rw [Multiset.map_id'])
  exact (funext tr).symm ▸ isHodge c am (fun h => (hC X j _ _ _ h).1) fun h y => ((hC X j _ _ _ h).2 y).1

end GeneralLinearForms.Link.VH
