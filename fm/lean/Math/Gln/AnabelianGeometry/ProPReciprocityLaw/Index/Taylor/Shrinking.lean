import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Taylor.Arcs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Taylor.SimpleRoots

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Taylor
open Filter Topology MvPowerSeries MumfordTateTateForms.LG Bound.Approximate

variable {p : ℕ} [Fact p.Prime] {σ : Type} {U : Filter ℕ} {T : ℕ → Arc p} {x : σ → ℂ_[p]}
  {y : ℕ → σ → ℂ_[p]} {c : ℂ_[p]}

def Shrinks (U : Filter ℕ) (T : ℕ → Arc p) : Prop := ∀ c, (fun j => (T j).series c, c) ∈ limits p U

theorem shrinks_of_isTranscendenceBasis (hx : IsTranscendenceBasis ℤ x)
    (h : ∀ i, (fun j => (T j).series (x i), x i) ∈ limits p U) : Shrinks U T := fun c => by
  let B := Algebra.adjoin ℤ (Set.range x)
  let φ := (RingHom.pi fun j => (T j).series).prod (.id _)
  have hB : B.toSubring ≤ (limits p U).comap φ := by
    rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
    exacts [eq_intCast (algebraMap ℤ ℂ_[p]) a ▸ intCast_mem _ a, h i]
  obtain ⟨Q₀, h0, hc⟩ := hx.isAlgebraic.isAlgebraic c
  obtain ⟨Q, hQ, hQ'⟩ := exists_simple_root (algebraMap B ℂ_[p])
    ((Polynomial.map_ne_zero_iff Subtype.val_injective).2 h0)
    ((Polynomial.eval_map_algebraMap _ _).trans hc)
  refine mem_limits_of_simple_root (fun j => (T j).constantCoeff_series c)
    (Q.map (φ.restrict B (limits p U) hB)) (fun j => ?_) (by rwa [Polynomial.map_map])
  have := Polynomial.IsRoot.map (f := (T j).series) hQ
  rwa [Polynomial.map_map] at this ⊢

namespace Shrinks
variable (hT : Shrinks U T)
include hT

theorem eventually_near (c : ℂ_[p]) {ε : ℂ_[p]} (hε : ε ≠ 0) :
    ∀ᶠ j in U, c ∈ (T j).domain ∧ ‖(T j).value c - c‖ ≤ ‖ε‖ := by
  filter_upwards [(hT c).2 ε⁻¹] with j hj
  refine ((T j).value_of_series_eq (a := ε) hj ?_).imp_right fun h => ?_
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hε, map_one, one_mul, add_sub_cancel]
  rw [h, add_sub_cancel_left]
  exact norm_mul_le_of_le_one le_rfl (norm_le_one_of_norm_sub_le (hj 0) (ev_near norm_endpoint_lt hj).le)

theorem eventually_isIntegral (c : ℂ_[p]) : ∀ᶠ j in U, IsIntegral (T j).domain c :=
  (hT.eventually_near c one_ne_zero).mono fun j h =>
    isIntegral_algebraMap (x := (⟨c, h.1⟩ : (T j).domain))

theorem tendsto_value (c : ℂ_[p]) : Tendsto (fun j => (T j).value c) U (𝓝 c) := by
  refine Metric.tendsto_nhds.2 fun r hr => ?_
  obtain ⟨ε, h0, hε⟩ := NormedField.exists_norm_lt ℂ_[p] hr
  exact (hT.eventually_near c (norm_pos_iff.1 h0)).mono fun j h =>
    (dist_eq_norm _ _).trans_lt (h.2.trans_lt hε)

theorem eventually_value_aeval (hy : ∀ i, ∀ᶠ j in U, (T j).value (x i) = y j i) (P : MvPolynomial σ ℤ) :
    ∀ᶠ j in U, (T j).value (MvPolynomial.aeval x P) = MvPolynomial.aeval (y j) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact .of_forall fun j => (T j).value_of_isAlgebraic (by simpa using isAlgebraic_intCast a)
  | add P Q hP hQ =>
    filter_upwards [hP, hQ, hT.eventually_isIntegral (MvPolynomial.aeval x P),
      hT.eventually_isIntegral (MvPolynomial.aeval x Q)] with j hP hQ h h'
    rw [map_add, map_add, (T j).value_add h h', hP, hQ]
  | mul_X P i hP =>
    filter_upwards [hP, hy i, hT.eventually_isIntegral (MvPolynomial.aeval x P),
      hT.eventually_isIntegral (x i)] with j hP hi h h'
    simp only [map_mul, MvPolynomial.aeval_X, (T j).value_mul h h', hP, hi]

theorem eventually_evalAt_eq_zero (hy : ∀ i, ∀ᶠ j in U, (T j).value (x i) = y j i)
    {P : MvPolynomial (Option σ) ℤ} (hP : evalAt x c P = 0) :
    ∀ᶠ j in U, evalAt (y j) ((T j).value c) P = 0 := by
  filter_upwards [hT.eventually_value_aeval (x := fun o : Option σ => o.elim c x)
    (y := fun j o => o.elim ((T j).value c) (y j)) (Option.forall.2 ⟨.of_forall fun _ => rfl, hy⟩) P]
    with j hj
  rw [← hj, hP, (T j).value_of_isAlgebraic isAlgebraic_zero]

theorem eventually_commute (hy : ∀ i, ∀ᶠ j in U, (T j).value (x i) = y j i) (τ : ℂ_[p] →+* ℂ_[p])
    (hτ : Continuous τ) (hτx : ∀ i, τ (x i) = x i) (hτy : ∀ j i, τ (y j i) = y j i)
    (hc : IsAlgebraic (Algebra.adjoin ℤ (Set.range x)) c) :
    ∀ᶠ j in U, τ ((T j).value c) = (T j).value (τ c) := by
  obtain ⟨P, hP, hP'⟩ := exists_simple_equation hc
  have e {t : σ → ℂ_[p]} (ht : ∀ i, τ (t i) = t i) {a Q} :
      evalAt t (τ a) Q = 0 ↔ evalAt t a Q = 0 := by
    have : τ.comp (evalAt t a).toRingHom = (evalAt t (τ a)).toRingHom :=
      MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) (by rintro (_ | i) <;> simp [ht])
    exact (RingHom.congr_fun this Q).congr_left.symm.trans (map_eq_zero τ)
  filter_upwards [hT.eventually_evalAt_eq_zero hy hP, hT.eventually_evalAt_eq_zero hy ((e hτx).2 hP),
    eventually_eq_of_simple_root (s := y) (fun i => (hT.tendsto_value _).congr' (hy i))
      ((hτ.tendsto c).comp (hT.tendsto_value c)) (hT.tendsto_value _) ((e hτx).not.2 hP')]
    with j h₁ h₂ h using h ((e (hτy j)).2 h₁) h₂

end Shrinks

theorem exists_shrinks (hy : ∀ i, Tendsto (y · i) U (𝓝 (x i)))
    (hxy : ∀ P : MvPolynomial σ ℤ, MvPolynomial.aeval x P = 0 →
      ∀ᶠ j in U, MvPolynomial.aeval (y j) P = 0) :
    ∃ T : ℕ → Arc p, Shrinks U T ∧ ∀ i, ∀ᶠ j in U, (T j).value (x i) = y j i := by
  classical
  have : FaithfulSMul ℤ ℂ_[p] := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective_int _)
  obtain ⟨s, hs⟩ := (AlgebraicIndependent.matroid ℤ ℂ_[p]).exists_isBasis (Set.range x)
  obtain ⟨hind, hsub, halg⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hs
  obtain ⟨b, hsb, hb⟩ := exists_isTranscendenceBasis_superset hind
  choose e he using fun c : s => hsub c.2
  let h (j : ℕ) (c : b) : ℂ_[p] := if hc : c.1 ∈ s then (y j (e ⟨c, hc⟩) - c) / p else 0
  have h0 c : Tendsto (h · c) U (𝓝 0) := by
    by_cases hc : c.1 ∈ s
    · simpa [h, hc, he] using ((hy (e ⟨c, hc⟩)).sub_const c.1).div_const (p : ℂ_[p])
    · simpa [h, hc] using tendsto_const_nhds
  choose T hTb using fun j => exists_arc hb (h j)
  have hT : Shrinks U T := shrinks_of_isTranscendenceBasis hb fun c =>
    ⟨fun j => (T j).constantCoeff_series _, fun δ => by
      filter_upwards [(h0 c).eventually (eventually_norm_mul_le_one δ)] with j hj
      rw [hTb, add_sub_cancel_left, ← mul_assoc, ← map_mul]
      exact mul_mem (C_mem_integralSeries hj) (X_mem_integralSeries₂ 0)⟩
  have hs (c : s) j : (T j).value (x (e c)) = y j (e c) := by
    rw [he, ((T j).value_of_series_eq (X_mem_integralSeries₂ 0) (hTb j ⟨c, hsb c.2⟩)).2,
      show evS (endpoint p) (X 0) = p from seriesSum_X _ _]
    simp [h, (Fact.out : p.Prime).ne_zero]
  refine ⟨T, hT, fun i => ?_⟩
  obtain ⟨P, hP, hP'⟩ := exists_simple_equation (t := fun c => x (e c)) (c := x i)
    (by rw [funext he, Subtype.range_coe]; exact halg _ ⟨i, rfl⟩)
  have hren (v : σ → ℂ_[p]) : MvPolynomial.aeval v (MvPolynomial.rename (·.elim i e) P) =
      evalAt (fun c => v (e c)) (v i) P := by
    rw [MvPolynomial.aeval_rename]
    exact congrArg (MvPolynomial.aeval · P) (funext (by rintro (_ | _) <;> rfl))
  filter_upwards [hxy _ ((hren x).trans hP), hT.eventually_evalAt_eq_zero (fun c => .of_forall (hs c)) hP,
    eventually_eq_of_simple_root (fun c => hy (e c)) (hT.tendsto_value _) (hy i) hP']
    with j h₁ h₂ h using h h₂ ((hren _).symm.trans h₁)

end MainClauses.AnabelianReciprocity.ProP.Index.Taylor
