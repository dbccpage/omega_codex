import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.OperatorProperties

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p}

theorem k0_ev_add (w w' : GeometricWordSpace X) (c : ℚ_[p]) (f : X.F) : ev (w + c • w') f = ev w f + c • ev w' f := by
  unfold ev
  rw [Finsupp.sum_add_index' (fun u => zero_smul ℚ_[p] (wd u.1 f)) (fun u a b => add_smul a b (wd u.1 f)),
    Finsupp.sum_smul_index' (fun u => zero_smul ℚ_[p] (wd u.1 f)),
    Finsupp.smul_sum]
  simp only [smul_eq_mul, smul_smul]

def wordEvaluationAddHom (f : X.F) : GeometricWordSpace X →+ X.F where
  toFun w := ev w f
  map_zero' := Finsupp.sum_zero_index
  map_add' w w' := by simpa using k0_ev_add w w' 1 f

theorem k0_ev_single (f : X.F) (u : {w : FreeMagma X.E // HasGeometricBracket w}) (c : ℚ_[p]) : wordEvaluationAddHom f (Finsupp.single u c) = c • wd u.1 f := by
  show (Finsupp.single u c).sum (fun (v : {w : FreeMagma X.E // HasGeometricBracket w}) (d : ℚ_[p]) => d • wd v.1 f) = _
  exact Finsupp.sum_single_index (zero_smul ℚ_[p] _)

theorem k0_lin {T : X.F → X.F} (h : EvOp T) {ι : Type} (s : Finset ι) (c : ι → ℚ_[p]) (g : ι → X.F) (m : ∀ i, g i ∈ evS X) :
    T (∑ i ∈ s, c i • g i) = ∑ i ∈ s, c i • T (g i) := by
  obtain ⟨L, e⟩ := h.lin
  rw [e _ ((evS X).sum_mem fun i _ => (evS X).smul_of_tower_mem (c i) (m i)), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.map_smul_of_tower, e _ (m i)]

theorem word_operator_bracket_sum {α β : Type} (an : LogarithmConvergenceBounds) (x : α →₀ ℚ_[p]) (ω : α → FreeMagma X.E) (y : β →₀ ℚ_[p]) (ω' : β → FreeMagma X.E) {f : X.F} (hf : IsAnalyticFunction₂ f) :
    (x.sum fun a c => c • wd (ω a) (y.sum fun b d => d • wd (ω' b) f)) - (y.sum fun b d => d • wd (ω' b) (x.sum fun a c => c • wd (ω a) f)) =
    ∑ a ∈ x.support, ∑ b ∈ y.support, (x a * y b) • wd (.mul (ω' b) (ω a)) f := by
  simp only [Finsupp.sum]
  have h1 : ∀ a, wd (ω a) (∑ b ∈ y.support, y b • wd (ω' b) f) = ∑ b ∈ y.support, y b • wd (ω a) (wd (ω' b) f) := fun a =>
    k0_lin (ev_wd an (ω a)) _ _ _ fun b => (ev_wd an (ω' b)).mem hf
  have h2 : ∀ b, wd (ω' b) (∑ a ∈ x.support, x a • wd (ω a) f) = ∑ a ∈ x.support, x a • wd (ω' b) (wd (ω a) f) := fun b =>
    k0_lin (ev_wd an (ω' b)) _ _ _ fun a => (ev_wd an (ω a)).mem hf
  simp only [h1, h2, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (s := y.support) (t := x.support), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm (y b), ← smul_sub]
  rfl

theorem k0_v {α β : Type} (x : α →₀ ℚ_[p]) (ω : α → FreeMagma X.E) (y : β →₀ ℚ_[p]) (ω' : β → FreeMagma X.E)
    (H : ∀ a ∈ x.support, ∀ b ∈ y.support, HasGeometricBracket (.mul (ω' b) (ω a))) :
    ∃ v : GeometricWordSpace X, ∀ f, ev v f = ∑ a ∈ x.support, ∑ b ∈ y.support, (x a * y b) • wd (.mul (ω' b) (ω a)) f := by
  classical
  refine ⟨∑ a ∈ x.support, ∑ b ∈ y.support, if h : HasGeometricBracket (.mul (ω' b) (ω a)) then Finsupp.single ⟨_, h⟩ (x a * y b) else 0, fun f => ?_⟩
  show wordEvaluationAddHom f _ = _
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [dif_pos (H a ha b hb), k0_ev_single]

theorem k0_b5 (an : LogarithmConvergenceBounds) (w w' : GeometricWordSpace X) : ∃ v, ∀ f, IsAnalyticFunction₂ f → ev v f = ev w (ev w' f) - ev w' (ev w f) := by
  obtain ⟨v, hv⟩ := k0_v w Subtype.val w' Subtype.val fun a _ b _ => Or.inr (Or.inr a.2)
  exact ⟨v, fun f hf => (hv f).trans (word_operator_bracket_sum an w Subtype.val w' Subtype.val hf).symm⟩

theorem k0_b6 (an : LogarithmConvergenceBounds) (w : GeometricWordSpace X) (e : X.E →₀ ℚ_[p]) : ∃ v, ∀ f, IsAnalyticFunction₂ f → ev v f = ev w (eu e f) - eu e (ev w f) := by
  obtain ⟨v, hv⟩ := k0_v w Subtype.val e FreeMagma.of fun a _ b _ => Or.inr (Or.inr a.2)
  exact ⟨v, fun f hf => (hv f).trans (word_operator_bracket_sum an w Subtype.val e FreeMagma.of hf).symm⟩

theorem k0_b7 (an : LogarithmConvergenceBounds) (e e' : X.E →₀ ℚ_[p]) (he : ∀ u ∈ e.support, u ∈ X.G) (he' : ∀ u ∈ e'.support, u ∈ X.G) :
    ∃ v, ∀ f, IsAnalyticFunction₂ f → ev v f = eu e (eu e' f) - eu e' (eu e f) := by
  obtain ⟨v, hv⟩ := k0_v e FreeMagma.of e' FreeMagma.of fun a ha b hb => Or.inl ⟨he' b hb, he a ha⟩
  exact ⟨v, fun f hf => (hv f).trans (word_operator_bracket_sum an e FreeMagma.of e' FreeMagma.of hf).symm⟩

def conjugateLetters (e : X.E) : FreeMagma X.E → FreeMagma X.E
  | .of u => .of (e⁻¹ * u * e)
  | .mul u v => .mul (conjugateLetters e u) (conjugateLetters e v)

theorem action_conj_pow_apply (e u : X.E) (N : ℕ) (q : X.Q) : X.κ e (X.κ ((e⁻¹ * u * e) ^ N) q) = X.κ (u ^ N) (X.κ e q) := by
  rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul,
    show e * (e⁻¹ * u * e) ^ N = u ^ N * e by rw [show e⁻¹ * u * e = e⁻¹ * u * e⁻¹⁻¹ by rw [inv_inv], conj_pow]; group]

theorem logOperator_conj_comp (e u : X.E) (f : X.F) : ActionLogarithm (e⁻¹ * u * e) (f ∘ X.κ e) = ActionLogarithm u f ∘ X.κ e := by
  funext q
  simp only [ActionLogarithm, Function.comp_apply]
  congr 1
  funext k
  rw [action_conj_pow_apply]

theorem word_operator_conjugateLetters_comp (e : X.E) (w : FreeMagma X.E) (f : X.F) : wd (conjugateLetters e w) (f ∘ X.κ e) = wd w f ∘ X.κ e := by
  induction w generalizing f with
  | ih1 u => exact logOperator_conj_comp e u f
  | ih2 u v a b =>
    show wd (conjugateLetters e v) (wd (conjugateLetters e u) (f ∘ X.κ e)) - wd (conjugateLetters e u) (wd (conjugateLetters e v) (f ∘ X.κ e)) = (wd v (wd u f) - wd u (wd v f)) ∘ X.κ e
    simp only [a, b]
    rfl

theorem hasGeometricLetter_conjugateLetters (e : X.E) (w : FreeMagma X.E) (h : HasGeometricLetter w) : HasGeometricLetter (conjugateLetters e w) := by
  induction w with
  | ih1 u => exact (by simpa using X.geo.1.conj_mem u h e⁻¹ : e⁻¹ * u * e ∈ X.G)
  | ih2 u v a b =>
    show HasGeometricLetter (conjugateLetters e u) ∨ HasGeometricLetter (conjugateLetters e v)
    exact (show HasGeometricLetter u ∨ HasGeometricLetter v from h).elim (fun h => Or.inl (a h)) fun h => Or.inr (b h)

theorem hasGeometricBracket_conjugateLetters (e : X.E) (w : FreeMagma X.E) (h : HasGeometricBracket w) : HasGeometricBracket (conjugateLetters e w) := by
  induction w with
  | ih1 u => exact h
  | ih2 u v a b =>
    show (HasGeometricLetter (conjugateLetters e u) ∧ HasGeometricLetter (conjugateLetters e v)) ∨ HasGeometricBracket (conjugateLetters e u) ∨ HasGeometricBracket (conjugateLetters e v)
    rcases (show (HasGeometricLetter u ∧ HasGeometricLetter v) ∨ HasGeometricBracket u ∨ HasGeometricBracket v from h) with ⟨x, y⟩ | x | x
    exacts [Or.inl ⟨hasGeometricLetter_conjugateLetters e u x, hasGeometricLetter_conjugateLetters e v y⟩, Or.inr (Or.inl (a x)), Or.inr (Or.inr (b x))]

theorem exists_word_evaluation_comp_action (w : GeometricWordSpace X) (e : X.E) : ∃ v, ∀ f, ev v (f ∘ X.κ e) = ev w f ∘ X.κ e := by
  refine ⟨w.mapDomain fun u => ⟨conjugateLetters e u.1, hasGeometricBracket_conjugateLetters e u.1 u.2⟩, fun f => ?_⟩
  unfold ev
  rw [Finsupp.sum_mapDomain_index (fun u => zero_smul ℚ_[p] (wd u.1 (f ∘ X.κ e))) (fun u a b => add_smul a b (wd u.1 (f ∘ X.κ e)))]
  funext q
  simp only [Finsupp.sum, Finset.sum_apply, Function.comp_apply, Pi.smul_apply, word_operator_conjugateLetters_comp]

theorem k0_of (an : LogarithmConvergenceBounds) : K0 := fun _ _ _ =>
  ⟨fun f h c a b => k0_ac f h c a b, fun u => k0_go_wd an u, fun w => k0_go_ev an w, fun e => isBoundedBiderivation_of_finsupp an e,
    fun w w' => k0_b5 an w w', fun w e => k0_b6 an w e, fun e e' a b => k0_b7 an e e' a b, fun w e => exists_word_evaluation_comp_action w e,
    fun w w' c f => k0_ev_add w w' c f⟩

end ProPGrothendieck.SurfaceGroupOuterActions.A
