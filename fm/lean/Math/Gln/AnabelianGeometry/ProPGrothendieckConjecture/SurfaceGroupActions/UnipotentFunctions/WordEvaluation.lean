import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.DerivationOperators

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p}

theorem k0_ev_add (w w' : WordCombination X) (c : ℚ_[p]) (f : X.F) : ev (w + c • w') f = ev w f + c • ev w' f := by
  unfold ev
  rw [Finsupp.sum_add_index' (fun u => zero_smul ℚ_[p] (wd u.1 f)) (fun u a b => add_smul a b (wd u.1 f)),
    Finsupp.sum_smul_index' (fun u => zero_smul ℚ_[p] (wd u.1 f)),
    Finsupp.smul_sum]
  simp only [smul_eq_mul, smul_smul]

def wordEvalAddHom (f : X.F) : WordCombination X →+ X.F where
  toFun w := ev w f
  map_zero' := Finsupp.sum_zero_index
  map_add' w w' := by simpa using k0_ev_add w w' 1 f

theorem k0_ev_single (f : X.F) (u : {w : FreeMagma X.E // HasTwoGeometricLetters w}) (c : ℚ_[p]) : wordEvalAddHom f (Finsupp.single u c) = c • wd u.1 f := by
  show (Finsupp.single u c).sum (fun (v : {w : FreeMagma X.E // HasTwoGeometricLetters w}) (d : ℚ_[p]) => d • wd v.1 f) = _
  exact Finsupp.sum_single_index (zero_smul ℚ_[p] _)

theorem k0_lin {T : X.F → X.F} (h : EvOp T) {ι : Type} (s : Finset ι) (c : ι → ℚ_[p]) (g : ι → X.F) (m : ∀ i, g i ∈ evS X) :
    T (∑ i ∈ s, c i • g i) = ∑ i ∈ s, c i • T (g i) := by
  obtain ⟨L, e⟩ := h.lin
  rw [e _ ((evS X).sum_mem fun i _ => (evS X).smul_of_tower_mem (c i) (m i)), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.map_smul_of_tower, e _ (m i)]

theorem sum_wd_bracket_expand {α β : Type} (an : LogarithmConvergenceBounds₂) (x : α →₀ ℚ_[p]) (ω : α → FreeMagma X.E) (y : β →₀ ℚ_[p]) (ω' : β → FreeMagma X.E) {f : X.F} (hf : HasGeometricDecay f) :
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
    (H : ∀ a ∈ x.support, ∀ b ∈ y.support, HasTwoGeometricLetters (.mul (ω' b) (ω a))) :
    ∃ v : WordCombination X, ∀ f, ev v f = ∑ a ∈ x.support, ∑ b ∈ y.support, (x a * y b) • wd (.mul (ω' b) (ω a)) f := by
  classical
  refine ⟨∑ a ∈ x.support, ∑ b ∈ y.support, if h : HasTwoGeometricLetters (.mul (ω' b) (ω a)) then Finsupp.single ⟨_, h⟩ (x a * y b) else 0, fun f => ?_⟩
  show wordEvalAddHom f _ = _
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [dif_pos (H a ha b hb), k0_ev_single]

theorem k0_b5 (an : LogarithmConvergenceBounds₂) (w w' : WordCombination X) : ∃ v, ∀ f, HasGeometricDecay f → ev v f = ev w (ev w' f) - ev w' (ev w f) := by
  obtain ⟨v, hv⟩ := k0_v w Subtype.val w' Subtype.val fun a _ b _ => Or.inr (Or.inr a.2)
  exact ⟨v, fun f hf => (hv f).trans (sum_wd_bracket_expand an w Subtype.val w' Subtype.val hf).symm⟩

theorem k0_b6 (an : LogarithmConvergenceBounds₂) (w : WordCombination X) (e : X.E →₀ ℚ_[p]) : ∃ v, ∀ f, HasGeometricDecay f → ev v f = ev w (eu e f) - eu e (ev w f) := by
  obtain ⟨v, hv⟩ := k0_v w Subtype.val e FreeMagma.of fun a _ b _ => Or.inr (Or.inr a.2)
  exact ⟨v, fun f hf => (hv f).trans (sum_wd_bracket_expand an w Subtype.val e FreeMagma.of hf).symm⟩

theorem k0_b7 (an : LogarithmConvergenceBounds₂) (e e' : X.E →₀ ℚ_[p]) (he : ∀ u ∈ e.support, u ∈ X.G) (he' : ∀ u ∈ e'.support, u ∈ X.G) :
    ∃ v, ∀ f, HasGeometricDecay f → ev v f = eu e (eu e' f) - eu e' (eu e f) := by
  obtain ⟨v, hv⟩ := k0_v e FreeMagma.of e' FreeMagma.of fun a ha b hb => Or.inl ⟨he' b hb, he a ha⟩
  exact ⟨v, fun f hf => (hv f).trans (sum_wd_bracket_expand an e FreeMagma.of e' FreeMagma.of hf).symm⟩

def conjLetters (e : X.E) : FreeMagma X.E → FreeMagma X.E
  | .of u => .of (e⁻¹ * u * e)
  | .mul u v => .mul (conjLetters e u) (conjLetters e v)

theorem action_conj_pow (e u : X.E) (N : ℕ) (q : X.Q) : X.κ e (X.κ ((e⁻¹ * u * e) ^ N) q) = X.κ (u ^ N) (X.κ e q) := by
  rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul,
    show e * (e⁻¹ * u * e) ^ N = u ^ N * e by rw [show e⁻¹ * u * e = e⁻¹ * u * e⁻¹⁻¹ by rw [inv_inv], conj_pow]; group]

theorem log_action_conj (e u : X.E) (f : X.F) : ActionLogarithm₂ (e⁻¹ * u * e) (f ∘ X.κ e) = ActionLogarithm₂ u f ∘ X.κ e := by
  funext q
  simp only [ActionLogarithm₂, Function.comp_apply]
  congr 1
  funext k
  rw [action_conj_pow]

theorem wd_conjLetters (e : X.E) (w : FreeMagma X.E) (f : X.F) : wd (conjLetters e w) (f ∘ X.κ e) = wd w f ∘ X.κ e := by
  induction w generalizing f with
  | ih1 u => exact log_action_conj e u f
  | ih2 u v a b =>
    show wd (conjLetters e v) (wd (conjLetters e u) (f ∘ X.κ e)) - wd (conjLetters e u) (wd (conjLetters e v) (f ∘ X.κ e)) = (wd v (wd u f) - wd u (wd v f)) ∘ X.κ e
    simp only [a, b]
    rfl

theorem hasGeometricLetter_conjLetters (e : X.E) (w : FreeMagma X.E) (h : HasGeometricLetter₂ w) : HasGeometricLetter₂ (conjLetters e w) := by
  induction w with
  | ih1 u => exact (by simpa using X.geo.1.conj_mem u h e⁻¹ : e⁻¹ * u * e ∈ X.G)
  | ih2 u v a b =>
    show HasGeometricLetter₂ (conjLetters e u) ∨ HasGeometricLetter₂ (conjLetters e v)
    exact (show HasGeometricLetter₂ u ∨ HasGeometricLetter₂ v from h).elim (fun h => Or.inl (a h)) fun h => Or.inr (b h)

theorem hasTwoGeometricLetters_conjLetters (e : X.E) (w : FreeMagma X.E) (h : HasTwoGeometricLetters w) : HasTwoGeometricLetters (conjLetters e w) := by
  induction w with
  | ih1 u => exact h
  | ih2 u v a b =>
    show (HasGeometricLetter₂ (conjLetters e u) ∧ HasGeometricLetter₂ (conjLetters e v)) ∨ HasTwoGeometricLetters (conjLetters e u) ∨ HasTwoGeometricLetters (conjLetters e v)
    rcases (show (HasGeometricLetter₂ u ∧ HasGeometricLetter₂ v) ∨ HasTwoGeometricLetters u ∨ HasTwoGeometricLetters v from h) with ⟨x, y⟩ | x | x
    exacts [Or.inl ⟨hasGeometricLetter_conjLetters e u x, hasGeometricLetter_conjLetters e v y⟩, Or.inr (Or.inl (a x)), Or.inr (Or.inr (b x))]

theorem exists_word_eval_comp_action_eq (w : WordCombination X) (e : X.E) : ∃ v, ∀ f, ev v (f ∘ X.κ e) = ev w f ∘ X.κ e := by
  refine ⟨w.mapDomain fun u => ⟨conjLetters e u.1, hasTwoGeometricLetters_conjLetters e u.1 u.2⟩, fun f => ?_⟩
  unfold ev
  rw [Finsupp.sum_mapDomain_index (fun u => zero_smul ℚ_[p] (wd u.1 (f ∘ X.κ e))) (fun u a b => add_smul a b (wd u.1 (f ∘ X.κ e)))]
  funext q
  simp only [Finsupp.sum, Finset.sum_apply, Function.comp_apply, Pi.smul_apply, wd_conjLetters]

theorem unipotentFunction_K0 (an : LogarithmConvergenceBounds₂) : K0 := fun _ _ _ =>
  ⟨fun f h c a b => k0_ac f h c a b, fun u => k0_go_wd an u, fun w => k0_go_ev an w, fun e => isBoundedBiderivation_of_finsupp₂ an e,
    fun w w' => k0_b5 an w w', fun w e => k0_b6 an w e, fun e e' a b => k0_b7 an e e' a b, fun w e => exists_word_eval_comp_action_eq w e,
    fun w w' c f => k0_ev_add w w' c f⟩

end ProPGrothendieck.SurfaceGroupOuterActions.K
