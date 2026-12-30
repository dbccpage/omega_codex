import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinTransform.ReciprocalGamma

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinContinuation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜] {n l : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)} {𝒱 : Submodule ℂ X} {𝔑 : ℕ → X → ℝ → Prop}

theorem derivedWord_mem_of_smoothVectorSpace (h : SmoothVectorSpace R 𝒱 𝔑) {v : X} (hv : v ∈ 𝒱) (w : List (Fin n × Fin n × Bool)) : vectorWordDerivative R w v ∈ 𝒱 := by
  induction w with
  | nil => exact hv
  | cons p w ih => exact h.fl _ ih p

theorem wR_smul_add (h : SmoothVectorSpace R 𝒱 𝔑) {v v' : X} (hv : v ∈ 𝒱) (hv' : v' ∈ 𝒱) (a : ℂ) (w : List (Fin n × Fin n × Bool)) :
    vectorWordDerivative R w (a • v + v') = a • vectorWordDerivative R w v + vectorWordDerivative R w v' := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    show vectorDerivative R p (vectorWordDerivative R w (a • v + v')) = a • vectorDerivative R p (vectorWordDerivative R w v) + vectorDerivative R p (vectorWordDerivative R w v')
    rw [ih, h.dl _ (derivedWord_mem_of_smoothVectorSpace h hv w) _ (derivedWord_mem_of_smoothVectorSpace h hv' w)]

theorem n_dn (h : SmoothVectorSpace R 𝒱 𝔑) {v : X} {B : ℝ} {M N : ℕ} (e : M ≤ N) : 𝔑 N v B → 𝔑 M v B := by
  induction N, e using Nat.le_induction with
  | base => exact id
  | succ N _ ih => exact fun g => ih (h.nm N v B B g le_rfl).1

theorem wR_bound_of_bound_add_length (h : SmoothVectorSpace R 𝒱 𝔑) {v : X} (hv : v ∈ 𝒱) {B : ℝ} (w : List (Fin n × Fin n × Bool)) (N : ℕ) :
    𝔑 (N + w.length) v B → 𝔑 N (vectorWordDerivative R w v) B := by
  induction w generalizing N with
  | nil => exact id
  | cons p w ih =>
    intro g
    refine h.nd _ (derivedWord_mem_of_smoothVectorSpace h hv w) N B p (ih (N + 1) ?_)
    rwa [List.length_cons, ← add_assoc, add_right_comm] at g

theorem Wcv_mem (h : SmoothVectorSpace R 𝒱 𝔑) {v : X} (hv : v ∈ 𝒱) (S : Finset (List (Fin n × Fin n × Bool))) (q) : Wcv R S q v ∈ 𝒱 :=
  Submodule.sum_mem _ fun w _ => 𝒱.smul_mem _ (derivedWord_mem_of_smoothVectorSpace h hv w)

theorem Wcv_lin (h : SmoothVectorSpace R 𝒱 𝔑) {v v' : X} (hv : v ∈ 𝒱) (hv' : v' ∈ 𝒱) (a : ℂ) (S : Finset (List (Fin n × Fin n × Bool))) (q) :
    Wcv R S q (a • v + v') = a • Wcv R S q v + Wcv R S q v' := by
  unfold Wcv
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [wR_smul_add h hv hv', smul_add, smul_comm]

theorem Wcv_n (h : SmoothVectorSpace R 𝒱 𝔑) {v : X} (hv : v ∈ 𝒱) {B : ℝ} (N : ℕ) (S : Finset (List (Fin n × Fin n × Bool))) (q : _ → ℂ)
    (g0 : 𝔑 N v B) (g : ∀ w ∈ S, 𝔑 N (vectorWordDerivative R w v) B) : 𝔑 N (Wcv R S q v) ((2 + ∑ w ∈ S, ‖q w‖) * B) := by
  induction S using Finset.induction_on with
  | empty =>
    have := h.nl v hv v hv (-1) N B B g0 g0
    simp only [neg_smul, one_smul, neg_add_cancel, norm_neg, norm_one, one_mul] at this
    simpa [Wcv, two_mul] using this
  | insert a S ha ih =>
    have := h.nl _ (derivedWord_mem_of_smoothVectorSpace h hv a) _ (Wcv_mem h hv S q) (q a) N _ _ (g a (Finset.mem_insert_self _ _))
      (ih fun w hw => g w (Finset.mem_insert_of_mem hw))
    have e1 : Wcv R (insert a S) q v = q a • vectorWordDerivative R a v + Wcv R S q v := by simp only [Wcv, Finset.sum_insert ha]
    have e2 : (2 + ∑ w ∈ insert a S, ‖q w‖) * B = ‖q a‖ * B + (2 + ∑ w ∈ S, ‖q w‖) * B := by
      rw [Finset.sum_insert ha]; ring
    rwa [e1, e2]

theorem Wcv_n' (h : SmoothVectorSpace R 𝒱 𝔑) (S : Finset (List (Fin n × Fin n × Bool))) (q : _ → ℂ) (N : ℕ) :
    ∃ (N' : ℕ) (c : ℝ), ∀ v ∈ 𝒱, ∀ B, 𝔑 N' v B → 𝔑 N (Wcv R S q v) (c * B) :=
  ⟨N + S.sup List.length, _, fun v hv B g => Wcv_n h hv N S q (n_dn h (Nat.le_add_right _ _) g) fun w hw =>
    wR_bound_of_bound_add_length h hv w N (n_dn h (Nat.add_le_add_left (Finset.le_sup (f := List.length) hw) N) g)⟩

theorem Me_smul_add [MeasurableSpace 𝕜] (μ : Measure 𝕜) (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (v v' : X) (a : ℂ) (ξ : CharacterEntry)
    (h : IUc μ fun t => TwistedWhittakerCoefficient R ℓ z v (a1 t) * ch ξ t) (h' : IUc μ fun t => TwistedWhittakerCoefficient R ℓ z v' (a1 t) * ch ξ t) :
    DiagonalMellinTransform μ R ℓ z (a • v + v') ξ = a * DiagonalMellinTransform μ R ℓ z v ξ + DiagonalMellinTransform μ R ℓ z v' ξ := by
  unfold DiagonalMellinTransform UnitsIntegral
  rw [← integral_const_mul, ← integral_add (Integrable.const_mul h a) h']
  congr 1; ext t
  by_cases e : t = 0
  · simp [e]
  · simp only [e, dite_false, TwistedWhittakerCoefficient, map_add, map_smul, smul_eq_mul]; ring

theorem main : St_ext → WhittakerMellinHolomorphic → WhittakerMellinRecursions → WhittakerMellinEntireContinuation := by
  intro hext hmcv hmrec 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' kL kR hμ l0 st
  obtain ⟨σa, ha, hbd⟩ := hmcv 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' kL kR hμ l0 st
  obtain ⟨S, q, q', hr⟩ := hmrec 𝕜 μ l z hμ l0
  obtain ⟨σb, hr⟩ := hr X R 𝒱 𝔑 ℓ p p' kL kR st
  have rs : SmoothVectorSpace R 𝒱 𝔑 := st.toSmoothVectorSpace
  have d0 : 0 < dd 𝕜 := by rcases realDim_eq_one_or_two 𝕜 with h | h <;> omega
  have δ0 : (0 : ℝ) < 1 / (dd 𝕜 : ℝ) := by positivity
  generalize hσ : max σa σb = σ₁
  have la : σa ≤ σ₁ := hσ ▸ le_max_left _ _
  have lb : σb ≤ σ₁ := hσ ▸ le_max_right _ _
  let D : ℕ → 𝒱 →ₗ[ℂ] 𝒱 := fun j => mkL (fun v => ⟨Wcv R S (q j) v.1, Wcv_mem rs v.2 S _⟩)
    fun a v v' => Subtype.ext (Wcv_lin rs v.2 v'.2 a S _)
  let h₀ : ℤ → 𝒱 →ₗ[ℂ] (ℂ → ℂ) := fun i => mkL (fun v s => if σ₁ < s.re then DiagonalMellinTransform μ R ℓ z v.1 (i, s) * ReciprocalGammaProduct 𝕜 l p p' (i, s) else 0)
    fun a v v' => funext fun s => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with e
      · rw [Submodule.coe_add, Submodule.coe_smul, Me_smul_add μ R ℓ z _ _ a _ ((ha v.1 v.2 i).2 s (la.trans_lt e)) ((ha v'.1 v'.2 i).2 s (la.trans_lt e))]
        ring
      · simp
  have hD : ∀ j (v : 𝒱), (D j v).1 = Wcv R S (q j) v.1 := fun _ _ => rfl
  have hh : ∀ i (v : 𝒱) s, σ₁ < s.re → h₀ i v s = DiagonalMellinTransform μ R ℓ z v.1 (i, s) * ReciprocalGammaProduct 𝕜 l p p' (i, s) := fun i v s e => if_pos e
  obtain ⟨H, H1, H2, H3⟩ := hext 𝒱 (1 / (dd 𝕜 : ℝ)) σ₁ l 1 D h₀ (fun i s => rA 𝕜 (i, s) + (l : ℂ) / 2) δ0
    (fun i => by simp only [rA]; exact (differentiable_id.add_const _).add_const _)
    (fun i v => (((ha v.1 v.2 i).1.mono fun s (e : σ₁ < s.re) => la.trans_lt e).mul (differentiable_reciprocalGammaFactor 𝕜 l p p' i).differentiableOn).congr
      fun s e => hh i v s e)
    (fun i v s e => by
      have e' : σ₁ < (s + ((1 / (dd 𝕜 : ℝ) : ℝ) : ℂ)).re := by rw [add_re, ofReal_re]; linarith
      have ex : ((i, s) : CharacterEntry) + e1 𝕜 = (i + 1, s + ((1 / (dd 𝕜 : ℝ) : ℝ) : ℂ)) := by simp [e1]
      rw [hh i v s e, Gf_eq_prod_mul_Gf_add_e1, ← mul_assoc, mul_comm (DiagonalMellinTransform μ R ℓ z v.1 (i, s)), (hr v.1 v.2 (i, s) (lb.trans_lt e)).1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hh _ _ _ e', hD, ex, mul_assoc])
  refine ⟨σ₁, H, H1, fun i v s e => ⟨(ha v.1 v.2 i).2 s (la.trans_lt e), by rw [H2 i v s e, hh i v s e]⟩, ?_⟩
  refine exists_norm_le_on_ball_of_recursion (1 / (dd 𝕜 : ℝ)) (σ₁ + 1) l 1 D H (fun i s => rA 𝕜 (i, s) + (l : ℂ) / 2) (fun N v B => 𝔑 N v.1 B) δ0
    (fun i => by simp only [rA]; fun_prop) H3 (fun N v B g => (rs.nm N v.1 B B g le_rfl).1)
    (fun j N => by
      obtain ⟨N', c, h⟩ := Wcv_n' rs S (q j) N
      exact ⟨N', c, fun v B g => h v.1 v.2 B g⟩) fun i ρ => ?_
  obtain ⟨N, C, h⟩ := hbd (σ₁ + 1) ρ (by linarith)
  obtain ⟨U, hU⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn (differentiable_reciprocalGammaFactor 𝕜 l p p' i).continuous.continuousOn
  refine ⟨N, C * U, fun v B g s hs e => ?_⟩
  rw [H2 i v s (by linarith), hh i v s (by linarith), norm_mul]
  calc _ ≤ C * B * U := mul_le_mul (h v.1 v.2 B g i s e ((re_le_norm s).trans hs)) (hU s (by simpa using hs)) (norm_nonneg _)
        ((norm_nonneg _).trans (h v.1 v.2 B g i s e ((re_le_norm s).trans hs)))
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.MellinContinuation
