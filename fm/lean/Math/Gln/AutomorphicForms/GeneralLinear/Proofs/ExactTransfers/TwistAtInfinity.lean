import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InfinitesimalCharacter.CapelliTwist
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliOperator.CharacterDerivative

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_twI
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Proofs₂.CapelliTwist
open GeneralLinearForms.Proofs₂.RealCapelliEigenvalues (dE_mul_eq_dE_id)
open GeneralLinearForms.Proofs₂.MatrixDerivatives (ex)
open GeneralLinearForms.Proofs₂.DeterminantCharacterSmoothness (det_ex determinant_mul_generalLinear)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H] {j : GL (Fin n) 𝕜 →* H} (c : 𝕜ˣ →* ℂ)

theorem lie_c (a b : Fin n) (x : 𝕜) (g : GL (Fin n) 𝕜) :
    lie (MonoidHom.id _) (single a b x) (fun y : GL (Fin n) 𝕜 => c (dt y)) g =
      c (dt g) * if a = b then lie (MonoidHom.id _) (single 0 0 x) (fun y : GL (Fin 1) 𝕜 => c (dt y)) 1 else 0 := by
  have e : ∀ t : ℝ, c (dt (g * ex (single a b x) t)) = c (dt g) * if a = b then c (dt (1 * ex (single (0 : Fin 1) 0 x) t)) else 1 := fun t => by
    rw [determinant_mul_generalLinear, map_mul, one_mul]
    congr 1
    split_ifs with h
    · exact congrArg c (Units.ext (by rw [det_ex, det_ex, if_pos h, if_pos rfl]))
    · rw [← map_one c]
      exact congrArg c (Units.ext (by rw [det_ex, if_neg h, mul_zero, NormedSpace.exp_zero]; rfl))
  show deriv (fun t : ℝ => c (dt (g * ex (single a b x) t))) 0 = _
  rw [funext e, deriv_const_mul_field]
  split_ifs with h
  · rfl
  · simp

theorem dE_comp_dt_eq_mul_ite (a b : Fin n) (g : GL (Fin n) 𝕜) :
    elementaryLieDerivative (MonoidHom.id _) a b (fun y : GL (Fin n) 𝕜 => c (dt y)) g =
      c (dt g) * if a = b then elementaryLieDerivative (MonoidHom.id _) 0 0 (fun y : GL (Fin 1) 𝕜 => c (dt y)) 1 else 0 := by
  rw [elementaryLieDerivative, lie_c c a b, lie_c c a b]
  split_ifs with h
  · rw [elementaryLieDerivative]; ring
  · simp

theorem smoothAt_comp_det (h : SmoothAt (MonoidHom.id _) fun y : GL (Fin 1) 𝕜 => c (dt y)) : SmoothAt (MonoidHom.id _) fun y : GL (Fin n) 𝕜 => c (dt y) := fun g => by
  obtain ⟨Φ, h1, h2⟩ := h 1
  have d : ContDiff ℝ ∞ fun y : Fin n → Fin n → 𝕜 => fun _ _ : Fin 1 => (Matrix.of y).det := by
    refine contDiff_pi.2 fun _ => contDiff_pi.2 fun _ => ?_
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => contDiff_apply_apply ℝ 𝕜 (σ i) i)
  refine ⟨fun y => c (dt g) * Φ fun _ _ => (Matrix.of y).det, contDiffOn_const.mul (h1.comp d.contDiffOn fun y hy => by simpa using hy), fun y => ?_⟩
  have := h2 (blockScalarDiagonal 1 (dt y))
  have e : dt (1 * (MonoidHom.id _) (blockScalarDiagonal 1 (dt y) : GL (Fin 1) 𝕜)) = dt y := Units.ext (by simp [dt, blockScalarDiagonal])
  beta_reduce at this ⊢
  rw [e] at this
  show c (dt (g * y)) = _
  rw [determinant_mul_generalLinear, map_mul, this]
  congr 2
  funext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  simp [blockScalarDiagonal, dt]
  rfl

variable {c} {s : ℂ} {ϑ : H → ℂ}

theorem deriv_char_det_mul (hp : ArchimedeanModels.PartialDerivativeRulesOnGroup) (h1 : SmoothAt (MonoidHom.id _) fun y : GL (Fin 1) 𝕜 => c (dt y)) {f : GL (Fin n) 𝕜 → ℂ} (hf : SmoothAt (MonoidHom.id _) f) (a b : Fin n) (g : GL (Fin n) 𝕜) :
    elementaryLieDerivative (MonoidHom.id _) a b (fun y => c (dt y) * f y) g = c (dt g) * (elementaryLieDerivative (MonoidHom.id _) a b f g +
      (if a = b then elementaryLieDerivative (MonoidHom.id _) 0 0 (fun y : GL (Fin 1) 𝕜 => c (dt y)) 1 else 0) * f g) := by
  have hc := hp 𝕜 n _ (smoothAt_comp_det c h1)
  have h1 := (hc.2.2.1 f hf)
  have hm := hp 𝕜 n _ h1.1
  have hk := dE_comp_dt_eq_mul_ite c a b g
  rw [hc.2.2.2.2.1 a b g] at hk
  rw [hm.2.2.2.2.1 a b g, (hp 𝕜 n f hf).2.2.2.2.1 a b g]
  simp only [(h1.2.2 _ b g).1]
  rw [mul_add, ← mul_assoc, ← hk, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem deriv_twist_mul (hp : ArchimedeanModels.PartialDerivativeRulesOnGroup) (h1 : InfAt (MonoidHom.id _) (fun y : GL (Fin 1) 𝕜 => c (dt y)) {s}) (hϑ : ∀ g y, ϑ (g * j y) = ϑ g * c (dt y))
    {φ : H → ℂ} (hφ : SmoothAt j φ) (a b : Fin n) (g : H) :
    elementaryLieDerivative j a b (fun g => ϑ g * φ g) g = ϑ g * (elementaryLieDerivative j a b φ g + if a = b then s * φ g else 0) := by
  have e1 := dE_mul_eq_dE_id j a b (fun g => ϑ g * φ g) g 1
  have e2 := dE_mul_eq_dE_id j a b φ g 1
  rw [map_one, mul_one] at e1 e2
  have e : (fun y => ϑ (g * j y) * φ (g * j y)) = fun y => c (dt y) * (ϑ g * φ (g * j y)) := by
    funext y
    rw [hϑ]; ring
  have d1 : ∀ m, c (dt (1 : GL (Fin m) 𝕜)) = 1 := fun m => by rw [dt, map_one, map_one]
  have hs : elementaryLieDerivative (MonoidHom.id _) 0 0 (fun y : GL (Fin 1) 𝕜 => c (dt y)) 1 = s := by
    have := h1.2.2 0 1
    unfold capelli at this
    simpa [List.finRange_succ, d1] using this
  rw [e1, e, deriv_char_det_mul hp h1.2.1 (smoothAt_mul (smoothAt_const₃ _) (smoothAt_comp_mul_left hφ g)) a b 1, dE_const_mul, ← e2, d1, map_one, mul_one, hs]
  split_ifs <;> ring

theorem fold_tw (hp : ArchimedeanModels.PartialDerivativeRulesOnGroup) (h1 : InfAt (MonoidHom.id _) (fun y : GL (Fin 1) 𝕜 => c (dt y)) {s}) (hϑ : ∀ g y, ϑ (g * j y) = ϑ g * c (dt y))
    {φ : H → ℂ} (hφ : SmoothAt j φ) (σ : Equiv.Perm (Fin n)) (u : ℂ) (L : List (Fin n)) :
    SmoothAt j (L.foldr (fun b f y => elementaryLieDerivative j (σ b) b f y + if σ b = b then (u + s + ((n : ℂ) - 1) / 2 - b.val) * f y else 0) φ) ∧
    L.foldr (fun b f y => elementaryLieDerivative j (σ b) b f y + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f y else 0) (fun g => ϑ g * φ g) =
      fun g => ϑ g * L.foldr (fun b f y => elementaryLieDerivative j (σ b) b f y + if σ b = b then (u + s + ((n : ℂ) - 1) / 2 - b.val) * f y else 0) φ g := by
  induction L with
  | nil => exact ⟨hφ, rfl⟩
  | cons b L ih =>
    simp only [List.foldr_cons]
    refine ⟨smoothAt_add₂ (smoothAt_dE hp ih.1 _ _) ?_, ?_⟩
    · by_cases hc : σ b = b
      · simp only [hc, if_true]; exact smoothAt_mul (smoothAt_const₃ _) ih.1
      · simp only [hc, if_false]; exact smoothAt_const₃ 0
    · rw [ih.2]
      funext g
      rw [deriv_twist_mul hp h1 hϑ ih.1]
      split_ifs <;> ring

theorem inf_tw (hp : ArchimedeanModels.PartialDerivativeRulesOnGroup) (h1 : InfAt (MonoidHom.id _) (fun y : GL (Fin 1) 𝕜 => c (dt y)) {s}) (hϑ : ∀ g y, ϑ (g * j y) = ϑ g * c (dt y))
    {w : H → ℂ} {l : Multiset ℂ} (h : InfAt j w l) : InfAt j (fun g => w g * ϑ g) (l.map (· + s)) := by
  rw [show (fun g => w g * ϑ g) = fun g => ϑ g * w g from funext fun g => mul_comm _ _]
  refine ⟨by rw [Multiset.card_map]; exact h.1, smoothAt_mul (smoothAt_of_forall_translate fun g => ?_) h.2.1, fun u g => ?_⟩
  · simp only [hϑ]
    exact smoothAt_mul (smoothAt_const₃ _) (smoothAt_comp_det c h1.2.1)
  · have e : capelli j u (fun g => ϑ g * w g) g = ϑ g * capelli j (u + s) w g := by
      unfold capelli
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [(fold_tw hp h1 hϑ h.2.1 σ u _).2]; ring
    rw [e, h.2.2, Multiset.map_map]
    have : (fun y => u + s + y) = (fun y => u + y) ∘ fun y => y + s := by funext y; simp only [Function.comp]; ring
    rw [this]; ring

theorem inf_one {j : GL (Fin 1) 𝕜 →* H} {ψ : H → ℂ} (h0 : ψ 1 ≠ 0) (hψ : ∀ y, ψ (1 * j y) = ψ 1 * c (dt y)) (h : InfAt j ψ {s}) :
    InfAt (MonoidHom.id _) (fun y : GL (Fin 1) 𝕜 => c (dt y)) {s} := by
  have e : (fun y : GL (Fin 1) 𝕜 => c (dt y)) = fun y => (ψ 1)⁻¹ * ψ (1 * j y) := funext fun y => by rw [hψ, inv_mul_cancel_left₀ h0]
  rw [e]
  refine ⟨rfl, smoothAt_mul (smoothAt_const₃ _) (smoothAt_comp_mul_left h.2.1 1), fun u g => ?_⟩
  have := h.2.2 u (1 * j g)
  unfold capelli at this ⊢
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldr_cons, List.foldr_nil, Fintype.sum_unique] at this ⊢
  rw [dE_mul_eq_dE_id] at this
  rw [dE_const_mul]
  simp at this ⊢
  linear_combination (ψ 1)⁻¹ * this

theorem diagonal_det_eq_of_rank_one {R : Type} [CommRing R] (g : GL (Fin 1) R) : blockScalarDiagonal 1 (GeneralLinearGroup.det g) = g := by
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  simp [blockScalarDiagonal]

theorem main : ArchimedeanModels.PartialDerivativeRulesOnGroup → AdelicAnalysis.St_char → IwahoriForms.TwistIsCuspForm → DeterminantOperators.DetArchimedeanInclusion → ExactTransfers.CharacterTwistParameters := by
  intro hp chr twF dj k _ _ f θ hθ
  obtain ⟨η, h1, h2, h3⟩ := (chr k).1 θ
  obtain ⟨m, pos, ψ, hψ⟩ := θ
  dsimp only at hθ h2 h3 ⊢
  subst hθ
  have e : ∀ g, ψ g = η (GeneralLinearGroup.det g) * ψ 1 := fun g => by rw [← h2, mul_one, diagonal_det_eq_of_rank_one]
  have h0 : ψ 1 ≠ 0 := fun z => hψ.ne (funext fun g => by rw [e, z, mul_zero]; rfl)
  have key : ∀ {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace k) (ε : w.Completion ≃+* 𝕜) l s, InfAt (infinitePlaceEmbedding w ε) f.φ l → InfAt (infinitePlaceEmbedding w ε) ψ {s} →
      InfAt (infinitePlaceEmbedding w ε) (fun g => f.φ g * η (GeneralLinearGroup.det g)) (l.map (· + s)) := by
    intro 𝕜 _ w ε l s hl hs
    let d : 𝕜ˣ →* GL (Fin 1) 𝕜 := MonoidHom.mk' (blockScalarDiagonal 1) fun a b => by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [blockScalarDiagonal]
    let c : 𝕜ˣ →* ℂ := η.comp (GeneralLinearGroup.det.comp ((infinitePlaceEmbedding w ε).comp d))
    have hc : ∀ n (g : G k n) y, η (GeneralLinearGroup.det (g * infinitePlaceEmbedding w ε y)) = η (GeneralLinearGroup.det g) * c (dt y) := fun n g y => by
      rw [map_mul, map_mul, dj]; rfl
    exact inf_tw hp (inf_one (c := c) h0 (fun y => by rw [e, hc, map_one, map_one, one_mul, mul_comm]) hs) (hc _) hl
  have t := twF k f.n f.φ η h1
  exact ⟨⟨f.n, f.pos, _, t.1 f.cusp⟩, rfl, fun v a z ha hz => t.2 v a z ha (by simpa using (h3 v _ hz).1),
    fun τ l s hl hs => ⟨fun ε => key _ ε l s (hl.1 ε) (hs.1 ε), fun ε e1 e2 => key _ ε l s (hl.2 ε e1 e2) (hs.2 ε e1 e2)⟩⟩

end GeneralLinearForms.Proofs₂.ExactTransfers_twI
