import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RankOne
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.TransposeOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.RankOne

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.CapelliTwist
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.RealCapelliEigenvalues (dE_mul_eq_dE_id)
open GeneralLinearForms.Proofs₂.RankOneLocalParameter (conj_character₂)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H] {j : GL (Fin n) 𝕜 →* H}

theorem smoothAt_add₂ {f f' : H → ℂ} (hf : SmoothAt j f) (hf' : SmoothAt j f') : SmoothAt j (fun g => f g + f' g) := fun g => by
  obtain ⟨Φ, h1, h2⟩ := hf g
  obtain ⟨Φ', h1', h2'⟩ := hf' g
  exact ⟨fun x => Φ x + Φ' x, h1.add h1', fun h => congrArg₂ (· + ·) (h2 h) (h2' h)⟩

theorem smoothAt_mul {f f' : H → ℂ} (hf : SmoothAt j f) (hf' : SmoothAt j f') : SmoothAt j (fun g => f g * f' g) := fun g => by
  obtain ⟨Φ, h1, h2⟩ := hf g
  obtain ⟨Φ', h1', h2'⟩ := hf' g
  exact ⟨fun x => Φ x * Φ' x, h1.mul h1', fun h => congrArg₂ (· * ·) (h2 h) (h2' h)⟩

theorem smoothAt_const₃ (c : ℂ) : SmoothAt j (fun _ => c) := fun _ => ⟨fun _ => c, contDiffOn_const, fun _ => rfl⟩

theorem smoothAt_comp_mul_left {w : H → ℂ} (hw : SmoothAt j w) (g : H) : SmoothAt (MonoidHom.id _) (fun y => w (g * j y)) := fun g' => by
  obtain ⟨Φ, h1, h2⟩ := hw (g * j g')
  exact ⟨Φ, h1, fun h => by
    show w (g * j (g' * h)) = _
    rw [map_mul, ← mul_assoc]; exact h2 h⟩

theorem smoothAt_of_forall_translate {F : H → ℂ} (hF : ∀ g, SmoothAt (MonoidHom.id _) (fun y => F (g * j y))) : SmoothAt j F := fun g => by
  obtain ⟨Φ, h1, h2⟩ := hF g 1
  exact ⟨Φ, h1, fun h => by simpa using h2 h⟩

theorem smoothAt_sum {ι : Type} (s : Finset ι) (F : ι → H → ℂ) (hF : ∀ i, SmoothAt j (F i)) : SmoothAt j (fun g => ∑ i ∈ s, F i g) := by
  induction s using Finset.induction_on with
  | empty => simpa using smoothAt_const₃ (j := j) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact smoothAt_add₂ (hF a) ih

theorem smoothAt_dE (hpd : ArchimedeanModels.PartialDerivativeRulesOnGroup) {w : H → ℂ} (hw : SmoothAt j w) (a b : Fin n) : SmoothAt j (elementaryLieDerivative j a b w) := by
  refine smoothAt_of_forall_translate fun g => ?_
  have e : (fun y => elementaryLieDerivative j a b w (g * j y)) = elementaryLieDerivative (MonoidHom.id _) a b (fun y => w (g * j y)) := funext fun y => dE_mul_eq_dE_id j a b w g y
  have P := hpd 𝕜 n _ (smoothAt_comp_mul_left hw g)
  rw [e, show elementaryLieDerivative (MonoidHom.id _) a b (fun y => w (g * j y)) = _ from funext (P.2.2.2.2.1 a b)]
  exact smoothAt_sum _ _ fun i => smoothAt_mul (P.2.2.2.1 i a).1 (P.1 i b)

theorem dE_const_mul (a b : Fin n) (c : ℂ) (f : H → ℂ) (g : H) : elementaryLieDerivative j a b (fun y => c * f y) g = c * elementaryLieDerivative j a b f g := by
  unfold elementaryLieDerivative lie
  rw [deriv_const_mul_field, deriv_const_mul_field]; ring

variable {δ : H →* 𝕜ˣ}

theorem dE_det_character_mul (hchd : ArchimedeanModels.DetCharacterShiftsDiagonalOperators) (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hδ : ∀ y, δ (j y) = dt y) (x : CharacterEntry) {φ : H → ℂ} (hφ : SmoothAt j φ) (a b : Fin n) (g : H) :
    elementaryLieDerivative j a b (fun g => ch x (δ g) * φ g) g = ch x (δ g) * (elementaryLieDerivative j a b φ g + if a = b then rA 𝕜 x * φ g else 0) := by
  have h1 := dE_mul_eq_dE_id j a b (fun g => ch x (δ g) * φ g) g 1
  have h2 := dE_mul_eq_dE_id j a b φ g 1
  rw [map_one, mul_one] at h1 h2
  have e : (fun y => ch x (δ (g * j y)) * φ (g * j y)) = fun y => ch x (dt y) * (ch x (δ g) * φ (g * j y)) := by
    funext y
    rw [map_mul, hδ, ((((hch 𝕜).2.2.2.1 x).2.2 (δ g) (dt y))).1]; ring
  have d1 : ch x (dt (1 : GL (Fin n) 𝕜)) = 1 := by
    rw [← hδ, map_one, map_one]; exact ((hch 𝕜).2.2.2.1 x).2.1
  rw [h1, e, (hchd 𝕜 n x).2 _ (smoothAt_mul (smoothAt_const₃ _) (smoothAt_comp_mul_left hφ g)) a b 1, dE_const_mul, ← h2, d1, map_one, mul_one]
  split_ifs <;> ring

theorem fold_tw (hpd : ArchimedeanModels.PartialDerivativeRulesOnGroup) (hchd : ArchimedeanModels.DetCharacterShiftsDiagonalOperators) (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hδ : ∀ y, δ (j y) = dt y) (x : CharacterEntry) {φ : H → ℂ} (hφ : SmoothAt j φ)
    (σ : Equiv.Perm (Fin n)) (u : ℂ) (L : List (Fin n)) :
    SmoothAt j (L.foldr (fun b f y => elementaryLieDerivative j (σ b) b f y + if σ b = b then (u + rA 𝕜 x + ((n : ℂ) - 1) / 2 - b.val) * f y else 0) φ) ∧
    L.foldr (fun b f y => elementaryLieDerivative j (σ b) b f y + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f y else 0) (fun g => ch x (δ g) * φ g) =
      fun g => ch x (δ g) * L.foldr (fun b f y => elementaryLieDerivative j (σ b) b f y + if σ b = b then (u + rA 𝕜 x + ((n : ℂ) - 1) / 2 - b.val) * f y else 0) φ g := by
  induction L with
  | nil => exact ⟨hφ, rfl⟩
  | cons b L ih =>
    simp only [List.foldr_cons]
    refine ⟨smoothAt_add₂ (smoothAt_dE hpd ih.1 _ _) ?_, ?_⟩
    · by_cases hc : σ b = b
      · simp only [hc, if_true]; exact smoothAt_mul (smoothAt_const₃ _) ih.1
      · simp only [hc, if_false]; exact smoothAt_const₃ 0
    · rw [ih.2]
      funext g
      rw [dE_det_character_mul hchd hch hδ x ih.1]
      split_ifs <;> ring

theorem cap_tw (hpd : ArchimedeanModels.PartialDerivativeRulesOnGroup) (hchd : ArchimedeanModels.DetCharacterShiftsDiagonalOperators) (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hδ : ∀ y, δ (j y) = dt y) (x : CharacterEntry) {φ : H → ℂ} (hφ : SmoothAt j φ) (u : ℂ) (g : H) :
    capelli j u (fun g => ch x (δ g) * φ g) g = ch x (δ g) * capelli j (u + rA 𝕜 x) φ g := by
  unfold capelli
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [(fold_tw hpd hchd hch hδ x hφ σ u _).2]; ring

theorem smoothAt_det_character (hchd : ArchimedeanModels.DetCharacterShiftsDiagonalOperators) (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hδ : ∀ y, δ (j y) = dt y) (x : CharacterEntry) : SmoothAt j (fun g => ch x (δ g)) := by
  refine smoothAt_of_forall_translate fun g => ?_
  have e : (fun y => ch x (δ (g * j y))) = fun y => ch x (δ g) * ch x (dt y) := by
    funext y
    rw [map_mul, hδ, ((((hch 𝕜).2.2.2.1 x).2.2 (δ g) (dt y))).1]
  rw [e]
  exact smoothAt_mul (smoothAt_const₃ _) (hchd 𝕜 n x).1

theorem inf_tw (hpd : ArchimedeanModels.PartialDerivativeRulesOnGroup) (hchd : ArchimedeanModels.DetCharacterShiftsDiagonalOperators) (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hδ : ∀ y, δ (j y) = dt y) (x : CharacterEntry) {w : H → ℂ} {l : Multiset ℂ}
    (h : InfAt j w l) : InfAt j (fun g => w g * ch x (δ g)) (l.map (· + rA 𝕜 x)) := by
  have e : (fun g => w g * ch x (δ g)) = fun g => ch x (δ g) * w g := funext fun g => mul_comm _ _
  rw [e]
  refine ⟨by rw [Multiset.card_map]; exact h.1, smoothAt_mul (smoothAt_det_character hchd hch hδ x) h.2.1, fun u g => ?_⟩
  rw [cap_tw hpd hchd hch hδ x h.2.1, h.2.2, Multiset.map_map]
  have : (fun y => u + rA 𝕜 x + y) = (fun y => u + y) ∘ fun y => y + rA 𝕜 x := by funext y; simp only [Function.comp]; ring
  rw [this]; ring

theorem main : ArchimedeanModels.PartialDerivativeRulesOnGroup → ArchimedeanModels.DetCharacterShiftsDiagonalOperators → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → TwistShiftsInfinitesimalCharacter := by
  intro hpd hchd hch 𝕜 _ n H _ j δ x w l hδ
  refine ⟨inf_tw hpd hchd hch hδ x, fun h => ?_⟩
  have := inf_tw hpd hchd hch hδ (-x.1, conj x.2) h
  unfold ArchimedeanParameters.HasAntiholomorphicInfinitesimalCharacter
  have e : (fun g => conj (w g * ch x (δ g))) = fun g => conj (w g) * ch (-x.1, conj x.2) (δ g) := by
    funext g; rw [map_mul, conj_character₂ hch]
  have r : rA 𝕜 (-x.1, conj x.2) = conj (rB 𝕜 x) := by
    simp only [rA, rB, map_sub, map_mul, map_div₀, map_natCast, map_intCast, map_one, map_ofNat]
    push_cast; ring
  rw [e, Multiset.map_map]
  rw [Multiset.map_map, r] at this
  convert this using 2
  simp
end GeneralLinearForms.Proofs₂.CapelliTwist
