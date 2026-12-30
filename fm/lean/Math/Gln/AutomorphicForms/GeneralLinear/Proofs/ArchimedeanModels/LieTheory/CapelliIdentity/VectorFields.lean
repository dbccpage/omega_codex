import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliOnVectors

open Complex Matrix RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Proofs₂.CapelliVectorFields
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet

theorem lie_conj_apply {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (Xm : Matrix (Fin n) (Fin n) 𝕜) (φ : H → ℂ) (g : H) :
    lie j Xm (fun g => conj (φ g)) g = conj (lie j Xm φ g) := by
  unfold lie
  exact deriv.star (f := fun t : ℝ => φ (g * j (Matrix.isUnit_exp ((t : 𝕜) • Xm)).unit)) (x := 0)

theorem main : FunctionalCoefficientsSmooth → CapelliOperatorOnVectors := by
  intro rp2 𝕜 _ n X _ _ R 𝒱 𝔑 hR v hv u
  have hd0 : (dd 𝕜 : ℂ) ≠ 0 := by
    have : 0 < dd 𝕜 := Module.finrank_pos
    exact_mod_cast this.ne'
  have hdV : ∀ (ε : ℂ), ∀ w ∈ 𝒱, ∀ a b, dV R ε a b w ∈ 𝒱 := fun ε w hw a b =>
    𝒱.smul_mem _ (𝒱.sub_mem (hR.fl w hw _) (𝒱.smul_mem _ (hR.fl w hw _)))
  have hfm : ∀ (ε : ℂ) (c : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (l : List (Fin n)), l.foldr (fun b w => dV R ε (σ b) b w + if σ b = b then c b • w else 0) v ∈ 𝒱 := by
    intro ε c σ l
    induction l with
    | nil => exact hv
    | cons b l ih =>
      rw [List.foldr_cons]
      exact 𝒱.add_mem (hdV ε _ ih _ _) (by split_ifs; exacts [𝒱.smul_mem _ ih, 𝒱.zero_mem])
  have hcm : ∀ (ε u' : ℂ), capelliDetVector R ε u' v ∈ 𝒱 := fun ε u' =>
    𝒱.sum_mem fun σ _ => 𝒱.smul_of_tower_mem _ (hfm ε (fun b => u' + ((n : ℂ) - 1) / 2 - b.val) σ _)
  refine ⟨hcm 1 u, hcm (-1) u, fun ℓ z hct g => ?_⟩
  have rp := (rp2 𝕜 n X R 𝒱 𝔑 ℓ z hR hct).1
  have hWs : ∀ (a : ℂ) (x y : X) g, TwistedWhittakerCoefficient R ℓ z (a • x + y) g = a * TwistedWhittakerCoefficient R ℓ z x g + TwistedWhittakerCoefficient R ℓ z y g := by
    intro a x y g
    unfold TwistedWhittakerCoefficient
    rw [map_add, map_smul, map_add, map_smul, smul_eq_mul]; ring
  have hW0 : ∀ g, TwistedWhittakerCoefficient R ℓ z (0 : X) g = 0 := by intro g; unfold TwistedWhittakerCoefficient; simp
  have hWd : ∀ (ε : ℂ) (a b : Fin n) (w : X) g, TwistedWhittakerCoefficient R ℓ z (dV R ε a b w) g = ((dd 𝕜 : ℂ))⁻¹ * (TwistedWhittakerCoefficient R ℓ z (vectorDerivative R (a, b, false) w) g - ε * I * TwistedWhittakerCoefficient R ℓ z (vectorDerivative R (a, b, true) w) g) := by
    intro ε a b w g
    unfold dV TwistedWhittakerCoefficient
    rw [map_smul, map_sub, map_smul, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hl1 : ∀ w ∈ 𝒱, ∀ (a b : Fin n) g, lie (MonoidHom.id _) (single a b (1 : 𝕜)) (TwistedWhittakerCoefficient R ℓ z w) g = TwistedWhittakerCoefficient R ℓ z (vectorDerivative R (a, b, false) w) g + (if a = b then z * dd 𝕜 else 0) * TwistedWhittakerCoefficient R ℓ z w g := by
    intro w hw a b g
    have := (rp w hw).2 (a, b, false) g
    simpa [fld] using this
  have hl2 : ∀ w ∈ 𝒱, ∀ (a b : Fin n) g, lie (MonoidHom.id _) (single a b (RCLike.I : 𝕜)) (TwistedWhittakerCoefficient R ℓ z w) g = TwistedWhittakerCoefficient R ℓ z (vectorDerivative R (a, b, true) w) g := by
    intro w hw a b g
    have := (rp w hw).2 (a, b, true) g
    simpa [fld] using this
  have hE1 : ∀ w ∈ 𝒱, ∀ (a b : Fin n) g, elementaryLieDerivative (MonoidHom.id _) a b (TwistedWhittakerCoefficient R ℓ z w) g = TwistedWhittakerCoefficient R ℓ z (dV R 1 a b w) g + (if a = b then z else 0) * TwistedWhittakerCoefficient R ℓ z w g := by
    intro w hw a b g
    unfold elementaryLieDerivative
    rw [hl1 w hw, hl2 w hw, hWd]
    have : ((Module.finrank ℝ 𝕜 : ℕ) : ℂ) = (dd 𝕜 : ℂ) := rfl
    rw [this]
    split_ifs <;> field_simp <;> ring
  have hE2 : ∀ w ∈ 𝒱, ∀ (a b : Fin n) g, elementaryLieDerivative (MonoidHom.id _) a b (fun g => conj (TwistedWhittakerCoefficient R ℓ z w g)) g = conj (TwistedWhittakerCoefficient R ℓ z (dV R (-1) a b w) g + (if a = b then z else 0) * TwistedWhittakerCoefficient R ℓ z w g) := by
    intro w hw a b g
    unfold elementaryLieDerivative
    rw [lie_conj_apply, lie_conj_apply, hl1 w hw, hl2 w hw, hWd]
    have : ((Module.finrank ℝ 𝕜 : ℕ) : ℂ) = (dd 𝕜 : ℂ) := rfl
    rw [this]
    have hcd : conj (dd 𝕜 : ℂ) = (dd 𝕜 : ℂ) := map_natCast _ _
    have hcd0 : conj (dd 𝕜 : ℂ) ≠ 0 := by rw [hcd]; exact hd0
    split_ifs <;> simp only [map_add, map_mul, map_sub, map_inv₀, map_neg, map_one, conj_I, hcd, map_zero] <;> field_simp <;> ring
  have hf1 : ∀ (σ : Equiv.Perm (Fin n)) (l : List (Fin n)),
      l.foldr (fun b F x => elementaryLieDerivative (MonoidHom.id _) (σ b) b F x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * F x else 0) (TwistedWhittakerCoefficient R ℓ z v) =
        TwistedWhittakerCoefficient R ℓ z (l.foldr (fun b w => dV R 1 (σ b) b w + if σ b = b then (u + z + ((n : ℂ) - 1) / 2 - b.val) • w else 0) v) := by
    intro σ l
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.foldr_cons, List.foldr_cons, ih]
      funext x
      have hm := hfm 1 (fun b => u + z + ((n : ℂ) - 1) / 2 - b.val) σ l
      rw [hE1 _ hm]
      have h1 := hWs 1 (dV R 1 (σ b) b (l.foldr (fun b w => dV R 1 (σ b) b w + if σ b = b then (u + z + ((n : ℂ) - 1) / 2 - b.val) • w else 0) v))
      simp only [one_smul, one_mul] at h1
      rw [h1]
      split_ifs
      · have h2 := hWs (u + z + ((n : ℂ) - 1) / 2 - b.val) (l.foldr (fun b w => dV R 1 (σ b) b w + if σ b = b then (u + z + ((n : ℂ) - 1) / 2 - b.val) • w else 0) v) 0 x
        rw [add_zero, hW0, add_zero] at h2
        rw [h2]; ring
      · rw [hW0]; ring
  have hf2 : ∀ (σ : Equiv.Perm (Fin n)) (l : List (Fin n)),
      l.foldr (fun b F x => elementaryLieDerivative (MonoidHom.id _) (σ b) b F x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * F x else 0) (fun g => conj (TwistedWhittakerCoefficient R ℓ z v g)) =
        fun g => conj (TwistedWhittakerCoefficient R ℓ z (l.foldr (fun b w => dV R (-1) (σ b) b w + if σ b = b then (conj u + z + ((n : ℂ) - 1) / 2 - b.val) • w else 0) v) g) := by
    intro σ l
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.foldr_cons, List.foldr_cons, ih]
      funext x
      have hm := hfm (-1) (fun b => conj u + z + ((n : ℂ) - 1) / 2 - b.val) σ l
      rw [hE2 _ hm]
      have h1 := hWs 1 (dV R (-1) (σ b) b (l.foldr (fun b w => dV R (-1) (σ b) b w + if σ b = b then (conj u + z + ((n : ℂ) - 1) / 2 - b.val) • w else 0) v))
      simp only [one_smul, one_mul] at h1
      rw [h1]
      have h22 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
      split_ifs
      · have h2 := hWs (conj u + z + ((n : ℂ) - 1) / 2 - b.val) (l.foldr (fun b w => dV R (-1) (σ b) b w + if σ b = b then (conj u + z + ((n : ℂ) - 1) / 2 - b.val) • w else 0) v) 0 x
        rw [add_zero, hW0, add_zero] at h2
        rw [h2]
        simp only [map_add, map_mul, map_sub, map_div₀, conj_conj, map_natCast, map_one, h22]
        ring
      · rw [hW0]; simp
  have hsum : ∀ (Vs : Equiv.Perm (Fin n) → X) g, TwistedWhittakerCoefficient R ℓ z (∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) • Vs σ) g = ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) * TwistedWhittakerCoefficient R ℓ z (Vs σ) g := by
    intro Vs g
    unfold TwistedWhittakerCoefficient
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, mul_assoc]
  constructor
  · unfold capelli capelliDetVector
    rw [hsum]
    exact Finset.sum_congr rfl fun σ _ => by rw [hf1]
  · unfold capelli capelliDetVector
    rw [hsum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hf2, map_mul]
    simp

end GeneralLinearForms.Proofs₂.CapelliVectorFields
