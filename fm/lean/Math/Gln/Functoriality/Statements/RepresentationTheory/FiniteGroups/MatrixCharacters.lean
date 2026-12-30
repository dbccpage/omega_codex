import Gln.Functoriality.Statements.Statements.Cuspidality.ArtinMackeyStatements
open Module Representation
noncomputable section
namespace TransferCuspidality.MatrixCharacterTheory
variable {G : Type} [Group G] {N : ℕ}

def rp (ρ : G →* GL (Fin N) ℂ) : Representation ℂ G (Fin N → ℂ) where
  toFun g := Matrix.toLin' (ρ g).val
  map_one' := by simp; rfl
  map_mul' x y := by
    rw [map_mul, Units.val_mul, Matrix.toLin'_mul]; rfl

theorem matrixRepresentation_apply (ρ : G →* GL (Fin N) ℂ) (g : G) (v : Fin N → ℂ) :
    rp ρ g v = Matrix.mulVec (ρ g).val v := rfl

theorem character_matrixRepresentation (ρ : G →* GL (Fin N) ℂ) (g : G) : (rp ρ).character g = trc ρ g := by
  change LinearMap.trace ℂ _ (Matrix.toLin' (ρ g).val) = _
  rw [Matrix.trace_toLin'_eq]; rfl

theorem card_sum [Fintype G] {N' : ℕ} (ρ : G →* GL (Fin N) ℂ) (ρ' : G →* GL (Fin N') ℂ) :
    ∑ g, trc ρ' g * trc ρ g⁻¹ = Nat.card G * finrank ℂ (IntertwiningMap (rp ρ) (rp ρ')) := by
  have hc : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.card_pos (α := G)).ne'
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hc
  have := card_inv_mul_sum_char_mul_char_eq_finrank (rp ρ) (rp ρ')
  simp only [character_matrixRepresentation] at this
  rw [← this, mul_inv_cancel_left₀ hc]

theorem of_irr (ρ : G →* GL (Fin N) ℂ) (h : (rp ρ).IsIrreducible) :
    (∀ W : Submodule ℂ (Fin N → ℂ), (∀ g, ∀ y ∈ W, Matrix.mulVec (ρ g).val y ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      0 < N := by
  constructor
  · intro W hW
    let S : Subrepresentation (rp ρ) := ⟨W, fun g _ hv => hW g _ hv⟩
    rcases h.eq_bot_or_eq_top S with e | e
    · exact Or.inl (congrArg Subrepresentation.toSubmodule e)
    · exact Or.inr (congrArg Subrepresentation.toSubmodule e)
  · by_contra hN
    obtain rfl : N = 0 := by omega
    have : (⊥ : Subrepresentation (rp ρ)) = ⊤ :=
      Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)
    exact bot_ne_top this

theorem irr_of (ρ : G →* GL (Fin N) ℂ)
    (h : ∀ W : Submodule ℂ (Fin N → ℂ), (∀ g, ∀ y ∈ W, Matrix.mulVec (ρ g).val y ∈ W) → W = ⊥ ∨ W = ⊤)
    (hN : 0 < N) : (rp ρ).IsIrreducible := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun S => ?_ }
  · exact bot_ne_top (α := Submodule ℂ (Fin N → ℂ)) (congrArg Subrepresentation.toSubmodule e)
  · rcases h S.toSubmodule (fun g y hy => S.apply_mem_toSubmodule g hy) with e | e
    · exact Or.inl (Subrepresentation.toSubmodule_injective e)
    · exact Or.inr (Subrepresentation.toSubmodule_injective e)

theorem pos_of_rank (ρ : G →* GL (Fin N) ℂ)
    (h : finrank ℂ (IntertwiningMap (rp ρ) (rp ρ)) = 1) : 0 < N := by
  by_contra hN
  obtain rfl : N = 0 := by omega
  have : Subsingleton (IntertwiningMap (rp ρ) (rp ρ)) :=
    ⟨fun f g => IntertwiningMap.ext (Subsingleton.elim _ _)⟩
  rw [finrank_zero_of_subsingleton] at h
  exact zero_ne_one h

theorem simple_of_rank [Fintype G] (ρ : G →* GL (Fin N) ℂ)
    (h : finrank ℂ (IntertwiningMap (rp ρ) (rp ρ)) = 1)
    (W : Submodule ℂ (Fin N → ℂ)) (hW : ∀ g, ∀ y ∈ W, Matrix.mulVec (ρ g).val y ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  have hN := pos_of_rank ρ h
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hc : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.card_pos (α := G)).ne'
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  have hp' : ∀ w ∈ W, (p w : Fin N → ℂ) = w := fun w hw => by
    have := LinearMap.congr_fun hp ⟨w, hw⟩
    simpa using congrArg Subtype.val this
  let T : (Fin N → ℂ) → (Fin N → ℂ) := fun v => ∑ g, rp ρ g (p (rp ρ g⁻¹ v) : Fin N → ℂ)
  have hT : ∀ (x : G) (v : Fin N → ℂ), T (rp ρ x v) = rp ρ x (T v) := fun x v => by
    simp only [T]
    rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft x)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e1 : rp ρ (x * y)⁻¹ (rp ρ x v) = rp ρ y⁻¹ v := by
      rw [← Module.End.mul_apply, ← map_mul]; simp
    have e2 : ∀ w, rp ρ (x * y) w = rp ρ x (rp ρ y w) := fun w => by
      rw [map_mul]; rfl
    simp only [Equiv.coe_mulLeft, e1, e2]
  have hTw : ∀ w ∈ W, T w = (Nat.card G : ℂ) • w := fun w hw => by
    have : ∀ g : G, rp ρ g (p (rp ρ g⁻¹ w) : Fin N → ℂ) = w := fun g => by
      have e : (p (rp ρ g⁻¹ w) : Fin N → ℂ) = rp ρ g⁻¹ w := hp' _ (hW g⁻¹ w hw)
      rw [e, ← Module.End.mul_apply, ← map_mul]; simp
    simp only [T, this, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
    exact Nat.cast_smul_eq_nsmul ℂ _ _ |>.symm
  have hTr : ∀ v, T v ∈ W := fun v =>
    W.sum_mem fun g _ => hW g _ (p (rp ρ g⁻¹ v)).2
  let P : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    (Nat.card G : ℂ)⁻¹ • ∑ g, rp ρ g ∘ₗ W.subtype ∘ₗ p ∘ₗ rp ρ g⁻¹
  have hPT : ∀ v, P v = (Nat.card G : ℂ)⁻¹ • T v := fun v => by
    simp [P, T, LinearMap.sum_apply]
  let f : IntertwiningMap (rp ρ) (rp ρ) :=
    P.intertwiningMap_of_isIntertwiningMap _ _ fun x v => by
      rw [hPT, hPT, hT, map_smul]
  have hf : ∀ v, f v = (Nat.card G : ℂ)⁻¹ • T v := hPT
  have hne : IntertwiningMap.id (rp ρ) ≠ 0 := fun e => by
    have : ∀ v : Fin N → ℂ, v = 0 := fun v => by
      simpa using congrArg (fun u : IntertwiningMap (rp ρ) (rp ρ) => u v) e
    exact one_ne_zero (this 1)
  obtain ⟨c, hc'⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 h f
  have hcv : ∀ v, f v = c • v := fun v => by rw [← hc']; rfl
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨w, hw, hw0⟩ := W.exists_mem_ne_zero_of_ne_bot hb
  have h1 : f w = w := by rw [hf, hTw w hw, inv_smul_smul₀ hc]
  have hc1 : c = 1 := by
    rw [hcv] at h1
    have : (c - 1) • w = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hw0)
  refine eq_top_iff.2 fun v _ => ?_
  have : f v = v := by rw [hcv, hc1, one_smul]
  rw [← this, hf]
  exact W.smul_mem _ (hTr v)

theorem sum_iff [Fintype G] (ρ : G →* GL (Fin N) ℂ) :
    ∑ g, trc ρ g * trc ρ g⁻¹ = Nat.card G ↔ finrank ℂ (IntertwiningMap (rp ρ) (rp ρ)) = 1 := by
  have hc : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.card_pos (α := G)).ne'
  rw [card_sum]
  constructor
  · intro h
    have : ((finrank ℂ (IntertwiningMap (rp ρ) (rp ρ)) : ℕ) : ℂ) = 1 :=
      mul_left_cancel₀ hc (by rw [h, mul_one])
    exact_mod_cast this
  · intro h
    rw [h]; simp

theorem irr_iff_sum [Fintype G] (ρ : G →* GL (Fin N) ℂ) :
    ((∀ W : Submodule ℂ (Fin N → ℂ), (∀ g, ∀ y ∈ W, Matrix.mulVec (ρ g).val y ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      0 < N) ↔ ∑ g, trc ρ g * trc ρ g⁻¹ = Nat.card G := by
  rw [sum_iff]
  constructor
  · rintro ⟨h, hN⟩
    have := irr_of ρ h hN
    exact IsIrreducible.finrank_intertwiningMap_self (rp ρ)
  · intro h
    exact ⟨simple_of_rank ρ h, pos_of_rank ρ h⟩

theorem iso_of [Fintype G] (ρ ρ' : G →* GL (Fin N) ℂ)
    (h : ∑ g, trc ρ g * trc ρ g⁻¹ = Nat.card G) (h' : ∑ g, trc ρ' g * trc ρ' g⁻¹ = Nat.card G)
    (h0 : ∑ g, trc ρ g * trc ρ' g⁻¹ ≠ 0) :
    ∃ X : GL (Fin N) ℂ, ∀ g, X * ρ g = ρ' g * X := by
  obtain ⟨a, b⟩ := (irr_iff_sum ρ).2 h
  obtain ⟨a', b'⟩ := (irr_iff_sum ρ').2 h'
  have i1 := irr_of ρ a b
  have i2 := irr_of ρ' a' b'
  have hs : ∑ g, trc ρ g * trc ρ' g⁻¹ = ∑ g, trc ρ' g * trc ρ g⁻¹ := by
    rw [← Equiv.sum_comp (Equiv.inv G)]
    exact Finset.sum_congr rfl fun g _ => by simp [mul_comm]
  obtain ⟨f, hf⟩ : ∃ f : IntertwiningMap (rp ρ) (rp ρ'), f ≠ 0 := by
    by_contra H
    push Not at H
    have : Subsingleton (IntertwiningMap (rp ρ) (rp ρ')) := ⟨fun x y => (H x).trans (H y).symm⟩
    apply h0
    rw [hs, card_sum, finrank_zero_of_subsingleton]; simp
  have hb := (IsIrreducible.bijective_or_eq_zero f).resolve_right hf
  let e := LinearEquiv.ofBijective f.toLinearMap hb
  let X : GL (Fin N) ℂ := ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp]; simp, by rw [← LinearMap.toMatrix'_comp]; simp⟩
  refine ⟨X, fun g => Units.ext ?_⟩
  rw [Units.val_mul, Units.val_mul]
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
  change Matrix.toLin' (LinearMap.toMatrix' e.toLinearMap) ∘ₗ _ = _ ∘ₗ Matrix.toLin' (LinearMap.toMatrix' e.toLinearMap)
  rw [Matrix.toLin'_toMatrix']
  exact LinearMap.ext fun v => IntertwiningMap.isIntertwining _ _ f g v

end TransferCuspidality.MatrixCharacterTheory

namespace TransferCuspidality

theorem finiteGroupCharacterTheory : FiniteGroupCharacterTheory₂ := fun _ _ _ _ ρ ρ' =>
  ⟨MatrixCharacterTheory.irr_iff_sum ρ, MatrixCharacterTheory.iso_of ρ ρ'⟩

end TransferCuspidality
