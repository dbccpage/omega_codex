import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.FactorMultiplicative

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem smul_root_eq_inv_of_cyclotomicChar_eq_neg_one (τ : padicAbsGaloisGroup p) (hτ : ((padicCyclotomicChar (p := p) τ : ℤ_[p]ˣ) : ℤ_[p]) = -1)
    (n : ℕ) (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ n) = 1) : τ • ζ = ζ⁻¹ := by
  have hNZ : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  set k := (PadicInt.toZModPow n (padicCyclotomicChar (p := p) τ : ℤ_[p])).val with hk
  have hk1 : ((k + 1 : ℕ) : ZMod (p ^ n)) = 0 := by
    rw [Nat.cast_add, hk, ZMod.natCast_zmod_val, hτ, map_neg, map_one, Nat.cast_one,
      neg_add_cancel]
  obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hk1
  have h1 : ζ ^ k * ζ = 1 := by
    rw [← pow_succ, hm, pow_mul, hζ, one_pow]
  rw [padicCyclotomicChar_cyc n ζ hζ τ, ← hk]
  exact eq_inv_of_mul_eq_one_left h1

theorem crossedHomLine_inv_char_conjugate {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    {ρ : H0 →* MulAut F} {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} (hψ : IsPPowerOrderChar p ⊤ ψ)
    {φ : (⊤ : Subgroup F) → ℂ_[p]} {H : Subgroup (padicInertiaSubgroup p)} {c : padicInertiaSubgroup p → ℂ_[p]}
    {φ' : (⊤ : Subgroup F) → ℂ_[p]} {H' : Subgroup (padicInertiaSubgroup p)} {c' : padicInertiaSubgroup p → ℂ_[p]}
    (hL : isCrossedHomLine p ρ ψ φ H c) (hL' : isCrossedHomLine p ρ ψ⁻¹ φ' H' c') (τ : padicAbsGaloisGroup p)
    (hτ : ((padicCyclotomicChar (p := p) τ : ℤ_[p]ˣ) : ℤ_[p]) = -1) :
    ∃ G' : Subgroup (padicInertiaSubgroup p), IsOpen (G' : Set (padicInertiaSubgroup p)) ∧ G' ≤ H ⊓ H' ∧
      ∀ σ ∈ G', c' σ = τ • c σ := by
  obtain ⟨hφZ, hφB, -, ⟨G0, hG0o, hG0⟩, hHo, hHH0, -, hrel⟩ := hL
  obtain ⟨-, hφB', hspan', ⟨G0', hG0o', hG0'⟩, hHo', hHH0', hkeep', hrel'⟩ := hL'
  obtain ⟨n, hn⟩ := hψ.2
  have hni : ∀ v, ((ψ⁻¹ v : ℂ_[p]ˣ) : ℂ_[p]) = ((ψ v : ℂ_[p]ˣ) : ℂ_[p])⁻¹ := fun v => by
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  have hζ : ∀ v, ((ψ v : ℂ_[p]ˣ) : ℂ_[p]) ^ (p ^ n) = 1 := fun v => by
    rw [← Units.val_pow_eq_pow_val, hn v, Units.val_one]
  have hζi : ∀ v, ((ψ⁻¹ v : ℂ_[p]ˣ) : ℂ_[p]) ^ (p ^ n) = 1 := fun v => by
    rw [hni, inv_pow, hζ v, inv_one]
  set T : ℂ_[p] →+* ℂ_[p] := galoisExtendCompletion τ with hT
  have hTψ : ∀ v, T (ψ v : ℂ_[p]) = ((ψ⁻¹ v : ℂ_[p]ˣ) : ℂ_[p]) := fun v => by
    rw [hT, ← padicAbsGalois_smul_def, smul_root_eq_inv_of_cyclotomicChar_eq_neg_one τ hτ n _ (hζ v), hni]
  have hφbZ : (fun v => T (φ v)) ∈ crossedHomSubmodule p ⊤ ψ⁻¹ := by
    refine ⟨(galoisExtendCompletion_continuous τ).comp hφZ.1, fun v w => ?_⟩
    show T (φ (v * w)) = T (φ v) + _ * T (φ w)
    rw [hφZ.2, map_add, map_mul, hTψ]
  obtain ⟨a, hab⟩ := hspan' _ hφbZ
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hab
  have hbv : ∀ v, T (φ v) = a * φ' v + b * (((ψ⁻¹ v : ℂ_[p]ˣ) : ℂ_[p]) - 1) := fun v => by
    have h := congrFun hb v
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h
    linear_combination -h
  have ha : a ≠ 0 := by
    intro ha0
    apply hφB
    refine Submodule.mem_span_singleton.mpr ⟨galoisExtendCompletion τ⁻¹ b, ?_⟩
    funext v
    have hinv : ∀ z : ℂ_[p], galoisExtendCompletion τ⁻¹ (T z) = z := fun z => by
      rw [hT, ← padicAbsGalois_smul_def, ← padicAbsGalois_smul_def]
      exact inv_smul_smul τ z
    have h1 := congrArg (galoisExtendCompletion τ⁻¹) (hbv v)
    rw [ha0, zero_mul, zero_add, hinv, map_mul, map_sub, map_one, ← hTψ, hinv] at h1
    simp only [Pi.smul_apply, smul_eq_mul]
    exact h1.symm
  have hLB : ∀ k l : ℂ_[p], (∀ v, k * φ' v = l * (((ψ⁻¹ v : ℂ_[p]ˣ) : ℂ_[p]) - 1)) → k = 0 := by
    intro k l h
    by_contra hk
    apply hφB'
    refine Submodule.mem_span_singleton.mpr ⟨k⁻¹ * l, ?_⟩
    funext v
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, ← h v, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  set K := cyclotomicUnitsKerModPow p (n + 1) with hK
  refine ⟨H ⊓ H' ⊓ G0 ⊓ G0' ⊓ K, ?_, ?_, ?_⟩
  · simp only [Subgroup.coe_inf]
    exact (((hHo.inter hHo').inter hG0o).inter hG0o').inter (cyclotomicUnitsKerModPow_open p (n + 1))
  · intro σ hσ
    simp only [Subgroup.mem_inf] at hσ ⊢
    exact ⟨hσ.1.1.1.1, hσ.1.1.1.2⟩
  intro σ hσ
  simp only [Subgroup.mem_inf] at hσ
  obtain ⟨⟨⟨⟨hσH, hσH'⟩, hσ0⟩, hσ0'⟩, hσK⟩ := hσ
  obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.mp (hrel ⟨σ, hHH0 hσH⟩ hσH)
  obtain ⟨l', hl'⟩ := Submodule.mem_span_singleton.mp (hrel' ⟨σ, hHH0' hσH'⟩ hσH')
  have hρ : (⟨σ, hHH0 hσH⟩ : H0) = ⟨σ, hHH0' hσH'⟩ := rfl
  have hk := hLB (a * (c' σ - T (c σ))) (T (c σ) * b + T l - a * l' - b) (fun v => by
    have e1 := congrFun hl v
    have e2 := congrFun hl' v
    have e3 := hbv v
    have e4 := hbv (toTopSubgroup (ρ ⟨σ, hHH0 hσH⟩ (v : F)))
    have e5 : ((ψ⁻¹ (toTopSubgroup (ρ ⟨σ, hHH0 hσH⟩ (v : F))) : ℂ_[p]ˣ) : ℂ_[p]) = ψ⁻¹ v := by
      rw [hρ, hkeep'.2 ⟨σ, hHH0' hσH'⟩ hσH' v (Subgroup.mem_top _)]
      exact cyclotomicUnitsKerModPow_fix p n σ hσK _ (hζi v)
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    rw [hG0 σ hσ0 v] at e1
    rw [hG0' σ hσ0' v, ← hρ] at e2
    have e6 := congrArg T e1
    rw [map_mul, map_sub, map_sub, map_one, hTψ, map_mul] at e6
    rw [e5] at e4
    linear_combination -e6 - e4 + a * e2 + T (c σ) * e3)
  have hk' := (mul_eq_zero.mp hk).resolve_left ha
  rw [padicAbsGalois_smul_def]
  exact sub_eq_zero.mp hk'

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
