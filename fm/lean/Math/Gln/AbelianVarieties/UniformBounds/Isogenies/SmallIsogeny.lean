import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements
import Gln.ZilberPink.Siegel.WeaklySpecial.WeightedComparison

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.Iso
open Matrix
open SiegelZilberPink (ComparableToWeights)
open SiegelEffective (Big)
open Fintype (card)

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem mem {L : Sys Γ ι} {L' : Sys Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ zc ℝ a * L.j = L'.j * zc ℝ a ∧ ∀ s ∈ Δ, zc ProfiniteIntegerRing a * L.ρ s = L'.ρ s * zc ProfiniteIntegerRing a := Iff.rfl

theorem comp {L₁ : Sys Γ ι} {L₂ : Sys Γ κ} {L₃ : Sys Γ μ} {Δ Δ₁ Δ₂ : Subgroup Γ} {a : Matrix κ ι ℤ}
    {b : Matrix μ κ ℤ} (ha : a ∈ Hom L₁ L₂ Δ₁) (hb : b ∈ Hom L₂ L₃ Δ₂) (h₁ : Δ ≤ Δ₁) (h₂ : Δ ≤ Δ₂) :
    b * a ∈ Hom L₁ L₃ Δ := by
  rw [mem] at ha hb ⊢
  refine ⟨?_, fun s hs => ?_⟩
  · rw [intCastMatrix_mul₃, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hb.1, Matrix.mul_assoc]
  · rw [intCastMatrix_mul₃, Matrix.mul_assoc, ha.2 s (h₁ hs), ← Matrix.mul_assoc, hb.2 s (h₂ hs), Matrix.mul_assoc]

theorem inj {a : Matrix κ ι ℤ} {δ : ℕ} (u : GL κ ℤ) (v : GL ι ℤ) (h : Inj a δ) : Inj (u.1 * (a * v.1)) δ := by
  unfold AbelianUniformBounds.Inj at h ⊢
  obtain ⟨hδ, a', ha'⟩ := h
  refine ⟨hδ, v⁻¹.1 * (a' * u⁻¹.1), ?_⟩
  calc v⁻¹.1 * (a' * u⁻¹.1) * (u.1 * (a * v.1)) = v⁻¹.1 * (a' * (u⁻¹.1 * u.1) * a * v.1) := by
        simp only [Matrix.mul_assoc]
    _ = δ • 1 := by
        rw [Units.inv_mul, Matrix.mul_one, ha', Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Units.inv_mul]

theorem isog {L₁ L : Sys Γ ι} (γ : GL ι ℤ) (h : γ.1 ∈ Hom L₁ L ⊤) : Isog L₁ L := by
  have hi : Inj γ.1 1 := by
    unfold AbelianUniformBounds.Inj
    exact ⟨one_pos, γ⁻¹.1, by rw [one_smul, Units.inv_mul]⟩
  unfold AbelianUniformBounds.Isog
  exact ⟨rfl, γ.1, h, 1, hi⟩

theorem wt_le {n : ℕ} {Q : Matrix ι ι ℝ} {w : ι → ℝ} (hn : card ι ≤ n)
    (h : ComparableToWeights (1 / (card ι + 1).factorial) Q w) : ComparableToWeights (1 / (n + 1).factorial) Q w :=
  (SiegelZilberPink.S3_holds ι ι _ Q w (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))) h).1 _
    (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _)))
    (one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.factorial_pos _)) (Nat.cast_le.2 (Nat.factorial_le (by omega))))

end AbelianUniformBounds.P.Iso

open AbelianUniformBounds AbelianUniformBounds.P.Iso in
theorem AbelianUniformBounds.P.iso (h1 : AbelianUniformBounds.IS1) (h2 : AbelianUniformBounds.PolarizedLatticeReduction) (h3 : AbelianUniformBounds.SmallHomomorphismSpan) (h4 : AbelianUniformBounds.InjectiveElementOfSpan) (h5 : AbelianUniformBounds.NumericalBounds₂) : AbelianUniformBounds.LatticeIsogenyBound := by
  intro Γ ι κ _ _ _ _ _ L L' R X χ Δ hR hn hP hP' hF
  unfold AbelianUniformBounds.Iso
  rintro ⟨a0, ha0, δ0, hi0⟩
  obtain ⟨γ, L₁, E, w, hγ, hγi, hE, hw⟩ := h2 Γ ι L χ hP
  obtain ⟨γ', L₁', E', w', hγ', hγi', hE', hw'⟩ := h2 Γ κ L' χ hP'
  have hS := (h1 Γ ι κ L L').2.2.2.1 L₁ L₁' (isog γ hγ) (isog γ' hγ')
  obtain ⟨N, hNX, hN⟩ := hF _ hS
  have hB : SiegelEffective.Big (SiegelEffective.E 1 R) := hR.E 1
  have hn' : Fintype.card ι + Fintype.card κ ≤ SiegelEffective.E 1 R := SiegelEffective.up0 1 hn
  have hf : (Fintype.card ι + Fintype.card κ + 1).factorial ≤ SiegelEffective.E 1 R :=
    SiegelEffective.step0 hR (SiegelEffective.Le.fact (SiegelEffective.Le.add (j := 0) (SiegelEffective.Le.atom hn) SiegelEffective.Le.num)).mono
  have hsm := h3 Γ ι κ L₁ L₁' (SiegelEffective.E 1 R) N (1 / (Fintype.card ι + Fintype.card κ + 1).factorial) χ E E' w w' Δ hB hn'
    (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))) (by rw [one_div, inv_inv]; exact_mod_cast hf)
    hE hE' (wt_le (by omega) hw) (wt_le (by omega) hw') hN
  obtain ⟨b, hb, δ, hδ, b', hδ0, hb', -⟩ := h4 ι κ (SiegelEffective.E 1 R) _ (Hom L₁ L₁' Δ) hB hn' hsm
    ⟨_, comp (comp hγ ha0 le_top le_rfl) hγi' le_rfl le_top, δ0, inj _ _ hi0⟩
  refine ⟨γ'.1 * (b * γ⁻¹.1), comp (comp hγi hb le_top le_rfl) hγ' le_rfl le_top, δ, ?_, inj _ _ ?_⟩
  · rw [(h5.2.1 12 R N hR).2.1, (h5.2.1 1 R _ hR).2.1] at hδ
    exact hδ.trans (h5.1 _ (12 + 1) 16 R _ X hR (by norm_num) (by norm_num)
      (by unfold AbelianUniformBounds.pw; exact Nat.pow_le_pow_left (by omega) _))
  · unfold AbelianUniformBounds.Inj
    exact ⟨hδ0, b', hb'⟩
