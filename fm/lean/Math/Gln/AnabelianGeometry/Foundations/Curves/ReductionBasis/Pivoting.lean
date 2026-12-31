import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ)

def ConstantReduction₂ (c : Ω) : κ := if h : c ∈ b.O then b.r ⟨c, h⟩ else 0

theorem constantReduction₂_one : ConstantReduction₂ b 1 = 1 := by
  unfold ConstantReduction₂; rw [dif_pos b.O.one_mem]; exact map_one b.r

theorem constantReduction₂_zero : ConstantReduction₂ b 0 = 0 := by
  unfold ConstantReduction₂; rw [dif_pos b.O.zero_mem]; exact map_zero b.r

theorem constantReduction₂_mem {c : Ω} (h : c ∈ b.O) : ConstantReduction₂ b c = b.r ⟨c, h⟩ := by
  unfold ConstantReduction₂; rw [dif_pos h]

theorem exists_integral_basis_reduction_linearIndependent {J : Type} [Fintype J] : ∀ (n : ℕ) (W : Submodule Ω (J → Ω)),
    Module.finrank Ω W = n → ∃ u : Fin n → J → Ω, (∀ s, u s ∈ W ∧ ∀ j, u s j ∈ b.O) ∧
      LinearIndependent κ (fun s j => ConstantReduction₂ b (u s j)) := by
  intro n
  induction n with
  | zero =>
    intro W _
    exact ⟨Fin.elim0, fun s => Fin.elim0 s, linearIndependent_empty_type⟩
  | succ n ih =>
    intro W hW
    have hne : W ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hW; exact Nat.succ_ne_zero n hW.symm
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨j1, hj1⟩ : ∃ j, w j ≠ 0 := by
      by_contra h; push Not at h; exact hw0 (funext h)
    have : Nonempty J := ⟨j1⟩
    obtain ⟨j0, hj0⟩ := Finite.exists_max (fun j => ‖b.j (w j)‖)
    have hw00 : w j0 ≠ 0 := by
      intro h
      have h1 := hj0 j1
      rw [h, map_zero, norm_zero] at h1
      exact hj1 ((map_eq_zero b.j).1 (norm_le_zero_iff.1 h1))
    set u0 : J → Ω := (w j0)⁻¹ • w with hu0
    have hu0W : u0 ∈ W := W.smul_mem _ hwW
    have hu0j : u0 j0 = 1 := by simp [hu0, hw00]
    have hu0O : ∀ j, u0 j ∈ b.O := by
      intro j
      apply (b.ok.2.2.1 _).2
      simp only [hu0, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, norm_mul, norm_inv]
      have hp : 0 < ‖b.j (w j0)‖ := norm_pos_iff.2 ((map_ne_zero b.j).2 hw00)
      rw [inv_mul_le_iff₀ hp, mul_one]; exact hj0 j
    set W' : Submodule Ω (J → Ω) := W ⊓ LinearMap.ker (LinearMap.proj j0 : (J → Ω) →ₗ[Ω] Ω) with hW'
    have hsup : W' ⊔ Ω ∙ u0 = W := by
      apply le_antisymm
      · exact sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hu0W)
      · intro x hx
        have : x = (x - x j0 • u0) + x j0 • u0 := by abel
        rw [this]
        refine Submodule.add_mem_sup ⟨W.sub_mem hx (W.smul_mem _ hu0W), ?_⟩ (Submodule.mem_span_singleton.2 ⟨x j0, rfl⟩)
        simp [hu0j]
    have hinf : W' ⊓ Ω ∙ u0 = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hx1, hx2⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx2
      have : (c • u0) j0 = 0 := hx1.2
      simp [hu0j] at this
      simp [this]
    have hu0n : u0 ≠ 0 := by intro h; have := congrFun h j0; rw [hu0j] at this; simp at this
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq W' (Ω ∙ u0)
    rw [hsup, hinf, finrank_bot, finrank_span_singleton hu0n, add_zero, hW] at hdim
    obtain ⟨u', hu'W, hu'I⟩ := ih W' (by omega)
    refine ⟨Fin.cons u0 u', fun s => ?_, ?_⟩
    · refine Fin.cases ⟨hu0W, hu0O⟩ (fun s => ⟨(hu'W s).1.1, (hu'W s).2⟩) s
    · have hf : (fun s j => ConstantReduction₂ b ((Fin.cons u0 u' : Fin (n + 1) → J → Ω) s j)) =
          Fin.cons (fun j => ConstantReduction₂ b (u0 j)) (fun s j => ConstantReduction₂ b (u' s j)) := by
        funext s
        refine Fin.cases ?_ (fun s => ?_) s <;> simp
      rw [hf, linearIndependent_finCons]
      refine ⟨hu'I, fun hmem => ?_⟩
      have hle : Submodule.span κ (Set.range fun s j => ConstantReduction₂ b (u' s j)) ≤
          LinearMap.ker (LinearMap.proj j0 : (J → κ) →ₗ[κ] κ) := by
        rw [Submodule.span_le]
        rintro _ ⟨s, rfl⟩
        have h0 : u' s j0 = 0 := (hu'W s).1.2
        simp [h0, constantReduction₂_zero]
      have := hle hmem
      simp [hu0j, constantReduction₂_one] at this
end
end PadicSections.G.LocalCurveModels
