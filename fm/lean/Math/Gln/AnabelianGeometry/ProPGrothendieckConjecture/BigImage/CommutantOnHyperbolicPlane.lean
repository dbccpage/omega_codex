import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.TransvectionIdentities

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix

section
variable {K m : Type} [Field K] [CharZero K] [Fintype m] [DecidableEq m] {Ω : Matrix m m K}

theorem alternatingFormOfMatrix_sub_left (x x' y : m → K) : alternatingFormOfMatrix Ω (x - x') y = alternatingFormOfMatrix Ω x y - alternatingFormOfMatrix Ω x' y := by
  simp [alternatingFormOfMatrix, sub_vecMul, sub_dotProduct]

theorem exists_eq_plane_projector_add_scalar (hΩ : Ωᵀ = -Ω) (hd : IsUnit Ω.det) {Z : Matrix m m K} {x₀ y₀ : m → K} (h1 : alternatingFormOfMatrix Ω x₀ y₀ = 1)
    (hc : ∀ v, ((alternatingFormOfMatrix Ω v x₀ = 0 ∧ alternatingFormOfMatrix Ω v y₀ = 0) ∨ v = x₀ ∨ v = y₀ ∨ v = x₀ + y₀) →
      rankOneOfForm Ω v v * Z = Z * rankOneOfForm Ω v v) :
    ∃ l μ : K, Z = (l - μ) • (rankOneOfForm Ω y₀ x₀ - rankOneOfForm Ω x₀ y₀) + μ • (1 : Matrix m m K) := by
  have h1' : alternatingFormOfMatrix Ω y₀ x₀ = -1 := by rw [alternatingFormOfMatrix_antisymm hΩ, h1]
  obtain ⟨l, hl⟩ := eigenvector_of_commute_rank_one_square hd (hc x₀ (.inr (.inl rfl)))
  obtain ⟨l2, hl2⟩ := eigenvector_of_commute_rank_one_square hd (hc y₀ (.inr (.inr (.inl rfl))))
  obtain ⟨l3, hl3⟩ := eigenvector_of_commute_rank_one_square hd (hc (x₀ + y₀) (.inr (.inr (.inr rfl))))
  rw [mulVec_add, hl, hl2] at hl3
  have e2 : l2 = l := by
    have a := congrArg (fun z => alternatingFormOfMatrix Ω z y₀) hl3
    have b := congrArg (fun z => alternatingFormOfMatrix Ω z x₀) hl3
    simp only [alternatingFormOfMatrix_add_left, alternatingFormOfMatrix_smul_left, h1, h1', alternatingFormOfMatrix_self hΩ] at a b
    linear_combination -b - a
  let W : Submodule K (m → K) :=
    { carrier := {z | alternatingFormOfMatrix Ω z x₀ = 0 ∧ alternatingFormOfMatrix Ω z y₀ = 0}
      add_mem' := fun {a b} ha hb => ⟨by rw [alternatingFormOfMatrix_add_left, ha.1, hb.1, add_zero], by rw [alternatingFormOfMatrix_add_left, ha.2, hb.2, add_zero]⟩
      zero_mem' := by simp [alternatingFormOfMatrix]
      smul_mem' := fun c {z} hz => ⟨by rw [alternatingFormOfMatrix_smul_left, hz.1, mul_zero], by rw [alternatingFormOfMatrix_smul_left, hz.2, mul_zero]⟩ }
  have memW : ∀ z, z ∈ W ↔ alternatingFormOfMatrix Ω z x₀ = 0 ∧ alternatingFormOfMatrix Ω z y₀ = 0 := fun z => Iff.rfl
  have hW : ∀ w ∈ W, ∃ k : K, Z *ᵥ w = k • w := fun w hw => eigenvector_of_commute_rank_one_square hd (hc w (.inl ((memW w).1 hw)))
  have mt : ∀ w ∈ W, Matrix.toLin' Z w ∈ W := fun w hw => by
    obtain ⟨k, hk⟩ := hW w hw
    rw [Matrix.toLin'_apply, hk]
    exact W.smul_mem k hw
  obtain ⟨μ, hμ⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
      (f := (Matrix.toLin' Z).restrict mt) fun w => by
    obtain ⟨k, hk⟩ := hW w w.2
    rw [LinearIndependent.pair_iff]
    push_neg
    refine ⟨k, -1, ?_, fun _ => by norm_num⟩
    apply Subtype.ext
    simp [hk]
  have hWμ : ∀ w ∈ W, Z *ᵥ w = μ • w := fun w hw => by
    have := congrArg (fun g => ((g ⟨w, hw⟩ : W) : m → K)) hμ
    simpa using this
  refine ⟨l, μ, Matrix.toLin'.injective (LinearMap.ext fun z => ?_)⟩
  simp only [Matrix.toLin'_apply]
  have hp : z - (alternatingFormOfMatrix Ω z y₀ • x₀ - alternatingFormOfMatrix Ω z x₀ • y₀) ∈ W := (memW _).2
    ⟨by simp only [alternatingFormOfMatrix_sub_left, alternatingFormOfMatrix_smul_left, alternatingFormOfMatrix_self hΩ, h1, h1']; ring, by simp only [alternatingFormOfMatrix_sub_left, alternatingFormOfMatrix_smul_left, alternatingFormOfMatrix_self hΩ, h1, h1']; ring⟩
  have sp : Z *ᵥ z = Z *ᵥ (alternatingFormOfMatrix Ω z y₀ • x₀ - alternatingFormOfMatrix Ω z x₀ • y₀) +
      Z *ᵥ (z - (alternatingFormOfMatrix Ω z y₀ • x₀ - alternatingFormOfMatrix Ω z x₀ • y₀)) := by
    rw [← mulVec_add, add_sub_cancel]
  rw [sp, hWμ _ hp, mulVec_sub, mulVec_smul, mulVec_smul, hl, hl2, e2]
  simp only [add_mulVec, smul_mulVec, sub_mulVec, rankOneOfForm_mulVec, one_mulVec, alternatingFormOfMatrix_antisymm hΩ x₀ z, alternatingFormOfMatrix_antisymm hΩ y₀ z]
  module
end
end ProPGrothendieck.BigImage₂
