import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LocalPoints.Statement

namespace AbsoluteGrothendieck.LocalPointsOfSections.InducedRepresentations
open AbsoluteGrothendieck.VirtualCharacterLemmas Topology
noncomputable section

variable {Γ : Type} [Group Γ] (V : Subgroup Γ)

open Classical in
def inducedBlockMatrix₂ {d : ℕ} (ρ : V →* Matrix (Fin d) (Fin d) ℂ) (g : Γ) :
    Matrix ((Γ ⧸ V) × Fin d) ((Γ ⧸ V) × Fin d) ℂ :=
  fun x y => if h : x.1.out⁻¹ * g * y.1.out ∈ V then ρ ⟨_, h⟩ x.2 y.2 else 0

theorem out_inv_mul_mul_out_mem_iff {g : Γ} {x y : Γ ⧸ V} :
    x.out⁻¹ * g * y.out ∈ V ↔ x = (QuotientGroup.mk (g * y.out) : Γ ⧸ V) := by
  conv_rhs => rw [← QuotientGroup.out_eq' x]
  rw [QuotientGroup.eq, mul_assoc]

theorem inducedBlockMatrix_mul [Fintype (Γ ⧸ V)] {d : ℕ} (ρ : V →* Matrix (Fin d) (Fin d) ℂ) (g h : Γ) :
    inducedBlockMatrix₂ V ρ (g * h) = inducedBlockMatrix₂ V ρ g * inducedBlockMatrix₂ V ρ h := by
  ext x z
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hz : x.1.out⁻¹ * (g * h) * z.1.out ∈ V
  · rw [Finset.sum_eq_single (QuotientGroup.mk (h * z.1.out) : Γ ⧸ V)]
    · have h2 : (QuotientGroup.mk (h * z.1.out) : Γ ⧸ V).out⁻¹ * h * z.1.out ∈ V :=
        (out_inv_mul_mul_out_mem_iff V).2 rfl
      have h1 : x.1.out⁻¹ * g * (QuotientGroup.mk (h * z.1.out) : Γ ⧸ V).out ∈ V := by
        have := V.mul_mem hz (V.inv_mem h2)
        convert this using 1; group
      simp only [inducedBlockMatrix₂, dif_pos hz, dif_pos h1, dif_pos h2]
      have e : (⟨_, hz⟩ : V) = ⟨_, h1⟩ * ⟨_, h2⟩ := Subtype.ext (by simp only [Subgroup.coe_mul]; group)
      rw [e, map_mul, Matrix.mul_apply]
    · intro q _ hq
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ¬ q.out⁻¹ * h * z.1.out ∈ V := fun e => hq ((out_inv_mul_mul_out_mem_iff V).1 e)
      simp only [inducedBlockMatrix₂, dif_neg this, mul_zero]
    · simp
  · rw [inducedBlockMatrix₂, dif_neg hz]
    symm
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun j _ => ?_
    simp only [inducedBlockMatrix₂]
    split_ifs with h1 h2
    · exact absurd (by convert V.mul_mem h1 h2 using 1; group) hz
    all_goals simp

theorem inducedBlockMatrix_one [DecidableEq (Γ ⧸ V)] {d : ℕ} (ρ : V →* Matrix (Fin d) (Fin d) ℂ) :
    inducedBlockMatrix₂ V ρ 1 = 1 := by
  ext x z
  obtain ⟨q, i⟩ := x
  obtain ⟨q', j⟩ := z
  by_cases h : q = q'
  · subst h
    have h1 : q.out⁻¹ * 1 * q.out ∈ V := by simp
    rw [inducedBlockMatrix₂, dif_pos h1]
    have e : (⟨_, h1⟩ : V) = 1 := Subtype.ext (by simp)
    rw [e, map_one]
    simp [Matrix.one_apply]
  · have h1 : ¬ q.out⁻¹ * 1 * q'.out ∈ V := fun e =>
      h (by rw [(out_inv_mul_mul_out_mem_iff V).1 e, one_mul, QuotientGroup.out_eq'])
    rw [inducedBlockMatrix₂, dif_neg h1, Matrix.one_apply, if_neg]
    simp [h]

def inducedMatrixRep [Fintype (Γ ⧸ V)] [DecidableEq (Γ ⧸ V)] {d : ℕ} (ρ : V →* Matrix (Fin d) (Fin d) ℂ) :
    Γ →* Matrix ((Γ ⧸ V) × Fin d) ((Γ ⧸ V) × Fin d) ℂ where
  toFun := inducedBlockMatrix₂ V ρ
  map_one' := inducedBlockMatrix_one V ρ
  map_mul' := inducedBlockMatrix_mul V ρ

theorem indM_trace [V.Normal] [Fintype (Γ ⧸ V)] {d : ℕ} (ρ : V →* Matrix (Fin d) (Fin d) ℂ)
    (χ : Γ → ℂ) (hχ : ∀ v : V, χ v = (ρ v).trace) (g : Γ) [Decidable (g ∈ V)] :
    (inducedBlockMatrix₂ V ρ g).trace = if g ∈ V then ∑ q : Γ ⧸ V, χ (q.out⁻¹ * g * q.out) else 0 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  split_ifs with hg
  · refine Finset.sum_congr rfl fun q _ => ?_
    have h1 : q.out⁻¹ * g * q.out ∈ V := by
      have := ‹V.Normal›.conj_mem g hg q.out⁻¹
      rwa [inv_inv] at this
    rw [show q.out⁻¹ * g * q.out = ((⟨_, h1⟩ : V) : Γ) from rfl, hχ ⟨_, h1⟩, Matrix.trace]
    simp only [Matrix.diag, inducedBlockMatrix₂, dif_pos h1]
  · refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun i _ => ?_
    have h1 : ¬ q.out⁻¹ * g * q.out ∈ V := fun e =>
      hg (by convert ‹V.Normal›.conj_mem _ e q.out using 1; group)
    simp only [Matrix.diag, inducedBlockMatrix₂, dif_neg h1]

end
end AbsoluteGrothendieck.LocalPointsOfSections.InducedRepresentations
