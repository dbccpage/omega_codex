import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AddingVariables.LeafModule

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AddingVariables
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

def firstVariablesEmbedding (m m2 : ℕ) : Fin (m + 1) ↪ Fin (m + m2 + 1) := Fin.castLEEmb (by omega)

theorem firstVariablesEmbedding_zero (m m2 : ℕ) : firstVariablesEmbedding m m2 0 = 0 := rfl
theorem firstVariablesEmbedding_succ (m m2 : ℕ) (i : Fin m) : firstVariablesEmbedding m m2 i.succ = (Fin.castAdd m2 i).succ := rfl
theorem natAdd_succ_not_mem_range_firstVariablesEmbedding (m m2 : ℕ) (i : Fin m2) : (Fin.natAdd m i).succ ∉ Set.range (firstVariablesEmbedding m m2) := by
  rintro ⟨j, hj⟩
  have := congrArg Fin.val hj
  have h2 := j.2
  simp [firstVariablesEmbedding] at this
  omega

theorem leaf_radius_nonneg {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m) (n : ℕ) (a : Fin m → ℕ∞) (i : Fin (m + 1)) :
    0 ≤ rd p Z.R Z.δ n a i := by
  have hR : 0 < Z.R := by simpa [pr, rd] using (Z.gen 0 0).1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [rd, Fin.cons_zero]; positivity
  · have h : 0 < Z.δ i * Z.R := by simpa [pr, rd] using (Z.gen 0 i.succ).1
    have := pos_of_mul_pos_left h hR.le
    simp only [rd, Fin.cons_succ]; positivity

theorem a2_acts {p : ℕ} [Fact p.Prime] {m m2 : ℕ} (Z : LeafData₂ p (m + m2)) (b : Fin m → Fin Z.M.h → ℂ_[p])
    (b2 : Fin m2 → Fin Z.M.h → ℂ_[p]) (w : Fin m → ℤ) (w2 : Fin m2 → ℤ) (hb : Z.b = Fin.append b b2)
    (hw : Z.w = Fin.append w w2) (a0 : Fin m → ℕ) (n : ℕ) (Γ : Finset Z.G.CC) (μ : ℝ)
    (H : Z.PolynomialActsOnSpecialisation (Fin.append (fun i => (a0 i : ℕ∞)) fun _ => ⊤) n Γ μ) :
    (Z.M.at' Z.G Z.c b w).Acts
      (Fin.cons ((p : ℝ) ^ n * Z.R) fun i => Z.δ (Fin.castAdd m2 i) * ((p : ℝ) ^ (n - a0 i) * Z.R)) Γ μ := by
  have h := a2_acts_of (firstVariablesEmbedding m m2) Z.M Z.G.io (β := zb (Fin.append (fun i => (a0 i : ℕ∞)) fun _ => ⊤) Z.β) Z.B.wt
    (firstVariablesEmbedding_zero m m2) (fun i hi => ?_) (leaf_radius_nonneg Z n _) (fun i hi => ?_) H
  · rw [Dat.at']
    convert h using 2
    · funext i
      refine Fin.cases rfl (fun i => ?_) i
      rw [firstVariablesEmbedding_succ]
      simp [zb, LeafData₂.β, Dat.bt, hb]
    · funext i
      refine Fin.cases rfl (fun i => ?_) i
      rw [firstVariablesEmbedding_succ]
      simp [LatticeWithFormBasis.wt, Z.hw, hw]
    · rename_i i
      refine Fin.cases rfl (fun i => ?_) i
      rw [firstVariablesEmbedding_succ]
      simp [rd]
  · revert hi
    refine Fin.cases (fun hi => absurd ⟨0, rfl⟩ hi) (fun i => ?_) i
    refine Fin.addCases (fun i hi => absurd ⟨i.succ, rfl⟩ hi) (fun i _ => ?_) i
    simp [zb]
  · revert hi
    refine Fin.addCases (fun i hi => ?_) (fun i _ => natAdd_succ_not_mem_range_firstVariablesEmbedding m m2 i) i
    simp at hi

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AddingVariables
