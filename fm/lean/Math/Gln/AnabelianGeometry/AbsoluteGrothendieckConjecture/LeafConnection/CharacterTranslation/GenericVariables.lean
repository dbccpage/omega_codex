import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantStatements
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g)

def tr_C1 (E : Set (Fin g)) : Subring G.CC := Subring.closure (Set.range G.io ∪ G.θ '' E)

def IsPolynomialInThetaVariables (E : Set (Fin g)) (x : G.CC) : Prop :=
  ∃ P : MvPolynomial (Fin g) G.C', (∀ n ∈ P.support, ∀ k ∉ E, n k = 0) ∧
    MvPolynomial.eval₂ G.C'.subtype G.θ P = x

theorem isPolynomialInThetaVariables_of_mem {E : Set (Fin g)} {x : G.CC} (hx : x ∈ tr_C1 G E) : IsPolynomialInThetaVariables G E x := by
  classical
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨k, hk, rfl⟩
    · refine ⟨MvPolynomial.C ⟨G.io a, (G.memIffMemRangeEmbedding _).2 ⟨a, rfl⟩⟩, fun n hn k _ => ?_, by simp⟩
      have h1 := MvPolynomial.mem_support_iff.1 hn
      rw [MvPolynomial.coeff_C] at h1
      split_ifs at h1 with h2
      · simp [← h2]
      · exact absurd rfl h1
    · refine ⟨MvPolynomial.X k, fun n hn k' hk' => ?_, by simp⟩
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hn
      subst hn
      rw [Finsupp.single_apply, if_neg]
      rintro rfl
      exact hk' hk
  | zero => exact ⟨0, by simp, by simp⟩
  | one => exact ⟨1, fun n hn k _ => by
      have := MvPolynomial.support_one (R := G.C') (σ := Fin g) ▸ hn
      rw [Finset.mem_singleton] at this
      simp [this], by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P + Q, fun n hn k hk => ?_, by simp⟩
    rcases Finset.mem_union.1 (MvPolynomial.support_add hn) with h | h
    · exact hP n h k hk
    · exact hQ n h k hk
  | neg x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨-P, fun n hn k hk => hP n (by rwa [MvPolynomial.support_neg] at hn) k hk, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P * Q, fun n hn k hk => ?_, by simp⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P Q hn)
    simp [hP a ha k hk, hQ b hb k hk]

theorem norm_coeff_le_mvPolynomialGaussNorm₅ (P : MvPolynomial (Fin g) G.C') (n : Fin g →₀ ℕ) :
    ‖((P.coeff n : G.C') : G.CC)‖ ≤ mvPolynomialGaussNorm P := by
  classical
  by_cases hn : n ∈ P.support
  · unfold mvPolynomialGaussNorm
    exact_mod_cast Finset.le_sup (f := fun m => ‖((P.coeff m : G.C') : G.CC)‖₊) hn
  · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hn]
    simp only [ZeroMemClass.coe_zero, norm_zero]
    unfold mvPolynomialGaussNorm; positivity

theorem tr_norm_θ (k : Fin g) : ‖G.θ k‖ = 1 := by
  classical
  have h := G.gauss (MvPolynomial.X k)
  rw [MvPolynomial.eval₂_X] at h
  rw [h]
  unfold mvPolynomialGaussNorm
  rw [MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X]
  simp

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.Tr
