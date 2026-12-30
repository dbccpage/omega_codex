import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.TateBound.PolynomialGaussNorm

namespace AbsoluteGrothendieck.OpenSubgroupModule.FiniteIndexMultiplicities
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sh_form_single {h : ℕ} (c : Fin h → ℂ_[p]) (l : Fin h) : form c (Pi.single l 1) = c l := by
  unfold form
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem leaf_form_zero_apply (M : Dat p) {g : ℕ} (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p]) (a : Fin M.h → ℤ_[p]) :
    M.bt G c Fin.elim0 0 a = ∑ k, G.θ k * G.io (form (c k) a) := rfl

theorem leaf_form_zero_ne_zero (M : Dat p) {g : ℕ} (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p]) (hc : c ≠ 0) :
    M.bt G c Fin.elim0 0 ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
  intro h0
  have h1 := congrFun h0 (Pi.single j 1)
  rw [leaf_form_zero_apply] at h1
  simp only [sh_form_single, Pi.zero_apply] at h1 hj
  let P : MvPolynomial (Fin g) G.C' :=
    ∑ k', MvPolynomial.C ⟨G.io (c k' j), (G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩⟩ * MvPolynomial.X k'
  have hev : MvPolynomial.eval₂ G.C'.subtype G.θ P = ∑ k', G.θ k' * G.io (c k' j) := by
    simp only [P, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_X, Subfield.coe_subtype]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hco : ((P.coeff (Finsupp.single k 1) : G.C') : G.CC) = G.io (c k j) := by
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      have : Finsupp.single b 1 ≠ Finsupp.single k 1 := by
        intro e; exact hb (Finsupp.single_left_injective one_ne_zero e)
      simp [this]
    · simp
  have hle := AbsoluteGrothendieck.ConstantClassPlane.Tf.norm_coeff_le_mvPolynomialGaussNorm₄ (CC := G.CC) P (Finsupp.single k 1)
  rw [hco, ← G.gauss P, hev, h1, norm_zero, G.io_norm] at hle
  exact hj (norm_le_zero_iff.1 hle)

theorem sh_tan (M : Dat p) {g : ℕ} (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p]) (hc : c ≠ 0)
    (hN : ∀ k, M.N.mulVec (c k) = c k) :
    M.Tan G.io (M.bt G c Fin.elim0) (Fin.cons 1 Fin.elim0) := by
  refine ⟨G.io_norm, rfl, fun i => ?_⟩
  have hi : i = 0 := Fin.fin_one_eq_zero i
  subst hi
  refine ⟨leaf_form_zero_ne_zero M G c hc, fun a => ?_, fun l => ?_⟩
  · simp only [leaf_form_zero_apply, sh_form_single]
    unfold form
    simp only [map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp only [leaf_form_zero_apply, sh_form_single, Fin.cons_zero, Int.cast_one, one_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e := congrFun (hN k) l
    simp only [Matrix.mulVec, dotProduct] at e
    rw [← e, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring

end
end AbsoluteGrothendieck.OpenSubgroupModule.FiniteIndexMultiplicities
