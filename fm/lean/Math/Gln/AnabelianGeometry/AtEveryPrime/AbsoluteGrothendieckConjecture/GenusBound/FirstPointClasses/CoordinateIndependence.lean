import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.CoordinateIndependence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses


namespace AbsoluteGrothendieck.W83.FirstPointClasses
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem coeff_eq_zero_of_not_mem_range_atEveryPrime (he : L0.EmbeddingStatement p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (b : Fin (M'.d + 1) → z.G.CC)
    (hb : ∑ l ∈ Finset.univ.filter (fun l => l ∉ Set.range s.ι), z'.G.θ l * s.φ (b l) = 0)
    (l1 : Fin (M'.d + 1)) (hl1 : l1 ∉ Set.range s.ι) : b l1 = 0 := by
  classical
  set l0 := s.ι 0 with hl0
  have hne : l0 ≠ l1 := fun e => hl1 ⟨0, e⟩
  set S : Matrix (Fin (M'.d + 1)) (Fin (M'.d + 1)) ℂ_[p] := Matrix.single l0 l1 1 with hS
  have hSS : S * S = 0 := by
    ext i j
    simp only [hS, Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h1 h2 <;> simp_all
  have hNN : (1 - S) * (1 + S) = 1 := by
    calc (1 - S) * (1 + S) = 1 - S * S := by noncomm_ring
      _ = 1 := by rw [hSS, sub_zero]
  have hN : ∀ l k, ‖(1 + S) l k‖ ≤ 1 := fun l k => by
    simp only [hS, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> simp_all
  have hN' : ∀ l k, ‖(1 - S) l k‖ ≤ 1 := fun l k => by
    simp only [hS, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> simp_all
  have hsum : ∀ k, ∑ l, z'.G.θ l * z'.G.io ((1 + S) l k) = z'.G.θ k + if k = l1 then z'.G.θ l0 else 0 := by
    intro k
    have e : ∀ l, z'.G.θ l * z'.G.io ((1 + S) l k) =
        (if l = k then z'.G.θ l else 0) + (if l0 = l ∧ l1 = k then z'.G.θ l else 0) := by
      intro l
      simp only [hS, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, map_add]
      split_ifs <;> simp [mul_add]
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib]
    by_cases hk : k = l1
    · subst hk
      simp
    · simp [hk, Ne.symm hk]
  obtain ⟨Φ, -, hΦψ, hΦθ, -⟩ := (he (M'.d + 1) (M'.d + 1) z'.G z'.G 1 (1 + S) (1 - S) hN hN' hNN).2 (M.d + 1) z.G
    s.ι s.φ s.φ s.φ_norm s.mapCompEmbedding s.φ_θ s.φ_norm (fun a => (s.mapCompEmbedding a).trans (congrArg z'.G.io (one_smul (padicAbsGaloisGroup p) a).symm)) (fun j => by
      rw [hsum, s.φ_θ, if_neg (fun e => hl1 ⟨j, e⟩), add_zero])
  have h2 := congrArg Φ hb
  rw [map_sum, map_zero] at h2
  simp only [map_mul, hΦψ, hΦθ, hsum, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_filter, Finset.mem_univ, true_and] at h2
  rw [hb, zero_add, if_pos hl1] at h2
  exact (map_eq_zero s.φ).mp ((mul_eq_zero.mp h2).resolve_left (CuspMultiplicityOne.gaussField_theta_ne_zero₄ z'.G l0))

end

end AbsoluteGrothendieck.W83.FirstPointClasses
