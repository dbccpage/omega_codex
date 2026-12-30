import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.WeightOneInjectivity.FormVanishing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.WeightOneInjectivity.ConstantTermFixed


namespace AbsoluteGrothendieck.W83.WeightOneInjectivity₃
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology AbsoluteGrothendieck.W83.Du Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem form_eq_zero_of_vanishing_on_classes_atEveryPrime (h : InAtEveryPrime p) (z : PtAtEveryPrime M) (hd : 0 < M.d) (a : Fin (M.d + 1) → ℂ_[p])
    (ha : ∀ x, z.Cl x → ∃ x', ∃ w ∈ z.K x', Eqv z.β x x' ∧ z.m x' = 1 ∧ w ≠ 0 ∧ ∑ j, z.G.io (a j) * yCAtEveryPrime z w j = 0) :
    ∀ v ∈ M.V, ∑ j, a j * form (z.c j) (M.ab v) = 0 := by
  classical
  have hcl := h.w.cl X M z
  obtain ⟨x, W, i0, ⟨⟨-, -, hE, A1, -, -, hA, -⟩, hdet, -, -, hEig⟩, -, h0, h1⟩ := hcl.1
  have h2 : ∀ k, k ≠ i0 → ∑ j, z.G.io (a j) * yCAtEveryPrime z (W k) j = 0 := fun k hk => by
    have b1 : W k ∈ z.K (x k) := ((hcl.2.2.2.2.2.2.1 _).2.1 _).mpr ⟨hE k, h1 k hk⟩
    have b2 : W k ≠ 0 := fun e => hdet (Matrix.det_eq_zero_of_row_eq_zero k fun j => congrFun e j)
    have := (hcl.2.2.2.2.2.2.1 (x k)).1
    obtain ⟨x', w, c1, c2, c3, c4, c5⟩ := ha (x k)
      (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_, b1⟩, fun e => b2 (congrArg Subtype.val e)⟩)
    have b3 : es (x' - x k) • W k ∈ z.K x' := ((hcl.2.2.2.2.2.2.1 _).2.1 _).mpr
      ⟨((hEig x').2.1 _).mp ((hEig x').1 ▸ Submodule.subset_span ⟨k, c2, rfl⟩), by
        have b4 := h1 k hk
        simp only [dd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at b4 ⊢
        rw [b4, mul_zero]⟩
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨w, c1⟩ : z.K x') fun e => c4 (congrArg Subtype.val e)).mp c3
      ⟨_, b3⟩
    have b5 : ∀ r, W72.ev0 (W k) r = c * W72.ev0 w r := fun r => by
      simpa [W72.ev0, Pr.constantCoeff_es₂] using (congrArg PowerSeries.constantCoeff (congrFun (congrArg Subtype.val hc) r)).symm
    rw [← mul_zero c, ← c5, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [yC_eq_sum_weightOne_atEveryPrime, b5, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ j, z.G.io (a j) * yCAtEveryPrime z (W i0) j := ⟨_, rfl⟩
  have h3 : ∀ k, ∑ j, (z.G.io (a j) - c * z.G.θ j) * yCAtEveryPrime z (W k) j = 0 := fun k => by
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, sum_theta_mul_eq_coeff_one_atEveryPrime]
    by_cases hk : k = i0
    · rw [hk, h0, ← hc]; simp
    · rw [h2 k hk, h1 k hk]; simp
  have h4 : ∀ r, ∑ j, (z.G.io (a j) - c * z.G.θ j) * z.G.io (w1_Y_atEveryPrime z j r) = 0 := fun r => by
    have b1 : ∀ j, z.G.io (w1_Y_atEveryPrime z j r) = ∑ k, yCAtEveryPrime z (W k) j * PowerSeries.constantCoeff (A1 k r) := fun j => by
      rw [← weightOne_mul_constantCoeff_eq_atEveryPrime h z, Matrix.mul_apply, map_sum]
      simp only [yC_eq_sum_weightOne_atEveryPrime, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [map_mul, Matrix.map_apply, ← W71.Sn.onS_const z.G.io z.β, show onS z.G.io z.β (M.T r' r) = z.T r' r
        from rfl, hA]
      simp [Matrix.mul_apply, W72.ev0, Finset.mul_sum, mul_assoc]
    simp only [b1, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, h3, zero_mul, Finset.sum_const_zero]
  let s : Fin M.R → ℂ_[p] := fun r => ∑ j, a j * w1_Y_atEveryPrime z j r
  have h5 : ∀ r, z.G.io (s r) = c * ∑ j, z.G.θ j * z.G.io (w1_Y_atEveryPrime z j r) := fun r => by
    have b1 := h4 r
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at b1
    simp only [s, map_sum, map_mul]
    exact sub_eq_zero.mp b1
  have hexp : ∀ μ : Fin (M.d + 1) → ℂ_[p], (∀ r, ∑ j, μ j * w1_Y_atEveryPrime z j r = 0) →
      ∀ v ∈ M.V, ∑ j, μ j * form (z.c j) (M.ab v) = 0 := fun μ hμ v hv => by
    simp only [form_ab_eq_sum_constant_term_atEveryPrime _ hv, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun r _ => by rw [← Finset.sum_mul]; exact (congrArg (· * _) (hμ r)).trans (zero_mul _)
  refine hexp a fun r' => ?_
  by_contra hne
  have h6 : ∀ r j, w1_Y_atEveryPrime z j r * s r' = s r * w1_Y_atEveryPrime z j r' := fun r j => sub_eq_zero.mp
    (Fintype.linearIndependent_iff.1 (algebraicIndependent_theta_over_constants (k := ℂ_[p]) z.G fun t => (z.G.memIffMemRangeEmbedding _).mpr ⟨t, rfl⟩).linearIndependent
      (fun j => w1_Y_atEveryPrime z j r * s r' - s r * w1_Y_atEveryPrime z j r') (by
        have b1 : ∀ (t : ℂ_[p]) (y : z.G.CC), t • y = z.G.io t * y := fun _ _ => rfl
        simp only [b1, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, h5]
        simp only [mul_comm _ (z.G.θ _), ← mul_assoc (z.G.θ _), ← Finset.sum_mul, mul_comm (c * _) (z.G.io _)]
        ring) j)
  have h7 : ∀ j j', j ≠ j' → w1_Y_atEveryPrime z j r' = 0 := fun j j' hj => by
    have b1 := CU.eq_zero_of_sum_mul_form_eq_zero₂_atEveryPrime M z _ (hexp (Pi.single j' (w1_Y_atEveryPrime z j r') - Pi.single j (w1_Y_atEveryPrime z j' r')) fun r => by
      refine mul_right_cancel₀ (b := s r') hne ?_
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_assoc, h6]
      ring)
    simpa [hj.symm] using congrFun b1 j'
  have : Nontrivial (Fin (M.d + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  exact hne (Finset.sum_eq_zero fun j _ => by
    obtain ⟨j', hj⟩ := exists_ne j
    rw [h7 j j' hj.symm, mul_zero])

end

end AbsoluteGrothendieck.W83.WeightOneInjectivity₃
