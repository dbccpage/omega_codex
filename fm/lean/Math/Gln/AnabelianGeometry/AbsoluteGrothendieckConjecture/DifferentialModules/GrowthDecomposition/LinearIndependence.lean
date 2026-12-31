import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.Statement

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

theorem dec_indep {F F' : Type} [Field F] [Field F'] (j : F →+* F') {m r : ℕ} (b : Fin m → Fin r → F)
    (hb : LinearIndependent F b) : LinearIndependent F' fun k => fun i => j (b k i) := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination F b)
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hb))
  have h1 : ∀ k a, ∑ i, LinearMap.toMatrix' g a i * b k i = if a = k then 1 else 0 := by
    intro k a
    have h := LinearMap.congr_fun hg (Pi.single k 1)
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, LinearMap.id_apply] at h
    have h2 : (LinearMap.toMatrix' g).mulVec (b k) = g (b k) := by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    have h3 := congrFun (h2.trans h) a
    rw [Pi.single_apply] at h3
    exact h3
  refine Fintype.linearIndependent_iff.2 fun c hc a => ?_
  have h4 : ∑ i, j (LinearMap.toMatrix' g a i) * (∑ k, c k • fun i => j (b k i)) i = c a := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h5 : ∀ k, ∑ i, j (LinearMap.toMatrix' g a i) * (c k * j (b k i)) = if a = k then c k else 0 := by
      intro k
      have h6 := congrArg j (h1 k a)
      rw [map_sum] at h6
      calc _ = c k * ∑ i, j (LinearMap.toMatrix' g a i * b k i) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
        _ = _ := by rw [h6]; split_ifs <;> simp
    simp only [h5]
    simp
  rw [hc] at h4
  simpa using h4.symm

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

theorem dec_gauge_one (y : Point CC μ0 r) : y.Gauge 1 (y.A.map (RingHom.id y.Ψ)) := by
  refine ⟨by simp, ?_⟩
  ext i k
  by_cases h : i = k <;> simp [Matrix.one_apply, h]

theorem nabla_gauge_mulVec_extension {y y' : Point CC μ0 r} (t : Ext y y') {B : Matrix (Fin r) (Fin r) y'.Ψ}
    (hB : y'.Gauge B (y.A.map t.j)) (w : Fin r → y.Ψ) :
    y'.na (B.mulVec fun i => t.j (w i)) = B.mulVec fun i => t.j (y.na w i) := by
  have h1 : (fun i => t.j (y.na w i)) =
      (fun i => y'.D (t.j (w i))) + (y.A.map t.j).mulVec fun i => t.j (w i) := by
    funext i
    show t.j (y.D (w i) + ∑ k, y.A i k * w k) = y'.D (t.j (w i)) + ∑ k, t.j (y.A i k) * t.j (w k)
    simp only [map_add, map_sum, map_mul, t.j_D]
  rw [h1, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← hB.2, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  funext i
  show y'.D (∑ k, B i k * t.j (w k)) + (y'.A.mulVec (B.mulVec fun i => t.j (w i))) i =
    ∑ k, B i k * y'.D (t.j (w k)) + (∑ k, y'.D (B i k) * t.j (w k) +
      (y'.A.mulVec (B.mulVec fun i => t.j (w i))) i)
  rw [map_sum, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem dec_j_smul {y y' : Point CC μ0 r} (t : Ext y y') (c : CC) (w : Fin r → y.Ψ) :
    (fun i => t.j ((c • w) i)) = c • fun i => t.j (w i) := by
  funext i
  simp only [Pi.smul_apply, Algebra.smul_def, map_mul, t.j_algebraMap]

theorem dec_sh_ext {y y' : Point CC μ0 r} (t : Ext y y') {B : Matrix (Fin r) (Fin r) y'.Ψ}
    (hB : y'.Gauge B (y.A.map t.j)) (x : CC) (w : Fin r → y.Ψ) :
    y'.sh x (B.mulVec fun i => t.j (w i)) = B.mulVec fun i => t.j (y.sh x w i) := by
  have h1 : (fun i => t.j (y.sh x w i)) = (fun i => t.j (y.na w i)) - x • fun i => t.j (w i) := by
    rw [← dec_j_smul]
    funext i
    show t.j (y.na w i - (x • w) i) = _
    rw [map_sub]; rfl
  rw [h1, Matrix.mulVec_sub, Matrix.mulVec_smul, ← nabla_gauge_mulVec_extension t hB]
  rfl

theorem dec_span {F F' : Type} [Field F] [Field F'] (j : F →+* F') {m r : ℕ} (b : Fin m → Fin r → F)
    (B : Matrix (Fin r) (Fin r) F') (v : Fin r → F) (hv : v ∈ Submodule.span F (Set.range b)) :
    (B.mulVec fun i => j (v i)) ∈ Submodule.span F' (Set.range fun k => B.mulVec fun i => j (b k i)) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hv
  refine (Submodule.mem_span_range_iff_exists_fun F').2 ⟨fun k => j (c k), ?_⟩
  have : (fun i => j ((∑ k, c k • b k) i)) = ∑ k, j (c k) • fun i => j (b k i) := by
    funext i; simp [Finset.sum_apply]
  rw [this, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]

end
end AbsoluteGrothendieck.DifferentialModuleFamily
