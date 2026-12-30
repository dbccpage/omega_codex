import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostConstantPolynomial.Edge

set_option autoImplicit false

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r m : ℕ} (S : Fam CC μ0 r m)
variable {Γ : Finset CC} {x l : CC} {lam e : ℝ} {a : Fin m → ℕ} {n' : ℕ}

def con_P0 (n' : ℕ) (PR : Polynomial (T1 (S.dk (con_z0 n') (con_z0_a n')).K)) : Polynomial CC :=
  PR.map (S.ev (con_z0 n') (con_z0_a n'))

theorem con_deg (C : discScaleHypotheses μ0 r Γ x l lam e) (hs : S.Stage Γ lam a n')
    (PR : Polynomial (T1 (S.dk (con_z0 n') (con_z0_a n')).K)) (hm : PR.Monic)
    (hcp : (S.pt (con_z0 n')).IsGrowthSpaceCharPoly x lam l (PR.map (S.dk (con_z0 n') (con_z0_a n')).ι)) :
    ∀ z : Ix m, (∀ i, (a i : ℕ∞) ≤ z.a i) → n' ≤ z.n → ∀ P, (S.pt z).IsGrowthSpaceCharPoly x lam l P →
      P.natDegree = PR.natDegree := by
  refine con_ind _ ?_ ?_
  · intro z hz ha hn P hP
    have := con_edge_deg C (S.dk z hz) (S.td z hz (con_z0 n') (con_z0_a n') hn) (hs z ha hn) hP hcp
    rw [this, hm.natDegree_map]
  · intro z i hi ih ha hn P hP
    obtain ⟨P1, hP1⟩ := exists_charPoly_of_discScale C (S.pt (con_top z i))
    have hA : ∀ j, (a j : ℕ∞) ≤ (con_top z i).a j := by
      intro j
      by_cases hj : j = i
      · subst hj; rw [con_top_a]; exact le_top
      · rw [(con_top_adj z i).2.1 j hj]; exact ha j
    rw [con_edge_deg C (S.ed z i hi) (S.tg z i hi _ (con_top_adj z i)) (hs z ha hn) hP hP1]
    exact ih hA hn P1 hP1

theorem con_up (C : discScaleHypotheses μ0 r Γ x l lam e) (hs : S.Stage Γ lam a n') (j : ℕ) (c : CC) (η : ℝ)
    (he : e ≤ η) (z z' : Ix m) (ha : ∀ i, (a i : ℕ∞) ≤ z.a i) (hn : n' ≤ z.n) (hzn : z.n = z'.n)
    (hle : ∀ i, z.a i ≤ z'.a i)
    (hb : ∀ P, (S.pt z).IsGrowthSpaceCharPoly x lam l P → ‖P.coeff j - algebraMap CC _ c‖ ≤ η) :
    ∀ P, (S.pt z').IsGrowthSpaceCharPoly x lam l P → ‖P.coeff j - algebraMap CC _ c‖ ≤ η := by
  have := con_walk z' (fun w => (∀ i, (a i : ℕ∞) ≤ w.a i) ∧ n' ≤ w.n ∧
    ∀ P, (S.pt w).IsGrowthSpaceCharPoly x lam l P → ‖P.coeff j - algebraMap CC _ c‖ ≤ η) ?_ z hzn hle ⟨ha, hn, hb⟩
  · exact this.2.2
  · rintro w w1 i hadj hfin - - ⟨hwa, hwn, hwb⟩
    refine ⟨fun k => ?_, by rw [hadj.1]; exact hwn, ?_⟩
    · by_cases hk : k = i
      · subst hk; exact (hwa k).trans hadj.2.2
      · rw [hadj.2.1 k hk]; exact hwa k
    · exact con_edge_val C (S.ed w i hfin) (S.tg w i hfin w1 hadj) (hs w hwa hwn) j c η he hwb

theorem con_disc (C : discScaleHypotheses μ0 r Γ x l lam e)
    (PR : Polynomial (T1 (S.dk (con_z0 n') (con_z0_a n')).K))
    (hcp : (S.pt (con_z0 n')).IsGrowthSpaceCharPoly x lam l (PR.map (S.dk (con_z0 n') (con_z0_a n')).ι))
    (z : Ix m) (hz : z.a = ⊤) (hn : n' ≤ z.n) (Q : Polynomial (T1 (S.dk z hz).K))
    (hQt : ∀ (y' : Point CC μ0 r) (t : Tgt (S.dk z hz) y'), y'.IsGrowthSpaceCharPoly x lam l (Q.map t.φ)) (k : ℕ) :
    ‖S.ev z hz (Q.coeff k) - (con_P0 S n' PR).coeff k‖ ≤ e := by
  obtain ⟨f', h1, h2⟩ := S.ev_res z hz (con_z0 n') (con_z0_a n') hn (Q.coeff k)
  have hu := (charPoly_coeff_unique_of_discScale C _ (hQt _ (S.td z hz (con_z0 n') (con_z0_a n') hn)) hcp).2 k
  rw [coeff_map, coeff_map, h1, ← map_sub] at hu
  rw [con_P0, coeff_map, ← h2, ← map_sub]
  exact (S.ev_le _ _ _).trans hu

theorem norm_shifted_coeff_le_mul_pow (C : discScaleHypotheses μ0 r Γ x l lam e)
    (PR : Polynomial (T1 (S.dk (con_z0 n') (con_z0_a n')).K)) (hm : PR.Monic)
    (hcp : (S.pt (con_z0 n')).IsGrowthSpaceCharPoly x lam l (PR.map (S.dk (con_z0 n') (con_z0_a n')).ι))
    (σ : S.G) (hv : ‖S.v σ - 1‖ ≤ e) (hx : ‖S.ac σ x / S.v σ - x‖ ≤ lam) (k : ℕ)
    (hk : k ≤ PR.natDegree) :
    ‖S.ac σ l ^ k * S.ac σ ((con_P0 S n' PR).coeff (PR.natDegree - k)) -
      ∑ j ∈ Finset.range (k + 1), ((((PR.natDegree - j).choose (k - j) : ℕ) : CC) *
        (S.ac σ x / S.v σ - x) ^ (k - j) * l ^ j) * (con_P0 S n' PR).coeff (PR.natDegree - j)‖
      ≤ e * ‖l‖ ^ k := by
  have hS := (C.hSym _ (S.ac σ) (S.v σ) (S.sD (con_z0 n') (con_z0_a n') σ) (S.ac_norm σ)
    (lt_of_le_of_lt hv C.e_lt)).2 x l lam e _ C.lam_ge C.lam_lt C.le_e hv hx hcp k
    (by rwa [hm.natDegree_map])
  rw [hm.natDegree_map] at hS
  obtain ⟨f', h1, h2⟩ := S.sD_ev (con_z0 n') (con_z0_a n') σ (PR.coeff (PR.natDegree - k))
  simp only [coeff_map] at hS
  rw [h1] at hS
  have hsm : ∀ (c : CC) (f : T1 (S.dk (con_z0 n') (con_z0_a n')).K),
      c • (S.dk (con_z0 n') (con_z0_a n')).ι f =
        (S.dk (con_z0 n') (con_z0_a n')).ι ((S.dk (con_z0 n') (con_z0_a n')).al c * f) := by
    intro c f; rw [map_mul, (S.dk _ _).embeddingAlgebraMap, Algebra.smul_def]
  simp only [hsm, ← map_sum, ← map_sub] at hS
  have := (S.ev_le _ _ _).trans hS
  simpa [con_P0, coeff_map, map_sub, map_sum, map_mul, S.ev_const₃, h2] using this

end
end AbsoluteGrothendieck.DifferentialModuleFamily
