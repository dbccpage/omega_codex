import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostConstantPolynomial.CoefficientInvariance

set_option autoImplicit false

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {μ0 : ℝ} {r m : ℕ}
variable (S : Fam CC μ0 r m) {Γ : Finset CC} {x l : CC} {lam e : ℝ} {a : Fin m → ℕ} {n' : ℕ}

theorem con_le1 (C : discScaleHypotheses μ0 r Γ x l lam e) (P0 : Polynomial CC) (hP01 : ∀ k, ‖P0.coeff k‖ ≤ 1)
    (y : Point CC μ0 r) (Q : Polynomial y.Ψ) (hQ : y.IsGrowthSpaceCharPoly x lam l Q) (k : ℕ) :
    ‖Q.coeff k - algebraMap CC y.Ψ (P0.coeff k)‖ ≤ 1 := by
  refine (con_sub_le _ _).trans (max_le ((charPoly_monic_natDegree_le_integral C y hQ).2.2 k) ?_)
  rw [norm_algebraMap']; exact hP01 k

theorem con_low_base (C : discScaleHypotheses μ0 r Γ x l lam e) (hs : S.Stage Γ lam a n')
    (PR : Polynomial (T1 (S.dk (con_z0 n') (con_z0_a n')).K)) (hm : PR.Monic)
    (hcp : (S.pt (con_z0 n')).IsGrowthSpaceCharPoly x lam l (PR.map (S.dk (con_z0 n') (con_z0_a n')).ι))
    (hP01 : ∀ k, ‖(con_P0 S n' PR).coeff k‖ ≤ 1)
    (H : Set S.G) (hv : ∀ σ ∈ H, ‖S.v σ - 1‖ ≤ e) (hx : ∀ σ ∈ H, ‖S.ac σ x / S.v σ - x‖ ≤ lam)
    (ε : ℝ) (heε : e ≤ ε) (K : ℕ) (hK : K ≤ PR.natDegree) (b : Fin m → ℕ) (n1 : ℕ)
    (Low : ∀ z : Ix m, (S.pt z).Ψ → Prop)
    (hL1 : ∀ (z : Ix m) (hz : ∀ i, z.a i ≠ ⊤), (∀ i, z.a i = b i) → n1 ≤ z.n →
      ∀ (κ : CC) (f : (S.ph z hz).Ψ), κ ≠ 0 → ‖f‖ ≤ ‖κ‖ →
      (∀ σ ∈ H, ‖(S.sP z hz σ).τ f - f‖ ≤ ε * ‖κ‖) → Low z (κ⁻¹ • (S.ex z hz).j f))
    (hL2 : ∀ z f f', Low z f → ‖f'‖ ≤ 1 → ‖f - f'‖ ≤ ε → Low z f')
    (z : Ix m) (hz : ∀ i, z.a i ≠ ⊤) (hzb : ∀ i, z.a i = b i) (hn1 : n1 ≤ z.n)
    (ha : ∀ i, (a i : ℕ∞) ≤ z.a i) (hn : n' ≤ z.n)
    (hb : ∀ P, (S.pt z).IsGrowthSpaceCharPoly x lam l P → ∀ j < K, ‖P.coeff (PR.natDegree - j) -
      algebraMap CC _ ((con_P0 S n' PR).coeff (PR.natDegree - j))‖ ≤ ε) :
    ∀ P, (S.pt z).IsGrowthSpaceCharPoly x lam l P → Low z (P.coeff (PR.natDegree - K) -
      algebraMap CC _ ((con_P0 S n' PR).coeff (PR.natDegree - K))) := by
  have hA := hs z ha hn
  have hE := C.hExt _ _ (S.ex z hz) Γ lam C.lam_pos C.lam_ge
  have hA' : (S.ph z hz).Acts Γ lam := hE.1.2 hA
  obtain ⟨P, hP⟩ := exists_charPoly_of_discScale C (S.ph z hz)
  have hPj := hE.2 x l C.sep C.xΓ hA' P hP
  have hd : P.natDegree = PR.natDegree := by
    rw [← con_deg S C hs PR hm hcp z ha hn _ hPj,
      natDegree_map_eq_of_injective (S.ex z hz).j.injective]
  have hjn : ∀ (u : (S.ph z hz).Ψ) (c : CC),
      ‖(S.ex z hz).j u - algebraMap CC _ c‖ = ‖u - algebraMap CC _ c‖ := by
    intro u c; rw [← (S.ex z hz).j_algebraMap, ← map_sub, (S.ex z hz).j_norm]
  have hlK : (l ^ K : CC) ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 (C.lam_pos.trans C.lam_lt))
  have hL := hL1 z hz hzb hn1 (l ^ K) (algebraMap CC _ (l ^ K) * (P.coeff (PR.natDegree - K) -
    algebraMap CC _ ((con_P0 S n' PR).coeff (PR.natDegree - K)))) hlK ?_ ?_
  · have e1 : (l ^ K)⁻¹ • (S.ex z hz).j (algebraMap CC _ (l ^ K) * (P.coeff (PR.natDegree - K) -
        algebraMap CC _ ((con_P0 S n' PR).coeff (PR.natDegree - K)))) =
        (P.map (S.ex z hz).j).coeff (PR.natDegree - K) -
          algebraMap CC _ ((con_P0 S n' PR).coeff (PR.natDegree - K)) := by
      rw [coeff_map, map_mul, map_sub, (S.ex z hz).j_algebraMap, (S.ex z hz).j_algebraMap, Algebra.smul_def,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ hlK, map_one, one_mul]
    rw [e1] at hL
    intro P' hP'
    refine hL2 z _ _ hL (con_le1 C _ hP01 _ P' hP' _) ?_
    rw [sub_sub_sub_cancel_right]
    exact ((charPoly_coeff_unique_of_discScale C _ hPj hP').2 _).trans heε
  · rw [norm_mul, norm_algebraMap']
    calc _ ≤ ‖l ^ K‖ * 1 := by gcongr; exact con_le1 C _ hP01 _ P hP _
      _ = ‖l ^ K‖ := mul_one _
  · intro σ hσ
    rw [norm_pow]
    refine con_tau C (S.ph z hz) (S.ac σ) (S.v σ) (S.sP z hz σ) (S.ac_norm σ) (hv σ hσ) (hx σ hσ)
      P hP (con_P0 S n' PR) PR.natDegree K hd hK ε heε
      (norm_shifted_coeff_le_mul_pow S C PR hm hcp σ (hv σ hσ) (hx σ hσ) K hK) ?_
    intro j hj
    have := hb _ hPj j hj
    rwa [coeff_map, hjn] at this

theorem con_low_face (C : discScaleHypotheses μ0 r Γ x l lam e) (hs : S.Stage Γ lam a n') (P0 : Polynomial CC)
    (hP01 : ∀ k, ‖P0.coeff k‖ ≤ 1) (k : ℕ) (ε : ℝ) (heε : e ≤ ε)
    (Low : ∀ z : Ix m, (S.pt z).Ψ → Prop)
    (hL2 : ∀ z f f', Low z f → ‖f'‖ ≤ 1 → ‖f - f'‖ ≤ ε → Low z f')
    (hL3 : ∀ (z : Ix m) (i : Fin m) (hi : z.a i ≠ ⊤) (z' : Ix m) (h : Adj i z z')
      (f : T1 (S.ed z i hi).K), z'.a i = ⊤ → Low z ((S.ed z i hi).ι f) → Low z' ((S.tg z i hi z' h).φ f))
    (z z' : Ix m) (hzn : z.n = z'.n) (hface : ∀ i, z'.a i = z.a i ∨ z'.a i = ⊤)
    (ha : ∀ i, (a i : ℕ∞) ≤ z.a i) (hn : n' ≤ z.n)
    (hL : ∀ P, (S.pt z).IsGrowthSpaceCharPoly x lam l P → Low z (P.coeff k - algebraMap CC _ (P0.coeff k))) :
    ∀ P, (S.pt z').IsGrowthSpaceCharPoly x lam l P → Low z' (P.coeff k - algebraMap CC _ (P0.coeff k)) := by
  have hle : ∀ i, z.a i ≤ z'.a i := fun i => by
    rcases hface i with h | h
    · rw [h]
    · rw [h]; exact le_top
  refine (con_walk z' (fun w => (∀ i, z.a i ≤ w.a i) ∧ (∀ i, (a i : ℕ∞) ≤ w.a i) ∧ n' ≤ w.n ∧
    ∀ P, (S.pt w).IsGrowthSpaceCharPoly x lam l P → Low w (P.coeff k - algebraMap CC _ (P0.coeff k))) ?_ z hzn hle
    ⟨fun _ => le_rfl, ha, hn, hL⟩).2.2.2
  rintro w w1 i hadj hfin hlt heq ⟨hzw, hwa, hwn, hwL⟩
  have htop : w1.a i = ⊤ := by
    rcases hface i with h | h
    · exfalso; rw [heq, h] at hlt; exact absurd hlt (not_lt.2 (hzw i))
    · rw [heq, h]
  refine ⟨fun j => ?_, fun j => ?_, by rw [hadj.1]; exact hwn, ?_⟩
  · by_cases hj : j = i
    · subst hj; exact (hzw j).trans hlt.le
    · rw [hadj.2.1 j hj]; exact hzw j
  · by_cases hj : j = i
    · subst hj; exact (hwa j).trans hlt.le
    · rw [hadj.2.1 j hj]; exact hwa j
  · obtain ⟨Q, -, -, hQ, hQt⟩ := C.hEd _ (S.ed w i hfin) Γ x l lam C.lam_pos C.lam_ge C.lam_lt C.sep
      C.xΓ (hs w hwa hwn)
    have hlow := hwL _ hQ
    rw [coeff_map, ← (S.ed w i hfin).embeddingAlgebraMap, ← map_sub] at hlow
    have h1 := hL3 w i hfin w1 hadj _ htop hlow
    rw [map_sub, (S.tg w i hfin w1 hadj).phi_algebraMap₂, ← coeff_map] at h1
    intro P' hP'
    refine hL2 w1 _ _ h1 (con_le1 C _ hP01 _ P' hP' _) ?_
    rw [sub_sub_sub_cancel_right]
    exact ((charPoly_coeff_unique_of_discScale C _ (hQt _ _) hP').2 _).trans heε

end
end AbsoluteGrothendieck.DifferentialModuleFamily
