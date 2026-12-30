import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.LocalLattice.DimensionBound

namespace AbsoluteGrothendieck.HolonomyTower.LocalLattice
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f n b : ℕ}
  {L : LeafModule₂ p CC 1 h R f} {r : Fin 2 → ℝ} {Q : Rg L.β r b} {O O' : Subring (LeafSeriesFractionField 1 CC)}
  {red : LeafSeriesFractionField 1 CC →ₗ[Q.k] Q.k} {wt : Fin n → ℤ}

theorem leib_Th (Q : Rg L.β r b) (hw : L.w = ![1, -(b : ℤ)]) : Leib Q.E L.LeafThetaConnection := by
  refine ⟨rowTheta_add L, fun a v => ?_⟩
  rw [← algebraMap_smul (LeafSeriesFractionField 1 CC) a v, rowTheta_smul, hw, Q.E_eq, algebraMap_smul, algebraMap_smul]

theorem leib_ThK (Q : Rg L.β r b) (hw : L.w = ![1, -(b : ℤ)]) (wt : Fin n → ℤ) :
    Leib Q.E (ThK (CC := CC) L.w wt) := by
  refine ⟨fun v v' => ?_, fun a v => ?_⟩
  · funext i
    simp only [ThK, Pi.add_apply, fractionEuler_add]
    ring
  · funext i
    simp only [ThK, Pi.add_apply, Pi.smul_apply]
    simp only [Algebra.smul_def, fractionEuler_mul]
    rw [hw, Q.E_eq]
    ring

theorem leibniz_connection {k : Type} [Field k] {E : k → k} (hE : Der E) {t : ℕ} (B : Matrix (Fin t) (Fin t) k) :
    Leib E (nb E B) := by
  refine ⟨fun v v' => ?_, fun a v => ?_⟩
  · funext i
    simp only [nb, Pi.add_apply, hE.1, Matrix.mulVec_add]
    ring
  · funext i
    simp only [nb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hE.2, Matrix.mulVec_smul]
    ring

theorem red_Th {io : ℂ_[p] →+* CC} (E : la_Env L r Q O O' red) (hN : Nice io L r)
    {ψ : Fin R → LeafSeriesFractionField 1 CC} (hψ : ∀ i, ψ i ∈ O) :
    nb Q.E (Matrix.of fun i j => -red (ik (L.T j i))) (fun i => red (ψ i)) = fun i => red (L.LeafThetaConnection ψ i) := by
  funext i
  rw [rowTheta_apply, map_sub, map_sum, (E.ek _ (hψ i)).2,
    Finset.sum_congr rfl fun l _ => red_mul_of_mem E.D E.hr (hψ l) (E.hl _ (hN.T_hol l i))]
  simp only [nb, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

theorem occurs_reduced_of_occurs_localLattice (hP : SubquotientTransport) {io : ℂ_[p] →+* CC} (E : la_Env L r Q O O' red) (hN : Nice io L r)
    (hw : L.w = ![1, -(b : ℤ)]) (c : EigenbasisCoordinates L wt) (tn : Q.k → SimpleObjectsUpToShift Q.E → SimpleObjectsUpToShift Q.E)
    (ac : (Q.k ≃+* Q.k) → SimpleObjectsUpToShift Q.E → SimpleObjectsUpToShift Q.E) (hA : Acts Q.E tn ac) (y : SimpleObjectsUpToShift Q.E)
    (hy : IsSubquotientOf Q.E (ThK L.w wt) y (sm (sK 1 CC) (localLatticeSubspace E c)) (localLatticeSubspace E c)) :
    IsSubquotientOf Q.E (nb Q.E (Matrix.of fun i j => -red (ik (L.T j i)))) y ⊥ ⊤ := by
  have h1 := (hP Q.k Q.E tn ac (Fin R → LeafSeriesFractionField 1 CC) (Fin n → LeafSeriesFractionField 1 CC) L.LeafThetaConnection (ThK L.w wt) Q.der hA
    (leib_Th Q hw) (leib_ThK Q hw wt)).2 (c.co.restrictScalars Q.k) y (integralRowSpace L O E.D.alg) _ _
    (fun ψ hψ => ⟨hN.th_W1 ψ hψ.1, th_apply_mem_of_nice E hN hψ.2⟩) le_rfl (fun ψ hψ => (c.th ψ hψ.1).symm) hy
  have hL := leibniz_connection Q.der (Matrix.of fun i j => -red (ik (L.T j i)))
  let F : (Fin R → LeafSeriesFractionField 1 CC) →ₗ[Q.k] (Fin R → Q.k) := red.compLeft (Fin R)
  have hF : ∀ ψ, F ψ = fun i => red (ψ i) := fun ψ => rfl
  have h2 := (hP Q.k Q.E tn ac (Fin R → LeafSeriesFractionField 1 CC) (Fin R → Q.k) L.LeafThetaConnection _ Q.der hA
    (leib_Th Q hw) hL).1 F.toAddMonoidHom (RingEquiv.refl _) 0 0 y _ _ ⊥ ⊤ (fun _ => rfl)
    (fun a v _ => F.map_smul a v) ?_ bot_le (fun _ _ => Submodule.mem_top) ?_ ?_ h1
  · rwa [hA.additiveActionZero, hA.ac_one] at h2
  · intro v hv
    rw [Submodule.mem_bot] at hv ⊢
    have := hL.1 0 0
    rw [add_zero] at this
    rw [hv]
    exact left_eq_add.mp this
  · intro ψ hψ h0
    have h0' : ∀ i, red (ψ i) = 0 := fun i => congrFun ((Submodule.mem_bot _).1 h0) i
    choose z hz hψz using fun i => exists_eq_mul_of_red_eq_zero E.D E.hr (hψ.2 i) (h0' i)
    have hs : ψ = sK 1 CC • z := by funext i; rw [hψz i]; rfl
    have hzW : z ∈ L.W1 := by
      have : z = (sK 1 CC)⁻¹ • ψ := by rw [hs, smul_smul, inv_mul_cancel₀ E.s0, one_smul]
      rw [this]; exact L.W1.smul_mem _ hψ.1
    refine Submodule.mem_map.2 ⟨c.co z, (mem_localLattice_iff E c _).2 ⟨z, hzW, hz, rfl⟩, ?_⟩
    show sK 1 CC • c.co z = c.co ψ
    rw [hs, map_smul]
  · intro ψ hψ
    rw [Submodule.mem_bot, Int.cast_zero, add_zero, zero_smul, sub_zero, sub_eq_zero]
    exact red_Th E hN hψ.2

end
end AbsoluteGrothendieck.HolonomyTower.LocalLattice
