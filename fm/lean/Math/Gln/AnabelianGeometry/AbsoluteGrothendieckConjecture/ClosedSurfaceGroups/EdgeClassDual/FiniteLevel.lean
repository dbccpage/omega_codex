import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.EdgeClassDual.Uniqueness

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.EdgeClassDual
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap AbsoluteGrothendieck.ClosedSurfaceGroups MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem toZModPow_edgeClassDual_stabilizer_eq_zero (hU : CrossingHomNeZero p) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)}
    {k : ℕ} {c : Fin k → F} {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
    [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V] {o t : procyclicCosetSpace c → V}
    (hP : ProP p F) (hS : SurfSys p ⊤ g a b) (hT : isProfiniteTreeModP p c V o t) (hM : ∀ s, MaxCyc (c s))
    (hN : NoPartIsCoboundary p c o t) (s : Fin k) (l0 : F → ZMod p) (hl0 : l0 ∈ locallyConstantHomsZMod p F) (hl0s : l0 (c s) ≠ 0)
    {l : F → ℤ_[p]} (hl : DualTo p a b (c s) l) (v : V) (d : F) (hd : d • v = v) (m : ℕ) :
    PadicInt.toZModPow (m + 1) (l d) = 0 := by
  classical
  obtain ⟨hE1, hE2⟩ := edgeDifference_exact_mod_prime_pow p o t hT.1 hT.2.1 hT.2.2.2.2.2.1 hT.2.2.2.2.2.2 (m + 1)
  have heo := hT.2.2.1
  have het := hT.2.2.2.1
  obtain ⟨A, hA⟩ := hE2 ⟨edgePartIndicator c (p ^ (m + 1)) s, isLocallyConstant_edge_of_forall c _ fun i => by
    show IsLocallyConstant fun x : F => (if i = s then (1 : ZMod (p ^ (m + 1))) else 0)
    exact IsLocallyConstant.const _⟩
  have hA' : ∀ e, A (t e) - A (o e) = edgePartIndicator c (p ^ (m + 1)) s e := hA
  have hla_all : ∀ (w : F) u, A (w • u) = A u + orbitDifference A v w := indicatorPrimitive_smul_eq_add_lambda c o t hE1 heo het s A hA' v
  have hla_add : ∀ w w' : F, orbitDifference A v (w * w') = orbitDifference A v w + orbitDifference A v w' :=
    indicatorPrimitive_lambda_mul c o t hE1 heo het s A hA' v
  have hla_lc : IsLocallyConstant (orbitDifference A v : F → ZMod (p ^ (m + 1))) := indicatorPrimitive_lambda_isLocallyConstant A v
  have hla_d : orbitDifference A v d = 0 := indicatorPrimitive_lambda_eq_zero_of_smul_eq c o t hE1 heo het s A hA' v v d hd
  have hG := gen_of_surf p hS
  obtain ⟨L0, hL0, hL0e⟩ := exists_isHom_of_isAbelianPPowerBasis p hG
    (fun i => (((l0 ((Sum.elim a b i : (⊤ : Subgroup F)) : F)).val : ℕ) : ℤ_[p]))
  let φ : ZMod (p ^ (m + 1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p)
  have hφL0 : ∀ x, φ (PadicInt.toZModPow (m + 1) (L0 x)) = l0 x := by
    intro x
    have := surfaceHom_eq_zero_of_generators p F g a b hS (fun x => φ (PadicInt.toZModPow (m + 1) (L0 x)) - l0 x)
      ⟨(((isLocallyConstant_toZModPow_of_isHom₃ p (m + 1) hL0).comp φ).sub hl0.1), fun x y => by
        simp only [toZModPow_map_mul_of_isHom p (m + 1) hL0, map_add, hl0.2]; ring⟩
      (fun j => by
        have e := hL0e (Sum.inl j)
        simp only [Sum.elim_inl] at e
        simp only [e, map_natCast, ZMod.natCast_zmod_val, sub_self])
      (fun j => by
        have e := hL0e (Sum.inr j)
        simp only [Sum.elim_inr] at e
        simp only [e, map_natCast, ZMod.natCast_zmod_val, sub_self])
    exact sub_eq_zero.mp (this x)
  obtain ⟨U, hUdef⟩ : ∃ U, U = PadicInt.toZModPow (m + 1) (L0 (c s)) := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K, K = ∑ i, (PadicInt.toZModPow (m + 1) (L0 (a i)) * orbitDifference A v (b i : F) -
      PadicInt.toZModPow (m + 1) (L0 (b i)) * orbitDifference A v (a i : F)) := ⟨_, rfl⟩
  have hφU : φ U ≠ 0 := by rw [hUdef, hφL0]; exact hl0s
  have hPr : ∀ l' : F → ℤ_[p], IsHom p ⊤ l' →
      U * ∑ i, (PadicInt.toZModPow (m + 1) (l' (a i)) * orbitDifference A v (b i : F) -
        PadicInt.toZModPow (m + 1) (l' (b i)) * orbitDifference A v (a i : F)) =
      PadicInt.toZModPow (m + 1) (l' (c s)) * K := by
    intro l' hl'
    have e := heisenberg_symplectic_sum_orbitDifference_eq_zero p c o t hE1 hE2 heo het a b hS.2.1 s A hA' v
      (fun x => U * PadicInt.toZModPow (m + 1) (l' x) -
        PadicInt.toZModPow (m + 1) (l' (c s)) * PadicInt.toZModPow (m + 1) (L0 x))
      (((isLocallyConstant_toZModPow_of_isHom₃ p (m + 1) hl').comp (fun y => U * y)).sub
        ((isLocallyConstant_toZModPow_of_isHom₃ p (m + 1) hL0).comp (fun y => PadicInt.toZModPow (m + 1) (l' (c s)) * y)))
      (fun x y => by simp only [toZModPow_map_mul_of_isHom p (m + 1) hL0, toZModPow_map_mul_of_isHom p (m + 1) hl']; ring)
      (by rw [hUdef]; ring)
    rw [hKdef, Finset.mul_sum, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
    beta_reduce
    ring
  obtain ⟨π, hπ, hπe, -⟩ := exists_dual_homs p hG
  have hlHom := hl.1
  have hab : ∀ j, U * orbitDifference A v (b j : F) + K * PadicInt.toZModPow (m + 1) (l (b j)) = 0 ∧
      U * orbitDifference A v (a j : F) + K * PadicInt.toZModPow (m + 1) (l (a j)) = 0 := by
    intro j
    have va1 : ∀ i, π (Sum.inl j) (a i : F) = if i = j then 1 else 0 := fun i => by
      have := hπe (Sum.inl j) (Sum.inl i); simpa using this
    have vb1 : ∀ i, π (Sum.inl j) (b i : F) = 0 := fun i => by
      have := hπe (Sum.inl j) (Sum.inr i); simpa using this
    have va2 : ∀ i, π (Sum.inr j) (a i : F) = 0 := fun i => by
      have := hπe (Sum.inr j) (Sum.inl i); simpa using this
    have vb2 : ∀ i, π (Sum.inr j) (b i : F) = if i = j then 1 else 0 := fun i => by
      have := hπe (Sum.inr j) (Sum.inr i); simpa using this
    have d1 : π (Sum.inl j) (c s) = - l (b j) := by
      rw [← hl.2 _ (hπ _)]; simp [om, va1, vb1]
    have d2 : π (Sum.inr j) (c s) = l (a j) := by
      rw [← hl.2 _ (hπ _)]; simp [om, va2, vb2]
    have P1 := hPr _ (hπ (Sum.inl j))
    have P2 := hPr _ (hπ (Sum.inr j))
    simp only [va1, vb1, va2, vb2, d1, d2, map_neg] at P1 P2
    have s1 : ∑ i, (PadicInt.toZModPow (m + 1) (if i = j then (1 : ℤ_[p]) else 0) * orbitDifference A v (b i : F) -
        PadicInt.toZModPow (m + 1) (0 : ℤ_[p]) * orbitDifference A v (a i : F)) = orbitDifference A v (b j : F) := by
      simp [apply_ite]
    have s2 : ∑ i, (PadicInt.toZModPow (m + 1) (0 : ℤ_[p]) * orbitDifference A v (b i : F) -
        PadicInt.toZModPow (m + 1) (if i = j then (1 : ℤ_[p]) else 0) * orbitDifference A v (a i : F)) =
        - orbitDifference A v (a j : F) := by
      simp [apply_ite]
    rw [s1] at P1
    rw [s2] at P2
    exact ⟨by linear_combination P1, by linear_combination -P2⟩
  have hHz : ∀ x, U * orbitDifference A v x + K * PadicInt.toZModPow (m + 1) (l x) = 0 :=
    locallyConstant_hom_eq_zero_of_generators p hS (m + 1) (fun x => U * orbitDifference A v x + K * PadicInt.toZModPow (m + 1) (l x))
      ((hla_lc.comp (fun y => U * y)).add ((isLocallyConstant_toZModPow_of_isHom₃ p (m + 1) hlHom).comp (fun y => K * y)))
      (fun x y => by simp only [hla_add, toZModPow_map_mul_of_isHom p (m + 1) hlHom]; ring)
      (fun j => (hab j).2) (fun j => (hab j).1)
  have hKp : φ K ≠ 0 := by
    intro hK0
    obtain ⟨z, w, hzw⟩ := hU F g a b k c V o t hP hS hT hM hN s ⟨l0, hl0, hl0s⟩ (A.map φ) (fun e => by
      show φ (A (t e)) - φ (A (o e)) = (if e.1 = s then 1 else 0)
      rw [← map_sub, hA' e]
      show φ (if e.1 = s then 1 else 0) = (if e.1 = s then 1 else 0)
      split_ifs <;> simp)
    apply hzw
    show φ (A (z • w)) = φ (A w)
    have hz : φ (orbitDifference A v z) = 0 := by
      have e := congrArg φ (hHz z)
      rw [map_add, map_mul, map_mul, hK0, zero_mul, add_zero, map_zero] at e
      rcases mul_eq_zero.mp e with h | h
      · exact absurd h hφU
      · exact h
    rw [hla_all z w, map_add, hz, add_zero]
  have hKu : IsUnit K := by
    rw [← ZMod.natCast_zmod_val K, ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out) (Nat.succ_pos m)]
    intro hdvd
    apply hKp
    rw [← ZMod.natCast_zmod_val K, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd]
  have e := hHz d
  rw [hla_d, mul_zero, zero_add] at e
  exact hKu.mul_right_eq_zero.mp e
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.EdgeClassDual
