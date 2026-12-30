import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.CharactersModPrime.Lemmas

namespace AbsoluteGrothendieck.ConfigurationProductFibres.K
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ConfigurationProductFibres
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem self_mem_Cyc (y : F) : y ∈ Cyc y :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers y)

theorem conj_pow_mem_of_mem_Cyc_conj {N : Subgroup F} (hN : IsClosed (N : Set F)) {c t y : F} {M : ℕ}
    (hc : c ^ M ∈ N) (hy : y ∈ Cyc (t * c * t⁻¹)) : t⁻¹ * y ^ M * t ∈ N := by
  have hS : IsClosed ((fun w : F => t⁻¹ * w ^ M * t) ⁻¹' (N : Set F)) :=
    hN.preimage ((continuous_const.mul (continuous_pow M)).mul continuous_const)
  have hsub : ((Subgroup.zpowers (t * c * t⁻¹) : Subgroup F) : Set F) ⊆
      (fun w : F => t⁻¹ * w ^ M * t) ⁻¹' (N : Set F) := by
    rintro _ ⟨k, rfl⟩
    show t⁻¹ * ((t * c * t⁻¹) ^ k) ^ M * t ∈ N
    have e : t⁻¹ * ((t * c * t⁻¹) ^ k) ^ M * t = (c ^ M) ^ k := by
      rw [conj_zpow, conj_pow]
      rw [show t⁻¹ * (t * (c ^ k) ^ M * t⁻¹) * t = (c ^ k) ^ M by group]
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    rw [e]
    exact N.zpow_mem hc k
  have := closure_minimal hsub hS
  have hy' : y ∈ closure ((Subgroup.zpowers (t * c * t⁻¹) : Subgroup F) : Set F) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hy
  exact this hy'

theorem orth_of_orth_pow {W : Subgroup F} {g : ℕ} {a b : Fin g → W} {y y' : F} (hy : y ∈ W)
    (hy' : y' ∈ W) {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (h : Orth p a b (y ^ n) (y' ^ n')) : Orth p a b y y' := by
  intro l hl hd
  have hl2 : IsHom p W (fun x => (n : ℤ_[p]) * l x) :=
    ⟨continuousOn_const.mul hl.1, fun x hx z hz => by simp only [hl.2 x hx z hz]; ring⟩
  have hd2 : ∀ l', IsHom p W l' → om p a b (fun x => (n : ℤ_[p]) * l x) l' = l' (y ^ n) := by
    intro l' hl'
    rw [AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_smul_left, hd l' hl', padicHom_map_pow p hl' hy]
  have e := h _ hl2 hd2
  rw [padicHom_map_pow p hl hy'] at e
  have h1 : (n : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h2 : (n' : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn'.ne'
  rcases mul_eq_zero.mp e with h3 | h3
  · exact absurd h3 h1
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 h2
    · exact h4
end

end
end AbsoluteGrothendieck.ConfigurationProductFibres.K
