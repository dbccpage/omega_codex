import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.TorsionLeafModule

namespace AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.Res AbsoluteGrothendieck.TransportRankOne.Fl MvPowerSeries
open AbsoluteGrothendieck.L0 (shift dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m : ℕ} (M : Dat p)
  {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC} {w : Fin (m + 1) → ℤ} {ζ : Fin M.h → ℂ_[p]}

theorem k1_fold (hT : M.Tan io β w) (l : List ℤ) (v : Fin M.R → padicComplexPowerSeries p M.h) :
    (fun r => onL io β (l.foldr (fun (u : ℤ) x =>
      SenOperatorOnVectors p M.N (M.T.map (shift p ζ)) x - (u : padicComplexPowerSeries p M.h) • x) v r)) =
    l.foldr (fun (u : ℤ) x => k1_A (M.lfF (shift p ζ) io β w) x - (u : CC) • x) (fun r => onL io β (v r)) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.foldr_cons, List.foldr_cons, ← ih]
    funext r
    have hu : onL io β (u : padicComplexPowerSeries p M.h) = C (u : CC) := by
      rw [← leafRestrictionRingHom_apply, map_intCast, map_intCast]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, k1_A_apply, SenOperatorOnVectors, Matrix.mulVec, dotProduct,
      onL_sub, onL_add, onL_mul, onL_sum, leafRestriction_discEuler_of_tangent M hT, hu]
    rfl

theorem semisimple_leaf_module (hS : SemisimpleOnJets p M) (hT : M.Tan io β w) (hζ : IsPrimePowerTorsionPoint p ζ) (j : ℕ) : ∃ l : List ℤ, l.Nodup ∧ ∀ r,
    l.foldr (fun (u : ℤ) x => k1_A (M.lfF (shift p ζ) io β w) x - (u : CC) • x) (Pi.single r 1) ∈
      k1_S (M.lfF (shift p ζ) io β w) j := by
  obtain ⟨l, hl, h⟩ := hS ζ hζ j
  simp only [bind_pure_comp, List.map_eq_map, List.foldr_map] at h
  refine ⟨l, hl, fun r => ?_⟩
  obtain ⟨c, hc⟩ := h (Pi.single r 1)
  have e : (fun i => onL io β ((Pi.single r 1 : Fin M.R → padicComplexPowerSeries p M.h) i)) = Pi.single r 1 := by
    funext i
    simp only [Pi.single_apply]
    split_ifs
    · exact onL_one io β
    · exact onL_zero io β
  rw [← e, ← k1_fold M hT]
  refine ⟨fun k => onL io β (c k), fun i => ?_⟩
  have h1 := leafRestriction_mem_vanishingIdeal io β (j := j) (g := _ - ∑ k, c k * shift p ζ (zA p (M.ρ k i))) fun I hI => by
    rw [map_sub, hc i I hI, sub_self]
  simp only [onL_sub, onL_sum, onL_mul] at h1
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact h1

theorem torsionPointLeafProperties_of_semisimpleOnJets (hS : SemisimpleOnJets p M) (hT : M.Tan io β w) (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) :
    torsionPointLeafProperties (M.lfF (shift p ζ) io β w) := by
  have := charZero_leafField io
  have hρ : k1_St (M.lfF (shift p ζ) io β w) := fun k => by
    obtain ⟨μ, -, h⟩ := torsionLeaf_relation_eigenvector M hT hζ k
    exact ⟨μ, funext h⟩
  refine ⟨torsionLeaf_sum_sen_mul_d_eq_euler M hT hζ, torsionLeaf_sum_relation_mul_d_eq_zero M hζ, torsionLeaf_relation_eigenvector M hT hζ, torsionLeaf_exists_row_relation_eq_ite_d M hζ,
    k1_lift _ hρ (k1_d_ne M hT hζ) (torsionLeaf_exists_row_relation_eq_ite_d M hζ) fun j r => ?_, ?_⟩
  · obtain ⟨l, hl, h⟩ := semisimple_leaf_module M hS hT hζ j
    exact ⟨l.toFinset, by rw [aeval_integerRootPolynomial_toFinset _ l hl]; exact h r⟩
  · obtain ⟨l, hl, h⟩ := semisimple_leaf_module M hS hT hζ 1
    refine ⟨l, hl, fun x => ?_⟩
    have e : (fun r => C (x r) : Fin M.R → PS m CC) = ∑ r, x r • (Pi.single r 1 : Fin M.R → PS m CC) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply, smul_eq_C_mul]
    have h1 : l.foldr (fun (u : ℤ) x => k1_A (M.lfF (shift p ζ) io β w) x - (u : CC) • x) (fun r => C (x r)) ∈
        k1_S (M.lfF (shift p ζ) io β w) 1 := by
      rw [← aeval_integerRootPolynomial_toFinset _ l hl, e, map_sum]
      exact sum_mem fun r _ => by
        rw [map_smul, aeval_integerRootPolynomial_toFinset _ l hl]
        exact Submodule.smul_mem _ _ (h r)
    obtain ⟨q, hq⟩ := h1
    refine ⟨fun k => constantCoeff (q k), fun r => ?_⟩
    have h2 := k1_J_one.mp (hq r)
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul, k1_c0_fold,
      constantCoeff_C, sub_eq_zero] at h2
    exact h2

end
end AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
