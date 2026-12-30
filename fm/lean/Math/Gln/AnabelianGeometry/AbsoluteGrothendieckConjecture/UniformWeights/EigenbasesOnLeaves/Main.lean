import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.EigenbasesOnLeaves.LinearCoordinateChange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.EigenbasesOnLeaves.SemisimplicityTransfer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.EigenbasesOnLeaves.LeafCover
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.EigenbasesOnLeaves.MaximalLeaf

namespace AbsoluteGrothendieck.UniformWeights.LC
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine AbsoluteGrothendieck.OpenSubgroupModule.Kos2 AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries
open AbsoluteGrothendieck.L0 (form shift)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]
open AbsoluteGrothendieck.TransportRankOne.Res

theorem exists_correction_torsionPointLeafProperties {m n : ℕ} (M : Dat p) {b : Fin (m + 1) → Fin M.h → ℂ_[p]} {w : Fin (m + 1) → ℤ}
    (hLB : ExistsSemisimpleCorrection p) (hb : IsMaximalLeafBasis p M b w) (hm : 2 ≤ m) {ζ : Fin M.h → ℂ_[p]}
    (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) (hS : IsSemisimpleOnCycleJets (lfb p M b w ζ)) {io : ℂ_[p] →+* CC}
    {β : Fin (n + 1) → (Fin M.h → ℤ_[p]) → CC} {v : Fin (n + 1) → ℤ} (hT : M.Tan io β v) (hv : ∀ a, v a ≠ 0) :
    ∃ u : Fin M.R → PS n CC, torsionPointLeafProperties (md (M.lfF (shift p ζ) io β v) u) := by
  have := charZero_leafField io
  obtain ⟨u, hu, hP⟩ := exists_isSemisimpleOnAllJets_of_cycleJets M hLB hb hm hζ hS
  choose t ht0 ht using fun a => lc_lam M hb io (fun l => β a (Pi.single l 1)) (v a) (hv a) (hT.2.2 a).2.2
  have hon := coordChange_onL io (fun i a => t a i) (fun i a => form (b i) a) β (fun a l => by
    simp only [k2_form_single]
    exact ht a l)
  have hd : ∀ r, (M.lfF (shift p ζ) io β v).d r = lc_S io (fun i a => t a i) ((lfb p M b w ζ).d r) :=
    fun r => (hon _).symm
  refine ⟨fun r => lc_S io (fun i a => t a i) (u r), torsionPointLeafProperties_md _ _ ?_ (torsionLeaf_sum_sen_mul_d_eq_euler M hT hζ) (torsionLeaf_sum_relation_mul_d_eq_zero M hζ)
    (torsionLeaf_relation_eigenvector M hT hζ) (torsionLeaf_exists_row_relation_eq_ite_d M hζ) (k1_d_ne M hT hζ)
    (exists_nodup_foldr_mem_of_isSemisimpleOnAllJets (lc_S io (fun i a => t a i)) (md (lfb p M b w ζ) u) _
      (coordChange_euler_comm io _ w v fun i a h => ht0 a i h) (fun r l => ?_) (fun k r => (hon _).symm)
      (fun j g hg => lc_S_J io _ hg) hP)⟩
  · have h1 := congrArg (lc_S io (fun i a => t a i)) hu
    simp only [map_sum, map_mul, map_zero, ← hd] at h1
    exact h1
  · show (M.lfF (shift p ζ) io β v).T r l - lc_S io (fun i a => t a i) (u r) * (M.lfF (shift p ζ) io β v).d l =
      lc_S io (fun i a => t a i) ((lfb p M b w ζ).T r l - u r * (lfb p M b w ζ).d l)
    rw [map_sub, map_mul, ← hd]
    congr 1
    exact (hon _).symm

variable (p)

theorem lc_main : EigenbasesOnLinesAndPlanes p := by
  intro hLB M m b w hF hb hm hS
  have e : shift p (1 : Fin M.h → ℂ_[p]) = id := funext shift_one_eq_self
  refine ⟨fun CC _ io β v hT ζ hζ => ?_, fun c hc CC _ io β hT => ?_⟩
  · have := charZero_leafField io
    obtain ⟨u, H⟩ := exists_correction_torsionPointLeafProperties M hLB hb hm hζ (hS ζ hζ) hT fun a => by
      rw [Subsingleton.elim (α := Fin 1) a 0, hT.2.1]
      exact one_ne_zero
    by_cases h1 : ζ = 1
    · subst h1
      rw [e] at H ⊢
      obtain ⟨wa, x, ε, c, g1, g2, g3, g4, -⟩ := leaf_cover_eigenspace_finrank M io hF hT u H
      obtain ⟨wt, h⟩ := k1_loc_line H g1 g2 g3 g4 (k2_d_c0 M io β v hT) (k2_d_lin M io β v hT 0)
        (n := M.n) (by simpa using hF.1)
      exact ⟨wt, lc_loc _ u h⟩
    · obtain ⟨wt, h⟩ := k2_loc_unit H M.rk (k1_d_unit M hT hζ h1)
      exact ⟨wt, lc_loc _ u h⟩
  · have := charZero_leafField io
    have hv : ∀ a, (![1, -(c : ℤ)] : Fin 2 → ℤ) a ≠ 0 := fun a => by
      fin_cases a
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        omega
    have h11 : ∃ k : ℕ, ∀ i : Fin M.h, (1 : Fin M.h → ℂ_[p]) i ^ p ^ k = 1 := ⟨0, fun _ => by simp⟩
    obtain ⟨u, H1⟩ := exists_correction_torsionPointLeafProperties M hLB hb hm h11 (hS 1 h11) hT hv
    rw [e] at H1
    obtain ⟨wa, x, ε, c', g1, g2, g3, g4, g5⟩ := leaf_cover_eigenspace_finrank M io hF hT u H1
    obtain ⟨wt, h1, h2⟩ := k2_loc_two H1 hc rfl rfl g1 g2 g3 g4 (k2_d_c0 M io β _ hT) (k2_d_lin M io β _ hT)
      (n := M.n) (by simpa using hF.1)
    have h3 := g5 (-(c : ℤ))
    rw [Int.cast_neg, Int.cast_natCast] at h3
    have h4 := lc_loc _ u h1
    refine ⟨fun ζ hζ => ?_, wt, h4, by omega⟩
    by_cases h0 : ζ = 1
    · rw [h0, e]
      exact ⟨wt, h4⟩
    · obtain ⟨u', H⟩ := exists_correction_torsionPointLeafProperties M hLB hb hm hζ (hS ζ hζ) hT hv
      obtain ⟨wt', h⟩ := k2_loc_unit H M.rk (k1_d_unit M hT hζ h0)
      exact ⟨wt', lc_loc _ u' h⟩

end
end AbsoluteGrothendieck.UniformWeights.LC
