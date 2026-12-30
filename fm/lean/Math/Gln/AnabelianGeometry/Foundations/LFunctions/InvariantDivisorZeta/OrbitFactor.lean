import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.InvariantDivisorZeta.DivisorWeight
import Gln.AnabelianGeometry.Foundations.LFunctions.InvariantDivisorZeta.OrbitSplitting

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem coeff_grdZeta {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F)
    (T : HDiv k F) (H : F) (N : ℕ) :
    PowerSeries.coeff N (grdZeta s T H) = ∑ᶠ E ∈ grdEff s T N, divisorWeight H E := by
  unfold grdZeta divisorWeight
  rw [PowerSeries.coeff_mk]

theorem zeta_addOrbit_holds : ZetaAddOrbit := by
  intro k F _ _ _ _ p a s C hset S D H hadm P n horb
  obtain ⟨-, -, -, -, -, h1, -⟩ := V.CBaseT_base k F hset.2.2.2.1
  have hSnn : ∀ V, 0 ≤ S V := fun V => by rcases hadm.1 V with h | h <;> omega
  have hSs := hadm.2.2.2.1
  have hfin := finite_grdEff h1 s hset.2.2.2.2.2.1
  have hYnn := orb_nonneg s P n
  have hmin := horb.2.2.1
  ext N
  rw [show grdZeta s S H * (1 - PowerSeries.C (grdOrbC s P n H) * PowerSeries.X ^ n) =
      grdZeta s S H - PowerSeries.C (grdOrbC s P n H) * (grdZeta s S H * PowerSeries.X ^ n) by
      ring, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', coeff_grdZeta,
    coeff_grdZeta, coeff_grdZeta]
  have hsplit : grdEff s S N =
      grdEff s (S + grdOrb s P n) N ∪ {E | E ∈ grdEff s S N ∧ E P ≠ 0} := by
    ext E
    rw [Set.mem_union, mem_grdEff_add_grdOrb_iff h1 s S hSnn hSs P n horb]
    simp only [Set.mem_ofPred_eq]
    tauto
  have hdisj : Disjoint (grdEff s (S + grdOrb s P n) N) {E | E ∈ grdEff s S N ∧ E P ≠ 0} := by
    rw [Set.disjoint_left]
    intro E hE hE'
    exact hE'.2 ((mem_grdEff_add_grdOrb_iff h1 s S hSnn hSs P n horb N E).1 hE).2
  rw [hsplit, finsum_mem_union hdisj (hfin _ _) ((hfin S N).subset fun E h => h.1)]
  by_cases hnN : n ≤ N
  · rw [if_pos hnN]
    have himg : {E | E ∈ grdEff s S N ∧ E P ≠ 0} =
        (fun E => E + grdOrb s P n) '' grdEff s S (N - n) := by
      ext E
      constructor
      · rintro ⟨hE, hP⟩
        obtain ⟨-, h⟩ := sub_grdOrb_mem_grdEff h1 s S hSnn hSs P n horb N E hE hP
        exact ⟨E - grdOrb s P n, h, sub_add_cancel E _⟩
      · rintro ⟨E', hE', rfl⟩
        exact add_grdOrb_mem_grdEff h1 s S hSnn hSs P n horb N hnN E' hE'
    rw [himg, finsum_mem_image (fun E _ E' _ h => add_right_cancel h)]
    have hw : ∀ E ∈ grdEff s S (N - n),
        divisorWeight H (E + grdOrb s P n) = grdOrbC s P n H * divisorWeight H E := fun E hE => by
      rw [divisorWeight_add H E _ hE.1 hYnn, w_orb s P n hmin H, mul_comm]
    rw [finsum_mem_congr rfl hw, finsum_mem_eq_finite_toFinset_sum _ (hfin S (N - n)),
      finsum_mem_eq_finite_toFinset_sum _ (hfin S (N - n)), ← Finset.mul_sum]
    ring
  · rw [if_neg hnN]
    have hemp : {E | E ∈ grdEff s S N ∧ E P ≠ 0} = ∅ := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hE
      by_contra hP
      exact hnN (sub_grdOrb_mem_grdEff h1 s S hSnn hSs P n horb N E hE hP).1
    rw [hemp, finsum_mem_empty]
    ring

end G
end PadicSections
