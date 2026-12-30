import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOnPoints
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section G1
variable {κ K L : Type} [Field κ] [Field K] [Field L] [Algebra κ K] [Algebra K L]

theorem aeval_push_pl (hE3 : E3) [IsAlgClosed K] (hL : IsFunField K L) {l : ℕ} [CharP κ l] (hl : l.Prime) {ε : ℤˣ}
    {a : κ} (hS : IsSupersingularParameter l ε a) (f : ℕ) (s : ConstantPreservingAut₃ K L) (hs : ∀ d, s.σ (algebraMap K L d) = algebraMap K L (d ^ l ^ (2 * f)))
    (u : PtL (algebraMap κ K a) L) (hu : HasCoordsIn₂ {z | s.σ z = z} u) (hNc : IsNonconstantPoint _ u) (c : Polynomial ℤ)
    (P : Pt (algebraMap κ K a)) :
    Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic K L)) c (pl _ u P) =
      pl _ u (c.eval (((ε : ℤ) * l) ^ f) • P) := by
  have hit : ∀ k, (⇑(Pic.push s))^[k] (pl _ u P) = pl _ u ((((ε : ℤ) * l) ^ f) ^ k • P) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, push_pl_eq_pl_smul hE3 hL hl hS f s hs u hu hNc, smul_smul, pow_succ']
  rw [aeval_push_eq_sum_iterate]
  simp only [hit]
  rw [Polynomial.eval_eq_sum_range, Finset.sum_smul]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul, smul_smul, map_zsmul]

theorem aeval_push_eq_frobeniusCorrespondenceMap (hE2 : E2) (hE3 : E3) [IsAlgClosed K] (hL : IsFunField K L) {l : ℕ} [CharP κ l] (hl : l.Prime)
    {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a) (f : ℕ) (s : ConstantPreservingAut₃ K L)
    (hs : ∀ d, s.σ (algebraMap K L d) = algebraMap K L (d ^ l ^ (2 * f))) {n : ℕ} (N : ℕ) (c : Polynomial ℤ)
    (u u' : Fin n → PtL (algebraMap κ K a) L) (hu : ∀ i, HasCoordsIn₂ {z | s.σ z = z} (u i)) (hNc : ∀ i, IsNonconstantPoint _ (u i))
    (P : Fin n → Pt (algebraMap κ K a)) (x : Pic K L) (hx : x ∈ P0 K L) :
    Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic K L)) c
        (N • x - ∑ i, pl _ (u i) (pu _ (u' i) x)) =
      FrobeniusCorrespondenceMap _ N c s u (fun i => c.eval (((ε : ℤ) * l) ^ f) • (u' i - ct _ (P i))) x := by
  have hOk : IsLegendreParameter (algebraMap κ K a) := PadicSections.G.LtL_T0_A.admissible_parameter_algebraMap hS.1
  unfold FrobeniusCorrespondenceMap
  rw [map_sub, map_nsmul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [aeval_push_pl hE3 hL hl hS f s hs (u i) (hu i) (hNc i) c]
  congr 1
  let hpuH := ConstantExtensionPoints.pushforwardHom₂ hE2 _ hL hOk
  have e1 : pu _ (c.eval (((ε : ℤ) * l) ^ f) • (u' i - ct _ (P i))) =
      c.eval (((ε : ℤ) * l) ^ f) • (pu _ (u' i) - pu _ (ct _ (P i) : PtL (algebraMap κ K a) L)) := by
    have h1 := map_zsmul hpuH (c.eval (((ε : ℤ) * l) ^ f)) (u' i - ct _ (P i))
    have h2 := map_sub hpuH (u' i) (ct _ (P i))
    exact h1.trans (congrArg _ h2)
  have e2 : pu _ (ct _ (P i) : PtL (algebraMap κ K a) L) x = 0 :=
    ((hE2 K L _ hL hOk (ct _ (P i))).2.2.1 (fun h => h ⟨P i, rfl⟩)) x hx
  rw [e1, AddMonoidHom.smul_apply, AddMonoidHom.sub_apply, e2, sub_zero]

theorem dg_natCast_smul (hPG : H.DegreeParallelogramLaw) [IsAlgClosed K] (hL : IsFunField K L) (b : K) (hb : IsLegendreParameter b) (v : PtL b L) :
    ∀ m : ℕ, H.dg b ((m : ℤ) • v) = (m : ℤ) ^ 2 * H.dg b v := by
  have h0 : H.dg b (0 : PtL b L) = 0 := by
    unfold H.dg
    rw [if_neg (fun h => h ⟨0, PadicSections.G.LtL_T0_A.constantPoint_zero₂ b⟩)]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m
    · simp [h0]
    · simp
    · show H.dg b (((m + 2 : ℕ) : ℤ) • v) = ((m + 2 : ℕ) : ℤ) ^ 2 * H.dg b v
      have hp := (hPG K L b hL hb (((m + 1 : ℕ) : ℤ) • v) v).1
      have e1 : (((m + 1 : ℕ) : ℤ) • v + v) = ((m + 2 : ℕ) : ℤ) • v := by
        rw [show ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring, add_smul, one_smul]
      have e2 : (((m + 1 : ℕ) : ℤ) • v - v) = ((m : ℕ) : ℤ) • v := by
        rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring, add_smul, one_smul, add_sub_cancel_right]
      rw [e1, e2, ih (m + 1) (by omega), ih m (by omega)] at hp
      push_cast at hp ⊢
      linear_combination hp

theorem isNonconstantPoint_zsmul (hPG : H.DegreeParallelogramLaw) [IsAlgClosed K] (hL : IsFunField K L) (b : K) (hb : IsLegendreParameter b) (v : PtL b L)
    (hv : IsNonconstantPoint b v) (m : ℤ) (hm : m ≠ 0) : IsNonconstantPoint b (m • v) := by
  have hneg : ∀ w : PtL b L, H.dg b (-w) = H.dg b w := by
    intro w
    have hp := (hPG K L b hL hb 0 w).1
    have h0 : H.dg b (0 : PtL b L) = 0 := by
      unfold H.dg
      rw [if_neg (fun h => h ⟨0, PadicSections.G.LtL_T0_A.constantPoint_zero₂ b⟩)]
    rw [zero_add, zero_sub, h0] at hp
    linarith
  have hpos := (hPG K L b hL hb v v).2.1 hv
  have hd : H.dg b (m • v) = m ^ 2 * H.dg b v := by
    rcases Int.natAbs_eq m with h | h
    · rw [h, dg_natCast_smul hPG hL b hb v]
    · rw [h, neg_smul, hneg, dg_natCast_smul hPG hL b hb v]; ring
  by_contra hn
  have : H.dg b (m • v) = 0 := by unfold H.dg; rw [if_neg hn]
  rw [hd] at this
  have hm2 : (0 : ℤ) < m ^ 2 := by positivity
  nlinarith

end G1
end PadicSections.G.LocalCurveModels
