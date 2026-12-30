import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.SecondOperator.HighWeightFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.SecondOperator.DualRows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.SecondOperator.PowerTraces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.SecondOperator.SymplecticFrame

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.SO.F ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped Classical
theorem fs_of (_ : HighCochainsStayHigh) (nk : PairDefectNilpotent) : StablePieceAtOne := by
  intro p _ Y G s q U mo ju hG ss hs nm fl cr φ κ hq gc ev f1 k t x a E k0 he mo1 tq hE
  obtain ⟨G', h, z, χ, Φ, T, u, K, n, sG, tG, x1, x2, a1, a2, inj, f, l, c2, xz, az⟩ := fs_fr p Y G s q U mo ju hG ss hs nm fl cr φ κ hq gc ev f1 t x a tq
  have m1 : ∀ k ∈ (Finsupp.single s (1 : ℂ_[p])).support, k ∈ G' := fun k o => Finset.mem_singleton.1 (Finsupp.support_single_subset o) ▸ sG
  have m2 : ∀ k ∈ (Finsupp.single t (1 : ℂ_[p])).support, k ∈ G' := fun k o => Finset.mem_singleton.1 (Finsupp.support_single_subset o) ▸ tG
  have m : ∀ k ∈ (Finsupp.single s (1 : ℂ_[p])).support ∪ (Finsupp.single t (1 : ℂ_[p])).support, k ∈ G' := fun k o => (Finset.mem_union.1 o).elim (m1 k) (m2 k)
  have κ0 : κ ≠ 0 := fun o => by rw [o, map_zero] at f1; exact zero_ne_one f1
  have e2 : 2 < φ (lm p (zC p q)) := by
    rw [he, show ((k : ℂ_[p]) + 2) * κ = (k + 2 : ℕ) • κ by rw [nsmul_eq_mul]; push_cast; ring, map_nsmul, f1, nsmul_eq_mul, mul_one]
    have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 k0
    push_cast; linarith
  have FLh := dualSumRows_holds p Y G s q U mo ju hG ss hs nm fl cr φ κ hq gc ev f1 k t x a _ h z χ k0 he mo1 tq rfl u
  have h1 : (1 : U →* ℂ_[p]) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const 1
  obtain ⟨A, rA⟩ := t4_hat K n h1 m1
  obtain ⟨mm, c, ν, B, W, li, c0', mo', ms, H⟩ := fs_co (θ := .single s 1) (d := .single t 1) φ f1 e2 K n m (by rw [fs_l1]; exact x1) (by rw [fs_l1]; exact x2) (by rw [fs_l1]; exact a1) (by rw [fs_l1]; exact a2) inj Φ T f
    (by rw [fs_l1]; exact l) c2 xz az (by rw [fs_l1, fs_l1]; exact FLh)
  subst hE
  refine ⟨mm, c, ν, B, cf 1 0 0 B.trace, W, li, c0', trace_eq_const_mul_X K.1 K.2.1 m κ0 (K.2.2.2.2.2 x a n 1 h1).2.1 li (fun i => (H i).1) (fun i => (H i).2) (nk p Y G s q U mo ju hG ss hs nm fl cr t κ (2 * κ) x a κ0 tq), fun j => ?_, ms, fun i => ?_⟩
  · rw [moment_add_pow_eq_trace_pow u K m1 rA, ← mo' j]
    exact congrArg (fun M => (M ^ j).trace) (fs_t1 f (by rw [fs_l1]; exact l) rA)
  · have := H i
    rw [fs_l1, fs_l1] at this
    exact this
end ProPGrothendieck.SO.A.U
