import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.TransferAndWeights.WeightAtPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EtaBound.StabiliserIndex
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Statement


namespace AbsoluteGrothendieck.W83.TransferAndWeights
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem weightAt_eq_of_eta_eq_mul_atEveryPrime {X : CtxAtEveryPrime p} {M M1 : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (s0 : StepAtEveryPrime z z1) {μ C δ : ℝ}
    (hF : s0.Fine μ C) (hμ : μ * M1.R < δ)
    (hδ : ∀ κ, z.Cl κ → ∀ i j, z.eta κ i j ≠ 0 → δ ≤ ‖z.eta κ i j‖) (hL : z.Level)
    (hV : ∀ (y : Fin (M1.d + 1) → z1.G.CC) (x1' x2' : z1.G.CC) (x1 x2 : z.G.CC), z1.Cl x1' → z1.Cl x2' →
      z1.HasBlockPointAt x1' y → z1.HasBlockPointAt x2' y → s0.Par x1' x1 → s0.Par x2' x2 → z.eta x1 = z.eta x2)
    (hsum : ∀ XX, z1.Reps XX → ∑ x ∈ XX, z1.m x + 1 = M1.R)
    (XX : Finset z1.G.CC) (y : Fin (M1.d + 1) → z1.G.CC) (x' : z1.G.CC) (w : ℕ) (hXX : z1.Reps XX)
    (hx' : z1.Cl x') (hA : z1.HasBlockPointAt x' y) (hw : w < M1.R)
    (he : ∀ i k, z1.etaAt XX y i k = w * z1.eta x' i k) : wAtAtEveryPrime z1 XX y = w := by
  classical
  obtain ⟨hμ0, -, -, hnear, -, hpar⟩ := hF
  obtain ⟨κ, hκ, -⟩ := hnear x' hx'
  have hP' : s0.Par x' κ := ⟨κ, hκ, W72.Eta.et_refl_atEveryPrime z κ⟩
  have hκc : z.Cl κ := hκ.1
  obtain ⟨i, j, hij⟩ : ∃ i j, z.eta κ i j ≠ 0 := by
    by_contra hc; push Not at hc; exact hL κ hκc (funext fun i => funext fun j => hc i j)
  have hclose : ∀ x ∈ XX.filter (fun x => z1.HasBlockPointAt x y),
      ‖s0.πC (fun i' => z1.eta x i' (s0.ι j)) i - s0.φ (z.eta κ i j)‖ ≤ μ := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hxc : z1.Cl x := hXX.1 x hx.1
    obtain ⟨κx, hκx, -⟩ := hnear x hxc
    have hPx : s0.Par x κx := ⟨κx, hκx, W72.Eta.et_refl_atEveryPrime z κx⟩
    have h0 := hV y x x' κx κ hxc hx' hx.2 hA hPx hP'
    have h1 := (hpar x κx hxc hPx).1 i j
    rwa [h0] at h1
  have hx'c := (hpar x' κ hx' hP').1 i j
  have hlin : s0.πC (fun i' => z1.etaAt XX y i' (s0.ι j)) i = ∑ x ∈ XX.filter (fun x => z1.HasBlockPointAt x y),
      (z1.m x : z1.G.CC) * s0.πC (fun i' => z1.eta x i' (s0.ι j)) i := by
    simp only [StepAtEveryPrime.πC, PtAtEveryPrime.etaAt, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i' _ => by ring
  have hlin2 : s0.πC (fun i' => z1.etaAt XX y i' (s0.ι j)) i =
      (w : z1.G.CC) * s0.πC (fun i' => z1.eta x' i' (s0.ι j)) i := by
    simp only [he, StepAtEveryPrime.πC, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i' _ => by ring
  have hwAt : ((wAtAtEveryPrime z1 XX y : ℕ) : z1.G.CC) = ∑ x ∈ XX.filter (fun x => z1.HasBlockPointAt x y), (z1.m x : z1.G.CC) := by
    simp only [wAtAtEveryPrime, Nat.cast_sum]
  have hkey : (((wAtAtEveryPrime z1 XX y : ℕ) : z1.G.CC) - w) * s0.φ (z.eta κ i j) =
      (w : z1.G.CC) * (s0.πC (fun i' => z1.eta x' i' (s0.ι j)) i - s0.φ (z.eta κ i j)) -
      ∑ x ∈ XX.filter (fun x => z1.HasBlockPointAt x y),
        (z1.m x : z1.G.CC) * (s0.πC (fun i' => z1.eta x i' (s0.ι j)) i - s0.φ (z.eta κ i j)) := by
    rw [hwAt]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hlin, hlin2]
    ring
  have hb : ‖(((wAtAtEveryPrime z1 XX y : ℕ) : z1.G.CC) - w) * s0.φ (z.eta κ i j)‖ ≤ μ := by
    rw [hkey, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ w)).trans hx'c
    · rw [norm_neg]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hμ0.le fun x hx => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans
        (hclose x hx)
  by_contra hne
  have hwA : wAtAtEveryPrime z1 XX y < M1.R := by
    have h1 := hsum XX hXX
    have h2 : wAtAtEveryPrime z1 XX y ≤ ∑ x ∈ XX, z1.m x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  have h3 := one_lt_mul_norm_natCast_sub z1.G hwA hw hne
  have he' : δ ≤ ‖s0.φ (z.eta κ i j)‖ := by rw [s0.φ_norm]; exact hδ κ hκc i j hij
  rw [norm_mul] at hb
  have hR : (0 : ℝ) ≤ M1.R := Nat.cast_nonneg _
  have hE : 0 < ‖s0.φ (z.eta κ i j)‖ := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left hb hR
  have h5 := mul_pos (sub_pos.mpr h3) hE
  nlinarith

end

end AbsoluteGrothendieck.W83.TransferAndWeights
