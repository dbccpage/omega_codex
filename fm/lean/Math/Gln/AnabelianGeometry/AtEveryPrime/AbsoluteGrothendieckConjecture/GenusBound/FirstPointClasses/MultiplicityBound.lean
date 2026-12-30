import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.MultiplicityBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.TwistedDifferences


namespace AbsoluteGrothendieck.W83.FirstPointClasses
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

open Classical in
theorem fs_count_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {μ C : ℝ} (hf : s.Fine μ C)
    (XX : Finset z'.G.CC) (hX : z'.Reps XX) {x : z.G.CC} (hx : z.m x = 1) (R : Finset X.F)
    (hRV : ∀ r ∈ R, r ∈ M.V) (hR : ∀ v ∈ M.V, ∃ r ∈ R, r⁻¹ * v ∈ M'.V) :
    ∑ x' ∈ XX.filter (fun x' => s.Par x' x), z'.m x' ≤ R.card := by
  classical
  obtain ⟨-, -, act, c, up, U, hpair, -⟩ := M.ex
  have hm : ∀ r : X.F, z.m (x + z.β (M.ab r)) = 1 := fun r =>
    (((hcl X M z).2.2.2.2.2.2.1 x).2.2.2.1 _ ⟨M.ab r, rfl⟩).1.trans hx
  have limitVector_eventually : ∀ x' ∈ XX.filter (fun x' => s.Par x' x), ∃ r ∈ R, s.Clu x' (x + z.β (M.ab r)) := by
    intro x' hx'
    obtain ⟨κ0, hn, a, ha⟩ := (Finset.mem_filter.mp hx').2
    obtain ⟨v, hv, hva⟩ := hpair.2.2.2.1 (-a)
    obtain ⟨r, hr, hrv⟩ := hR v hv
    have hrV := hRV r hr
    have hk := ((s.hV _).mp hrv).2
    choose b hb using hk
    have e : a + M.ab r = (p : ℤ_[p]) ^ s.k • -b := by
      ext i
      have h1 := hb i
      rw [(ab_mul_and_continuousOn_atEveryPrime M).1 _ (M.V.inv_mem hrV) _ hv, ab_inv₂_atEveryPrime M hrV, hva] at h1
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      linear_combination -h1
    exact ⟨r, hr, κ0, -b, hn, by rw [ha, add_assoc, ← beta_add₂_atEveryPrime, e]⟩
  calc ∑ x' ∈ XX.filter (fun x' => s.Par x' x), z'.m x'
      ≤ ∑ x' ∈ XX.filter (fun x' => s.Par x' x), ∑ r ∈ R,
          (if s.Clu x' (x + z.β (M.ab r)) then z'.m x' else 0) := Finset.sum_le_sum fun x' hx' => by
        obtain ⟨r, hr, hc⟩ := limitVector_eventually x' hx'
        have h1 := Finset.single_le_sum (f := fun r => if s.Clu x' (x + z.β (M.ab r)) then z'.m x' else 0)
          (fun _ _ => Nat.zero_le _) hr
        simp only [if_pos hc] at h1
        exact h1
    _ = ∑ r ∈ R, ∑ x' ∈ XX.filter (fun x' => s.Par x' x),
          (if s.Clu x' (x + z.β (M.ab r)) then z'.m x' else 0) := Finset.sum_comm
    _ ≤ ∑ r ∈ R, ∑ x' ∈ XX, (if s.Clu x' (x + z.β (M.ab r)) then z'.m x' else 0) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ r ∈ R, z.m (x + z.β (M.ab r)) := Finset.sum_congr rfl fun r _ => by
        rw [← Finset.sum_filter]
        convert (hf.2.2.2.2.1 XX hX _ (show z.Cl _ by rw [PtAtEveryPrime.Cl, hm r]; exact one_pos)).1
    _ = R.card := by simp [hm]

end

end AbsoluteGrothendieck.W83.FirstPointClasses
