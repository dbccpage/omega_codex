import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Pair
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Lemmas


namespace AbsoluteGrothendieck.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem point_beta_zero₆_atEveryPrime {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) : z.β 0 = 0 := by
  have h := top_beta_add_atEveryPrime z 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem eqv_one_apply₄_atEveryPrime {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) : Eqv z.β x ((1 : z.G.De).1 x) :=
  ⟨0, by rw [point_beta_zero₆_atEveryPrime, add_zero]; rfl⟩

theorem torsor_cocycle_one_atEveryPrime (hI : InAtEveryPrime p) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) : z.P x 1 = 0 := by
  have hs : z.β (z.P x 1) = (1 : z.G.De).1 x - x := by
    unfold PtAtEveryPrime.P GaussField₂.PP
    exact Classical.epsilon_spec (p := fun a => z.β a = (1 : z.G.De).1 x - x) ⟨0, by rw [point_beta_zero₆_atEveryPrime]; simp⟩
  have h0 : z.β (z.P x 1) = 0 := by rw [hs]; simp
  obtain ⟨c, hc, hb⟩ := (hI.cl X M z).2.1
  have h1 := hb (z.P x 1)
  rw [h0, norm_zero] at h1
  have h2 : ‖z.P x 1‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (z.P x 1)]) (norm_nonneg _)
  exact norm_eq_zero.mp h2

theorem prime_pow_dvd_torsor_cocycle_one_sub_zero_atEveryPrime (hI : InAtEveryPrime p) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) (k : ℕ) (i' : Fin M.h) :
    (p : ℤ_[p]) ^ k ∣ z.P x 1 i' - (0 : M.B) i' := by
  rw [torsor_cocycle_one_atEveryPrime hI]; simp

theorem exists_pair_over_identity_atEveryPrime (hI : InAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (i : ℕ) (v : X.F) (hv : v ∈ Φ.V i) :
    ∃ T : ∀ l, Φ.I l → Φ.I l,
      (∀ l, i ≤ l → Function.Bijective (T l) ∧ (∀ x', Φ.par l (T (l + 1) x') = T l (Φ.par l x')) ∧
        ∀ (x : Φ.I l) (y : Φ.J l → Φ.C 0), Φ.PointTendsToClass l x y → Φ.PointTendsToClass l (T l x) (Φ.nF l v y)) ∧
      (∀ x : Φ.I i, T i x = x) ∧
      ∀ x' : Φ.I (i + 1), Φ.CongruentModLevel₂ i (Φ.clu i (T (i + 1) x')) (Φ.clu i x' + (Φ.M i).ab v) := by
  obtain ⟨T, h1, h2⟩ := hPR X A Φ i v hv (fun _ => 1)
  have hh : ∀ x : Φ.I i, T i x = x ∧ ∀ x', Φ.par i x' = x →
      Φ.CongruentModLevel₂ i (Φ.clu i (T (i + 1) x')) (Φ.clu i x' + 0 + (Φ.M i).ab v) := by
    intro x
    refine h2 x 0 (Filter.Eventually.of_forall fun t => ⟨eqv_one_apply₄_atEveryPrime (Φ.zt t i) (Φ.rep i x t), fun i' => ?_⟩)
    exact prime_pow_dvd_torsor_cocycle_one_sub_zero_atEveryPrime hI (Φ.zt t i) (Φ.rep i x t) _ i'
  refine ⟨T, fun l hl => ⟨(h1 l hl).1, (h1 l hl).2.1, fun x y hx =>
    (h1 l hl).2.2 x y y hx (Filter.Eventually.of_forall fun t j => rfl)⟩, fun x => (hh x).1, fun x' => ?_⟩
  have := (hh (Φ.par i x')).2 x' rfl
  rwa [add_zero] at this

end

end AbsoluteGrothendieck.LevelTower.Cn
