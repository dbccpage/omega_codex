import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.ActionOnPoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02

namespace AbsoluteGrothendieck.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {Φ : FamAtEveryPrime A}

theorem antitone_levelSubgroup₆_atEveryPrime (hnl : LevelMatricesCocycleAtEveryPrime p) (Φ : FamAtEveryPrime A) : Antitone Φ.V :=
  antitone_nat_of_succ_le fun l => (hnl X A Φ.toApAtEveryPrime.toScAtEveryPrime l).2.2.2.2.2.1

theorem tower_action_point_eq_nF_inv_atEveryPrime (hnl : LevelMatricesCocycleAtEveryPrime p) {T : Pre0AtEveryPrime A} {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.GeneratedWithMatrixAction T f)
    (hτ : Φ.IsOverPadicAlgClosure τ) (m : ℕ) {v d : X.F} (hv : v ∈ Φ.V 0) (hd : d ∈ T.D) (hw : v⁻¹ * d ∈ Φ.V m) :
    (fun j => τ (T.a d (f m j))) = Φ.nF m v⁻¹ fun j => τ (f m j) := by
  obtain ⟨-, h2, -, -, -, -, h7, -, -, h10, h11, -⟩ := hnl X A Φ.toApAtEveryPrime.toScAtEveryPrime m
  have hd' : SemidirectProduct.inl d ∈ T.E := hd
  have h1 := hT.2.2.2.2.1 τ hτ ⟨_, hd'⟩ m
  have e : (fun j => τ (T.a d (f m j))) = fun j => τ (T.act ⟨_, hd'⟩ (f m j)) :=
    funext fun j => by rw [Pre0AtEveryPrime.a, dif_pos hd']
  rw [← e] at h1
  have h3 : Φ.nF m d (fun j => τ (T.a d (f m j))) = fun j => τ (f m j) := h1
  have hd0 : d ∈ Φ.V 0 := by simpa using mul_mem hv (h7 hw)
  rw [← h3, ← h10 _ (inv_mem hv) _ hd0]
  unfold ScAtEveryPrime.nF ScAtEveryPrime.nv
  rw [h2 _ hw, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem exists_eventually_coset_and_congr₂_atEveryPrime (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) {h : ℕ} (k : ℕ) (v : ℕ → X.F)
    (b : ℕ → Fin h → ℤ_[p]) (Q : ℕ → Prop) (hQ : ∀ᶠ t in NonprincipalUltrafilter, Q t) :
    ∃ t0, Q t0 ∧ ∀ᶠ t in NonprincipalUltrafilter, (v t0)⁻¹ * v t ∈ W ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ b t i - b t0 i := by
  haveI : Finite (X.F ⧸ W) := Subgroup.quotient_finite_of_isOpen W hW
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let F : ℕ → (X.F ⧸ W) × (Fin h → ZMod (p ^ k)) := fun t =>
    (QuotientGroup.mk (v t), fun i => PadicInt.toZModPow k (b t i))
  obtain ⟨c, hc⟩ : ∃ c, ∀ᶠ t in NonprincipalUltrafilter, F t = c :=
    Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall fun t => ⟨F t, rfl⟩)
  obtain ⟨t0, h1, h2⟩ := (hQ.and hc).exists
  refine ⟨t0, h1, hc.mono fun t ht => ?_⟩
  have e : F t0 = F t := h2.trans ht.symm
  refine ⟨QuotientGroup.eq.1 (congrArg Prod.fst e), fun i => ?_⟩
  have e2 : PadicInt.toZModPow k (b t0 i) = PadicInt.toZModPow k (b t i) := congrFun (congrArg Prod.snd e) i
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, e2, sub_self]

end

end AbsoluteGrothendieck.LevelTower.Pp
