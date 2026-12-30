import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Notation.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.SurfaceGroupClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.ChainStabilisers.FreeChains
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Defs

section
namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

theorem eventually_ncard_ancestors_lt_of_free (hI : In p) (hNL : LevelMatricesCocycle p) (hPR : PairsPermuteClasses p) (hB0 : AncestorLimitsBaseLevel p) (a : Φ.J 0)
    (y : ∀ m, Φ.J m → Φ.C 0) (hy : Φ.Chain a y) (hF : Free Φ y) (l : ℕ) : ∃ m1, ∀ m, m1 ≤ m →
      {x' : Φ.I l | ∃ x : Φ.I m, Φ.PointTendsTo₂ m x (y m) ∧ Φ.IsAncestor₂ x l x'}.ncard < (Φ.M 0).R := by
  obtain ⟨m1, hm1⟩ := eventually_levelStabiliser_le_of_free Φ hNL a y hy hF l
  refine ⟨m1 + l, fun m hm => ?_⟩
  have hl : l ≤ m := by omega
  have hy1 : y m (Φ.ι0 m a) = 1 := (hy m).1.1
  let F : Finset (Φ.I m) := Finset.univ.filter fun x => Φ.PointTendsTo₂ m x (y m)
  let st0 := levelStabiliser Φ hNL m (y m) 0
  have heq : levelStabiliser Φ hNL m (y m) l = st0 :=
    le_antisymm (fun v hv => ⟨levelSubgroup_le_zero Φ hNL l hv.1, hv.2⟩) (fun v hv => ⟨hm1 m (by omega) hv, hv.2⟩)
  let q := (Φ.V m).relIndex st0
  have h1 : st0.relIndex (Φ.V 0) * F.card ≤ Φ.n m :=
    (relIndex_mul_card_le_card_orbitClasses₂ Φ hI hNL hPR hB0 (Nat.zero_le m) a (y m) hy1).trans
      ((Finset.card_le_univ _).trans (by simp))
  have h2 := card_classes_succ_le_R₂ Φ hB0 m
  have h20 := card_classes_succ_le_R₂ Φ hB0 0
  have hR := R_sub_one_eq_relIndex_mul₂ Φ hNL (Nat.zero_le m)
  have hmul : q * st0.relIndex (Φ.V 0) = (Φ.V m).relIndex (Φ.V 0) :=
    Subgroup.relIndex_mul_relIndex _ _ _ (levelSubgroup_le_levelStabiliser Φ hNL (Nat.zero_le m) (y m)) (levelStabiliser_le Φ hNL m (y m) 0)
  have hq0 : q ≠ 0 := fun h => hR.2 (by rw [← hmul, h, zero_mul])
  have hs0 : st0.relIndex (Φ.V 0) ≠ 0 := fun h => hR.2 (by rw [← hmul, h, mul_zero])
  have hFc : F.card ≤ q * ((Φ.M 0).R - 1) := by
    have h3 : st0.relIndex (Φ.V 0) * F.card ≤ st0.relIndex (Φ.V 0) * (q * ((Φ.M 0).R - 1)) := by
      calc st0.relIndex (Φ.V 0) * F.card ≤ Φ.n m := h1
        _ ≤ (Φ.M m).R - 1 := by omega
        _ = st0.relIndex (Φ.V 0) * (q * ((Φ.M 0).R - 1)) := by rw [hR.1, ← hmul]; ring
    exact Nat.le_of_mul_le_mul_left h3 (Nat.pos_of_ne_zero hs0)
  let G := F.image fun x => ancestorAtLevel Φ x l hl
  have hG : q * G.card ≤ F.card := by
    refine Finset.mul_card_image_le_card F q fun b hb => ?_
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hb
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx0
    have ht := relIndex_stabiliser_le_card_sameAncestorClasses Φ hI hNL hPR (y m) (m - l) l hl (by omega) x0 hx0
    rw [heq] at ht
    refine ht.trans (Finset.card_le_card fun x hx => ?_)
    simp only [sameAncestorClasses₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [F, hx.1, hx.2]
  have hsub : {x' : Φ.I l | ∃ x : Φ.I m, Φ.PointTendsTo₂ m x (y m) ∧ Φ.IsAncestor₂ x l x'} ⊆ ↑G := by
    rintro x' ⟨x, hx, ha⟩
    obtain ⟨hl', rfl⟩ := eq_ancestorAtLevel_of_anc Φ x ha
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, by simp [F, hx], rfl⟩)
  have h4 := Set.ncard_le_ncard hsub (Finset.finite_toSet G)
  rw [Set.ncard_coe_finset] at h4
  have h5 : G.card ≤ (Φ.M 0).R - 1 :=
    Nat.le_of_mul_le_mul_left (hG.trans hFc) (Nat.pos_of_ne_zero hq0)
  omega

theorem orbitCountBound_of_ancestorLimitsBaseLevel (hI : In p) (hNL : LevelMatricesCocycle p) (hPR : PairsPermuteClasses p) (hB0 : AncestorLimitsBaseLevel p) : OrbitCountBound p :=
  fun _ _ _ Φ a => ⟨fun l m hlm n f hf hd => lt_R_of_inequivalent_points Φ hI hNL hPR hB0 a l m hlm n f hf hd,
    fun l n f hf hd => lt_R_of_inequivalent_chains Φ hI hNL hPR hB0 a l n f hf hd,
    fun y hy hF l => eventually_ncard_ancestors_lt_of_free Φ hI hNL hPR hB0 a y hy hF l⟩

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
end

section
namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

def chainStabiliser (hNL : LevelMatricesCocycle p) (y : ∀ l, Φ.J l → Φ.C 0) : Subgroup X.F := ⨅ l, levelStabiliser Φ hNL l (y l) 0

theorem mem_chainStabiliser_iff (hNL : LevelMatricesCocycle p) (y : ∀ l, Φ.J l → Φ.C 0) (v : X.F) :
    v ∈ chainStabiliser Φ hNL y ↔ v ∈ Φ.V 0 ∧ ∀ l, Φ.nF l v (y l) = y l := by
  simp only [chainStabiliser, Subgroup.mem_iInf, mem_levelStabiliser_iff]
  exact ⟨fun h => ⟨(h 0).1, fun l => (h l).2⟩, fun h l => ⟨h.1, h.2 l⟩⟩

theorem isClosed_chainStabiliser (hNL : LevelMatricesCocycle p) (y : ∀ l, Φ.J l → Φ.C 0) : IsClosed (chainStabiliser Φ hNL y : Set X.F) := by
  rw [chainStabiliser, Subgroup.coe_iInf]
  exact isClosed_iInter fun l => isClosed_levelStabiliser Φ hNL (Nat.zero_le l) (y l)

theorem free_iff_chainStabiliser_eq_bot (hNL : LevelMatricesCocycle p) (y : ∀ l, Φ.J l → Φ.C 0) : Free Φ y ↔ chainStabiliser Φ hNL y = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  exact ⟨fun h v hv => h v ((mem_chainStabiliser_iff Φ hNL y v).mp hv).1 ((mem_chainStabiliser_iff Φ hNL y v).mp hv).2,
    fun h v hv hy => h v ((mem_chainStabiliser_iff Φ hNL y v).mpr ⟨hv, hy⟩)⟩

variable (p) in
def limitSubgroupInProcyclic (hNL : LevelMatricesCocycle p) : Prop := ∀ (X : Ctx p) (A : Arith X.toBase), G0 X → ∃ κ : Kap X, ∀ Φ : Fam A, Φ.Big κ →
    ∀ a y, Φ.Chain a y → ∃ c : X.F, chainStabiliser Φ hNL y ≤ Cyc c

variable (p) in
def procyclicLimitSubgroupTrivial (hNL : LevelMatricesCocycle p) : Prop := ∀ (X : Ctx p) (A : Arith X.toBase), G0 X → ∃ κ : Kap X, ∀ Φ : Fam A, Φ.Big κ →
    ∀ a y, Φ.Chain a y → ∀ c : X.F, chainStabiliser Φ hNL y ≤ Cyc c → chainStabiliser Φ hNL y = ⊥

theorem freeness_of_inProcyclic_of_procyclicTrivial (hNL : LevelMatricesCocycle p) (hE : limitSubgroupInProcyclic p hNL) (hD : procyclicLimitSubgroupTrivial p hNL) : FreenessStatement p := by
  intro X A hG
  obtain ⟨κ1, h1⟩ := hE X A hG
  obtain ⟨κ2, h2⟩ := hD X A hG
  refine ⟨fun M0 z M => max (κ1 M0 z M) (κ2 M0 z M), fun Φ hB a y hy => ?_⟩
  have hB1 : Φ.Big κ1 := fun l => (le_max_left _ _).trans (hB l)
  have hB2 : Φ.Big κ2 := fun l => (le_max_right _ _).trans (hB l)
  obtain ⟨c, hc⟩ := h1 Φ hB1 a y hy
  exact (free_iff_chainStabiliser_eq_bot Φ hNL y).mpr (h2 Φ hB2 a y hy c hc)

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
end

section
namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {M : L0.Mod X} (z : Pt M)

theorem beta_injective_on_module (hI : In p) (a b : M.B) (h : z.β a = z.β b) : a = b := by
  have h0 : z.β (a - b) = 0 := by
    have := top_beta_add z (a - b) b
    rw [sub_add_cancel, h] at this
    exact right_eq_add.mp this
  obtain ⟨c, hc, hb⟩ := (hI.cl X M z).2.1
  have h1 := hb (a - b)
  rw [h0, norm_zero] at h1
  have h2 : ‖a - b‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - b)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h2)

theorem P_eq_of_apply_eq_add_beta (hI : In p) (x : z.G.CC) (σ : z.G.De) (a : M.B) (h : σ.1 x = x + z.β a) : z.P x σ = a := by
  have ha : z.β a = σ.1 x - x := by rw [h]; ring
  have hs : z.β (z.P x σ) = σ.1 x - x := by
    unfold Pt.P GF.PP
    exact Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, ha⟩
  exact beta_injective_on_module z hI _ _ (hs.trans ha.symm)

theorem exists_two_of_zeroExponentPoints (hI : In p) (hM : M.IsFull) (hz : z.Level) (c : ℕ) (hc : c ≠ 0) (x : z.G.CC) (hx : z.Cl x) :
    ∃ k, hasPeriodPairWithNonzeroMinor z c k x := by
  obtain ⟨L, x0, F, hL, -, hE, -⟩ := ((hI.cl X M z).2.2.2.2.2.2.2.2 x hx).2.2.2.2
  have hev : z.G.HoldsOnOpenGaussSubgroup fun σ => Eqv z.β x (σ.1 x) := by
    refine ⟨{x0}, fun s hs => ?_, fun σ hσ => (hE σ).mp fun a ha => ?_⟩
    · rw [Finset.mem_singleton.mp hs]
      exact ⟨F, hL.1.ne_zero, fun n => (hL.2.1 n).1, hL.2.2.1⟩
    · rw [hL.2.2.2.2] at ha
      have hle : Subfield.closure ((z.G.FF : Set z.G.CC) ∪ {x0}) ≤
          RingHom.eqLocusField (σ.1 : z.G.CC →+* z.G.CC) (RingHom.id _) := by
        rw [Subfield.closure_le]
        rintro s (hs | hs)
        · exact σ.2.2 s hs
        · rw [Set.mem_singleton_iff.mp hs]; exact hσ x0 (Finset.mem_singleton_self _)
      exact hle ha
  obtain ⟨σ, τ, ⟨a, ha⟩, ⟨b, hb⟩, hli⟩ := (hI.r1 X M z hM hz x hx).2 _ hev
  rw [P_eq_of_apply_eq_add_beta z hI x σ a ha, P_eq_of_apply_eq_add_beta z hI x τ b hb, LinearIndependent.pair_iff] at hli
  obtain ⟨i, j, hij⟩ : ∃ i j, a i * b j - a j * b i ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : a = 0 := funext fun i => by
      have := (hli (b i) (- a i) (funext fun j => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination - h i j)).2
      simpa using this
    exact one_ne_zero (hli 1 0 (by simp [h1])).1
  obtain ⟨k, hk⟩ := FiniteMultiplicity.of_prime_left (PadicInt.prime_p (p := p))
    (mul_ne_zero (Nat.cast_ne_zero.mpr hc : (c : ℤ_[p]) ≠ 0) hij)
  exact ⟨k + 1, σ, τ, a, b, ha, hb, i, j, hk⟩

theorem eventually_two_forall_zeroExponentPoints (hI : In p) (hM : M.IsFull) (hz : z.Level) (c : ℕ) (hc : c ≠ 0) :
    ∃ k, ∀ k', k ≤ k' → ∀ x, z.Cl x → hasPeriodPairWithNonzeroMinor z c k' x := by
  obtain ⟨XX, hX⟩ := (hI.cl X M z).2.2.2.1
  choose! k hk using fun x hx => exists_two_of_zeroExponentPoints z hI hM hz c hc x hx
  refine ⟨XX.sup k, fun k' hk' x hx => ?_⟩
  obtain ⟨x0, hx0, e, rfl⟩ := hX.2.2 x hx
  obtain ⟨σ, τ, a, b, ha, hb, i, j, hn⟩ := hk x0 (hX.1 x0 hx0)
  refine ⟨σ, τ, a, b, ?_, ?_, i, j, fun h => hn ((pow_dvd_pow _ ((Finset.le_sup hx0).trans hk')).trans h)⟩
  · rw [map_add, ha, De_apply_beta]; ring
  · rw [map_add, hb, De_apply_beta]; ring

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
end

section
namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

def clusterOrbitClasses₂ (hNL : LevelMatricesCocycle p) {m : ℕ} (hm : 0 < m) (y : Φ.J m → Φ.C 0) (x : Φ.I m) : Finset (Φ.I m) :=
  Finset.univ.filter fun x' => Φ.PointTendsTo₂ m x' y ∧ ∃ n ∈ levelStabiliser Φ hNL m y 0,
    Φ.CongrModLevel 0 (Φ.clu 0 (ancestorAtLevel Φ x' (0 + 1) hm)) (Φ.clu 0 (ancestorAtLevel Φ x (0 + 1) hm) + (Φ.M 0).ab n)

theorem relIndex_stabiliser_le_card_clusterOrbitClasses (hI : In p) (hNL : LevelMatricesCocycle p) (hPR : PairsPermuteClasses p) {m : ℕ} (hlt : 0 < m) (y : Φ.J m → Φ.C 0)
    (x : Φ.I m) (hx : Φ.PointTendsTo₂ m x y) : (Φ.V m).relIndex (levelStabiliser Φ hNL m y 0) ≤ (clusterOrbitClasses₂ Φ hNL hlt y x).card := by
  choose TT hTT using fun r hr => exists_class_maps_over_levelAction Φ hI hPR 0 r hr
  let S : X.F → Finset (Φ.I m) := fun r => if hr : r ∈ Φ.V 0 then sameAncestorClasses₂ Φ y (0 + 1) hlt (TT r hr m x) else ∅
  have hSr : ∀ r (hr : r ∈ Φ.V 0), S r = sameAncestorClasses₂ Φ y (0 + 1) hlt (TT r hr m x) := fun r hr => dif_pos hr
  have hTa : ∀ r (hr : r ∈ Φ.V 0), ancestorAtLevel Φ (TT r hr m x) (0 + 1) hlt = TT r hr (0 + 1) (ancestorAtLevel Φ x (0 + 1) hlt) :=
    fun r hr => ancestorAtLevel_map Φ (TT r hr) (fun l hl => ((hTT r hr).1 l hl).2.1) x (m - (0 + 1)) _ (by omega) (by omega) hlt
  have hc : ∀ r (hr : r ∈ Φ.V 0), ∀ x' ∈ S r, Φ.PointTendsTo₂ m x' y ∧
      Φ.CongrModLevel 0 (Φ.clu 0 (ancestorAtLevel Φ x' (0 + 1) hlt)) (Φ.clu 0 (ancestorAtLevel Φ x (0 + 1) hlt) + (Φ.M 0).ab r) := by
    intro r hr x' hx'
    rw [hSr r hr] at hx'
    simp only [sameAncestorClasses₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    refine ⟨hx'.1, ?_⟩
    rw [hx'.2, hTa r hr]
    exact (hTT r hr).2.2 _
  have key := relIndex_mul_le_card_of_disjoint_cosets (levelStabiliser Φ hNL m y (0 + 1)) (levelStabiliser Φ hNL m y 0) S (clusterOrbitClasses₂ Φ hNL hlt y x)
    ((Φ.V m).relIndex (levelStabiliser Φ hNL m y (0 + 1)))
    (fun r hr => by
      rw [hSr r hr.1]
      refine relIndex_stabiliser_le_card_sameAncestorClasses Φ hI hNL hPR y (m - (0 + 1)) (0 + 1) hlt (by omega) _ ?_
      exact Eq.mp (congrArg (fun w => Φ.PointTendsTo₂ m (TT r hr.1 m x) w) hr.2) (((hTT r hr.1).1 m hlt.le).2.2 x y hx))
    (fun r hr x' hx' => by
      simp only [clusterOrbitClasses₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hc r hr.1 x' hx').1, r, hr, (hc r hr.1 x' hx').2⟩)
    (fun r hr r' hr' x' h1 h2 =>
      ⟨inv_mul_mem_succ_of_ab_congr Φ 0 r r' hr.1 hr'.1 (pow_dvd_sub_of_classFromTower Φ _ _ _ _ (hc r hr.1 x' h1).2 (hc r' hr'.1 x' h2).2),
        ((levelStabiliser Φ hNL m y 0).mul_mem ((levelStabiliser Φ hNL m y 0).inv_mem hr) hr').2⟩)
  have hm := Subgroup.relIndex_mul_relIndex _ _ _ (levelSubgroup_le_levelStabiliser Φ hNL hlt y) (levelStabiliser_succ_le Φ hNL m y 0)
  rw [← hm, mul_comm]
  exact key

theorem card_classes_at_le_relIndex_stabiliser_mul (hI : In p) (hNL : LevelMatricesCocycle p) (hPR : PairsPermuteClasses p) (hB0 : AncestorLimitsBaseLevel p) {m : ℕ} (a : Φ.J 0)
    (y : Φ.J m → Φ.C 0) (hy1 : y (Φ.ι0 m a) = 1) : (Φ.V m).relIndex (levelStabiliser Φ hNL m y 0) ≠ 0 ∧
    (Finset.univ.filter fun x => Φ.PointTendsTo₂ m x y).card ≤ (Φ.V m).relIndex (levelStabiliser Φ hNL m y 0) * ((Φ.M 0).R - 1) := by
  have h1 : _ ≤ Φ.n m := (relIndex_mul_card_le_card_orbitClasses₂ Φ hI hNL hPR hB0 (Nat.zero_le m) a y hy1).trans
      ((Finset.card_le_univ _).trans (by simp))
  have h2 := card_classes_succ_le_R₂ Φ hB0 m
  have hR := R_sub_one_eq_relIndex_mul₂ Φ hNL (Nat.zero_le m)
  have hmul := Subgroup.relIndex_mul_relIndex _ _ _ (levelSubgroup_le_levelStabiliser Φ hNL (Nat.zero_le m) y) (levelStabiliser_le Φ hNL m y 0)
  have hs0 : (levelStabiliser Φ hNL m y 0).relIndex (Φ.V 0) ≠ 0 := fun h => hR.2 (by rw [← hmul, h, mul_zero])
  refine ⟨fun h => hR.2 (by rw [← hmul, h, zero_mul]), Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hs0)⟩
  calc _ ≤ Φ.n m := h1
    _ ≤ (Φ.M m).R - 1 := by omega
    _ = _ := by rw [hR.1, ← hmul]; ring

theorem exists_smul_cluster_shift_from_stabiliser (hI : In p) (hNL : LevelMatricesCocycle p) (hPR : PairsPermuteClasses p) (hB0 : AncestorLimitsBaseLevel p) {m : ℕ} (hm : 0 < m)
    (a : Φ.J 0) (y : Φ.J m → Φ.C 0) (hy1 : y (Φ.ι0 m a) = 1) (u : ℕ → Φ.I m) (hu : ∀ i, Φ.PointTendsTo₂ m (u i) y)
    (c s : (Φ.M 0).B) (hs : ∀ i, Φ.CongrModLevel 0 (Φ.clu 0 (ancestorAtLevel Φ (u i) (0 + 1) hm)) (c + i • s)) :
    ∃ d, 0 < d ∧ d < (Φ.M 0).R ∧ ∃ n ∈ levelStabiliser Φ hNL m y 0, ∃ n' ∈ levelStabiliser Φ hNL m y 0,
      Φ.CongrModLevel 0 (d • s) ((Φ.M 0).ab n - (Φ.M 0).ab n') := by
  by_contra hne
  have key : ∀ i j : ℕ, i < j → j < (Φ.M 0).R → ∀ x, x ∈ clusterOrbitClasses₂ Φ hNL hm y (u i) → x ∈ clusterOrbitClasses₂ Φ hNL hm y (u j) →
      False := by
    intro i j hij hj x h1 h2
    simp only [clusterOrbitClasses₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨-, n, hn, e1⟩ := h1
    obtain ⟨-, n', hn', e2⟩ := h2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
    refine hne ⟨d, by omega, by omega, n, hn, n', hn', fun k => ?_⟩
    have := dvd_sub (dvd_sub (e1 k) (e2 k)) (dvd_sub (hs (i + d) k) (hs i k))
    convert this using 1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hdisj : (↑(Finset.range (Φ.M 0).R) : Set ℕ).PairwiseDisjoint fun i => clusterOrbitClasses₂ Φ hNL hm y (u i) := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x h1 h2
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h (by simpa using hj) x h1 h2
    · exact key j i h (by simpa using hi) x h2 h1
  obtain ⟨hq, hF⟩ := card_classes_at_le_relIndex_stabiliser_mul Φ hI hNL hPR hB0 a y hy1
  have h0 := card_classes_succ_le_R₂ Φ hB0 0
  have h3 : (Φ.V m).relIndex (levelStabiliser Φ hNL m y 0) * (Φ.M 0).R ≤
      (Φ.V m).relIndex (levelStabiliser Φ hNL m y 0) * ((Φ.M 0).R - 1) :=
    calc _ = ∑ _i ∈ Finset.range (Φ.M 0).R, (Φ.V m).relIndex (levelStabiliser Φ hNL m y 0) := by simp [mul_comm]
      _ ≤ ∑ i ∈ Finset.range (Φ.M 0).R, (clusterOrbitClasses₂ Φ hNL hm y (u i)).card :=
        Finset.sum_le_sum fun i _ => relIndex_stabiliser_le_card_clusterOrbitClasses Φ hI hNL hPR hm y _ (hu i)
      _ = _ := (Finset.card_biUnion hdisj).symm
      _ ≤ _ := Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ x hx => by
          simp only [clusterOrbitClasses₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.1)
      _ ≤ _ := hF
  have := Nat.le_of_mul_le_mul_left h3 (Nat.pos_of_ne_zero hq)
  omega

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
end

section
namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

def coordinatewiseAction (σ : (Φ.z 0).G.De) {l : ℕ} (y : Φ.J l → Φ.C 0) : Φ.J l → Φ.C 0 := fun j => σ.1 (y j)

theorem coordinatewiseAction_mul (σ τ : (Φ.z 0).G.De) {l : ℕ} (y : Φ.J l → Φ.C 0) :
    coordinatewiseAction Φ (σ * τ) y = coordinatewiseAction Φ σ (coordinatewiseAction Φ τ y) := rfl

theorem coordinatewiseAction_injective (σ : (Φ.z 0).G.De) {l : ℕ} (y y' : Φ.J l → Φ.C 0) (h : coordinatewiseAction Φ σ y = coordinatewiseAction Φ σ y') :
    y = y' := funext fun j => σ.1.injective (congrFun h j)

theorem coordinatewiseAction_nF_comm (σ : (Φ.z 0).G.De) (l : ℕ) (v : X.F) (y : Φ.J l → Φ.C 0) :
    coordinatewiseAction Φ σ (Φ.nF l v y) = Φ.nF l v (coordinatewiseAction Φ σ y) := by
  funext j
  simp only [coordinatewiseAction, Sc.nF, Sc.nv, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, fix_io]

theorem coordinatewiseAction_mem_limitPoints (hNL : LevelMatricesCocycle p) (hYY : LimitPointProperties p) (hG : G0 X) (σ : (Φ.z 0).G.De) (a : Φ.J 0) (l : ℕ)
    (y : Φ.J l → Φ.C 0) (hy : y ∈ Φ.VisibleLimitPoints₂ a l) : coordinatewiseAction Φ σ y ∈ Φ.VisibleLimitPoints₂ a l := by
  obtain ⟨h1, -, -, -, h5, -⟩ := (hYY X A hG Φ a l).2 y hy
  have h := h1 (ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl 1) (by rw [map_one]; exact Φ.E0.one_mem) (Φ.C 0) y (RingHom.id _)
    (σ.1 : Φ.C 0 →+* Φ.C 0) (fun _ => rfl) (fun _ => rfl) (fun s => fix_io _ σ _) (by
      have := congrArg σ.1 h5
      simp only [map_sum, map_mul, fix_θ, map_zero] at this
      exact this)
  have e := levelAction_one Φ hNL l (coordinatewiseAction Φ σ y)
  exact Eq.mp (congrArg (· ∈ Φ.VisibleLimitPoints₂ a l) e) h

theorem chain_coordinatewiseAction (hNL : LevelMatricesCocycle p) (hYY : LimitPointProperties p) (hG : G0 X) (σ : (Φ.z 0).G.De) (a : Φ.J 0)
    (y : ∀ l, Φ.J l → Φ.C 0) (hy : Φ.Chain a y) : Φ.Chain a fun l => coordinatewiseAction Φ σ (y l) :=
  fun l => ⟨coordinatewiseAction_mem_limitPoints Φ hNL hYY hG σ a l _ (hy l).1, fun j => congrArg σ.1 ((hy l).2 j)⟩

theorem exists_coordinatewiseAction_pow_eq_nF (hI : In p) (hNL : LevelMatricesCocycle p) (hPR : PairsPermuteClasses p) (hB0 : AncestorLimitsBaseLevel p) (hYY : LimitPointProperties p)
    (hG : G0 X) (σ : (Φ.z 0).G.De) (a : Φ.J 0) (y : ∀ l, Φ.J l → Φ.C 0) (hy : Φ.Chain a y) :
    ∃ d, 0 < d ∧ d < (Φ.M 0).R ∧ ∃ w ∈ Φ.V 0, ∀ l, coordinatewiseAction Φ (σ ^ d) (y l) = Φ.nF l w (y l) := by
  by_contra hne
  have key : ∀ i j : ℕ, i < j → j < (Φ.M 0).R → ∀ v ∈ Φ.V 0,
      (∀ l, coordinatewiseAction Φ (σ ^ j) (y l) = Φ.nF l v (coordinatewiseAction Φ (σ ^ i) (y l))) → False := by
    intro i j hij hj v hv h
    refine hne ⟨j - i, by omega, by omega, v, hv, fun l => coordinatewiseAction_injective Φ (σ ^ i) _ _ ?_⟩
    rw [← coordinatewiseAction_mul, ← pow_add, coordinatewiseAction_nF_comm, ← h l]
    congr 2
    omega
  refine lt_irrefl _ (lt_R_of_inequivalent_chains Φ hI hNL hPR hB0 a 0 (Φ.M 0).R (fun i l => coordinatewiseAction Φ (σ ^ (i : ℕ)) (y l))
    (fun i => chain_coordinatewiseAction Φ hNL hYY hG _ a y hy) fun i j v hv h => ?_)
  rcases lt_trichotomy (i : ℕ) j with h1 | h1 | h1
  · exact (key i j h1 j.2 v hv h).elim
  · exact Fin.ext h1
  · exact (key j i h1 i.2 v⁻¹ (inv_mem hv) fun l => (levelAction_inv_of_eq Φ hNL l v hv _ _ (h l).symm).symm).elim

theorem conj_mem_chainStabiliser (hNL : LevelMatricesCocycle p) (σ : (Φ.z 0).G.De) (y : ∀ l, Φ.J l → Φ.C 0) (w : X.F) (hw : w ∈ Φ.V 0)
    (h : ∀ l, coordinatewiseAction Φ σ (y l) = Φ.nF l w (y l)) (n : X.F) (hn : n ∈ chainStabiliser Φ hNL y) :
    w * n * w⁻¹ ∈ chainStabiliser Φ hNL y ∧ w⁻¹ * n * w ∈ chainStabiliser Φ hNL y := by
  rw [mem_chainStabiliser_iff] at hn
  rw [mem_chainStabiliser_iff, mem_chainStabiliser_iff]
  have hi := inv_mem hw
  refine ⟨⟨mul_mem (mul_mem hw hn.1) hi, fun l => coordinatewiseAction_injective Φ σ _ _ ?_⟩,
    ⟨mul_mem (mul_mem hi hn.1) hw, fun l => ?_⟩⟩
  · rw [coordinatewiseAction_nF_comm, h l, ← levelAction_mul₂ Φ hNL l _ _ (mul_mem (mul_mem hw hn.1) hi) hw, inv_mul_cancel_right,
      levelAction_mul₂ Φ hNL l _ _ hw hn.1, hn.2 l]
  · rw [levelAction_mul₂ Φ hNL l _ _ (mul_mem hi hn.1) hw, ← h l, levelAction_mul₂ Φ hNL l _ _ hi hn.1, ← coordinatewiseAction_nF_comm, hn.2 l]
    exact levelAction_inv_of_eq Φ hNL l w hw _ _ (h l).symm

theorem exists_stabiliser_subset_of_chainStabiliser_subset (hNL : LevelMatricesCocycle p) (a : Φ.J 0) (y : ∀ m, Φ.J m → Φ.C 0) (hy : Φ.Chain a y) (W : Set X.F)
    (hW : IsOpen W) (hN : ∀ v ∈ chainStabiliser Φ hNL y, v ∈ W) :
    ∃ m, 1 ≤ m ∧ ∀ v ∈ levelStabiliser Φ hNL m (y m) 0, v ∈ W := by
  let D : ℕ → Set X.F := fun m => (levelStabiliser Φ hNL m (y m) 0 : Set X.F) ∩ Wᶜ
  have hdec : ∀ m, D (m + 1) ⊆ D m := by
    intro m v hv
    refine ⟨⟨hv.1.1, funext fun j => ?_⟩, hv.2⟩
    have hym : y m = fun j => y (m + 1) ((Φ.s m).ι j) := funext fun j => ((hy m).2 j).symm
    rw [hym, ← levelAction_succ_restrict Φ hNL m v hv.1.1, hv.1.2]
  have hcl : ∀ m, IsClosed (D m) := fun m => (isClosed_levelStabiliser Φ hNL (Nat.zero_le m) (y m)).inter hW.isClosed_compl
  by_contra hne
  have hne' : ∀ m, (D m).Nonempty := by
    intro m
    by_contra h0
    exact hne ⟨m + 1, by omega, fun v hv => by_contra fun hv' => h0 ⟨v, hdec m ⟨hv, hv'⟩⟩⟩
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D hdec hne'
    ((hcl 0).isCompact) hcl
  rw [Set.mem_iInter] at hv
  exact (hv 0).2 (hN v ((mem_chainStabiliser_iff Φ hNL y v).mpr ⟨(hv 0).1.1, fun m => (hv m).1.2⟩))

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
end
