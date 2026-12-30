import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Notation.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.ClassFromTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.SurfaceGroupTowers.SurfaceGroupStatements

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tow_smul {X : Ctx p} {A : Arith X.toBase} {M : Mod X} (z z' : Pt M) (t : Fin (M.d + 1) → ℂ_[p])
    (ht : ∀ l (σ : padicAbsGaloisGroup p), σ • t l = t l) (hc : ∀ l, z'.c l = t l • z.c l) (h : (ClosedSurfaceGroupGalois.L0.Pt.Alg z) A) :
    (ClosedSurfaceGroupGalois.L0.Pt.Alg z') A := by
  obtain ⟨U, hU, hU2⟩ := h
  refine ⟨U, hU, fun u hu v hv => ⟨(hU2 u hu v hv).1, fun j => ?_⟩⟩
  have h7 : ∀ a b : ℂ_[p], (u : padicAbsGaloisGroup p) • (a * b) = (u : padicAbsGaloisGroup p) • a * (u : padicAbsGaloisGroup p) • b :=
    fun a b => smul_mul' (u : padicAbsGaloisGroup p) a b
  rw [hc, AbsoluteGrothendieck.W77.form_smul, AbsoluteGrothendieck.W77.form_smul, (hU2 u hu v hv).2 j, h7, ht]
  ring

theorem tow_alg {X : Ctx p} {A : Arith X.toBase} {M : Mod X} (z : Pt M) (J : Set (Fin (M.d + 1))) (N : ℕ)
    (h : (ClosedSurfaceGroupGalois.L0.Pt.Alg z) A) : (ClosedSurfaceGroupGalois.L0.Pt.Alg (z.scale J N)) A := by
  classical
  refine tow_smul z _ (fun l => if l ∈ J then (1 : ℂ_[p]) else (p : ℂ_[p]) ^ N) (fun _ σ => ?_)
    (fun l => rfl) h
  split_ifs
  · exact smul_one σ
  · exact AbsoluteGrothendieck.LevelTower.Sc.sc_fix_pow σ N

theorem tow_level (h : SurfaceClassHypotheses p) {X : Ctx p} (A : Arith X.toBase) (N : Subgroup X.F) (hN : IsOpen (N : Set X.F)) :
    ∃ (M : Mod X) (z : Pt M), M.V ≤ N ∧ M.IsFull ∧ (ClosedSurfaceGroupGalois.L0.Pt.Alg z) A ∧ z.Level := by
  obtain ⟨M0, hV, hM0⟩ := (h.ex.2.2.2 X).1 N hN
  obtain ⟨z0, hz0⟩ := ((h.ex.2.2.2 X).2.2 M0).2.2.1 A hM0
  obtain ⟨M, z, s0, hk, hM, hz, -⟩ := h.stepEx X A M0 z0 hz0 1
  obtain ⟨M', z', ⟨hD', hz', hle⟩, hl⟩ := h.nc X (fun M z => Deep p M ∧ (ClosedSurfaceGroupGalois.L0.Pt.Alg z) A ∧ M.V ≤ N) (fun M z hq => by
    refine ⟨hq.1, Filter.eventually_atTop.2 ⟨1, fun k hk => ?_⟩⟩
    obtain ⟨M', z', s, hsk, hM', hz', hst⟩ := h.stepEx X A M z hq.2.1 k
    refine ⟨M', z', s, hsk, hM', hst hq.1.1, Filter.Eventually.of_forall fun n => ?_⟩
    exact ⟨⟨hM', tow_perf M', M, s.k, hq.1.1, hsk ▸ hk, s.hV⟩, tow_alg z' _ n hz',
      fun v hv => hq.2.2 ((s.hV v).1 hv).1⟩) M z
    ⟨⟨hM, tow_perf M, M0, s0.k, hM0, hk.ge, s0.hV⟩, hz, fun v hv => hV ▸ ((s0.hV v).1 hv).1⟩
  exact ⟨M', z', hle, hD'.1, hz', hl⟩

theorem exists_level_with_visible_point_below_open (h : SurfaceClassHypotheses p) (h3 : LevelTower.SmallSubgroupCleanQuotientRankGeThree p) (hR : LevelEtaRankOne p) (hV : W80.EveryPointVisible p) {X : Ctx p}
    (A : Arith X.toBase) (N : Subgroup X.F) (hN : IsOpen (N : Set X.F)) :
    ∃ (M : Mod X) (z : Pt M), M.V ≤ N ∧ M.IsFull ∧ (ClosedSurfaceGroupGalois.L0.Pt.Alg z) A ∧ z.Level ∧ (∃ x, z.Cl x) ∧
      ∀ x y, z.Cl x → z.HasClosedBlockPointAt x y → z.IsClosedVisible y := by
  obtain ⟨N3, hN3, h3'⟩ := h3 X
  obtain ⟨M, z, hle, hf, ha, hl⟩ := tow_level h A (N ⊓ N3) (hN.inter hN3)
  obtain ⟨k0, hv⟩ := hV X M z (h3' M.V (isOpen_moduleSubgroup M) (hle.trans inf_le_right) M rfl hf) hf hl
  obtain ⟨M', z', s, hk, hf', ha', hst⟩ := h.stepEx X A M z ha k0
  obtain ⟨n, b, c⟩ := (((h.step X M M' z z' s).2.2 hl).and (hv M' z' s hf' hk.ge (hst hf))).exists
  refine ⟨M', s.pt n, fun v hv => (hle ((s.hV v).1 hv).1).1, hf', tow_alg z' _ n ha', b, ?_,
    fun x y h1 h2 => c.2 y x h1 h2⟩
  obtain ⟨XX, hXX⟩ := (h.cl X M' (s.pt n)).2.2.2.1
  have h1 := (h.cl X M' (s.pt n)).2.2.2.2.1 XX hXX
  have h2 := ((h.ex.2.2.2 X).2.2 M').1
  obtain ⟨x, hx⟩ : XX.Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => by
    rw [e, Finset.sum_empty] at h1
    omega
  exact ⟨x, hXX.1 x hx⟩

variable (p) in
def CofinalClassesFromTowers : Prop := ∀ (X : Ctx p) (A : Arith X.toBase), NoStableNoncuspidalClass p X.ρ X.x → ∀ N : Subgroup X.F,
    IsOpen (N : Set X.F) → ∃ (M : Mod X) (z : Pt M), M.V ≤ N ∧ M.IsFull ∧ (ClosedSurfaceGroupGalois.L0.Pt.Alg z) A ∧ z.Level ∧ (∃ x, z.Cl x) ∧
      ∀ x, z.Cl x → ∃ y, z.HasClosedBlockPointAt x y ∧ ∃ x', z.Cl x' ∧ z.HasClosedBlockPointAt x' y ∧ ∃ T : Pre A, T.Tower ∧
        ∃ (io : T.KK →+* z.G.CC) (q : z.G.De → X.F), TowerFormsPoints.IsPt T.toPre0 M.V z.G io q ∧
          z.eta x' = - z.G.hy fun δ => M.ab (q δ)

theorem tow_C (h : SurfaceClassHypotheses p) (h3 : LevelTower.SmallSubgroupCleanQuotientRankGeThree p) (hR : LevelEtaRankOne p) (hV : W80.EveryPointVisible p) (hC : LevelTowerDefs.VisibleClassFromTower p) :
    CofinalClassesFromTowers p := by
  intro X A hns N hN
  obtain ⟨N1, hN1, hch⟩ := hC X A hns
  obtain ⟨M, z, hle, hf, ha, hl, hx, hv⟩ := exists_level_with_visible_point_below_open h h3 hR hV A (N ⊓ N1) (hN.inter hN1)
  refine ⟨M, z, hle.trans inf_le_left, hf, ha, hl, hx, fun x hx => ?_⟩
  obtain ⟨⟨r, y, -, a3⟩, -⟩ := hR X M z hf hl x hx
  have a4 : z.HasClosedBlockPointAt x fun j => z.G.frm (z.c j) y :=
    ⟨hl x hx, fun k => ⟨r * z.G.frm (z.c k) y, fun j => by
      simp only [Pt.E, a3, GF.frm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [← Finset.mul_sum]; ring⟩⟩
  obtain ⟨x', b1, b2, T, b3, -, b4⟩ := hch M z (hle.trans inf_le_right) hf hl ha _ (hv x _ hx a4)
  exact ⟨_, a4, x', b1, b2, T, b3, b4⟩

variable (p) in
def TowerProperty : Prop := ∀ (X : ClosedSurfaceGroupGalois.L0.Base p) (A : Arith X), UniformWeights.HasHodgeTateMetabelianJets p X.ρ → NoStableMaximalProcyclicClass p X.ρ → ∃ T : Pre A, T.Tower

theorem tow_T (h : SurfaceClassHypotheses p) (hT : CofinalClassesFromTowers p) : TowerProperty p := by
  intro B A hH hns
  obtain ⟨X, rfl, -⟩ := h.ex.2.2.1 B hH
  obtain ⟨M, z, -, -, -, -, ⟨x, hx⟩, h1⟩ := hT X A (fun c hc _ => hns c hc) ⊤ isOpen_univ
  obtain ⟨-, -, -, -, -, T, hT, -⟩ := h1 x hx
  exact ⟨T, hT⟩

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem
