import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ppK {X : Ctx p} : Kap X := fun M0 _ M => 9 * M.R ^ 2 + M0.R.factorial + M.R + 9

def WeightZeroFormsKillEta₃ : Prop := ∀ (X : Ctx p) (A : Arith X.toBase), G0 X → ∀ (Φ : Fam A) (a : Φ.J 0) (T : Pre0 A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F),
    Φ.IsClosedTowerGeneratedByMatrixFamily T f → Φ.MapsGeneratorsToChain₃ a T f τ → Φ.IsDecompositionLift₂ T τ q → ∀ (i : ℕ) {ι : Type} [Fintype ι] (μ : ι → ℂ_[p])
    (l : ι → X.F → ℤ_[p]), (∀ r, IsHom p (Φ.V i) (l r)) →
    (fun v : Φ.V i => ∑ r, μ r * GaussFieldAbelConverse.zc p (l r v)) ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ (Φ.V i) 0) →
    ∀ b, ∑ r, (Φ.z 0).G.io (μ r) * (Φ.z 0).G.hy (fun δ => ![l r (q δ)]) 0 b = 0

def EtaFormsAtEveryLevel₂ : Prop := ∀ (X : Ctx p) (A : Arith X.toBase), G0 X → ∀ Φ : Fam A, Φ.Big (ppK p) →
    ∀ (a : Φ.J 0) (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F),
    Φ.IsClosedTowerGeneratedByMatrixFamily T f → Φ.MapsGeneratorsToChain₃ a T f τ → Φ.IsDecompositionLift₂ T τ q → ∃ m1, ∀ m, m1 ≤ m → ∀ x : Φ.I m, Φ.PointTendsTo₃ m x (fun j => τ (f m j)) →
      ∀ i j b, (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) =
        - Φ.LevelZeroEtaCoordinate (Φ.ancestorZero m x) a b * τ (f i j)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem chain_apply_baseEmbedding {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A) (a : Φ.J 0) (y : ∀ l, Φ.J l → Φ.C 0)
    (hy : Φ.Chain a y) : ∀ (m : ℕ) (j : Φ.J 0), y m (Φ.ι0 m j) = y 0 j := by
  intro m
  induction m with
  | zero => intro j; rfl
  | succ m ih =>
    intro j
    change y (m + 1) ((Φ.s m).ι (Φ.ι0 m j)) = y 0 j
    rw [(hy m).2, ih]

theorem isHom_ab_apply₃ {X : Ctx p} (M : Mod X) (r : Fin M.h) : IsHom p M.V fun v => M.ab v r := by
  obtain ⟨-, -, act, c, up, U, hpair, -⟩ := (exists_pair_foxDerivationMatrix₂ M)
  exact hpair.2.2.1 r

theorem gHom_ab_comp_of_point {X : Ctx p} {A : Arith X.toBase} (hqw : TowerStabiliserGroup p) (hG : G0 X) (Φ : Fam A) (a : Φ.J 0) (T : Pre0 A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) (hT : Φ.IsClosedTowerGeneratedByMatrixFamily T f)
    (hP : Φ.MapsGeneratorsToChain₃ a T f τ) (hQ : Φ.IsDecompositionLift₂ T τ q) (i : ℕ) : (Φ.z 0).G.IsContinuousHomOnOpenSubgroup fun σ => (Φ.M i).ab (q σ) := by
  obtain ⟨-, -, hW, -⟩ := hqw X A hG Φ a T f τ hT hP
  obtain ⟨W, -, -, -, -, hg⟩ := hW q hQ i
  exact hg _ (Φ.M i).ab fun r => isHom_ab_apply₃ _ r

theorem eta_coord_projection (hI : In p) {g h : ℕ} (G : GaussField₂ p g) (P : G.De → Fin h → ℤ_[p]) (hP : G.IsContinuousHomOnOpenSubgroup P) (r : Fin h)
    (b : Fin g) : G.hy (fun δ => ![P δ r]) 0 b = G.hy P r b := by
  let π : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin 1 → ℤ_[p]) := LinearMap.pi fun _ => LinearMap.proj r
  have e : (fun δ => ![P δ r]) = fun δ => π (P δ) := by
    funext δ k
    rw [Fin.fin_one_eq_zero k]
    rfl
  rw [e, (((hI.hy g h G).2.1 P hP).2.2.2.1 1 π).2 0 b]
  rw [Finset.sum_eq_single r]
  · simp [π]
  · intro i' _ hi'
    simp [π, Ne.symm hi']
  · intro h'; exact absurd (Finset.mem_univ r) h'

theorem basePairing_eq_mul_of_at {X : Ctx p} {A : Arith X.toBase} (hb0 : AncestorLimitsBaseLevel p) (Φ : Fam A) (a : Φ.J 0) (u : Φ.I 0)
    (y : Φ.J 0 → Φ.C 0) (hat : Φ.PointTendsTo₃ 0 u y) (h1 : y a = 1) (j b : Φ.J 0) :
    Φ.LevelZeroEtaCoordinate u j b = Φ.LevelZeroEtaCoordinate u a b * y j := by
  obtain ⟨hA, -, -, -, -, -, h0⟩ := hb0 X A Φ
  have ht := ((hA 0 u).2.2.1 a y hat h1).2.1 j b
  have e : (fun t => Φ.Y 0 u t j b) = fun _ => Φ.LevelZeroEtaCoordinate u j b := funext fun t => (h0 u).2.1 t j b
  rw [e] at ht
  exact tendsto_const_nhds_iff.1 ht

theorem apply_eq_zero_of_mem_span_weight_zero {X : Ctx p} {V : Subgroup X.F} {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω]
    (𝒴 : ContinuousPadicComplexHoms p V →ₗ[ℂ_[p]] Ω) (h0 : ∀ φ : ContinuousPadicComplexHoms p V, (φ : V → ℂ_[p]) ∈ HomsOfWeight₂ p X.ρ V 0 → 𝒴 φ = 0)
    (ψ : ContinuousPadicComplexHoms p V) (hψ : (ψ : V → ℂ_[p]) ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ V 0)) : 𝒴 ψ = 0 := by
  have key : ∀ g ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ V 0), ∃ hh : g ∈ ContinuousPadicComplexHoms p V, 𝒴 ⟨g, hh⟩ = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨H, h1, h2, he⟩ := hg
      exact ⟨he.1, h0 ⟨g, he.1⟩ ⟨H, h1, h2, he⟩⟩
    | zero => exact ⟨(ContinuousPadicComplexHoms p V).zero_mem, 𝒴.map_zero⟩
    | add g1 g2 _ _ ih1 ih2 =>
      obtain ⟨k1, e1⟩ := ih1
      obtain ⟨k2, e2⟩ := ih2
      refine ⟨(ContinuousPadicComplexHoms p V).add_mem k1 k2, ?_⟩
      have : (⟨g1 + g2, (ContinuousPadicComplexHoms p V).add_mem k1 k2⟩ : ContinuousPadicComplexHoms p V) = ⟨g1, k1⟩ + ⟨g2, k2⟩ := rfl
      rw [this, map_add, e1, e2, add_zero]
    | smul c g _ ih =>
      obtain ⟨k, e⟩ := ih
      refine ⟨(ContinuousPadicComplexHoms p V).smul_mem c k, ?_⟩
      have : (⟨c • g, (ContinuousPadicComplexHoms p V).smul_mem c k⟩ : ContinuousPadicComplexHoms p V) = c • ⟨g, k⟩ := rfl
      rw [this, map_smul, e, smul_zero]
  obtain ⟨hh, e⟩ := key _ hψ
  exact e

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

def ppι (i : ℕ) : ∀ n, Φ.J i → Φ.J (i + n)
  | 0 => id
  | n + 1 => fun j => (Φ.s (i + n)).ι (ppι i n j)

def ppπ (i : ℕ) : ∀ n, (Φ.M (i + n)).B →ₗ[ℤ_[p]] (Φ.M i).B
  | 0 => LinearMap.id
  | n + 1 => (ppπ i n).comp (Φ.s (i + n)).π

def ppφ (i : ℕ) : ∀ n, Φ.C i →+* Φ.C (i + n)
  | 0 => RingHom.id _
  | n + 1 => (Φ.s (i + n)).φ.comp (ppφ i n)

def ppA (i : ℕ) : ∀ n, Φ.I (i + n) → Φ.I i
  | 0 => id
  | n + 1 => fun x => ppA i n (Φ.par (i + n) x)

variable {Φ}

theorem form_iteratedIota_eq (i : ℕ) : ∀ n j a, form ((Φ.z (i + n)).c (ppι Φ i n j)) a = form ((Φ.z i).c j) (ppπ Φ i n a)
  | 0, _, _ => rfl
  | n + 1, j, a => by
    change form ((Φ.z (i + n + 1)).c ((Φ.s (i + n)).ι (ppι Φ i n j))) a = _
    rw [(Φ.s (i + n)).hc, form_iteratedIota_eq i n j]
    rfl

theorem ab_eq_iteratedPi_ab (i : ℕ) : ∀ n, ∀ v ∈ Φ.V (i + n), (Φ.M i).ab v = ppπ Φ i n ((Φ.M (i + n)).ab v)
  | 0, _, _ => rfl
  | n + 1, v, hv => by
    have hv' : v ∈ Φ.V (i + n) := (((Φ.s (i + n)).hV v).1 hv).1
    rw [ab_eq_iteratedPi_ab i n v hv', (Φ.s (i + n)).hπ v hv]
    rfl

theorem norm_iteratedPhi (i : ℕ) : ∀ n a, ‖ppφ Φ i n a‖ = ‖a‖
  | 0, _ => rfl
  | n + 1, a => by
    change ‖(Φ.s (i + n)).φ (ppφ Φ i n a)‖ = _
    rw [(Φ.s (i + n)).φ_norm, norm_iteratedPhi i n a]

theorem iteratedPhi_baseFieldEmbedding (i : ℕ) : ∀ n a, ppφ Φ i n (Φ.φ0 i a) = Φ.φ0 (i + n) a
  | 0, _ => rfl
  | n + 1, a => by
    change (Φ.s (i + n)).φ (ppφ Φ i n (Φ.φ0 i a)) = (Φ.s (i + n)).φ (Φ.φ0 (i + n) a)
    rw [iteratedPhi_baseFieldEmbedding i n a]

theorem baseFieldEmbedding_io : ∀ l c, Φ.φ0 l ((Φ.z 0).G.io c) = (Φ.z l).G.io c
  | 0, _ => rfl
  | l + 1, c => by
    change (Φ.s l).φ (Φ.φ0 l ((Φ.z 0).G.io c)) = _
    rw [baseFieldEmbedding_io l c, (Φ.s l).mapCompEmbedding]

theorem norm_baseFieldEmbedding : ∀ l a, ‖Φ.φ0 l a‖ = ‖a‖
  | 0, _ => rfl
  | l + 1, a => by
    change ‖(Φ.s l).φ (Φ.φ0 l a)‖ = _
    rw [(Φ.s l).φ_norm, norm_baseFieldEmbedding l a]

theorem pp_ancestorZero_A (i : ℕ) : ∀ n (x : Φ.I (i + n)), Φ.ancestorZero (i + n) x = Φ.ancestorZero i (ppA Φ i n x)
  | 0, _ => rfl
  | n + 1, x => by
    change Φ.ancestorZero (i + n) (Φ.par (i + n) x) = _
    rw [pp_ancestorZero_A i n]
    rfl

theorem chain_apply_iteratedIota {a : Φ.J 0} {y : ∀ l, Φ.J l → Φ.C 0} (hy : Φ.Chain a y) (i : ℕ) :
    ∀ n j, y (i + n) (ppι Φ i n j) = y i j
  | 0, _ => rfl
  | n + 1, j => by
    change y (i + n + 1) ((Φ.s (i + n)).ι (ppι Φ i n j)) = _
    rw [(hy (i + n)).2, chain_apply_iteratedIota hy i n j]

theorem at_iteratedAncestor (hb0 : AncestorLimitsBaseLevel p) (i : ℕ) : ∀ n (x : Φ.I (i + n)) (y : Φ.J (i + n) → Φ.C 0),
    Φ.PointTendsTo₃ (i + n) x y → Φ.PointTendsTo₃ i (ppA Φ i n x) fun j => y (ppι Φ i n j)
  | 0, _, _, h => h
  | n + 1, x, y, h => by
    obtain ⟨-, -, hS, -⟩ := hb0 X A Φ
    exact at_iteratedAncestor hb0 i n (Φ.par (i + n) x) _ ((hS (i + n) x).2.1 y h)

theorem tendsto_sub_iteratedPhi_ancestor_zero (hb0 : AncestorLimitsBaseLevel p) (i : ℕ) : ∀ n (x : Φ.I (i + n)) j b,
    Tendsto (fun t => Φ.Y (i + n) x t (ppι Φ i n j) b - ppφ Φ i n (Φ.Y i (ppA Φ i n x) t j b)) NonprincipalUltrafilter (𝓝 0)
  | 0, x, j, b => by simp [ppι, ppφ, ppA]
  | n + 1, x, j, b => by
    obtain ⟨-, -, hS, -⟩ := hb0 X A Φ
    have h1 := (hS (i + n) x).1 (ppι Φ i n j) b
    have h2 := tendsto_sub_iteratedPhi_ancestor_zero hb0 i n (Φ.par (i + n) x) j b
    rw [tendsto_zero_iff_norm_tendsto_zero] at h2
    have h2' : Tendsto (fun t => (Φ.s (i + n)).φ (Φ.Y (i + n) (Φ.par (i + n) x) t (ppι Φ i n j) b -
        ppφ Φ i n (Φ.Y i (ppA Φ i n (Φ.par (i + n) x)) t j b))) NonprincipalUltrafilter (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [(Φ.s (i + n)).φ_norm] using h2
    have := h1.add h2'
    rw [add_zero] at this
    refine this.congr fun t => ?_
    simp only [map_sub]
    change _ = Φ.Y (i + n + 1) x t ((Φ.s (i + n)).ι (ppι Φ i n j)) b -
      (Φ.s (i + n)).φ (ppφ Φ i n (Φ.Y i (ppA Φ i n (Φ.par (i + n) x)) t j b))
    ring

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Classical in
theorem towerPersistence_of_etaFormsAtEveryLevel (hI : In p) (hdec : WeightZeroOneDecomposition p) (hb0 : AncestorLimitsBaseLevel p) (hqw : TowerStabiliserGroup p) (hx1 : WeightZeroFormsKillEta₃ p)
    (hc : EtaFormsAtEveryLevel₂ p) : TowerPersistence p := by
  intro X A hG
  refine ⟨ppK p, fun Φ hB a T f τ q hT hP hQ => ?_⟩
  obtain ⟨m1, hm1⟩ := hc X A hG Φ hB a T f τ q hT hP hQ
  have hch := hP.2.2
  obtain ⟨hA, -, -, -, hreps, -, -⟩ := hb0 X A Φ
  have hw : ∀ (i : ℕ) (c : Fin (Φ.M i).h → ℂ_[p]), (Φ.M i).ClosedFormHasWeight 0 c → ∀ b,
      (Φ.z 0).G.frm c (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) = 0 := by
    intro i c hc b
    have hg := gHom_ab_comp_of_point hqw hG Φ a T f τ q hT hP hQ i
    have h := hx1 X A hG Φ a T f τ q hT hP hQ i c (fun r v => (Φ.M i).ab v r) (fun r => isHom_ab_apply₃ _ r)
      (Submodule.subset_span (by
        have hc' : (fun v : (Φ.M i).V => form c ((Φ.M i).ab v)) ∈ HomsOfWeight₂ p X.ρ (Φ.M i).V 0 := hc
        convert hc' using 2 with v
        simp only [form]
        exact Finset.sum_congr rfl fun r _ => mul_comm _ _)) b
    rw [← h]
    simp only [GF.frm]
    exact Finset.sum_congr rfl fun r _ =>
      congrArg ((Φ.z 0).G.io (c r) * ·) (eta_coord_projection hI (Φ.z 0).G (fun σ => (Φ.M i).ab (q σ)) hg r b).symm
  refine ⟨⟨m1, fun m hm x hx => ?_⟩, ?_⟩
  · have hy1 : τ (f m (Φ.ι0 m a)) = 1 := (hch m).1.1
    have e0 : (fun j => τ (f m (Φ.ι0 m j))) = fun j => τ (f 0 j) :=
      funext (chain_apply_baseEmbedding Φ a (fun l j => τ (f l j)) hch m)
    have hat0 : Φ.PointTendsTo₃ 0 (Φ.ancestorZero m x) (fun j => τ (f 0 j)) :=
      (congrArg (Φ.PointTendsTo₃ 0 (Φ.ancestorZero m x)) e0).mp ((hA m x).2.2.1 a _ hx hy1).2.2.2
    have hE := basePairing_eq_mul_of_at hb0 Φ a (Φ.ancestorZero m x) _ hat0 (hch 0).1.1
    funext i b
    obtain ⟨L, hL⟩ := (hdec.1 X (Φ.M 0) (Φ.z 0) (Φ.full 0)).2.2
    have hcl : (Φ.z 0).Cl (Φ.x0 (Φ.ancestorZero m x)) :=
      hreps.1 _ (Finset.mem_image_of_mem Φ.x0 (Finset.mem_univ _))
    obtain ⟨-, -, -, -, -, -, -, -, hx2⟩ := hI.cl X (Φ.M 0) (Φ.z 0)
    have h1 := hL _ (Φ.z 0).G (fun i => (Φ.z 0).eta (Φ.x0 (Φ.ancestorZero m x)) i b)
      (fun c hc => (hx2 _ hcl).2.2.1 c hc b) i
    have hneg : ∀ (c : Fin (Φ.M 0).h → ℂ_[p]), (Φ.z 0).G.frm c
        (fun i => - (Φ.z 0).G.hy (fun δ => (Φ.M 0).ab (q δ)) i b) =
        - (Φ.z 0).G.frm c (fun i => (Φ.z 0).G.hy (fun δ => (Φ.M 0).ab (q δ)) i b) := fun c => by
      simp only [GF.frm, mul_neg, Finset.sum_neg_distrib]
    have h2 := hL _ (Φ.z 0).G (fun i => - (Φ.z 0).G.hy (fun δ => (Φ.M 0).ab (q δ)) i b)
      (fun c hc => by rw [hneg, hw 0 c hc b, neg_zero]) i
    show _ = - (Φ.z 0).G.hy (fun δ => (Φ.M 0).ab (q δ)) i b
    rw [h1, h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hneg, hm1 m hm x hx 0 j b, neg_mul, neg_neg, ← hE j b]
    rfl
  · obtain ⟨h1, x', -, hx'⟩ := (hch m1).1
    have hE := ((hA m1 x').2.2.1 a _ hx' h1).1
    refine ⟨Φ.ancestorZero m1 x', hE, fun i => ⟨fun j b => hm1 m1 le_rfl x' hx' i j b, ?_⟩⟩
    intro 𝒴 hEv l φ hl hφ b
    obtain ⟨la, hla⟩ := (hdec.1 X (Φ.M i) (Φ.z i) (Φ.full i)).1 (φ : Φ.V i → ℂ_[p]) φ.2
    let φj : Fin ((Φ.M i).d + 1) → ContinuousPadicComplexHoms p (Φ.V i) := fun j =>
      ⟨fun v => form ((Φ.z i).c j) ((Φ.M i).ab v), by
        obtain ⟨H, -, -, he⟩ := (Φ.z i).c_wt j
        exact he.1⟩
    have hY : 𝒴 φ = ∑ j, la j • τ (f i j) := by
      have hk := apply_eq_zero_of_mem_span_weight_zero 𝒴 hEv.1 (φ - ∑ j, la j • φj j) (by
        convert hla using 1
        funext v
        simp [φj])
      rw [map_sub, map_sum, sub_eq_zero] at hk
      rw [hk]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hEv.2 j (φj j) fun v => rfl]
    have hg := gHom_ab_comp_of_point hqw hG Φ a T f τ q hT hP hQ i
    have hx := hx1 X A hG Φ a T f τ q hT hP hQ i (ι := Option (Fin ((Φ.M i).d + 1) × Fin (Φ.M i).h))
      (fun o => o.elim 1 fun jr => -(la jr.1 * (Φ.z i).c jr.1 jr.2))
      (fun o => o.elim l fun jr v => (Φ.M i).ab v jr.2)
      (fun o => by
        cases o with
        | none => exact hl
        | some jr => exact isHom_ab_apply₃ _ jr.2)
      (by
        convert hla using 1
        funext v
        simp only [Fintype.sum_option, Option.elim, Fintype.sum_prod_type, one_mul, form, hφ,
          Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
        congr 1
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring) b
    simp only [Fintype.sum_option, Option.elim, Fintype.sum_prod_type, map_one, one_mul] at hx
    have e1 : (Φ.z 0).G.hy (fun δ => ![l (q δ)]) 0 b = ∑ j, (Φ.z 0).G.io (la j) *
        (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) := by
      rw [eq_neg_of_add_eq_zero_left hx]
      simp only [GF.frm, map_neg, map_mul, neg_mul, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      rw [eta_coord_projection hI (Φ.z 0).G (fun σ => (Φ.M i).ab (q σ)) hg r b]
      ring
    rw [e1, hY, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hm1 m1 le_rfl x' hx' i j b, Algebra.smul_def]
    show _ = _ * ((Φ.z 0).G.io (la j) * _)
    ring

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase} {Φ : Fam A}

theorem coeff_iteratedIota_eq_sum (i n : ℕ) (j : Φ.J i) (r : Fin (Φ.M (i + n)).h) :
    (Φ.z (i + n)).c (ppι Φ i n j) r = ∑ r', GaussFieldAbelConverse.zc p (ppπ Φ i n (Pi.single r 1) r') * (Φ.z i).c j r' := by
  rw [← form_pi_single_one₃ ((Φ.z (i + n)).c (ppι Φ i n j)) r, form_iteratedIota_eq]
  rfl

theorem norm_coeff_iteratedIota_le_sum (i n : ℕ) (j : Φ.J i) (r : Fin (Φ.M (i + n)).h) :
    ‖(Φ.z (i + n)).c (ppι Φ i n j) r‖ ≤ ∑ r', ‖(Φ.z i).c j r'‖ := by
  rw [coeff_iteratedIota_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r' _ => ?_)
  rw [norm_mul, AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂]
  exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)

theorem form_eta_level_add_eq_baseFieldEmbedding (hI : In p) (hqw : TowerStabiliserGroup p) (hG : G0 X) (a : Φ.J 0) (T : Pre0 A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) (hT : Φ.IsClosedTowerGeneratedByMatrixFamily T f)
    (hP : Φ.MapsGeneratorsToChain₃ a T f τ) (hQ : Φ.IsDecompositionLift₂ T τ q) (i k : ℕ) (j : Φ.J i) (b : Φ.J 0) :
    (Φ.z (i + k)).G.frm ((Φ.z (i + k)).c (ppι Φ i k j))
      (fun r => Φ.φ0 (i + k) ((Φ.z 0).G.hy (fun δ => (Φ.M (i + k)).ab (q δ)) r b)) =
    Φ.φ0 (i + k) ((Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b)) := by
  have hg := gHom_ab_comp_of_point hqw hG Φ a T f τ q hT hP hQ (i + k)
  have hlin := ((hI.hy _ _ (Φ.z 0).G).2.1 _ hg).2.2.2.1 _ (ppπ Φ i k)
  obtain ⟨-, -, hW, -⟩ := hqw X A hG Φ a T f τ hT hP
  obtain ⟨W, hW1, ⟨S, hS, hS'⟩, -⟩ := hW q hQ (i + k)
  have hgerm := ((hI.hy _ _ (Φ.z 0).G).2.1 _ hlin.1).2.1 (fun δ => (Φ.M i).ab (q δ))
    ⟨S, hS, fun σ hσ => ab_eq_iteratedPi_ab i k _ ((hW1 σ).1 (hS' σ hσ)).2⟩
  rw [hgerm.2]
  simp only [GF.frm, map_sum, map_mul, baseFieldEmbedding_io, hlin.2, Finset.mul_sum, GF.zp, RingHom.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coeff_iteratedIota_eq_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [map_mul]
  ring

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase} {Φ : Fam A}

theorem ancestor_of_ancestor_parent₂ {m l : ℕ} {x : Φ.I (m + 1)} {x' : Φ.I l} (h : Φ.IsAncestor₃ (Φ.par m x) l x') : Φ.IsAncestor₃ x l x' := by
  induction h with
  | refl => exact Fam.IsAncestor₃.step m x Fam.IsAncestor₃.refl
  | step l x' _ ih => exact Fam.IsAncestor₃.step l x' ih

theorem ancestor_iteratedAncestor (l : ℕ) : ∀ n (x : Φ.I (l + n)), Φ.IsAncestor₃ x l (ppA Φ l n x)
  | 0, _ => Fam.IsAncestor₃.refl
  | n + 1, x => ancestor_of_ancestor_parent₂ (m := l + n) (x := x) (ancestor_iteratedAncestor l n _)

theorem exists_ancestor_succ_parent_eq₂ {m l : ℕ} {x : Φ.I m} {x' : Φ.I l} (h : Φ.IsAncestor₃ x l x') (hl : l < m) :
    ∃ x'', Φ.IsAncestor₃ x (l + 1) x'' ∧ Φ.par l x'' = x' := by
  cases h with
  | refl => exact absurd hl (lt_irrefl _)
  | step _ x'' h => exact ⟨x'', h, rfl⟩

theorem ancestor_map_of_comm_parent {i m l : ℕ} {T : ∀ l, Φ.I l → Φ.I l}
    (hT : ∀ l, i ≤ l → ∀ x', Φ.par l (T (l + 1) x') = T l (Φ.par l x')) {x : Φ.I m} {x' : Φ.I l}
    (h : Φ.IsAncestor₃ x l x') : i ≤ l → Φ.IsAncestor₃ (T m x) l (T l x') := by
  induction h with
  | refl => exact fun _ => Fam.IsAncestor₃.refl
  | step l x' _ ih =>
    intro hl
    rw [← hT l hl]
    exact Fam.IsAncestor₃.step l _ (ih (by omega))

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def AncestorEtaNearNegEta : Prop := ∀ (X : Ctx p) (A : Arith X.toBase), G0 X → ∀ Φ : Fam A, Φ.Big (ppK p) →
    ∀ (a : Φ.J 0) (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F),
    Φ.IsClosedTowerGeneratedByMatrixFamily T f → Φ.MapsGeneratorsToChain₃ a T f τ → Φ.IsDecompositionLift₂ T τ q → ∀ l, ∃ m1, ∀ n, m1 ≤ l + n → ∀ x : Φ.I (l + n),
      Φ.PointTendsTo₃ (l + n) x (fun j => τ (f (l + n) j)) → ∀ᶠ t in NonprincipalUltrafilter, ∀ r b,
        ‖Φ.et l (ppA Φ l n x) t r b + Φ.φ0 l ((Φ.z 0).G.hy (fun δ => (Φ.M l).ab (q δ)) r b)‖ ≤
          (p : ℝ) ^ (-(l : ℝ))

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
end
