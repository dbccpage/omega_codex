import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.SecondKindRelation.EigenvectorWeight
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.SecondKindRelation.HomomorphismLift

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Filter Topology Multiplicative ProPGrothendieck.SO.C ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (PreservesSubgroupFamily PowerHasSingleRoot FrattiniTowerStep FrattiniTowerIntersection Kb)
open ProPGrothendieck.SO.F (HasGeneralizedWeight lm)
open Subgroup (zpowers)
open MulAut (conj)
open ProPGrothendieck.VirtuallySolubleAction (AdK IsPolynomialAlongLayer)
open ProPGrothendieck.SO.U (t0_op t0_le frattiniTowerStep_succ_le)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q}
theorem conj_mem_towerTop_of_twoFormsKillEachFloor (dp : TwoFormsKillEachFloor X O) {y z : Y.Q} (hy : y ∈ O) (hz : z ∈ FrattiniTowerIntersection X O) : y * z * y⁻¹ ∈ FrattiniTowerIntersection X O :=
  Subgroup.mem_iInf.2 fun i => (dp.2.1.2.2.2.1 i).1.conj_mem (⟨z, iInf_le (FrattiniTowerStep X O) 0 hz⟩ : O) (iInf_le (FrattiniTowerStep X O) i hz) ⟨y, hy⟩
theorem j2_cof (dp : TwoFormsKillEachFloor X O) {W : Set Y.Q} (w : IsOpen W) (h : ↑(FrattiniTowerIntersection X O) ⊆ W) : ∃ i, ↑(FrattiniTowerStep X O i) ⊆ W :=
  CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun i => (FrattiniTowerStep X O i : Set Y.Q)) (antitone_nat_of_succ_le fun i => frattiniTowerStep_succ_le i).directed_ge
    (fun i => Subgroup.isClosed_of_isOpen _ (t0_op dp.1 i)) fun _ z => w.mem_nhds (h (Subgroup.mem_iInf.2 (Set.mem_iInter.1 z)))
variable {σ : MulAut O} {k : ℕ} {Γ : FloorPairingModule p O (RelativeTowerStep X O) σ k} {π : Y.Q → Γ.M} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]}
theorem floor_form_eq_zero_of_proj_eq_zero (dp : TwoFormsKillEachFloor X O) (nn : NoUniversalNorm X O) (pa : IsDualityPairingFamily I) (m : ∀ y ∈ FrattiniTowerIntersection X O, ∀ z ∈ FrattiniTowerIntersection X O, ∀ i, Γ.I i (π y) (π z) = I (FrattiniTowerStep X O i) y z) {z : Y.Q} (w : z ∈ FrattiniTowerIntersection X O) (z0 : π z = 0) (i : ℕ)
    {l : Y.Q → ℤ_[p]} (hl : IsZeroExtendedHom (FrattiniTowerStep X O i) l) : l z = 0 := by
  have oV := t0_op (X := X) dp.1
  have lH : ∀ i, FrattiniTowerIntersection X O ≤ FrattiniTowerStep X O i := fun i => iInf_le _ i
  obtain ⟨y, -, rfl⟩ := ((pa _ (oV i)).1 l).1 hl
  rw [(pa _ (oV i)).2.1, nn _ (t0_le i) (oV i) (lH i) (I _ z) fun W le ow h => ⟨_, (pa _ (oV i)).2.2.2.1 W le ow z (h w), fun r x => ?_⟩]
  · exact neg_zero
  obtain ⟨j, f⟩ := j2_cof dp ow h
  have g : ∀ v ∈ W, v⁻¹ * r * v ∈ FrattiniTowerIntersection X O := fun v t => by simpa using conj_mem_towerTop_of_twoFormsKillEachFloor dp (inv_mem (t0_le i (le t))) x
  refine (((pa _ ow).2.2.2.1 _ f (oV j) z (lH j w)).2.2 r fun v t => lH j (g v t)).trans (finsum_eq_zero_of_forall_eq_zero fun v => ?_)
  rw [← m z w _ (g _ v.out.2) j, z0, map_zero]
  rfl
theorem j2_K (dp : TwoFormsKillEachFloor X O) (nn : NoUniversalNorm X O) (pa : IsDualityPairingFamily I) (m : ∀ y ∈ FrattiniTowerIntersection X O, ∀ z ∈ FrattiniTowerIntersection X O, ∀ i, Γ.I i (π y) (π z) = I (FrattiniTowerStep X O i) y z) (hπ : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (FrattiniTowerIntersection X O) π) (sπ : π '' FrattiniTowerIntersection X O = Set.univ)
    {l : Y.Q → ℤ_[p]} (hl : IsZeroExtendedHom O l) : ∃ K : Γ.M →ₗ[ℤ_[p]] ℤ_[p], ∀ z ∈ FrattiniTowerIntersection X O, K (π z) = l z := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen dp.1).isCompact
  have lH : ∀ i, FrattiniTowerIntersection X O ≤ FrattiniTowerStep X O i := fun i => iInf_le _ i
  let N := (FrattiniTowerIntersection X O).subgroupOf O
  have cN : IsClosed (N : Set O) := IsClosed.preimage continuous_subtype_val (by rw [Subgroup.coe_iInf]; exact isClosed_iInter fun i => Subgroup.isClosed_of_isOpen _ (t0_op dp.1 i) : IsClosed (FrattiniTowerIntersection X O : Set Y.Q))
  have hπ' : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn N fun z : O => π z := ⟨hπ.1.comp continuous_subtype_val.continuousOn fun _ => id, fun y a z b => hπ.2 _ a _ b⟩
  have sπ' : ∀ w, ∃ z ∈ N, π z = w := fun w => let ⟨z, a, b⟩ := sπ.ge (Set.mem_univ w); ⟨⟨z, lH 0 a⟩, a, b⟩
  have sc : ∀ a : ℤ_[p], Continuous fun r : ℤ_[p] => r • a := fun a => by fun_prop
  obtain ⟨f, -, fe⟩ := exists_continuous_linear_factor sc cN hπ' sπ' (β := fun y => l y) ⟨(hl.1.comp continuous_subtype_val).continuousOn, fun y _ z _ => hl.2.2 _ y.2 _ z.2⟩ fun y a b => floor_form_eq_zero_of_proj_eq_zero dp nn pa m a b 0 hl
  exact ⟨f, fun z hz => fe ⟨z, lH 0 hz⟩ hz⟩
theorem j2_ev {G : Subgroup (MulAut Y.Q)} (H : AdK p G) (o : IsOpen (O : Set Y.Q)) {s : MulAut Y.Q} (ms : s ∈ G) (cs : Continuous s) (pws : ∀ (φ : Y.Q → ℂ_[p]) (m : ℕ), IsPolynomialAlongLayer φ → lg (s ^ m) φ = (m : ℂ_[p]) • lg s φ)
    {q : ℤ_[p]ˣ} {c₀ : ℚ_[p]} (la : MarkedExtensions₂.B.laL p ((q : ℤ_[p]) : ℚ_[p]) c₀) {a₀ : ℕ} (a1 : a₀ ≠ 0) (hq : Γ.q = q ^ a₀) (ks : IsOpenInvariant (s ^ a₀) O) (sH : ∀ z ∈ FrattiniTowerIntersection X O, (s ^ a₀) z ∈ FrattiniTowerIntersection X O)
    (hS : ∀ z ∈ FrattiniTowerIntersection X O, Γ.S (π z) = π ((s ^ a₀) z)) (hρ : ∀ y : O, ∀ z ∈ FrattiniTowerIntersection X O, Γ.ρ y (π z) = π (y * z * y⁻¹)) (hK : ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom O l → ∃ K : Γ.M →ₗ[ℤ_[p]] ℤ_[p], ∀ z ∈ FrattiniTowerIntersection X O, K (π z) = l z)
    (cj : ∀ y ∈ O, ∀ z ∈ FrattiniTowerIntersection X O, y * z * y⁻¹ ∈ FrattiniTowerIntersection X O) (sπ : π '' FrattiniTowerIntersection X O = Set.univ) {μ : Y.Q} (hμ : μ ∈ FrattiniTowerIntersection X O) (tw : Γ.IsTopWeight (π μ)) {f : Y.Q → ℂ_[p]} (hf : IsZeroExtendedHom O f) :
    lg s f μ = ((k : ℂ_[p]) + 1) * algebraMap ℚ_[p] ℂ_[p] c₀ * f μ := by
  obtain ⟨n, n0, hm⟩ := tw
  obtain ⟨h, x, l, -, b⟩ := exists_surface_generators_dual_basis Y o
  choose K hK using fun i => hK (l i) (b.1 i).1
  have rep : ∀ g : Y.Q → ℂ_[p], IsZeroExtendedHom O g → ∀ z ∈ FrattiniTowerIntersection X O, g z = ∑ i, zC p (K i (π z)) * g (x i) := fun g hg z hz => by
    rw [b.2 g hg z]
    simp only [hK _ z hz, Function.comp_apply]
  have Sn : ∀ (j : ℕ), ∀ z ∈ FrattiniTowerIntersection X O, (Γ.S ^ j) (π z) = π (((s ^ a₀) ^ j) z) ∧ ((s ^ a₀) ^ j) z ∈ FrattiniTowerIntersection X O := fun j => by
    induction j with
    | zero => intro z hz; exact ⟨rfl, hz⟩
    | succ j ih =>
      intro z hz
      obtain ⟨e1, e2⟩ := ih z hz
      rw [pow_succ', Module.End.mul_apply, e1, hS _ e2, pow_succ', MulAut.mul_apply]
      exact ⟨rfl, sH _ e2⟩
  have good : ∀ m' ∈ Submodule.span ℤ_[p] {w | ∃ y, (Γ.S ^ n) w = Γ.q ^ ((k + 1) * n) • Γ.ρ y w}, ∀ g : Y.Q → ℂ_[p], IsZeroExtendedHom O g →
      ∑ i, zC p (K i m') * lg s g (x i) = ((k : ℂ_[p]) + 1) * algebraMap ℚ_[p] ℂ_[p] c₀ * ∑ i, zC p (K i m') * g (x i) := fun m' hm' => by
    induction hm' using Submodule.span_induction with
    | zero => intro g _; simp
    | add _ _ _ _ a b => intro g hg; simp only [map_add, add_mul, Finset.sum_add_distrib, a g hg, b g hg, mul_add]
    | smul r _ _ a => intro g hg; simp only [map_smul, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a g hg]; ring
    | mem w hw =>
      intro g hg
      obtain ⟨y, hy⟩ := hw
      obtain ⟨ω, hω, rfl⟩ := sπ.ge (Set.mem_univ w)
      have e : ∀ g : Y.Q → ℂ_[p], IsZeroExtendedHom O g → g ((s ^ (a₀ * n)) ω) = zC p ((q : ℤ_[p]) ^ (a₀ * ((k + 1) * n))) * g ω := fun g hg => by
        rw [pow_mul, rep g hg _ (Sn n ω hω).2, ← (Sn n ω hω).1, hy, hρ y ω hω, ← congrFun (form_comp_conj hg y.2) ω, Function.comp_apply, MulAut.conj_apply, rep g hg _ (cj _ y.2 _ hω), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Units.smul_def, map_smul, smul_eq_mul, map_mul, hq, ← pow_mul, Units.val_pow_eq_pow_val, mul_assoc]
        rfl
      have w1 := j2_wt H o ms cs pws la (a := a₀ * n) (by rw [pow_mul]; exact ks.pow n) e hg
      rw [← rep _ ((natural_operator_log H ms).ho o hg) ω hω, ← rep g hg ω hω]
      have c1 : ((a₀ * n : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero a1 n0)
      refine mul_left_cancel₀ c1 (w1.trans ?_)
      push_cast
      ring
  rw [rep _ ((natural_operator_log H ms).ho o hf) μ hμ, rep f hf μ hμ]
  exact good _ hm f hf
end ProPGrothendieck.SO.A.B
