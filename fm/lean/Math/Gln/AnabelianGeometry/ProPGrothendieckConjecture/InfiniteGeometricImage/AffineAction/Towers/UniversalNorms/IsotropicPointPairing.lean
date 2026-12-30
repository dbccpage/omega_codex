import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.UniversalNorms.Part02
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.U (FrattiniTowerStep FrattiniTowerIntersection)
theorem universal_norm_eq_pairing_isotropic {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {X : Subgroup Y.Q → Subgroup Y.Q} {O U : Subgroup Y.Q} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} (T : SO.U.IsSubgroupTower X) (PI : IsDualityPairingFamily I) (o : IsOpen (O : Set Y.Q))
    (le : U ≤ O) (oU : IsOpen (U : Set Y.Q)) (hU : FrattiniTowerIntersection X O ≤ U) {g : Y.Q → ℤ_[p]} (nm : C.IsUniversalNormForm (FrattiniTowerIntersection X O) U g) :
    ∃ y ∈ FrattiniTowerIntersection X O, I U y = g ∧ ∀ O' ≤ O, IsOpen (O' : Set Y.Q) → FrattiniTowerIntersection X O ≤ O' → ∀ h ∈ FrattiniTowerIntersection X O, I O' y h = 0 := by
  obtain ⟨a, -, -⟩ := SO.U.t0_of p Y X O T o
  have an := antitone_nat_of_succ_le fun i => (a i).2.2.1
  have lH i : FrattiniTowerIntersection X O ≤ FrattiniTowerStep X O i := iInf_le _ i
  have cl i := (FrattiniTowerStep X O i).isClosed_of_isOpen (a i).1
  have nH (v) (m : v ∈ O) (h) (b : h ∈ FrattiniTowerIntersection X O) : v⁻¹ * h * v ∈ FrattiniTowerIntersection X O := Subgroup.mem_iInf.2 fun i => ((a i).2.2.2 (MulAut.conj v⁻¹) (hasMultiplier_conj_one _).1 (T.2 _ ⟨_, rfl⟩) (le_antisymm (by
    rintro _ ⟨y, u, rfl⟩; exact mul_mem (mul_mem (inv_mem m) u) (inv_mem (inv_mem m))) fun y u => ⟨_, mul_mem (mul_mem m u) (inv_mem m), by simp [mul_assoc]⟩)).le ⟨h, lH i b, by simp⟩
  have ex (W : Subgroup Y.Q) (w : IsOpen (W : Set Y.Q)) (l : FrattiniTowerIntersection X O ≤ W) : ∃ i, FrattiniTowerStep X O i ≤ W := CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun i => (FrattiniTowerStep X O i : Set Y.Q)) an.directed_ge cl fun y m =>
    w.mem_nhds (l (Subgroup.mem_iInf.2 (Set.mem_iInter.1 m)))
  have dn (W : Subgroup Y.Q) (l : W ≤ O) (w : IsOpen (W : Set Y.Q)) (i) (b : FrattiniTowerStep X O i ≤ W) (y) (m : y ∈ FrattiniTowerStep X O i) (z : ∀ h ∈ FrattiniTowerIntersection X O, I (FrattiniTowerStep X O i) h y = 0) (h) (c : h ∈ FrattiniTowerIntersection X O) : I W y h = 0 :=
    (((PI W w).2.2.2.1 _ b (a i).1 y m).2.2 h fun v u => lH i (nH v (l u) h c)).trans (finsum_eq_zero_of_forall_eq_zero fun q => by rw [(PI _ (a i).1).2.1, z _ (nH _ (l q.out.2) h c), neg_zero])
  have ho {W : Subgroup Y.Q} (w : IsOpen (W : Set Y.Q)) {y} (m : y ∈ W) : IsZeroExtendedHom W (I W y) := ((PI W w).1 _).2 ⟨y, m, rfl⟩
  obtain ⟨k, lk⟩ := ex U oU hU
  have lU n : FrattiniTowerStep X O (k + n) ≤ U := (an (Nat.le_add_right k n)).trans lk
  let S (n) := (FrattiniTowerStep X O (k + n) : Set Y.Q) ∩ ((⋂ z ∈ U, {y | I U z y = -g z}) ∩ ⋂ h ∈ FrattiniTowerIntersection X O, {y | I (FrattiniTowerStep X O (k + n)) h y = 0})
  have cS n : IsClosed (S n) := (cl _).inter ((isClosed_biInter fun z m => isClosed_eq (ho oU m).1 continuous_const).inter (isClosed_biInter fun z m => isClosed_eq (ho (a _).1 (lH _ m)).1 continuous_const))
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S (fun n y m => ⟨(a _).2.2.1 m.1, m.2.1, Set.mem_iInter₂.2 fun h c => ((PI _ (a _).1).2.1 h y).trans
    (neg_eq_zero.2 (dn _ ((lU n).trans le) (a _).1 _ (a _).2.2.1 y m.1 (Set.mem_iInter₂.1 m.2.2 :) h c))⟩) (fun n => by
      obtain ⟨l, c, z⟩ := nm _ (lU n) (a _).1 (lH _)
      obtain ⟨y, m, rfl⟩ := ((PI _ (a _).1).1 l).1 c.2.1
      refine ⟨y, m, Set.mem_iInter₂.2 fun x u => ((PI U oU).2.1 x y).trans (congrArg _ ?_), Set.mem_iInter₂.2 fun h b => ((PI _ (a _).1).2.1 h y).trans (neg_eq_zero.2 (z h b))⟩
      obtain ⟨W, cW, lW⟩ := exists_Cr_subset_of_isOpen Y (a (k + n)).1 (one_mem _)
      have := normal_of_Cr cW
      have := W.quotient_finite_of_isOpen cW.1
      have e : ∀ v ∈ U, v⁻¹ * x ^ W.index * v ∈ FrattiniTowerStep X O (k + n) := fun v _ => lW (‹W.Normal›.conj_mem' _ (W.pow_index_mem x) v)
      exact nsmul_right_injective W.index_ne_zero_of_finite ((SO.U.u_n (ho oU (lU n m)) u _).symm.trans (((((PI U oU).2.2.2.1 _ (lU n) (a _).1 y m).2.2 _ e).trans (c.2.2 _ e).symm).trans (SO.U.u_n c.1 u _)))) (cS 0).isCompact cS
  rw [Set.mem_iInter] at hy
  refine ⟨y, Subgroup.mem_iInf.2 fun i => an (Nat.le_add_left i k) (hy i).1, funext fun z => (em (z ∈ U)).elim (fun m => ((PI U oU).2.1 y z).trans (neg_eq_iff_eq_neg.2 (Set.mem_iInter₂.1 (hy 0).2.1 z m)))
    fun m => ((ho oU (lU 0 (hy 0).1)).2.1 z m).trans ((nm U le_rfl oU hU).choose_spec.1.1.2.1 z m).symm, fun W l w b => ?_⟩
  obtain ⟨i, c⟩ := ex W w b
  exact dn W l w _ ((an (Nat.le_add_left i k)).trans c) y (hy i).1 (Set.mem_iInter₂.1 (hy i).2.2 :)
end ProPGrothendieck.SO.A.B
