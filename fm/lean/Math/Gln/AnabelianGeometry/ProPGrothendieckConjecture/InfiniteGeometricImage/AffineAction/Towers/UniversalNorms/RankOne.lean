import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.UniversalNorms.IsotropicPointPairing
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.U (FrattiniTowerStep FrattiniTowerIntersection)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q}
theorem antitone_Vn : Antitone (FrattiniTowerStep X O) := antitone_nat_of_succ_le fun i => SO.U.frattiniTowerStep_succ_le i
theorem pow_prime_pow_mem_Vn (n i : ℕ) {x : Y.Q} (m : x ∈ FrattiniTowerStep X O n) : x ^ p ^ i ∈ FrattiniTowerStep X O (n + i) := by
  induction i with
  | zero => simpa using m
  | succ i q =>
    rw [← add_assoc, SO.U.t0_s, pow_succ, pow_mul]
    exact SO.U.t0_mem.2 ⟨pow_mem q p, fun f a _ => by rw [SO.U.u_n a q, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]⟩
theorem apply_mem_iff_of_map_eq {k : MulAut Y.Q} {V : Subgroup Y.Q} (e : V.map k.toMonoidHom = V) (w : Y.Q) : k w ∈ V ↔ w ∈ V := ⟨fun q => by
  rw [← e] at q
  obtain ⟨w', a, r⟩ := q
  exact k.injective r ▸ a, fun q => e ▸ Subgroup.mem_map_of_mem _ q⟩
theorem Ke_conj_Vn (T : SO.U.IsSubgroupTower X) (o : IsOpen (O : Set Y.Q)) {v : Y.Q} (m : v ∈ O) (i : ℕ) : IsOpenInvariant (MulAut.conj v) (FrattiniTowerStep X O i) :=
  ⟨SO.U.t0_op o i, apply_mem_iff_of_map_eq (SO.U.t0_mp o (hasMultiplier_conj_one v).1 (T.2 _ ⟨v, rfl⟩) (le_antisymm (by rintro _ ⟨y, hy, rfl⟩; exact mul_mem (mul_mem m hy) (inv_mem m))
    fun y hy => ⟨v⁻¹ * y * v, mul_mem (mul_mem (inv_mem m) hy) m, by simp [mul_assoc]⟩) i)⟩
theorem conj_mem_Hs_iff (T : SO.U.IsSubgroupTower X) (o : IsOpen (O : Set Y.Q)) {v : Y.Q} (m : v ∈ O) (y : Y.Q) : MulAut.conj v y ∈ FrattiniTowerIntersection X O ↔ y ∈ FrattiniTowerIntersection X O := by
  simp only [Subgroup.mem_iInf, (Ke_conj_Vn T o m _).2]
theorem inv_conj_mem_Vn_of_Tw (T : SO.U.IsSubgroupTower X) (o : IsOpen (O : Set Y.Q)) (i : ℕ) {v : Y.Q} (m : v ∈ O) {z : Y.Q} (n : z ∈ FrattiniTowerStep X O i) : v⁻¹ * z * v ∈ FrattiniTowerStep X O i := by
  simpa using ((Ke_conj_Vn T o (inv_mem m) i).2 z).2 n
theorem exists_Vn_le_of_isOpen (o : IsOpen (O : Set Y.Q)) {W : Subgroup Y.Q} (w : IsOpen (W : Set Y.Q)) (l : FrattiniTowerIntersection X O ≤ W) : ∃ i, FrattiniTowerStep X O i ≤ W :=
  CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun i => (FrattiniTowerStep X O i : Set Y.Q)) antitone_Vn.directed_ge (fun i => (FrattiniTowerStep X O i).isClosed_of_isOpen (SO.U.t0_op o i)) fun _ m =>
    w.mem_nhds (l (Subgroup.mem_iInf.2 (Set.mem_iInter.1 m)))
theorem pow_dvd_relIndex_Vn (T : SO.U.IsSubgroupTower X) (dp : TwoFormsKillEachFloor X O) (n i : ℕ) : p ^ (2 * i) ∣ (FrattiniTowerStep X O (n + i)).relIndex (FrattiniTowerStep X O n) := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨l, li, hl⟩ := dp.2.2 (n + i)
    have oi := SO.U.t0_op (X := X) dp.1 (n + i)
    show p ^ (2 * (i + 1)) ∣ (FrattiniTowerStep X O (n + i + 1)).relIndex (FrattiniTowerStep X O n)
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ (SO.U.frattiniTowerStep_succ_le (n + i)) (antitone_Vn (Nat.le_add_right n i)), Nat.mul_succ, pow_add, mul_comm]
    refine mul_dvd_mul ?_ ih
    rw [SO.U.t0_s]
    exact sq_dvd_relIndex_Vn_one oi (fun b hb => (((T.1 _ oi).1 b).1 hb).1) li hl
end
theorem noUniversalNorm_of_forms_proportional {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} (T : SO.U.IsSubgroupTower X) (PI : IsDualityPairingFamily I) (dp : TwoFormsKillEachFloor X O) {K : Subgroup Y.Q → Subgroup Y.Q}
    (hK : ∀ O' ≤ O, IsOpen (O' : Set Y.Q) → FrattiniTowerIntersection X O ≤ O' → K O' ≤ O' ∧ (∀ k : MulAut Y.Q, Continuous k → IsOpenInvariant k O' → (∀ y, k y ∈ FrattiniTowerIntersection X O ↔ y ∈ FrattiniTowerIntersection X O) → ∀ y ∈ K O', k y ∈ K O') ∧
      (∀ O'' ≤ O', IsOpen (O'' : Set Y.Q) → FrattiniTowerIntersection X O ≤ O'' → K O'' ≤ K O') ∧ ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom O' l → (∃ O'' ≤ O', IsOpen (O'' : Set Y.Q) ∧ FrattiniTowerIntersection X O ≤ O'' ∧ ∀ y ∈ K O'', l y = 0) ∨ ¬ IsUniversalNormForm (FrattiniTowerIntersection X O) O' l)
    (D : ∀ i (g g' : Y.Q → ℤ_[p]), IsZeroExtendedHom (FrattiniTowerStep X O i) g → IsZeroExtendedHom (FrattiniTowerStep X O i) g' → (∀ y ∈ K (FrattiniTowerStep X O i), g y = 0) → (∀ y ∈ K (FrattiniTowerStep X O i), g' y = 0) → ∀ y ∈ FrattiniTowerStep X O i, ∀ z ∈ FrattiniTowerStep X O i, g y * g' z = g z * g' y) : NoUniversalNorm X O := by
  intro U le oU hU g nm
  have o := dp.1
  obtain ⟨y0, yH, rfl, iso⟩ := universal_norm_eq_pairing_isotropic T PI o le oU hU nm
  have lH : ∀ i, FrattiniTowerIntersection X O ≤ FrattiniTowerStep X O i := iInf_le _
  have Vi : ∀ i, FrattiniTowerStep X O i ≤ O := SO.U.t0_le
  have op : ∀ i, IsOpen (FrattiniTowerStep X O i : Set Y.Q) := SO.U.t0_op o
  have L1 : ∀ W : Subgroup Y.Q, IsOpen (W : Set Y.Q) → FrattiniTowerIntersection X O ≤ W → IsZeroExtendedHom W (I W y0) := fun W w h => ((PI W w).1 _).2 ⟨y0, h yH, rfl⟩
  have L2 : ∀ W : Subgroup Y.Q, IsOpen (W : Set Y.Q) → ∀ W' ≤ W, IsOpen (W' : Set Y.Q) → FrattiniTowerIntersection X O ≤ W' → SO.C.IsNormOfForm W W' (I W y0) (I W' y0) := fun W w W' l w' h => (PI W w).2.2.2.1 W' l w' y0 (h yH)
  have cl : ∀ n, ∀ x ∈ FrattiniTowerStep X O n, I (FrattiniTowerStep X O n) y0 x = 0 := fun n x xV => by_contra fun ne => ne (padicInt_eq_zero_of_forall_pow_dvd₅ fun i => by
    have oi := op (n + i)
    have hμ := L1 _ (op n) (lH n)
    have hO := L1 _ oi (lH (n + i))
    obtain ⟨O', le', oO, h', k0⟩ := ((hK _ (Vi _) oi (lH _)).2.2.2 _ hO).resolve_right (not_not.2 fun W l w h => ⟨_, L2 _ oi W l w h, iso W (l.trans (Vi _)) w h⟩)
    obtain ⟨j, lj⟩ := exists_Vn_le_of_isOpen o oO h'
    have l1 : FrattiniTowerStep X O (n + (i + j)) ≤ O' := (antitone_Vn (by omega)).trans lj
    have o1 := op (n + (i + j))
    have l2 := l1.trans le'
    replace k0 := fun y m => k0 y ((hK O' (le'.trans (Vi _)) oO h').2.2.1 _ l1 o1 (lH _) m)
    obtain ⟨g, hg, eg⟩ := exists_form_restrict_open hO l2 o1
    obtain ⟨KO, K3, -⟩ := hK _ (Vi (n + (i + j))) o1 (lH _)
    obtain ⟨_, e⟩ := cor_eq_sum_conj_out (V := FrattiniTowerStep X O n) oi
    have co : ∀ z ∈ FrattiniTowerStep X O (n + i), I (FrattiniTowerStep X O n) y0 z = ∑ v : FrattiniTowerStep X O n ⧸ (FrattiniTowerStep X O (n + i)).subgroupOf (FrattiniTowerStep X O n), I (FrattiniTowerStep X O (n + i)) y0 (v.out.1⁻¹ * z * v.out.1) := fun z m =>
      ((L2 _ (op n) _ (antitone_Vn (Nat.le_add_right n i)) oi (lH _)).2.2 z fun v w => inv_conj_mem_Vn_of_Tw T o _ (Vi n w) m).trans (e _ _)
    have pr : ∀ y ∈ FrattiniTowerStep X O (n + (i + j)), ∀ z ∈ FrattiniTowerStep X O (n + (i + j)), I (FrattiniTowerStep X O n) y0 y * g z = I (FrattiniTowerStep X O n) y0 z * g y := fun y my z mz => by
      rw [co y (l2 my), co z (l2 mz), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      have vV := Vi n (inv_mem v.out.2)
      obtain ⟨g', hg', eg'⟩ := exists_form_restrict_open (isForm_comp_of_isOpenInvariant hO (hasMultiplier_conj_one _).1 (Ke_conj_Vn T o vV (n + i))) l2 o1
      have := D _ g' g hg' hg (fun y m => (eg' y (KO m)).symm.trans (k0 _ (K3 _ (hasMultiplier_conj_one _).1 (Ke_conj_Vn T o vV _) (conj_mem_Hs_iff T o vV) y m))) (fun y m => (eg y (KO m)).symm.trans (k0 y m)) y my z mz
      simpa [← eg' y my, ← eg' z mz] using this
    have y1 := pow_prime_pow_mem_Vn n (i + j) xV
    have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have n0 : I (FrattiniTowerStep X O n) y0 (x ^ p ^ (i + j)) ≠ 0 := by rw [Ho_apply_pow hμ xV]; exact mul_ne_zero (by simp [p0]) ne
    have := co _ (l2 y1)
    rw [Finset.sum_congr rfl fun v _ => (eg _ (inv_conj_mem_Vn_of_Tw T o _ (Vi n v.out.2) y1)).trans (mul_left_cancel₀ n0 ((pr _ y1 _ (inv_conj_mem_Vn_of_Tw T o _ (Vi n v.out.2) y1)).trans
      (congrArg (· * _) (by simpa using congrFun (form_comp_conj hμ (inv_mem v.out.2)) (x ^ p ^ (i + j)))))), ← eg _ y1, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Ho_apply_pow hμ xV, pow_add, pow_mul,
      Ho_apply_pow hO (pow_prime_pow_mem_Vn n i xV)] at this
    obtain ⟨k, ek⟩ := pow_dvd_relIndex_Vn T dp n i
    rw [show Nat.card _ = _ from ek] at this
    refine ⟨k * I (FrattiniTowerStep X O (n + i)) y0 (x ^ p ^ i), mul_left_cancel₀ (pow_ne_zero (i + j) p0) ?_⟩
    push_cast [nsmul_eq_mul] at this
    linear_combination this)
  obtain ⟨n, ln⟩ := exists_Vn_le_of_isOpen o oU hU
  obtain ⟨_, e⟩ := cor_eq_sum_conj_out (V := U) (op n)
  exact form_eq_zero_of_eq_zero_on_open (L1 U oU hU) (op n) ln fun z m => ((L2 U oU _ ln (op n) (lH n)).2.2 z fun v w => inv_conj_mem_Vn_of_Tw T o n (le w) m).trans
    ((e _ _).trans (Finset.sum_eq_zero fun q _ => cl n _ (inv_conj_mem_Vn_of_Tw T o n (le q.out.2) m)))
end ProPGrothendieck.SO.A.B
