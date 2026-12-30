import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
def DPl : Prop := ∀ (p : ℕ) [Fact p.Prime] (R : Type) [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] (g n : ℕ) (a b : Fin g → R) (y : Fin n → R),
  p ≠ 2 → MarkSys p a b y → ProP p R → ∃ N : OpenSubgroup R, ∀ B ≤ N, ∃ M : OpenSubgroup R, (∀ z ∈ B, z ∈ Cusp y → z ∈ M) ∧ (∀ a ∈ B, ∀ z ∈ B, z ∈ M → a * z * a⁻¹ ∈ M) ∧
    ∃ a ∈ B, ∃ b ∈ B, a * b * a⁻¹ * b⁻¹ ∉ M
@[ext] structure UnitriangularZMod (m : ℕ) where
  x : ZMod m
  y : ZMod m
  z : ZMod m
namespace UnitriangularZMod
variable {m : ℕ}
instance instMul : Mul (UnitriangularZMod m) := ⟨fun u v => ⟨u.x + v.x, u.y + v.y, u.z + v.z + u.x * v.y⟩⟩
instance instOne : One (UnitriangularZMod m) := ⟨⟨0, 0, 0⟩⟩
instance instInv : Inv (UnitriangularZMod m) := ⟨fun u => ⟨-u.x, -u.y, -u.z + u.x * u.y⟩⟩
theorem mul_d (u v : UnitriangularZMod m) : u * v = ⟨u.x + v.x, u.y + v.y, u.z + v.z + u.x * v.y⟩ := rfl
theorem one_d : (1 : UnitriangularZMod m) = ⟨0, 0, 0⟩ := rfl
theorem inv_d (u : UnitriangularZMod m) : u⁻¹ = ⟨-u.x, -u.y, -u.z + u.x * u.y⟩ := rfl
instance instGroup : Group (UnitriangularZMod m) := Group.ofLeftAxioms (fun u v w => by simp only [mul_d, UnitriangularZMod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩)
  (fun u => by simp only [mul_d, one_d]; ext <;> simp) (fun u => by simp only [mul_d, one_d, inv_d, UnitriangularZMod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩)
theorem pow_x (s : ℕ) : (⟨1, 0, 0⟩ : UnitriangularZMod m) ^ s = ⟨s, 0, 0⟩ := by
  induction s with
  | zero => simp [one_d]
  | succ s i => rw [pow_succ, i, mul_d]; simp
theorem pow_y (s : ℕ) : (⟨0, 1, 0⟩ : UnitriangularZMod m) ^ s = ⟨0, s, 0⟩ := by
  induction s with
  | zero => simp [one_d]
  | succ s i => rw [pow_succ, i, mul_d]; simp
theorem unitriangular_commutator_eq (s t : ZMod m) : (⟨s, 0, 0⟩ : UnitriangularZMod m) * ⟨0, t, 0⟩ * (⟨s, 0, 0⟩ : UnitriangularZMod m)⁻¹ * (⟨0, t, 0⟩ : UnitriangularZMod m)⁻¹ = ⟨0, 0, s * t⟩ := by
  simp [mul_d, inv_d]
def eqv : UnitriangularZMod m ≃ ZMod m × ZMod m × ZMod m := ⟨fun u => (u.x, u.y, u.z), fun u => ⟨u.1, u.2.1, u.2.2⟩, fun _ => rfl, fun _ => rfl⟩
theorem card : Nat.card (UnitriangularZMod m) = m ^ 3 := by
  rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring
end UnitriangularZMod
theorem surface_generator_pow_commutator_ne_one {p : ℕ} [hp : Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (k : ℕ) : ∃ (P : Type) (_ : Group P) (t : Y.Q →* P) (u w : Y.Q), IsLocallyConstant t ∧
    ∀ i j, 0 < i → i ≤ k → 0 < j → j ≤ k → t (u ^ i * w ^ j * (u ^ i)⁻¹ * (w ^ j)⁻¹) ≠ 1 := by
  obtain ⟨h2, -, un⟩ := Y.sf
  have : NeZero (p ^ (k * k)) := ⟨pow_ne_zero _ hp.1.ne_zero⟩
  have : Finite (UnitriangularZMod (p ^ (k * k))) := Finite.of_equiv _ UnitriangularZMod.eqv.symm
  let i0 : Fin Y.g := ⟨0, by omega⟩
  let i1 : Fin Y.g := ⟨1, by omega⟩
  have n01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  obtain ⟨t, ⟨lc, ta, -⟩, -⟩ := un (UnitriangularZMod (p ^ (k * k))) (.of_card (n := k * k * 3) (by rw [UnitriangularZMod.card, ← pow_mul])) (fun i => if i = i0 then ⟨1, 0, 0⟩ else if i = i1 then ⟨0, 1, 0⟩ else 1) (fun _ => 1) (by simp [rel])
  refine ⟨_, _, t, Y.a i0, Y.a i1, lc, fun i j a b c d e => ?_⟩
  have e0 : t (Y.a i0) = ⟨1, 0, 0⟩ := (congrFun ta i0).trans (if_pos rfl)
  have e1 : t (Y.a i1) = ⟨0, 1, 0⟩ := (congrFun ta i1).trans ((if_neg n01).trans (if_pos rfl))
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow, map_pow, e0, e1, UnitriangularZMod.pow_x, UnitriangularZMod.pow_y, UnitriangularZMod.unitriangular_commutator_eq, UnitriangularZMod.one_d, UnitriangularZMod.mk.injEq, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at e
  have l1 : i * j ≤ k * k := Nat.mul_le_mul b d
  have l2 : k * k < p ^ (k * k) := Nat.lt_pow_self hp.1.one_lt
  have := Nat.le_of_dvd (Nat.mul_pos a c) e.2.2
  omega
section
variable {Q R : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
theorem map_mem_cyc_of_continuous₂ (f : Q →* R) (c : Continuous f) {x z : Q} (m : z ∈ Cyc x) : f z ∈ Cyc (f x) := by
  have : Cyc x ≤ (Cyc (f x)).comap f := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers (f x)))) ((Subgroup.isClosed_topologicalClosure _).preimage c)
  exact this m
theorem conj_mem_cyc_conj₂ (g : Q) {x z : Q} (m : z ∈ Cyc x) : g * z * g⁻¹ ∈ Cyc (g * x * g⁻¹) := map_mem_cyc_of_continuous₂ (MulAut.conj g).toMonoidHom ((continuous_const.mul continuous_id).mul continuous_const) m
theorem cyc_inv_eq_cyc (x : Q) : Cyc x⁻¹ = Cyc x := by rw [Cyc, Cyc, Subgroup.zpowers_inv]
theorem mem_cyc_subtype_of_compact [T2Space Q] {D : Subgroup Q} [CompactSpace D] {x : D} {z : Q} (m : z ∈ Cyc x.1) : ∃ h : z ∈ D, (⟨z, h⟩ : D) ∈ Cyc x := by
  have : Cyc x.1 ≤ (Cyc x).map D.subtype := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ⟨x, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x), rfl⟩)
    ((Subgroup.isClosed_topologicalClosure _).isCompact.image continuous_subtype_val).isClosed
  obtain ⟨w, hw, rfl⟩ := this m
  exact ⟨w.2, hw⟩
variable [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem proP_subgroup_of_index_pow {p : ℕ} [Fact p.Prime] (pr : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (D : Subgroup Q) : ProP p D := by
  intro N o _
  obtain ⟨W, oW, e⟩ := isOpen_induced_iff.1 o
  obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oW (show (1 : Q) ∈ W from (Set.ext_iff.1 e 1).2 N.one_mem)
  obtain ⟨c, hc⟩ := pr K.toOpenSubgroup
  have le : K.toSubgroup.subgroupOf D ≤ N := fun x hx => (Set.ext_iff.1 e x).1 (hK hx)
  have d : N.index ∣ p ^ c := (Subgroup.index_dvd_of_le le).trans (hc ▸ Subgroup.relIndex_dvd_index_of_normal _ _)
  exact ((Nat.dvd_prime_pow Fact.out).1 d).imp fun _ h => h.2
theorem exists_openSubgroup_cutting_out (D : Subgroup Q) (M : OpenSubgroup D) : ∃ U : OpenSubgroup Q, ∀ z : D, z.1 ∈ U ↔ z ∈ M := by
  obtain ⟨W, oW, e⟩ := isOpen_induced_iff.1 M.isOpen'
  obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oW (show (1 : Q) ∈ W from (Set.ext_iff.1 e 1).2 M.one_mem)
  refine ⟨⟨M.toSubgroup.map D.subtype ⊔ K.toSubgroup, Subgroup.isOpen_mono le_sup_right K.isOpen'⟩, fun z => ⟨fun h => ?_, fun h => Subgroup.mem_sup_left ⟨z, h, rfl⟩⟩⟩
  obtain ⟨_, ⟨c, mc, rfl⟩, n, mn, e'⟩ := Subgroup.mem_sup_of_normal_right.1 h
  have m1 : c⁻¹ * z ∈ M := (Set.ext_iff.1 e (c⁻¹ * z)).1 (hK (by
    have : (c⁻¹ * z : D).1 = n := by rw [Subgroup.coe_mul, ← e']; simp
    rw [this]; exact mn))
  simpa using M.mul_mem mc m1
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
