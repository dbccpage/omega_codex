import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.RootOrbits.ClosedImage

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.U ProPGrothendieck.SO.C ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
def inverseRootsOnFloor (X : Subgroup Y.Q → Subgroup Y.Q) (O : Subgroup Y.Q) (t u : MulAut Y.Q) (i : ℕ) : Set Y.Q :=
  {a | a ∈ FrattiniTowerStep X O i ∧ ∀ r (c : Fin r → FrattiniTowerStep X O i), SO.U.HasRootsOnCharacters (FrattiniTowerStep X O i) u (saturatedLogImage X O t i) c → saturatedLogImage X O t i ≠ FrattiniTowerStep X O i → ∃ b, (c b : Y.Q) * a ∈ saturatedLogImage X O t i}
variable {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {t u : MulAut Y.Q}
theorem isInverseRootOnFloors_iff {a : Y.Q} : isInverseRootOnFloors X O t u a ↔ ∀ i, a ∈ inverseRootsOnFloor X O t u i :=
  ⟨fun h i => ⟨Hs_le_Vn i h.1, h.2 i⟩, fun h => ⟨Subgroup.mem_iInf.2 fun i => (h i).1, fun i => (h i).2⟩⟩
variable (h : rlC X O t u)
include h
theorem rlC.ev {i : ℕ} {x : Y.Q} (m : x ∈ saturatedLogImage X O t i) {l : Y.Q → ℂ_[p]} (hl : IsZeroExtendedHom (FrattiniTowerStep X O i) l) (e : pb u l = l) : l x = 0 := ((h.mB i).1 m).2 l hl e
theorem rlC.bV {i : ℕ} {x : Y.Q} (m : x ∈ saturatedLogImage X O t i) : x ∈ FrattiniTowerStep X O i := ((h.mB i).1 m).1
theorem rlC.mul_mem_saturatedLogImage_of_inv_mul_mem {i : ℕ} {x y a : Y.Q} (hx : x ∈ FrattiniTowerStep X O i) (hy : y ∈ FrattiniTowerStep X O i) (ha : a ∈ FrattiniTowerStep X O i) (m : x⁻¹ * y ∈ saturatedLogImage X O t i) (n : x * a ∈ saturatedLogImage X O t i) : y * a ∈ saturatedLogImage X O t i :=
  (h.mB i).2 ⟨mul_mem hy ha, fun l hl e => by
    have a1 := h.ev m hl e
    have a2 := h.ev n hl e
    rw [hl.2.2 _ (inv_mem hx) _ hy, form_apply_inv hl hx] at a1
    rw [hl.2.2 _ hx _ ha] at a2
    rw [hl.2.2 _ hy _ ha]
    linear_combination a1 + a2⟩
theorem rlC.tI (ro : RootsMapOntoRoots) (i : ℕ) {r} {c : Fin r → FrattiniTowerStep X O i} (R : SO.U.HasRootsOnCharacters (FrattiniTowerStep X O i) u (saturatedLogImage X O t i) c) {a : Y.Q} (aV : a ∈ FrattiniTowerStep X O i) {b} (m : (c b : Y.Q) * a ∈ saturatedLogImage X O t i) : a ∈ inverseRootsOnFloor X O t u i := by
  refine ⟨aV, fun r' c' R' ne => ?_⟩
  obtain ⟨b', o⟩ := (h.ro ro le_rfl R' R ne).2 b
  refine ⟨b', h.mul_mem_saturatedLogImage_of_inv_mul_mem (c b).2 (c' b').2 aV ?_ m⟩
  simpa using inv_mem o
theorem rlC.tc (ro : RootsMapOntoRoots) (i : ℕ) : IsClosed (inverseRootsOnFloor X O t u i) := by
  by_cases ne : saturatedLogImage X O t i = FrattiniTowerStep X O i
  · rw [show inverseRootsOnFloor X O t u i = (FrattiniTowerStep X O i : Set Y.Q) from Set.ext fun a => ⟨fun m => m.1, fun m => ⟨m, fun _ _ _ n => (n ne).elim⟩⟩]
    exact (FrattiniTowerStep X O i).isClosed_of_isOpen (h.op i)
  · obtain ⟨r, c, R⟩ := h.rt i
    rw [show inverseRootsOnFloor X O t u i = (FrattiniTowerStep X O i : Set Y.Q) ∩ ⋃ b, {a | (c b : Y.Q) * a ∈ saturatedLogImage X O t i} from Set.ext fun a =>
      ⟨fun m => ⟨m.1, Set.mem_iUnion.2 (m.2 r c R ne)⟩, fun m => let ⟨_, o⟩ := Set.mem_iUnion.1 m.2; h.tI ro i R m.1 o⟩]
    exact ((FrattiniTowerStep X O i).isClosed_of_isOpen (h.op i)).inter (isClosed_iUnion_of_finite fun b => (h.cl i).preimage (continuous_const.mul continuous_id))
theorem rlC.ne {i j : ℕ} (le : i ≤ j) (ne : saturatedLogImage X O t i ≠ FrattiniTowerStep X O i) : saturatedLogImage X O t j ≠ FrattiniTowerStep X O j := fun e =>
  ne (le_antisymm (fun _ => h.bV) fun y m => (h.mB i).2 ⟨m, fun _ hl el => congrFun (t1_z (h.op j) hl fun _ b => h.ev (h.mo le (e.ge b)) hl el) y⟩)
theorem rlC.ta (ro : RootsMapOntoRoots) {i j : ℕ} (le : i ≤ j) : inverseRootsOnFloor X O t u j ⊆ inverseRootsOnFloor X O t u i := by
  intro a m
  refine ⟨floor_antitone le m.1, fun r c R ne => ?_⟩
  obtain ⟨r', c', R'⟩ := h.rt j
  obtain ⟨b', o⟩ := m.2 r' c' R' (h.ne le ne)
  obtain ⟨b, w⟩ := (h.ro ro le R R' ne).2 b'
  exact ⟨b, h.mul_mem_saturatedLogImage_of_inv_mul_mem (floor_antitone le (c' b').2) (c b).2 (floor_antitone le m.1) (by simpa using inv_mem w) (h.mo le o)⟩
theorem rlC.on (ro : RootsMapOntoRoots) (i : ℕ) {r} {c : Fin r → FrattiniTowerStep X O i} (R : SO.U.HasRootsOnCharacters (FrattiniTowerStep X O i) u (saturatedLogImage X O t i) c) (ne : saturatedLogImage X O t i ≠ FrattiniTowerStep X O i) (b : Fin r) : ∃ a, isInverseRootOnFloors X O t u a ∧ (c b : Y.Q) * a ∈ saturatedLogImage X O t i := by
  have cl : ∀ j, IsClosed (inverseRootsOnFloor X O t u (i + j) ∩ {a | (c b : Y.Q) * a ∈ saturatedLogImage X O t i}) := fun j => (h.tc ro _).inter ((h.cl i).preimage (continuous_const.mul continuous_id))
  obtain ⟨a, o⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun j => inverseRootsOnFloor X O t u (i + j) ∩ {a | (c b : Y.Q) * a ∈ saturatedLogImage X O t i})
    (fun j => Set.inter_subset_inter_left _ (h.ta ro (Nat.le_succ _))) (fun j => by
      obtain ⟨r', c', R'⟩ := h.rt (i + j)
      obtain ⟨b', w⟩ := (h.ro ro (i.le_add_right j) R R' ne).1 b
      have v := floor_antitone (i.le_add_right j) (c' b').2
      exact ⟨(c' b' : Y.Q)⁻¹, h.tI ro _ R' (inv_mem (c' b').2) (b := b') (by simp), h.mul_mem_saturatedLogImage_of_inv_mul_mem v (c b).2 (inv_mem v) (by simpa using inv_mem w) (by simp)⟩) (cl 0).isCompact cl
  rw [Set.mem_iInter] at o
  refine ⟨a, isInverseRootOnFloors_iff.2 fun j => ?_, (o 0).2⟩
  rcases le_total j i with l | l
  · exact h.ta ro l (o 0).1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
    exact (o k).1
end ProPGrothendieck.SO.A.B
