import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.RootOrbits.OrbitBound

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.U ProPGrothendieck.SO.C ProPGrothendieck.SO.F Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
def rlL (X : Subgroup Y.Q → Subgroup Y.Q) (O : Subgroup Y.Q) (t u : MulAut Y.Q) (a a' : Y.Q) : Prop := ∃ y ∈ O, rlE X O t a (y * a' * (u y)⁻¹)
variable {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {t u : MulAut Y.Q} (h : rlC X O t u)
include h
theorem rlC.ls {a a' : Y.Q} (q : rlL X O t u a a') : rlL X O t u a' a :=
  let ⟨y, yO, m⟩ := q; ⟨y⁻¹, inv_mem yO, fun i => h.q1 yO (m i)⟩
theorem rlC.lc {a a' : Y.Q} (q : ∀ i, sameOrbitOnFloor X O t u i a a') : rlL X O t u a a' := by
  have cl : ∀ i, IsClosed ((O : Set Y.Q) ∩ {y | a⁻¹ * (y * a' * (u y)⁻¹) ∈ saturatedLogImage X O t i}) := fun i =>
    (O.isClosed_of_isOpen h.oO).inter ((h.cl i).preimage (continuous_const.mul ((continuous_id.mul continuous_const).mul h.kb.1.inv)))
  obtain ⟨y, o⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun i => (O : Set Y.Q) ∩ {y | a⁻¹ * (y * a' * (u y)⁻¹) ∈ saturatedLogImage X O t i})
    (fun i => Set.inter_subset_inter_right _ fun _ m => h.mo i.le_succ m) (fun i => let ⟨y, yO, m⟩ := q i; ⟨y, yO, m⟩) (cl 0).isCompact cl
  rw [Set.mem_iInter] at o
  exact ⟨y, (o 0).1, fun i => (o i).2⟩
theorem rlC.fb (r2 : R2) {m : ℕ} (a : Fin m → Y.Q) (ha : ∀ l, isInverseRootOnFloors X O t u (a l)) (inj : ∀ l l', rlL X O t u (a l) (a l') → l = l') : m ≤ 2 * (O.index * Y.g) + 1 := by
  obtain ⟨i, hi⟩ := (eventually_all.2 fun l => eventually_all.2 fun l' => show ∀ᶠ i in atTop, sameOrbitOnFloor X O t u i (a l) (a l') → l = l' from by
    by_cases e : l = l'
    · exact Eventually.of_forall fun _ _ => e
    · obtain ⟨i, n⟩ := not_forall.1 fun q => e (inj l l' (h.lc q))
      filter_upwards [eventually_ge_atTop i] with j le q
      exact (n (h.qm le q)).elim).exists
  by_cases ne : saturatedLogImage X O t i = FrattiniTowerStep X O i
  · have : Subsingleton (Fin m) := ⟨fun l l' => hi l l' ⟨1, one_mem _, ne.ge (by simpa using mul_mem (inv_mem (Hs_le_Vn i (ha l).1)) (Hs_le_Vn i (ha l').1))⟩⟩
    exact (Fin.subsingleton_iff_le_one.1 this).trans (Nat.le_add_left _ _)
  · exact h.cn r2 ne a (fun l => isInverseRootOnFloors_iff.1 (ha l) i) hi
theorem rlC.nn (ro : RootsMapOntoRoots) : ∃ x, isInverseRootOnFloors X O t u x := by
  by_cases al : ∀ i, saturatedLogImage X O t i = FrattiniTowerStep X O i
  · exact ⟨1, one_mem _, fun i _ _ _ ne => (ne (al i)).elim⟩
  · obtain ⟨i, ne⟩ := not_forall.1 al
    obtain ⟨r, c, R⟩ := h.rt i
    obtain ⟨x, hx, -⟩ := h.on ro i R ne ⟨0, (h.rk ne R).1⟩
    exact ⟨x, hx⟩
theorem rlC.fm (ro : RootsMapOntoRoots) (r2 : R2) : ∃ (r : ℕ) (a : Fin (r + 1) → FrattiniTowerIntersection X O), (∀ j, isInverseRootOnFloors X O t u (a j)) ∧ ∀ x, isInverseRootOnFloors X O t u x → ∃ j, ∃ y ∈ O, rlE X O t x (y * a j * (u y)⁻¹) := by
  classical
  let P : ℕ → Prop := fun m => ∃ a : Fin m → Y.Q, (∀ l, isInverseRootOnFloors X O t u (a l)) ∧ ∀ l l', rlL X O t u (a l) (a l') → l = l'
  obtain ⟨x₀, h0⟩ := h.nn ro
  have P1 : P 1 := ⟨fun _ => x₀, fun _ => h0, fun _ _ _ => Subsingleton.elim _ _⟩
  have c1 : 1 ≤ 2 * (O.index * Y.g) + 1 := Nat.le_add_left _ _
  have g1 := Nat.le_findGreatest c1 P1
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' g1
  have top : ¬ P (r + 1 + 1) := fun ⟨a, ha, inj⟩ => by
    have := Nat.le_findGreatest (P := P) (h.fb r2 a ha inj) ⟨a, ha, inj⟩
    omega
  obtain ⟨a, ha, inj⟩ : P (r + 1) := hr ▸ Nat.findGreatest_spec c1 P1
  refine ⟨r, fun j => ⟨a j, (ha j).1⟩, ha, fun x hx => by_contra fun n => top ⟨Fin.cons x a, Fin.cases hx ha, ?_⟩⟩
  have n' : ∀ j, ¬ rlL X O t u x (a j) := fun j q => n ⟨j, q⟩
  intro l l'
  refine Fin.cases (Fin.cases (fun _ => rfl) (fun j q => (n' j q).elim) l') (fun j => Fin.cases (fun q => (n' j (h.ls q)).elim) (fun j' q => congrArg Fin.succ (inj j j' q)) l') l
end ProPGrothendieck.SO.A.B
