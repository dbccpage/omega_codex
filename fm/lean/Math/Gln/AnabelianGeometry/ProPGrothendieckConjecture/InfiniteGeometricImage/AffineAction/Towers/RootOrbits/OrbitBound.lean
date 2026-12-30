import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.RootOrbits.Surjectivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.RootCount.TwistedOrbitSum
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.U ProPGrothendieck.SO.C ProPGrothendieck.SO.F ProPGrothendieck.IR Module
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
def sameOrbitOnFloor (X : Subgroup Y.Q → Subgroup Y.Q) (O : Subgroup Y.Q) (t u : MulAut Y.Q) (i : ℕ) (a a' : Y.Q) : Prop := ∃ y ∈ O, a⁻¹ * (y * a' * (u y)⁻¹) ∈ saturatedLogImage X O t i
variable {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {t u : MulAut Y.Q}
theorem sameOrbitOnFloor.refl (i : ℕ) (a : Y.Q) : sameOrbitOnFloor X O t u i a a := ⟨1, one_mem _, by simp⟩
variable (h : rlC X O t u)
include h
theorem rlC.q1 {i : ℕ} {a a' y : Y.Q} (yO : y ∈ O) (m : a⁻¹ * (y * a' * (u y)⁻¹) ∈ saturatedLogImage X O t i) : a'⁻¹ * (y⁻¹ * a * (u y⁻¹)⁻¹) ∈ saturatedLogImage X O t i := by
  have := h.nB i (inv_mem ((h.kb.2 y).1.2 yO)) (inv_mem m)
  convert this using 1
  simp only [map_inv]
  group
theorem rlC.qs {i : ℕ} {a a' : Y.Q} (q : sameOrbitOnFloor X O t u i a a') : sameOrbitOnFloor X O t u i a' a :=
  let ⟨y, yO, m⟩ := q; ⟨y⁻¹, inv_mem yO, h.q1 yO m⟩
theorem rlC.qt {i : ℕ} {a a' a'' : Y.Q} (q : sameOrbitOnFloor X O t u i a a') (q' : sameOrbitOnFloor X O t u i a' a'') : sameOrbitOnFloor X O t u i a a'' := by
  obtain ⟨y, yO, m⟩ := q
  obtain ⟨y', yO', m'⟩ := q'
  refine ⟨y * y', mul_mem yO yO', ?_⟩
  have := mul_mem m (h.nB i ((h.kb.2 y).1.2 yO) m')
  convert this using 1
  simp only [map_mul]
  group
theorem rlC.qm {i j : ℕ} (le : i ≤ j) {a a' : Y.Q} (q : sameOrbitOnFloor X O t u j a a') : sameOrbitOnFloor X O t u i a a' := q.imp fun _ m => ⟨m.1, h.mo le m.2⟩
theorem rlC.ps {i : ℕ} (ne : saturatedLogImage X O t i ≠ FrattiniTowerStep X O i) : ∃ ψ : FrattiniTowerStep X O i →* ℂ_[p], Continuous ψ ∧ ψ ≠ 1 ∧ (saturatedLogImage X O t i).subgroupOf (FrattiniTowerStep X O i) ≤ ψ.ker := by
  obtain ⟨y, yV, l, hl, e, n⟩ : ∃ y ∈ FrattiniTowerStep X O i, ∃ l : Y.Q → ℂ_[p], IsZeroExtendedHom (FrattiniTowerStep X O i) l ∧ pb u l = l ∧ l y ≠ 0 := by
    by_contra H
    push Not at H
    exact ne (le_antisymm (fun _ => h.bV) fun y m => (h.mB i).2 ⟨m, H y m⟩)
  have : CompactSpace (FrattiniTowerStep X O i) := isCompact_iff_compactSpace.1 ((FrattiniTowerStep X O i).isClosed_of_isOpen (h.op i)).isCompact
  obtain ⟨s, s1, s2, s3⟩ := VirtuallySolubleAction.exists_mem_ch_ne_one_of_additive (c := fun y : FrattiniTowerStep X O i => l y) (hl.1.comp continuous_subtype_val) (fun a b => hl.2.2 _ a.2 _ b.2) (t := ⟨y, yV⟩) n
  exact ⟨s, s1.continuous, fun e => s2 (by rw [e]; rfl), fun y m => s3 y (h.ev m hl e)⟩
theorem rlC.rk {i : ℕ} (ne : saturatedLogImage X O t i ≠ FrattiniTowerStep X O i) {r} {c : Fin r → FrattiniTowerStep X O i} (R : SO.U.HasRootsOnCharacters (FrattiniTowerStep X O i) u (saturatedLogImage X O t i) c) : 0 < r ∧ r ≤ 2 * ((FrattiniTowerStep X O i).index * Y.g) + 1 := by
  obtain ⟨ψ, cψ, n, kψ⟩ := h.ps ne
  obtain ⟨k', A, hk, a⟩ := t1_ex (h.kB i) kψ
  obtain ⟨fd, z, z1, z2⟩ := t1_fd (h.op i) cψ n
  obtain ⟨-, e⟩ := trace_eq_sum_and_finrank_eq_of_charpoly A (fun b => ψ (c b)) fun a' => R k' ψ A a' hk cψ n kψ a
  obtain ⟨g, x, χ, uv, -, -, -, -, -, -, -, f⟩ := u_as' VirtuallySolubleAction.cocycles_eq_valueSpan_and_finrank_eq Y (FrattiniTowerStep X O i) (h.op i)
  have d : finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = 2 * g - 1 := (f ⟨ψ, cψ⟩ n).2
  have eg := ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y (FrattiniTowerStep X O i)).2 g (Subtype.val ∘ x) ⟨h.op i, x, fun _ => rfl, uv.2.1⟩).1
  have le := Submodule.finrank_quotient_le ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ))
  refine ⟨?_, ?_⟩
  · rw [← e]
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨Submodule.Quotient.mk ⟨z, z1⟩, fun w => z2 (show (⟨z, z1⟩ : ContinuousTwistedCocycles ψ).1 ∈ TwistedCoboundaries ψ from (Submodule.Quotient.mk_eq_zero ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ))).1 w)⟩
  · have m : (FrattiniTowerStep X O i).index * (Y.g - 1) ≤ (FrattiniTowerStep X O i).index * Y.g := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have e' : r ≤ 2 * g - 1 := e ▸ d ▸ le
    omega
theorem rlC.cn (r2 : R2) {i : ℕ} (ne : saturatedLogImage X O t i ≠ FrattiniTowerStep X O i) {m : ℕ} (a : Fin m → Y.Q) (ha : ∀ l, a l ∈ inverseRootsOnFloor X O t u i) (inj : ∀ l l', sameOrbitOnFloor X O t u i (a l) (a l') → l = l') : m ≤ 2 * (O.index * Y.g) + 1 := by
  classical
  obtain ⟨r, c, R⟩ := h.rt i
  choose b hb using fun l => (ha l).2 r c R ne
  have nV : O ≤ Subgroup.normalizer (FrattiniTowerStep X O i : Set Y.Q) := fun y yO => Subgroup.mem_normalizer_iff.2 fun x => ((h.cj i yO).2 x).symm
  have nB : O ≤ Subgroup.normalizer (saturatedLogImage X O t i : Set Y.Q) := fun y yO => Subgroup.mem_normalizer_iff.2 fun x => ⟨h.nB i yO, fun w => by simpa [mul_assoc] using h.nB i (inv_mem yO) w⟩
  have ct := fun l => r2 p Y u O _ _ _ r c (b l) (h.op i) ⟨t0_le i, nV⟩ rk_st ne nB ⟨h.kb.1, fun y => ⟨(h.kb.2 y).1, fun w => Hs_le_Vn i ((h.kb.2 y).2 w)⟩⟩ (h.kB i) (h.un i).choose_spec h.vp R
  have q1 : ∀ l, sameOrbitOnFloor X O t u i (c (b l) : Y.Q)⁻¹ (a l) := fun l => ⟨1, one_mem _, by simpa using hb l⟩
  let S : Fin m → Finset (Fin r) := fun l => Finset.univ.filter fun j => ∃ y ∈ O, (c j : Y.Q) * (y * (c (b l) : Y.Q)⁻¹ * (u y)⁻¹) ∈ saturatedLogImage X O t i
  have cS : ∀ l, (FrattiniTowerStep X O i).relIndex O ≤ (S l).card := fun l => (ct l).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_subtype])
  have dj : ∀ l ∈ (Finset.univ : Finset (Fin m)), ∀ l' ∈ (Finset.univ : Finset (Fin m)), l ≠ l' → Disjoint (S l) (S l') := fun l _ l' _ n => Finset.disjoint_left.2 fun j w w' => n (by
    have e1 : sameOrbitOnFloor X O t u i (c j : Y.Q)⁻¹ (c (b l) : Y.Q)⁻¹ := by simpa [sameOrbitOnFloor] using (Finset.mem_filter.1 w).2
    have e2 : sameOrbitOnFloor X O t u i (c j : Y.Q)⁻¹ (c (b l') : Y.Q)⁻¹ := by simpa [sameOrbitOnFloor] using (Finset.mem_filter.1 w').2
    exact inj l l' (h.qt (h.qs (q1 l)) (h.qt (h.qs e1) (h.qt e2 (q1 l')))))
  have s1 : m * (FrattiniTowerStep X O i).relIndex O ≤ r := by
    have := (Finset.card_biUnion dj).symm.trans_le (Finset.card_le_univ _)
    rw [Fintype.card_fin] at this
    refine le_trans ?_ this
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun l => (S l).card) _ fun l _ => cS l
  have s2 := (h.rk ne R).2
  have ix := Subgroup.relIndex_mul_index (t0_le (X := X) (V := O) i)
  have := (FrattiniTowerStep X O i).quotient_finite_of_isOpen (h.op i)
  have i0 : (FrattiniTowerStep X O i).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have r0 : 0 < (FrattiniTowerStep X O i).relIndex O := Nat.pos_of_ne_zero fun z => i0 (by rw [← ix, z, zero_mul])
  refine Nat.le_of_mul_le_mul_right ?_ r0
  rw [← ix] at s2
  nlinarith
end ProPGrothendieck.SO.A.B
