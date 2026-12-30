import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.OuterCentraliserDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.ActionNearIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.QuotientTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
theorem exists_restriction_to_level_tower {k Q Y : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [Group Y] [TopologicalSpace Y] {T : BranchedGaloisCover k Q} {O : Subgroup Q} {q : O →* Y} {T1 : BranchedGaloisCover k Y} {i}
    (h : Quo T O q T1 i) (hs : Function.Surjective q) {s τ μ B} (o : T.LiesOverWithActionFixing s τ μ B) (m : ∀ x, μ x ∈ O ↔ x ∈ O) {ν : MulAut Y} (n : ∀ u v : O, v.1 = μ u → q v = ν (q u))
    {B1 : Finset T1.KK} (b : ∀ z ∈ B1, i z ∈ B) : ∃ τ1, T1.LiesOverWithActionFixing s τ1 ν B1 := by
  obtain ⟨f, hf⟩ := SurfaceActionLimitTower.C.fin_hom (τ.toRingHom.comp i.toRingHom) i.toRingHom fun z => (h.2 _).2 fun v hv => by
    have a : μ.symm v ∈ O := (m _).1 (by simp)
    have c : q ⟨_, a⟩ = 1 := ν.injective (by rw [← n ⟨_, a⟩ v (by simp), map_one]; exact hv)
    have := o.2.1 (μ.symm v) (i z)
    rw [(h.2 _).1 ⟨z, rfl⟩ ⟨_, a⟩ c, μ.apply_symm_apply] at this
    exact this.symm
  replace hf : ∀ z, i (f z) = τ (i z) := hf
  have su : Function.Surjective f := fun z => by
    obtain ⟨y, hy⟩ := (h.2 (τ.symm (i z))).2 fun v hv => τ.injective (by
      rw [o.2.1, τ.apply_symm_apply]
      exact (h.2 _).1 ⟨z, rfl⟩ ⟨_, (m v).2 v.2⟩ ((n v _ rfl).trans (by rw [show q v = 1 from hv, map_one])))
    exact ⟨y, i.injective (by
      show i _ = i _
      rw [hf, hy, τ.apply_symm_apply])⟩
  refine ⟨RingEquiv.ofBijective f ⟨f.injective, su⟩, fun c => i.injective ?_, fun d z => i.injective ?_, fun z a => i.injective ?_⟩
  · show i (f _) = i _
    rw [hf, i.commutes, i.commutes, o.1]
  · obtain ⟨u, rfl⟩ := hs d
    show i (f _) = i (T1.af _ (f z))
    rw [← n u ⟨_, (m u).2 u.2⟩ rfl, hf, h.1, h.1, hf, o.2.1]
  · show i (f _) = i _
    rw [hf, o.2.2 _ (b z a)]
section
variable {p : ℕ} [Fact p.Prime] {M : MarkedGroupWithDouble p}
theorem exists_eq_conj_mul_of_double_eq (cn : DoubleOfMapProperties) {a b : MulAut M.Q} {u v φ ψ d} (x : M.IsDoubleOfAut a u φ) (y : M.IsDoubleOfAut b v ψ) (e : φ = MulAut.conj d * ψ) : ∃ q, a = MulAut.conj q * b := by
  obtain ⟨q, -, h⟩ := (((cn p M).2 _ _).2 _ ((((cn p M).2 _ _).2 _ x).2.2.1 _ _ _ (((cn p M).2 _ _).2 _ y).2.1)).2.2.2.1 d (by rw [e, mul_inv_cancel_right])
  exact ⟨q, by rw [← h, inv_mul_cancel_right]⟩
theorem exists_actsOnSecondHomologyBy_inv_mul_mul_conj (cn : DoubleOfMapProperties) {a b : MulAut M.Q} {u v t ψ} (x : M.RaisesMarksToPower a u t) (y : M.IsDoubleOfAut b v ψ) (w : M.Q) : ∃ v t, M.RaisesMarksToPower (a⁻¹ * b * MulAut.conj w) v t := by
  obtain ⟨φ, x, -⟩ := (((cn p M).2 _ _).1 _ x).1
  obtain ⟨-, t, -, h, -⟩ := (((cn p M).2 _ _).2 _ ((((cn p M).2 _ _).2 _ (((cn p M).2 _ _).2 _ x).2.1).2.2.1 _ _ _ y)).2.2.1 _ _ _ ((cn p M).1 w)
  exact ⟨_, t, h⟩
end
theorem level_action_eq_mul_conj {Q Y : Type} [Group Q] [Group Y] {O : Subgroup Q} {q : O →* Y} {μ k : MulAut Q} {k1 : MulAut Y} (w : O) (d : Y) (b : ∀ x, k x ∈ O → x ∈ O)
    (h : ∀ u v : O, v.1 = k u → q v = k1 (q u)) (g : ∀ u v : O, v.1 = (μ⁻¹ * k * MulAut.conj w.1) u → q v = MulAut.conj d (q u)) (u v : O) (e : v.1 = μ u) :
    q v = (k1 * MulAut.conj (q w * d⁻¹)) (q u) := by
  have a : k.symm v ∈ O := b _ (by simp)
  rw [h ⟨_, a⟩ v (by simp), g (w⁻¹ * ⟨_, a⟩ * w) u (by simp [mul_assoc, e])]
  simp [mul_assoc]
end ProPGrothendieck.MarkedSurfaceGroups
