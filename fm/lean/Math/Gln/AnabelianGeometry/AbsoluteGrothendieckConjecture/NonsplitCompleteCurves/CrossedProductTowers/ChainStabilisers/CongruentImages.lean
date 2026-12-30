import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Notation.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.SurfaceGroupClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Defs

section
namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

def ancestorAtLevel {m : ℕ} (x : Φ.I m) (j : ℕ) (hj : j ≤ m) : Φ.I j :=
  if h : j = m then Fin.cast (by rw [h]) x else Φ.par j (ancestorAtLevel x (j + 1) (by omega))
termination_by m - j

theorem ancestorAtLevel_self {m : ℕ} (x : Φ.I m) (h : m ≤ m) : ancestorAtLevel Φ x m h = x := by
  rw [ancestorAtLevel]; simp

theorem ancestorAtLevel_eq_parent {m : ℕ} (x : Φ.I m) (j : ℕ) (hj : j < m) :
    ancestorAtLevel Φ x j hj.le = Φ.par j (ancestorAtLevel Φ x (j + 1) hj) := by
  rw [ancestorAtLevel]; simp [hj.ne]

theorem ancestorAtLevel_map {i m : ℕ} (T : ∀ l, Φ.I l → Φ.I l) (hT : ∀ l, i ≤ l → ∀ x', Φ.par l (T (l + 1) x') = T l (Φ.par l x'))
    (x : Φ.I m) : ∀ e j, j + e = m → i ≤ j → ∀ hj : j ≤ m, ancestorAtLevel Φ (T m x) j hj = T j (ancestorAtLevel Φ x j hj) := by
  intro e
  induction e with
  | zero =>
    intro j hj _ h
    obtain rfl : j = m := by simpa using hj
    rw [ancestorAtLevel_self, ancestorAtLevel_self]
  | succ e ih =>
    intro j hj hi h
    have hlt : j < m := by omega
    rw [ancestorAtLevel_eq_parent Φ _ j hlt, ancestorAtLevel_eq_parent Φ _ j hlt, ih (j + 1) (by omega) (by omega) hlt, hT j hi]

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
end

section
namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A) (hNL : LevelMatricesCocycle p)
include hNL

theorem levelSubgroup_le_zero (j : ℕ) : Φ.V j ≤ Φ.V 0 := (hNL X A Φ.toSc j).2.2.2.2.2.2.1

theorem levelSubgroup_add_le : ∀ (e j : ℕ), Φ.V (j + e) ≤ Φ.V j := by
  intro e
  induction e with
  | zero => intro j; exact le_rfl
  | succ e ih => intro j; exact ((hNL X A Φ.toSc (j + e)).2.2.2.2.2.1).trans (ih j)

theorem levelSubgroup_antitone₂ {j m : ℕ} (h : j ≤ m) : Φ.V m ≤ Φ.V j := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h; exact levelSubgroup_add_le Φ hNL e j

theorem levelAction_eq_self_of_mem (m : ℕ) (v : X.F) (hv : v ∈ Φ.V m) (y : Φ.J m → Φ.C 0) : Φ.nF m v y = y := by
  have h2 := (hNL X A Φ.toSc m).2.1 v hv
  change ((Φ.N m (ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl v)).map (Φ.z 0).G.io) *ᵥ y = y
  rw [h2, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem levelAction_mul₂ (m : ℕ) (v v' : X.F) (hv : v ∈ Φ.V 0) (hv' : v' ∈ Φ.V 0) (y : Φ.J m → Φ.C 0) :
    Φ.nF m (v * v') y = Φ.nF m v (Φ.nF m v' y) :=
  (hNL X A Φ.toSc m).2.2.2.2.2.2.2.2.2.1 v hv v' hv' y

theorem levelAction_one (m : ℕ) (y : Φ.J m → Φ.C 0) : Φ.nF m 1 y = y :=
  (hNL X A Φ.toSc m).2.2.2.2.2.2.2.2.2.2.1 y

theorem levelAction_apply_baseIndex (m : ℕ) (v : X.F) (hv : v ∈ Φ.V 0) (y : Φ.J m → Φ.C 0) (b : Φ.J 0) :
    Φ.nF m v y (Φ.ι0 m b) = y (Φ.ι0 m b) := by
  have he : ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl v ∈ Φ.E0 := ((hNL X A Φ.toSc m).2.2.2.2.1 v).mpr hv
  exact ((hNL X A Φ.toSc m).2.2.1 _ he).2.2.1 y b

theorem levelAction_inv_of_eq (m : ℕ) (v : X.F) (hv : v ∈ Φ.V 0) (y y' : Φ.J m → Φ.C 0) (h : Φ.nF m v y = y') :
    Φ.nF m v⁻¹ y' = y := by
  rw [← h, ← levelAction_mul₂ Φ hNL m _ _ (inv_mem hv) hv, inv_mul_cancel, levelAction_one Φ hNL]

def levelStabiliser (m : ℕ) (y : Φ.J m → Φ.C 0) (j : ℕ) : Subgroup X.F where
  carrier := {v | v ∈ Φ.V j ∧ Φ.nF m v y = y}
  one_mem' := ⟨(Φ.V j).one_mem, levelAction_one Φ hNL m y⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [levelAction_mul₂ Φ hNL m a b (levelSubgroup_le_zero Φ hNL j ha.1) (levelSubgroup_le_zero Φ hNL j hb.1), hb.2, ha.2]⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, levelAction_inv_of_eq Φ hNL m a (levelSubgroup_le_zero Φ hNL j ha.1) y y ha.2⟩

theorem mem_levelStabiliser_iff {m : ℕ} {y : Φ.J m → Φ.C 0} {j : ℕ} {v : X.F} :
    v ∈ levelStabiliser Φ hNL m y j ↔ v ∈ Φ.V j ∧ Φ.nF m v y = y := Iff.rfl

theorem levelStabiliser_le (m : ℕ) (y : Φ.J m → Φ.C 0) (j : ℕ) : levelStabiliser Φ hNL m y j ≤ Φ.V j := fun _ h => h.1

theorem levelStabiliser_succ_le (m : ℕ) (y : Φ.J m → Φ.C 0) (j : ℕ) :
    levelStabiliser Φ hNL m y (j + 1) ≤ levelStabiliser Φ hNL m y j :=
  fun _ h => ⟨(hNL X A Φ.toSc j).2.2.2.2.2.1 h.1, h.2⟩

theorem levelSubgroup_le_levelStabiliser {m j : ℕ} (h : j ≤ m) (y : Φ.J m → Φ.C 0) : Φ.V m ≤ levelStabiliser Φ hNL m y j :=
  fun v hv => ⟨levelSubgroup_antitone₂ Φ hNL h hv, levelAction_eq_self_of_mem Φ hNL m v hv y⟩

omit hNL in
theorem isHom_ab_coord₅ (j : ℕ) (i : Fin (Φ.M j).h) : IsHom p (Φ.V j) fun y => (Φ.M j).ab y i := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := (exists_pair_foxDerivationMatrix (Φ.M j))
  exact hP.2.2.1 i

omit hNL in
theorem inv_mul_mem_succ_of_ab_congr (j : ℕ) (r r' : X.F) (hr : r ∈ Φ.V j) (hr' : r' ∈ Φ.V j)
    (h : ∀ i, (p : ℤ_[p]) ^ Φ.k j ∣ (Φ.M j).ab r' i - (Φ.M j).ab r i) : r⁻¹ * r' ∈ Φ.V (j + 1) := by
  refine ((Φ.s j).hV _).mpr ⟨mul_mem (inv_mem hr) hr', fun i => ?_⟩
  have hh := (isHom_ab_coord₅ Φ j i).2
  have h1 : (Φ.M j).ab (r⁻¹ * r') i = (Φ.M j).ab r⁻¹ i + (Φ.M j).ab r' i := hh _ (inv_mem hr) _ hr'
  have h2 : (Φ.M j).ab (r⁻¹ * r) i = (Φ.M j).ab r⁻¹ i + (Φ.M j).ab r i := hh _ (inv_mem hr) _ hr
  have h3 : (Φ.M j).ab (1 * 1) i = (Φ.M j).ab 1 i + (Φ.M j).ab 1 i := hh _ (one_mem _) _ (one_mem _)
  rw [inv_mul_cancel] at h2
  rw [one_mul] at h3
  have h4 : (Φ.M j).ab (r⁻¹ * r') i = (Φ.M j).ab r' i - (Φ.M j).ab r i := by
    rw [h1]; linear_combination -h2 - h3
  rw [h4]; exact h i

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Cn
end
