import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

def ancestorAtLevel₂ {m : ℕ} (x : Φ.I m) (j : ℕ) (hj : j ≤ m) : Φ.I j :=
  if h : j = m then Fin.cast (by rw [h]) x else Φ.par j (ancestorAtLevel₂ x (j + 1) (by omega))
termination_by m - j

theorem ancestorAtLevel_self₂ {m : ℕ} (x : Φ.I m) (h : m ≤ m) : ancestorAtLevel₂ Φ x m h = x := by
  rw [ancestorAtLevel₂]; simp

theorem ancestorAtLevel_of_lt {m : ℕ} (x : Φ.I m) (j : ℕ) (hj : j < m) :
    ancestorAtLevel₂ Φ x j hj.le = Φ.par j (ancestorAtLevel₂ Φ x (j + 1) hj) := by
  rw [ancestorAtLevel₂]; simp [hj.ne]

theorem ancestorAtLevel_map₂ {i m : ℕ} (T : ∀ l, Φ.I l → Φ.I l) (hT : ∀ l, i ≤ l → ∀ x', Φ.par l (T (l + 1) x') = T l (Φ.par l x'))
    (x : Φ.I m) : ∀ e j, j + e = m → i ≤ j → ∀ hj : j ≤ m, ancestorAtLevel₂ Φ (T m x) j hj = T j (ancestorAtLevel₂ Φ x j hj) := by
  intro e
  induction e with
  | zero =>
    intro j hj _ h
    obtain rfl : j = m := by simpa using hj
    rw [ancestorAtLevel_self₂, ancestorAtLevel_self₂]
  | succ e ih =>
    intro j hj hi h
    have hlt : j < m := by omega
    rw [ancestorAtLevel_of_lt Φ _ j hlt, ancestorAtLevel_of_lt Φ _ j hlt, ih (j + 1) (by omega) (by omega) hlt, hT j hi]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cn
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A) (hNL : LevelMatricesCocycle p)
include hNL

theorem tower_subgroup_le_base (j : ℕ) : Φ.V j ≤ Φ.V 0 := (hNL X A Φ.toSc j).2.2.2.2.2.2.1

theorem tower_subgroup_add_le : ∀ (e j : ℕ), Φ.V (j + e) ≤ Φ.V j := by
  intro e
  induction e with
  | zero => intro j; exact le_rfl
  | succ e ih => intro j; exact ((hNL X A Φ.toSc (j + e)).2.2.2.2.2.1).trans (ih j)

theorem tower_subgroup_antitone {j m : ℕ} (h : j ≤ m) : Φ.V m ≤ Φ.V j := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h; exact tower_subgroup_add_le Φ hNL e j

theorem pointAction_eq_self_of_mem (m : ℕ) (v : X.F) (hv : v ∈ Φ.V m) (y : Φ.J m → Φ.C 0) : Φ.nF m v y = y := by
  have h2 := (hNL X A Φ.toSc m).2.1 v hv
  change ((Φ.N m (SemidirectProduct.inl v)).map (Φ.z 0).G.io) *ᵥ y = y
  rw [h2, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem pointAction_mul (m : ℕ) (v v' : X.F) (hv : v ∈ Φ.V 0) (hv' : v' ∈ Φ.V 0) (y : Φ.J m → Φ.C 0) :
    Φ.nF m (v * v') y = Φ.nF m v (Φ.nF m v' y) :=
  (hNL X A Φ.toSc m).2.2.2.2.2.2.2.2.2.1 v hv v' hv' y

theorem pointAction_one (m : ℕ) (y : Φ.J m → Φ.C 0) : Φ.nF m 1 y = y :=
  (hNL X A Φ.toSc m).2.2.2.2.2.2.2.2.2.2.1 y

theorem pointAction_base_coord (m : ℕ) (v : X.F) (hv : v ∈ Φ.V 0) (y : Φ.J m → Φ.C 0) (b : Φ.J 0) :
    Φ.nF m v y (Φ.ι0 m b) = y (Φ.ι0 m b) := by
  have he : SemidirectProduct.inl v ∈ Φ.E0 := ((hNL X A Φ.toSc m).2.2.2.2.1 v).mpr hv
  exact ((hNL X A Φ.toSc m).2.2.1 _ he).2.2.1 y b

theorem pointAction_inv_eq (m : ℕ) (v : X.F) (hv : v ∈ Φ.V 0) (y y' : Φ.J m → Φ.C 0) (h : Φ.nF m v y = y') :
    Φ.nF m v⁻¹ y' = y := by
  rw [← h, ← pointAction_mul Φ hNL m _ _ (inv_mem hv) hv, inv_mul_cancel, pointAction_one Φ hNL]

def levelPointStabiliser (m : ℕ) (y : Φ.J m → Φ.C 0) (j : ℕ) : Subgroup X.F where
  carrier := {v | v ∈ Φ.V j ∧ Φ.nF m v y = y}
  one_mem' := ⟨(Φ.V j).one_mem, pointAction_one Φ hNL m y⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [pointAction_mul Φ hNL m a b (tower_subgroup_le_base Φ hNL j ha.1) (tower_subgroup_le_base Φ hNL j hb.1), hb.2, ha.2]⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, pointAction_inv_eq Φ hNL m a (tower_subgroup_le_base Φ hNL j ha.1) y y ha.2⟩

theorem mem_levelPointStabiliser {m : ℕ} {y : Φ.J m → Φ.C 0} {j : ℕ} {v : X.F} :
    v ∈ levelPointStabiliser Φ hNL m y j ↔ v ∈ Φ.V j ∧ Φ.nF m v y = y := Iff.rfl

theorem levelPointStabiliser_le (m : ℕ) (y : Φ.J m → Φ.C 0) (j : ℕ) : levelPointStabiliser Φ hNL m y j ≤ Φ.V j := fun _ h => h.1

theorem levelPointStabiliser_succ_le (m : ℕ) (y : Φ.J m → Φ.C 0) (j : ℕ) :
    levelPointStabiliser Φ hNL m y (j + 1) ≤ levelPointStabiliser Φ hNL m y j :=
  fun _ h => ⟨(hNL X A Φ.toSc j).2.2.2.2.2.1 h.1, h.2⟩

theorem le_levelPointStabiliser {m j : ℕ} (h : j ≤ m) (y : Φ.J m → Φ.C 0) : Φ.V m ≤ levelPointStabiliser Φ hNL m y j :=
  fun v hv => ⟨tower_subgroup_antitone Φ hNL h hv, pointAction_eq_self_of_mem Φ hNL m v hv y⟩

omit hNL in
theorem tower_isHom_ab (j : ℕ) (i : Fin (Φ.M j).h) : IsHom p (Φ.V j) fun y => (Φ.M j).ab y i := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := (exists_pair_foxDerivationMatrix₂ (Φ.M j))
  exact hP.2.2.1 i

omit hNL in
theorem inv_mul_mem_succ_of_ab_congr₂ (j : ℕ) (r r' : X.F) (hr : r ∈ Φ.V j) (hr' : r' ∈ Φ.V j)
    (h : ∀ i, (p : ℤ_[p]) ^ Φ.k j ∣ (Φ.M j).ab r' i - (Φ.M j).ab r i) : r⁻¹ * r' ∈ Φ.V (j + 1) := by
  refine ((Φ.s j).hV _).mpr ⟨mul_mem (inv_mem hr) hr', fun i => ?_⟩
  have hh := (tower_isHom_ab Φ j i).2
  have h1 : (Φ.M j).ab (r⁻¹ * r') i = (Φ.M j).ab r⁻¹ i + (Φ.M j).ab r' i := hh _ (inv_mem hr) _ hr'
  have h2 : (Φ.M j).ab (r⁻¹ * r) i = (Φ.M j).ab r⁻¹ i + (Φ.M j).ab r i := hh _ (inv_mem hr) _ hr
  have h3 : (Φ.M j).ab (1 * 1) i = (Φ.M j).ab 1 i + (Φ.M j).ab 1 i := hh _ (one_mem _) _ (one_mem _)
  rw [inv_mul_cancel] at h2
  rw [one_mul] at h3
  have h4 : (Φ.M j).ab (r⁻¹ * r') i = (Φ.M j).ab r' i - (Φ.M j).ab r i := by
    rw [h1]; linear_combination -h2 - h3
  rw [h4]; exact h i

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cn
end
