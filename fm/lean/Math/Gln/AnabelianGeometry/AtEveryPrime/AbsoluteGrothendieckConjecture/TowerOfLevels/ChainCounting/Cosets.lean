import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Cosets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement


namespace AbsoluteGrothendieck.W77.ChainCounting
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.W77 Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A) (hNL : LevelMatricesCocycleAtEveryPrime p)
include hNL

theorem levelSubgroup_le_zero₆_atEveryPrime (j : ℕ) : Φ.V j ≤ Φ.V 0 := (hNL X A Φ.toScAtEveryPrime j).2.2.2.2.2.2.1

theorem levelSubgroup_add_le₄_atEveryPrime : ∀ (e j : ℕ), Φ.V (j + e) ≤ Φ.V j := by
  intro e
  induction e with
  | zero => intro j; exact le_rfl
  | succ e ih => intro j; exact ((hNL X A Φ.toScAtEveryPrime (j + e)).2.2.2.2.2.1).trans (ih j)

theorem levelSubgroup_le_of_le₂_atEveryPrime {j m : ℕ} (h : j ≤ m) : Φ.V m ≤ Φ.V j := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h; exact levelSubgroup_add_le₄_atEveryPrime Φ hNL e j

theorem nF_eq_self_of_mem_atEveryPrime (m : ℕ) (v : X.F) (hv : v ∈ Φ.V m) (y : Φ.J m → Φ.C 0) : Φ.nF m v y = y := by
  have h2 := (hNL X A Φ.toScAtEveryPrime m).2.1 v hv
  change ((Φ.N m (SemidirectProduct.inl v)).map (Φ.z 0).G.io) *ᵥ y = y
  rw [h2, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem nF_mul₂_atEveryPrime (m : ℕ) (v v' : X.F) (hv : v ∈ Φ.V 0) (hv' : v' ∈ Φ.V 0) (y : Φ.J m → Φ.C 0) :
    Φ.nF m (v * v') y = Φ.nF m v (Φ.nF m v' y) :=
  (hNL X A Φ.toScAtEveryPrime m).2.2.2.2.2.2.2.2.2.1 v hv v' hv' y

theorem nF_one₂_atEveryPrime (m : ℕ) (y : Φ.J m → Φ.C 0) : Φ.nF m 1 y = y :=
  (hNL X A Φ.toScAtEveryPrime m).2.2.2.2.2.2.2.2.2.2.1 y

theorem nF_apply_iota0₂_atEveryPrime (m : ℕ) (v : X.F) (hv : v ∈ Φ.V 0) (y : Φ.J m → Φ.C 0) (b : Φ.J 0) :
    Φ.nF m v y (Φ.ι0 m b) = y (Φ.ι0 m b) := by
  have he : SemidirectProduct.inl v ∈ Φ.E0 := ((hNL X A Φ.toScAtEveryPrime m).2.2.2.2.1 v).mpr hv
  exact ((hNL X A Φ.toScAtEveryPrime m).2.2.1 _ he).2.2.1 y b

theorem nF_inv_of_eq_atEveryPrime (m : ℕ) (v : X.F) (hv : v ∈ Φ.V 0) (y y' : Φ.J m → Φ.C 0) (h : Φ.nF m v y = y') :
    Φ.nF m v⁻¹ y' = y := by
  rw [← h, ← nF_mul₂_atEveryPrime Φ hNL m _ _ (inv_mem hv) hv, inv_mul_cancel, nF_one₂_atEveryPrime Φ hNL]

def pointStabilizer₂AtEveryPrime (m : ℕ) (y : Φ.J m → Φ.C 0) (j : ℕ) : Subgroup X.F where
  carrier := {v | v ∈ Φ.V j ∧ Φ.nF m v y = y}
  one_mem' := ⟨(Φ.V j).one_mem, nF_one₂_atEveryPrime Φ hNL m y⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [nF_mul₂_atEveryPrime Φ hNL m a b (levelSubgroup_le_zero₆_atEveryPrime Φ hNL j ha.1) (levelSubgroup_le_zero₆_atEveryPrime Φ hNL j hb.1), hb.2, ha.2]⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, nF_inv_of_eq_atEveryPrime Φ hNL m a (levelSubgroup_le_zero₆_atEveryPrime Φ hNL j ha.1) y y ha.2⟩

theorem mem_pointStabilizer_atEveryPrime {m : ℕ} {y : Φ.J m → Φ.C 0} {j : ℕ} {v : X.F} :
    v ∈ pointStabilizer₂AtEveryPrime Φ hNL m y j ↔ v ∈ Φ.V j ∧ Φ.nF m v y = y := Iff.rfl

theorem pointStabilizer_le_atEveryPrime (m : ℕ) (y : Φ.J m → Φ.C 0) (j : ℕ) : pointStabilizer₂AtEveryPrime Φ hNL m y j ≤ Φ.V j := fun _ h => h.1

theorem pointStabilizer_succ_le_atEveryPrime (m : ℕ) (y : Φ.J m → Φ.C 0) (j : ℕ) :
    pointStabilizer₂AtEveryPrime Φ hNL m y (j + 1) ≤ pointStabilizer₂AtEveryPrime Φ hNL m y j :=
  fun _ h => ⟨(hNL X A Φ.toScAtEveryPrime j).2.2.2.2.2.1 h.1, h.2⟩

theorem levelSubgroup_le_pointStabilizer_atEveryPrime {m j : ℕ} (h : j ≤ m) (y : Φ.J m → Φ.C 0) : Φ.V m ≤ pointStabilizer₂AtEveryPrime Φ hNL m y j :=
  fun v hv => ⟨levelSubgroup_le_of_le₂_atEveryPrime Φ hNL h hv, nF_eq_self_of_mem_atEveryPrime Φ hNL m v hv y⟩

omit hNL in
theorem isHom_level_ab₂_atEveryPrime (j : ℕ) (i : Fin (Φ.M j).h) : IsHom p (Φ.V j) fun y => (Φ.M j).ab y i := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := (Φ.M j).ex
  exact hP.2.2.1 i

omit hNL in
theorem inv_mul_mem_succ_of_ab_congr₄_atEveryPrime (j : ℕ) (r r' : X.F) (hr : r ∈ Φ.V j) (hr' : r' ∈ Φ.V j)
    (h : ∀ i, (p : ℤ_[p]) ^ Φ.k j ∣ (Φ.M j).ab r' i - (Φ.M j).ab r i) : r⁻¹ * r' ∈ Φ.V (j + 1) := by
  refine ((Φ.s j).hV _).mpr ⟨mul_mem (inv_mem hr) hr', fun i => ?_⟩
  have hh := (isHom_level_ab₂_atEveryPrime Φ j i).2
  have h1 : (Φ.M j).ab (r⁻¹ * r') i = (Φ.M j).ab r⁻¹ i + (Φ.M j).ab r' i := hh _ (inv_mem hr) _ hr'
  have h2 : (Φ.M j).ab (r⁻¹ * r) i = (Φ.M j).ab r⁻¹ i + (Φ.M j).ab r i := hh _ (inv_mem hr) _ hr
  have h3 : (Φ.M j).ab (1 * 1) i = (Φ.M j).ab 1 i + (Φ.M j).ab 1 i := hh _ (one_mem _) _ (one_mem _)
  rw [inv_mul_cancel] at h2
  rw [one_mul] at h3
  have h4 : (Φ.M j).ab (r⁻¹ * r') i = (Φ.M j).ab r' i - (Φ.M j).ab r i := by
    rw [h1]; linear_combination -h2 - h3
  rw [h4]; exact h i

end

end AbsoluteGrothendieck.W77.ChainCounting
