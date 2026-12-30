import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.UnipotentRoots

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.C (IsOpenInvariant)
open ProPGrothendieck.SO.U (FrattiniTowerStep FrattiniTowerIntersection)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]}
structure mdB (X : Subgroup Y.Q → Subgroup Y.Q) (O : Subgroup Y.Q) (I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]) : Prop where
  pa : IsDualityPairingFamily I
  oV : ∀ i, IsOpen (FrattiniTowerStep X O i : Set Y.Q)
  nV : ∀ i, ∀ y ∈ O, IsOpenInvariant (conj y) (FrattiniTowerStep X O i)
def mdF (X : Subgroup Y.Q → Subgroup Y.Q) (O : Subgroup Y.Q) (I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]) (y : Y.Q) : ℕ → FrattiniTowerIntersection X O → ℤ_[p] := fun i z => I (FrattiniTowerStep X O i) y z
theorem towerTop_le_floor (i : ℕ) : FrattiniTowerIntersection X O ≤ FrattiniTowerStep X O i := iInf_le _ i
def mdK (κ : MulAut Y.Q) (ke : ∀ i, IsOpenInvariant κ (FrattiniTowerStep X O i)) (y : FrattiniTowerIntersection X O) : FrattiniTowerIntersection X O := ⟨κ y, Subgroup.mem_iInf.2 fun i => ((ke i).2 _).2 (towerTop_le_floor i y.2)⟩
def scaledPullback (κ' : FrattiniTowerIntersection X O → FrattiniTowerIntersection X O) (c : ℤ_[p]) : (ℕ → FrattiniTowerIntersection X O → ℤ_[p]) →ₗ[ℤ_[p]] (ℕ → FrattiniTowerIntersection X O → ℤ_[p]) where
  toFun f i z := c * f i (κ' z)
  map_add' f g := by funext i z; simp [mul_add]
  map_smul' a f := by funext i z; simp [mul_left_comm]
theorem continuous_scaledPullback (κ' : FrattiniTowerIntersection X O → FrattiniTowerIntersection X O) (c : ℤ_[p]) : Continuous (scaledPullback κ' c) :=
  continuous_pi fun i => continuous_pi fun z => continuous_const.mul ((continuous_apply (κ' z)).comp (continuous_apply i))
namespace mdB
variable (B : mdB X O I)
include B
theorem ho (i : ℕ) {z : Y.Q} (h : z ∈ FrattiniTowerStep X O i) : IsZeroExtendedHom (FrattiniTowerStep X O i) (I (FrattiniTowerStep X O i) z) := ((B.pa _ (B.oV i)).1 _).2 ⟨z, h, rfl⟩
theorem an (i : ℕ) (y z : Y.Q) : I (FrattiniTowerStep X O i) y z = -I (FrattiniTowerStep X O i) z y := (B.pa _ (B.oV i)).2.1 y z
theorem iv (i : ℕ) {κ : MulAut Y.Q} {c : ℤ_[p]ˣ} (hm : HasMultiplier₂ κ c) (ke : IsOpenInvariant κ (FrattiniTowerStep X O i)) (y z : Y.Q) : I (FrattiniTowerStep X O i) (κ y) (κ z) = c * I (FrattiniTowerStep X O i) y z :=
  (B.pa _ (B.oV i)).2.2.1 κ c hm ke y z
theorem F_mul {y y' : Y.Q} (h : y ∈ FrattiniTowerIntersection X O) (h' : y' ∈ FrattiniTowerIntersection X O) : mdF X O I (y * y') = mdF X O I y + mdF X O I y' := by
  funext i z
  simp only [mdF, Pi.add_apply]
  rw [B.an, B.an i y, B.an i y', (B.ho i (towerTop_le_floor i z.2)).2.2 _ (towerTop_le_floor i h) _ (towerTop_le_floor i h'), neg_add]
theorem F_one : mdF X O I 1 = 0 := by simpa using B.F_mul (one_mem _) (one_mem _)
theorem F_pow {y : Y.Q} (h : y ∈ FrattiniTowerIntersection X O) (n : ℕ) : mdF X O I (y ^ n) = n • mdF X O I y := by
  induction n with
  | zero => simpa using B.F_one
  | succ n ih => rw [pow_succ, B.F_mul (pow_mem h n) h, ih, succ_nsmul]
theorem F_cont : Continuous fun y : FrattiniTowerIntersection X O => mdF X O I y := continuous_pi fun i => continuous_pi fun z => by
  have : (fun y : FrattiniTowerIntersection X O => mdF X O I y i z) = fun y : FrattiniTowerIntersection X O => -I (FrattiniTowerStep X O i) z y := funext fun y => B.an i _ _
  rw [this]
  exact ((B.ho i (towerTop_le_floor i z.2)).1.comp continuous_subtype_val).neg
theorem cH : CompactSpace (FrattiniTowerIntersection X O) := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun i => (FrattiniTowerStep X O i).isClosed_of_isOpen (B.oV i)))
def M : Submodule ℤ_[p] (ℕ → FrattiniTowerIntersection X O → ℤ_[p]) where
  carrier := Set.range fun y : FrattiniTowerIntersection X O => mdF X O I y
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, B.F_mul a.2 b.2⟩
  zero_mem' := ⟨1, B.F_one⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    have := B.cH
    have cl : IsClosed (Set.range fun y : FrattiniTowerIntersection X O => mdF X O I y) := (isCompact_range B.F_cont).isClosed
    exact PadicInt.denseRange_natCast.induction_on (p := fun c : ℤ_[p] => c • mdF X O I a ∈ Set.range fun y : FrattiniTowerIntersection X O => mdF X O I y) c
      (cl.preimage (f := fun c : ℤ_[p] => c • mdF X O I a) (by fun_prop)) fun n => ⟨a ^ n, by simpa [Nat.cast_smul_eq_nsmul] using B.F_pow a.2 n⟩
def f (y : FrattiniTowerIntersection X O) : B.M := ⟨mdF X O I y, y, rfl⟩
theorem f_sur (m : B.M) : ∃ y, B.f y = m := m.2.imp fun _ h => Subtype.ext h
theorem f_mul (a b : FrattiniTowerIntersection X O) : B.f (a * b) = B.f a + B.f b := Subtype.ext (B.F_mul a.2 b.2)
theorem f_one : B.f 1 = 0 := Subtype.ext B.F_one
theorem f_inv (a : FrattiniTowerIntersection X O) : B.f a⁻¹ = -B.f a := eq_neg_of_add_eq_zero_left (by rw [← B.f_mul, inv_mul_cancel, B.f_one])
theorem f_conj_eq (h w : FrattiniTowerIntersection X O) : B.f (h * w * h⁻¹) = B.f w := by rw [B.f_mul, B.f_mul, B.f_inv]; abel
theorem f_cont : Continuous B.f := B.F_cont.subtype_mk _
theorem cM : CompactSpace B.M := isCompact_iff_compactSpace.1 (by have := B.cH; exact isCompact_range B.F_cont)
theorem f_ext {a b : FrattiniTowerIntersection X O} (h : ∀ i (z : FrattiniTowerIntersection X O), I (FrattiniTowerStep X O i) a z = I (FrattiniTowerStep X O i) b z) : B.f a = B.f b := Subtype.ext (funext fun i => funext fun z => h i z)
theorem e_ext {A A' : Module.End ℤ_[p] B.M} (h : ∀ y, A (B.f y) = A' (B.f y)) : A = A' := LinearMap.ext fun m => by obtain ⟨y, rfl⟩ := B.f_sur m; exact h y
theorem Op_aux {κ : MulAut Y.Q} {c : ℤ_[p]ˣ} (hm : HasMultiplier₂ κ c) (ke : ∀ i, IsOpenInvariant κ (FrattiniTowerStep X O i)) (y : FrattiniTowerIntersection X O) :
    scaledPullback (mdK κ⁻¹ fun i => (ke i).inv) c (mdF X O I y) = mdF X O I (mdK κ ke y) := by
  funext i z
  have := B.iv i hm (ke i) y (κ⁻¹ z)
  rw [MulAut.apply_inv_self] at this
  exact this.symm
def LevelPreservingAction {κ : MulAut Y.Q} {c : ℤ_[p]ˣ} (hm : HasMultiplier₂ κ c) (ke : ∀ i, IsOpenInvariant κ (FrattiniTowerStep X O i)) : Module.End ℤ_[p] B.M :=
  (scaledPullback (mdK κ⁻¹ fun i => (ke i).inv) c).restrict (by rintro _ ⟨y, rfl⟩; exact ⟨mdK κ ke y, (B.Op_aux hm ke y).symm⟩)
theorem Op_f {κ : MulAut Y.Q} {c : ℤ_[p]ˣ} (hm : HasMultiplier₂ κ c) (ke : ∀ i, IsOpenInvariant κ (FrattiniTowerStep X O i)) (y : FrattiniTowerIntersection X O) : B.LevelPreservingAction hm ke (B.f y) = B.f (mdK κ ke y) := Subtype.ext (B.Op_aux hm ke y)
theorem Op_cont {κ : MulAut Y.Q} {c : ℤ_[p]ˣ} (hm : HasMultiplier₂ κ c) (ke : ∀ i, IsOpenInvariant κ (FrattiniTowerStep X O i)) : Continuous (B.LevelPreservingAction hm ke) :=
  ((continuous_scaledPullback _ _).comp continuous_subtype_val).subtype_mk _
def s (m : B.M) : FrattiniTowerIntersection X O := Classical.choose m.2
theorem s_f (m : B.M) : B.f (B.s m) = m := Subtype.ext (Classical.choose_spec m.2)
theorem s_ap (m : B.M) (i : ℕ) (z : FrattiniTowerIntersection X O) : m.1 i z = I (FrattiniTowerStep X O i) (B.s m) z := congrFun (congrFun (congrArg Subtype.val (B.s_f m)).symm i) z
theorem K (i : ℕ) (m m' : B.M) : m.1 i (B.s m') = -(m'.1 i (B.s m)) := by rw [B.s_ap m, B.s_ap m', B.an]
def J (i : ℕ) : B.M →ₗ[ℤ_[p]] B.M →ₗ[ℤ_[p]] ℤ_[p] :=
  LinearMap.mk₂ ℤ_[p] (fun m m' => m.1 i (B.s m')) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun m a b => by rw [B.K, B.K i m a, B.K i m b]; simp; abel) (fun c m a => by rw [B.K, B.K i m a]; simp)
theorem J_ap (i : ℕ) (m m' : B.M) : B.J i m m' = -(m'.1 i (B.s m)) := B.K i m m'
theorem J_f (i : ℕ) (y z : FrattiniTowerIntersection X O) : B.J i (B.f y) (B.f z) = I (FrattiniTowerStep X O i) y z := by
  rw [B.J_ap]
  show -(I (FrattiniTowerStep X O i) z (B.s (B.f y))) = _
  rw [← B.an, ← B.s_ap]
  rfl
end mdB
end ProPGrothendieck.SO.A.B
