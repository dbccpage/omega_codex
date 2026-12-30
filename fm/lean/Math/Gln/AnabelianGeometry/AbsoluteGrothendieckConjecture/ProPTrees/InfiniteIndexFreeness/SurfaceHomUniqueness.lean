import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.TreeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.Obstruction
namespace AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX
noncomputable section
variable (p : ℕ) [Fact p.Prime]

@[ext] structure fr_H where
  u : ZMod p
  v : ZMod p
  c : ZMod p

variable {p} in
instance fr_H_mul : Mul (fr_H p) := ⟨fun x y => ⟨x.u + y.u, x.v + y.v, x.c + y.c + x.u * y.v⟩⟩
variable {p} in
instance fr_H_one : One (fr_H p) := ⟨⟨0, 0, 0⟩⟩
variable {p} in
instance fr_H_inv : _root_.Inv (fr_H p) := ⟨fun x => ⟨-x.u, -x.v, -x.c + x.u * x.v⟩⟩

section
variable {p}
@[simp] theorem fr_H_mul_u (x y : fr_H p) : (x * y).u = x.u + y.u := rfl
@[simp] theorem fr_H_mul_v (x y : fr_H p) : (x * y).v = x.v + y.v := rfl
@[simp] theorem fr_H_mul_c (x y : fr_H p) : (x * y).c = x.c + y.c + x.u * y.v := rfl
@[simp] theorem fr_H_one_u : (1 : fr_H p).u = 0 := rfl
@[simp] theorem fr_H_one_v : (1 : fr_H p).v = 0 := rfl
@[simp] theorem fr_H_one_c : (1 : fr_H p).c = 0 := rfl
@[simp] theorem fr_H_inv_u (x : fr_H p) : x⁻¹.u = -x.u := rfl
@[simp] theorem fr_H_inv_v (x : fr_H p) : x⁻¹.v = -x.v := rfl
@[simp] theorem fr_H_inv_c (x : fr_H p) : x⁻¹.c = -x.c + x.u * x.v := rfl
end

instance fr_H_group : Group (fr_H p) where
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by ext <;> simp

def fr_H_equiv : fr_H p ≃ ZMod p × ZMod p × ZMod p where
  toFun x := (x.u, x.v, x.c)
  invFun y := ⟨y.1, y.2.1, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance fr_H_finite : Finite (fr_H p) := Finite.of_equiv _ (fr_H_equiv p).symm

theorem fr_H_card : Nat.card (fr_H p) = p ^ 3 := by
  rw [Nat.card_congr (fr_H_equiv p), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

theorem fr_H_pgroup : IsPGroup p (fr_H p) := IsPGroup.of_card (fr_H_card p)

theorem fr_H_comm (x y : fr_H p) : x * y * x⁻¹ * y⁻¹ = ⟨0, 0, x.u * y.v - y.u * x.v⟩ := by
  ext <;> simp <;> ring

theorem fr_H_prod (n : ℕ) : ∀ f : Fin n → ZMod p,
    (List.ofFn fun i => (⟨0, 0, f i⟩ : fr_H p)).prod = ⟨0, 0, ∑ i, f i⟩ := by
  induction n with
  | zero => intro f; simp; rfl
  | succ n ih =>
    intro f
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => f i.succ), Fin.sum_univ_succ]
    ext <;> simp

def fr_Hc : Multiplicative (ZMod p) →* fr_H p where
  toFun c := ⟨0, 0, Multiplicative.toAdd c⟩
  map_one' := rfl
  map_mul' x y := by ext <;> simp

def uCoordinateHom : fr_H p →* Multiplicative (ZMod p) where
  toFun x := Multiplicative.ofAdd x.u
  map_one' := rfl
  map_mul' x y := rfl

def vCoordinateHom : fr_H p →* Multiplicative (ZMod p) where
  toFun x := Multiplicative.ofAdd x.v
  map_one' := rfl
  map_mul' x y := rfl

theorem fr_Hc_zpow (n : ℤ) : (⟨0, 0, 1⟩ : fr_H p) ^ n = ⟨0, 0, (n : ZMod p)⟩ := by
  have e : (⟨0, 0, 1⟩ : fr_H p) = fr_Hc p (Multiplicative.ofAdd 1) := rfl
  rw [e, ← map_zpow, ← ofAdd_zsmul]
  ext <;> simp [fr_Hc]

theorem fr_Hc_npow (n : ℕ) : (⟨0, 0, 1⟩ : fr_H p) ^ n = ⟨0, 0, (n : ZMod p)⟩ := by
  have := fr_Hc_zpow p (n : ℤ)
  rw [zpow_natCast] at this
  rw [this]
  simp

theorem fr_rel_comm {Q : Type} [CommGroup Q] {g : ℕ} (α β : Fin g → Q) :
    (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod = 1 := by
  rw [List.prod_ofFn]
  refine Finset.prod_eq_one (fun i _ => ?_)
  rw [mul_right_comm, mul_inv_cancel_right, mul_inv_cancel]

theorem zpowers_normal_of_central {Q : Type} [Group Q] (c : Q) (hc : ∀ g : Q, g * c = c * g) :
    (Subgroup.zpowers c).Normal := by
  constructor
  intro n hn g
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
  have h : Commute g (c ^ k) := (Commute.zpow_right (hc g) k)
  rw [h.eq, mul_inv_cancel_right]
  exact Subgroup.zpow_mem_zpowers c k

theorem fr_surf_uniq {X : Type} [Group X] [TopologicalSpace X] {g : ℕ} {a b : Fin g → (⊤ : Subgroup X)}
    (hS : SurfSys p ⊤ g a b) {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q)
    (t1 t2 : (⊤ : Subgroup X) →* Q) (h1 : IsLocallyConstant t1) (h2 : IsLocallyConstant t2)
    (ha : ∀ i, t1 (a i) = t2 (a i)) (hb : ∀ i, t1 (b i) = t2 (b i)) : t1 = t2 := by
  have hrel : (List.ofFn fun i => t1 (a i) * t1 (b i) * (t1 (a i))⁻¹ * (t1 (b i))⁻¹).prod = 1 := by
    have e := congrArg t1 hS.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at e
    simpa [Function.comp_def] using e
  obtain ⟨t, -, htu⟩ := hS.2.2 Q hQ (fun i => t1 (a i)) (fun i => t1 (b i)) hrel
  have e1 := htu t1 ⟨h1, fun i => rfl, fun i => rfl⟩
  have e2 := htu t2 ⟨h2, fun i => (ha i).symm, fun i => (hb i).symm⟩
  rw [e1, e2]
end
end AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
