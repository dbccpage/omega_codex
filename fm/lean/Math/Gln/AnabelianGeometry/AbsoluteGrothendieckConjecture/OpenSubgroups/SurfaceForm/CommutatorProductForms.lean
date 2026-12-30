import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section

variable (p : ℕ) [Fact p.Prime]

@[ext] structure h2_Hs (k : ℕ) where
  u1 : ZMod (p ^ k)
  u2 : ZMod (p ^ k)
  v1 : ZMod (p ^ k)
  v2 : ZMod (p ^ k)
  z : ZMod (p ^ k)

variable {p} in
instance h2_Hs_mul (k : ℕ) : Mul (h2_Hs p k) :=
  ⟨fun x y => ⟨x.u1 + y.u1, x.u2 + y.u2, x.v1 + y.v1, x.v2 + y.v2,
    x.z + y.z + (x.u1 * y.v1 + x.u2 * y.v2)⟩⟩
variable {p} in
instance h2_Hs_one (k : ℕ) : One (h2_Hs p k) := ⟨⟨0, 0, 0, 0, 0⟩⟩
variable {p} in
instance h2_Hs_inv (k : ℕ) : _root_.Inv (h2_Hs p k) :=
  ⟨fun x => ⟨-x.u1, -x.u2, -x.v1, -x.v2, -x.z + (x.u1 * x.v1 + x.u2 * x.v2)⟩⟩

section
variable {p} {k : ℕ}
@[simp] theorem h2_Hs_mul_u1 (x y : h2_Hs p k) : (x * y).u1 = x.u1 + y.u1 := rfl
@[simp] theorem h2_Hs_mul_u2 (x y : h2_Hs p k) : (x * y).u2 = x.u2 + y.u2 := rfl
@[simp] theorem h2_Hs_mul_v1 (x y : h2_Hs p k) : (x * y).v1 = x.v1 + y.v1 := rfl
@[simp] theorem h2_Hs_mul_v2 (x y : h2_Hs p k) : (x * y).v2 = x.v2 + y.v2 := rfl
@[simp] theorem h2_Hs_mul_z (x y : h2_Hs p k) :
    (x * y).z = x.z + y.z + (x.u1 * y.v1 + x.u2 * y.v2) := rfl
@[simp] theorem h2_Hs_one_u1 : (1 : h2_Hs p k).u1 = 0 := rfl
@[simp] theorem h2_Hs_one_u2 : (1 : h2_Hs p k).u2 = 0 := rfl
@[simp] theorem h2_Hs_one_v1 : (1 : h2_Hs p k).v1 = 0 := rfl
@[simp] theorem h2_Hs_one_v2 : (1 : h2_Hs p k).v2 = 0 := rfl
@[simp] theorem h2_Hs_one_z : (1 : h2_Hs p k).z = 0 := rfl
@[simp] theorem h2_Hs_inv_u1 (x : h2_Hs p k) : x⁻¹.u1 = -x.u1 := rfl
@[simp] theorem h2_Hs_inv_u2 (x : h2_Hs p k) : x⁻¹.u2 = -x.u2 := rfl
@[simp] theorem h2_Hs_inv_v1 (x : h2_Hs p k) : x⁻¹.v1 = -x.v1 := rfl
@[simp] theorem h2_Hs_inv_v2 (x : h2_Hs p k) : x⁻¹.v2 = -x.v2 := rfl
@[simp] theorem h2_Hs_inv_z (x : h2_Hs p k) :
    x⁻¹.z = -x.z + (x.u1 * x.v1 + x.u2 * x.v2) := rfl
end

instance h2_Hs_group (k : ℕ) : Group (h2_Hs p k) where
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by ext <;> simp <;> ring

def h2_HsEquiv (k : ℕ) :
    h2_Hs p k ≃ ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) where
  toFun x := (x.u1, x.u2, x.v1, x.v2, x.z)
  invFun y := ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance h2_Hs_finite (k : ℕ) : Finite (h2_Hs p k) := Finite.of_equiv _ (h2_HsEquiv p k).symm

theorem h2_Hs_pgroup (k : ℕ) : IsPGroup p (h2_Hs p k) := by
  apply IsPGroup.of_card (n := 5 * k)
  rw [Nat.card_congr (h2_HsEquiv p k), Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_prod, Nat.card_zmod]
  ring

def h2_U1 (k : ℕ) : h2_Hs p k →* Multiplicative (ZMod (p ^ k)) where
  toFun x := Multiplicative.ofAdd x.u1
  map_one' := rfl
  map_mul' _ _ := rfl

def h2_U2 (k : ℕ) : h2_Hs p k →* Multiplicative (ZMod (p ^ k)) where
  toFun x := Multiplicative.ofAdd x.u2
  map_one' := rfl
  map_mul' _ _ := rfl

def h2_V1 (k : ℕ) : h2_Hs p k →* Multiplicative (ZMod (p ^ k)) where
  toFun x := Multiplicative.ofAdd x.v1
  map_one' := rfl
  map_mul' _ _ := rfl

def h2_V2 (k : ℕ) : h2_Hs p k →* Multiplicative (ZMod (p ^ k)) where
  toFun x := Multiplicative.ofAdd x.v2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem h2_Hs_comm {k : ℕ} (x y : h2_Hs p k) :
    x * y * x⁻¹ * y⁻¹ =
      ⟨0, 0, 0, 0, x.u1 * y.v1 + x.u2 * y.v2 - (y.u1 * x.v1 + y.u2 * x.v2)⟩ := by
  ext <;> simp <;> ring

theorem h2_Hs_prod {k : ℕ} (n : ℕ) : ∀ f : Fin n → ZMod (p ^ k),
    (List.ofFn fun i => (⟨0, 0, 0, 0, f i⟩ : h2_Hs p k)).prod = ⟨0, 0, 0, 0, ∑ i, f i⟩ := by
  induction n with
  | zero => intro f; simp; rfl
  | succ n ih =>
    intro f
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => f i.succ), Fin.sum_univ_succ]
    ext <;> simp

section Grp
variable {F : Type} [Group F] [TopologicalSpace F]

def h2_tau (k : ℕ) (l n l' m : F → ℤ_[p]) (x : F) : h2_Hs p k :=
  ⟨PadicInt.toZModPow k (l x), PadicInt.toZModPow k (n x), PadicInt.toZModPow k (l' x),
    PadicInt.toZModPow k (m x), 0⟩

theorem sum_eq_surfaceForm_add_surfaceForm {V : Subgroup F} {g : ℕ} (a b : Fin g → V) (l n l' m : F → ℤ_[p]) :
    (∑ i, (l (a i) * l' (b i) + n (a i) * m (b i) - (l (b i) * l' (a i) + n (b i) * m (a i)))) =
      om p a b l l' + om p a b n m := by
  simp only [om, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem surfaceForm_smul_left {V : Subgroup F} {g : ℕ} (a b : Fin g → V) (s : ℤ_[p]) (l m : F → ℤ_[p]) :
    om p a b (fun x => s * l x) m = s * om p a b l m := by
  simp only [om, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem h2_prod_tau {k : ℕ} {V : Subgroup F} {g : ℕ} (a b : Fin g → V) (l n l' m : F → ℤ_[p]) :
    (List.ofFn fun i => h2_tau p k l n l' m (a i) * h2_tau p k l n l' m (b i) *
      (h2_tau p k l n l' m (a i))⁻¹ * (h2_tau p k l n l' m (b i))⁻¹).prod =
      ⟨0, 0, 0, 0, PadicInt.toZModPow k (om p a b l l' + om p a b n m)⟩ := by
  simp only [h2_Hs_comm]
  rw [h2_Hs_prod, ← sum_eq_surfaceForm_add_surfaceForm, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [h2_tau, map_sub, map_add, map_mul]

theorem h2_coord {V : Subgroup F} {g : ℕ} {a b : Fin g → V} (hS : SurfSys p V g a b) {k : ℕ}
    (t : V →* h2_Hs p k) (ht : IsLocallyConstant t)
    (π : h2_Hs p k →* Multiplicative (ZMod (p ^ k))) {lam : F → ℤ_[p]} (hl : IsHom p V lam)
    (ha : ∀ i, π (t (a i)) = Multiplicative.ofAdd (PadicInt.toZModPow k (lam (a i))))
    (hb : ∀ i, π (t (b i)) = Multiplicative.ofAdd (PadicInt.toZModPow k (lam (b i)))) :
    ∀ x : V, π (t x) = Multiplicative.ofAdd (PadicInt.toZModPow k (lam x)) := by
  have h := zmodHom_ext_of_isAbelianPPowerBasis p (gen_of_surf p hS) (t := π.comp t) (t' := homReductionModPow p hl k)
    (ht.comp π) (red_lc p hl k) (fun i => by
      cases i with
      | inl i => simp only [Sum.elim_inl, MonoidHom.coe_comp, Function.comp_apply, ha, homReductionModPow_apply]
      | inr i => simp only [Sum.elim_inr, MonoidHom.coe_comp, Function.comp_apply, hb, homReductionModPow_apply])
  intro x
  exact DFunLike.congr_fun h x

end Grp
end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2
