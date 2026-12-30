import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.Freeness

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
open Classical
noncomputable section

@[ext] structure permWreathProduct (X A : Type) where
  f : X → A
  σ : Equiv.Perm X

section
variable {X A : Type} [AddCommGroup A]

instance instMulPermWreathProduct : Mul (permWreathProduct X A) := ⟨fun x y => ⟨fun v => x.f v + y.f (x.σ⁻¹ v), x.σ * y.σ⟩⟩
instance instOnePermWreathProduct : One (permWreathProduct X A) := ⟨⟨0, 1⟩⟩
instance instInvPermWreathProduct : Inv (permWreathProduct X A) := ⟨fun x => ⟨fun v => -x.f (x.σ v), x.σ⁻¹⟩⟩

@[simp] theorem permWreathProduct_mul_f (x y : permWreathProduct X A) (v : X) : (x * y).f v = x.f v + y.f (x.σ⁻¹ v) := rfl
@[simp] theorem mul_σ (x y : permWreathProduct X A) : (x * y).σ = x.σ * y.σ := rfl
@[simp] theorem permWreathProduct_one_f (v : X) : (1 : permWreathProduct X A).f v = 0 := rfl
@[simp] theorem one_σ : (1 : permWreathProduct X A).σ = 1 := rfl
@[simp] theorem permWreathProduct_inv_f (x : permWreathProduct X A) (v : X) : x⁻¹.f v = -x.f (x.σ v) := rfl
@[simp] theorem inv_σ (x : permWreathProduct X A) : x⁻¹.σ = x.σ⁻¹ := rfl

instance instGroupPermWreathProduct : Group (permWreathProduct X A) where
  mul_assoc x y z := by
    refine permWreathProduct.ext ?_ ?_
    · funext v; simp [mul_inv_rev, Equiv.Perm.mul_apply, add_assoc]
    · simp [mul_assoc]
  one_mul x := by
    refine permWreathProduct.ext ?_ ?_
    · funext v; simp
    · simp
  mul_one x := by
    refine permWreathProduct.ext ?_ ?_
    · funext v; simp
    · simp
  inv_mul_cancel x := by
    refine permWreathProduct.ext ?_ ?_
    · funext v; simp
    · simp

def wreathEquivProd (X A : Type) : permWreathProduct X A ≃ (X → A) × Equiv.Perm X where
  toFun x := (x.f, x.σ)
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFinitePermWreathProduct [Finite X] [Finite A] : Finite (permWreathProduct X A) := Finite.of_equiv _ (wreathEquivProd X A).symm

def wreathPermHom : permWreathProduct X A →* Equiv.Perm X where
  toFun x := x.σ
  map_one' := rfl
  map_mul' _ _ := rfl

def wreathMap {B : Type} [AddCommGroup B] (φ : A →+ B) : permWreathProduct X A →* permWreathProduct X B where
  toFun x := ⟨fun v => φ (x.f v), x.σ⟩
  map_one' := by
    refine permWreathProduct.ext ?_ rfl
    funext v; show φ 0 = 0; simp
  map_mul' x y := by
    refine permWreathProduct.ext ?_ rfl
    funext v; show φ (x.f v + y.f (x.σ⁻¹ v)) = φ (x.f v) + φ (y.f (x.σ⁻¹ v)); simp

def wreathZeroFunctionSubgroup : Subgroup (permWreathProduct X A) where
  carrier := {w | w.f = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    funext v; simp [ha, hb]
  one_mem' := by show (1 : permWreathProduct X A).f = 0; rfl
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    funext v; simp [ha]

theorem permWreathProduct_list_prod_f_eq_zero (L : List (permWreathProduct X A)) (h : ∀ w ∈ L, w.f = 0) : L.prod.f = 0 := by
  have := (wreathZeroFunctionSubgroup (X := X) (A := A)).list_prod_mem (l := L) h
  exact this

theorem permWreathProduct_ofFn_prod_f : ∀ {k : ℕ} (C : Fin k → permWreathProduct X A) (s : Fin k → Equiv.Perm X), (∀ j : Fin k, (C j).σ = s j) →
    ∀ i : Fin k, (∀ j : Fin k, j ≠ i → (C j).f = 0) → ∀ v : X,
    ((List.ofFn C).prod).f v = (C i).f ((Fin.partialProd s i.castSucc)⁻¹ v)
  | 0, _, _, _, i, _, _ => i.elim0
  | k + 1, C, s, hs, i, h, v => by
    rw [List.ofFn_succ, List.prod_cons, permWreathProduct_mul_f]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · have hP : (List.ofFn fun j : Fin k => C j.succ).prod.f = 0 := permWreathProduct_list_prod_f_eq_zero _ (by
        intro w hw
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hw
        exact h _ (Fin.succ_ne_zero j))
      rw [hP]; simp [Fin.partialProd_zero]
    · have h0 : (C 0).f = 0 := h 0 (Fin.succ_ne_zero i').symm
      rw [h0, Pi.zero_apply, zero_add,
        permWreathProduct_ofFn_prod_f (fun j => C j.succ) (fun j => s j.succ) (fun j => hs _) i'
          (fun j hj => h _ (fun e => hj (Fin.succ_injective _ e))) _]
      congr 1
      rw [← Fin.succ_castSucc, Fin.partialProd_succ', ← hs 0]
      simp [mul_inv_rev, Equiv.Perm.mul_apply]
      rfl

theorem permWreathProduct_pow_perm (M : permWreathProduct X A) (k : ℕ) : (M ^ k).σ = M.σ ^ k := by
  show wreathPermHom (M ^ k) = wreathPermHom M ^ k
  exact map_pow _ _ _

theorem permWreathProduct_pow_f (M : permWreathProduct X A) (k : ℕ) (v : X) :
    (M ^ k).f v = ∑ j ∈ Finset.range k, M.f ((M.σ ^ j)⁻¹ v) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, permWreathProduct_mul_f, ih, Finset.sum_range_succ, permWreathProduct_pow_perm]

theorem permWreathProduct_conj_f (T M : permWreathProduct X A) (v : X) (h : M.σ (T.σ⁻¹ v) = T.σ⁻¹ v) :
    (T * M * T⁻¹).f v = M.f (T.σ⁻¹ v) := by
  have h2 : M.σ⁻¹ (T.σ⁻¹ v) = T.σ⁻¹ v := by rw [Equiv.Perm.inv_eq_iff_eq]; exact h.symm
  have h3 : T.σ (T.σ⁻¹ v) = v := by rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  simp only [permWreathProduct_mul_f, permWreathProduct_inv_f, mul_σ, mul_inv_rev, Equiv.Perm.mul_apply, h2, h3]
  abel

theorem single_perm [DecidableEq X] (π : Equiv.Perm X) (v : X) (c0 : A) :
    (fun w : X => (Pi.single v c0 : X → A) (π⁻¹ w)) = (Pi.single (π v) c0 : X → A) := by
  funext w
  simp only [Pi.single_apply, Equiv.Perm.inv_eq_iff_eq]

end
end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
