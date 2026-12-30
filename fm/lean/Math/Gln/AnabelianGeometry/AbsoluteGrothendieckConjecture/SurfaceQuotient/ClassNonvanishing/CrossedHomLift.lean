import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ClassNonvanishing.DifferenceEquation

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def cl_sh (g : Multiplicative (ZMod (p ^ 2))) : MulAut (Multiplicative (ZMod (p ^ 2) → ZMod p)) where
  toFun n := Multiplicative.ofAdd (fun a => n.toAdd (a - g.toAdd))
  invFun n := Multiplicative.ofAdd (fun a => n.toAdd (a + g.toAdd))
  left_inv n := by
    apply Multiplicative.toAdd.injective; funext a; simp
  right_inv n := by
    apply Multiplicative.toAdd.injective; funext a; simp
  map_mul' _ _ := rfl

def translationActionOnFunctions : Multiplicative (ZMod (p ^ 2)) →* MulAut (Multiplicative (ZMod (p ^ 2) → ZMod p)) where
  toFun := cl_sh p
  map_one' := by
    refine MulEquiv.ext fun n => ?_
    apply Multiplicative.toAdd.injective; funext a; simp [cl_sh]
  map_mul' g h := by
    refine MulEquiv.ext fun n => ?_
    apply Multiplicative.toAdd.injective; funext a
    simp only [cl_sh, MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.mul_apply, toAdd_ofAdd, toAdd_mul]
    abel_nf

theorem cl_sh_apply (g : Multiplicative (ZMod (p ^ 2))) (n : Multiplicative (ZMod (p ^ 2) → ZMod p))
    (a : ZMod (p ^ 2)) : (translationActionOnFunctions p g n).toAdd a = n.toAdd (a - g.toAdd) := rfl

abbrev cl_P := SemidirectProduct (Multiplicative (ZMod (p ^ 2) → ZMod p)) (Multiplicative (ZMod (p ^ 2))) (translationActionOnFunctions p)

def wreathProductEquivProd : cl_P p ≃ (Multiplicative (ZMod (p ^ 2) → ZMod p)) × (Multiplicative (ZMod (p ^ 2))) :=
  ⟨fun x => (x.left, x.right), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

instance cl_P_fin : Finite (cl_P p) := Finite.of_equiv _ (wreathProductEquivProd p).symm

theorem isPGroup_wreathProduct : IsPGroup p (cl_P p) := by
  apply IsPGroup.of_card (n := p ^ 2 + 2)
  rw [Nat.card_congr (wreathProductEquivProd p), Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_zmod, pow_add]

theorem isPGroup_multiplicative_zmod_sq : IsPGroup p (Multiplicative (ZMod (p ^ 2))) := by
  apply IsPGroup.of_card (n := 2)
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem isPGroup_multiplicative_zmod₉ : IsPGroup p (Multiplicative (ZMod p)) := by
  apply IsPGroup.of_card (n := 1)
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one]

theorem cl_lift {Φ : Type} [Group Φ] [TopologicalSpace Φ] {B : Subgroup Φ} (hB : IsFreeProP p B)
    (lam : B →* Multiplicative (ZMod (p ^ 2))) (hl : IsLocallyConstant lam) (ch : B → ZMod p)
    (hc : IsLocallyConstant ch) (hch : ∀ y z : B, ch (y * z) = ch y + ch z) :
    ∃ ph : B → ZMod (p ^ 2) → ZMod p, IsLocallyConstant ph ∧
      (∀ y z : B, ∀ a, ph (y * z) a = ph y a + ph z (a - (lam y).toAdd)) ∧
      ∀ y, ∑ a, ph y a = ch y := by
  obtain ⟨h, x, hFS⟩ := hB
  obtain ⟨ρ, ⟨hρl, hρa⟩, -⟩ := hFS (cl_P p) (isPGroup_wreathProduct p)
    (fun i => ⟨Multiplicative.ofAdd (fun c => if c = 0 then ch (x i) else 0), lam (x i)⟩)
  have hright : ∀ y, (ρ y).right = lam y := by
    obtain ⟨t0, -, hu⟩ := hFS (Multiplicative (ZMod (p ^ 2))) (isPGroup_multiplicative_zmod_sq p) (fun i => lam (x i))
    have e1 := hu (SemidirectProduct.rightHom.comp ρ)
      ⟨hρl.comp SemidirectProduct.rightHom, fun i => by simp [hρa]⟩
    have e2 := hu lam ⟨hl, fun i => rfl⟩
    intro y
    have := DFunLike.congr_fun (e1.trans e2.symm) y
    simpa using this
  let ph : B → ZMod (p ^ 2) → ZMod p := fun y => Multiplicative.toAdd (ρ y).left
  have hx : ∀ y z : B, ∀ a, ph (y * z) a = ph y a + ph z (a - (lam y).toAdd) := by
    intro y z a
    simp only [ph, map_mul, SemidirectProduct.mul_left, toAdd_mul, Pi.add_apply]
    rw [cl_sh_apply, hright]
  refine ⟨ph, hρl.comp (fun q => Multiplicative.toAdd q.left), hx, ?_⟩
  have hs : ∀ y z : B, ∑ a, ph (y * z) a = ∑ a, ph y a + ∑ a, ph z a := by
    intro y z
    simp only [hx, Finset.sum_add_distrib]
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight (lam y).toAdd) _ _ (fun a => rfl)
  have h1 : ∑ a, ph 1 a = 0 := by
    simp [ph]
  have hc1 : ch 1 = 0 := by
    have := hch 1 1
    simpa using this
  let A : B →* Multiplicative (ZMod p) :=
    { toFun := fun y => Multiplicative.ofAdd (∑ a, ph y a)
      map_one' := by simp only [h1, ofAdd_zero]
      map_mul' := fun y z => by simp only [hs, ofAdd_add] }
  let C : B →* Multiplicative (ZMod p) :=
    { toFun := fun y => Multiplicative.ofAdd (ch y)
      map_one' := by simp only [hc1, ofAdd_zero]
      map_mul' := fun y z => by simp only [hch, ofAdd_add] }
  obtain ⟨t0, -, hu⟩ := hFS (Multiplicative (ZMod p)) (isPGroup_multiplicative_zmod₉ p) (fun i => Multiplicative.ofAdd (ch (x i)))
  have e1 := hu A ⟨(hρl.comp (fun q => Multiplicative.toAdd q.left)).comp
      (fun f : ZMod (p ^ 2) → ZMod p => Multiplicative.ofAdd (∑ a, f a)), fun i => ?_⟩
  · have e2 := hu C ⟨hc.comp Multiplicative.ofAdd, fun i => rfl⟩
    intro y
    exact Multiplicative.ofAdd.injective (DFunLike.congr_fun (e1.trans e2.symm) y)
  · simp only [A, MonoidHom.coe_mk, OneHom.coe_mk, ph, hρa]
    simp

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
