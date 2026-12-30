import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.ExtVanishing
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.PerfectPolynomials
noncomputable section
open CategoryTheory TensorProduct
namespace ArtinAllFields.GammaSpaceModel.Witt

section
variable (k : Type) [CommRing k]

abbrev tensMod : ModuleCat.{0} k × ModuleCat.{0} k ⥤ ModuleCat.{0} k where
  obj X := .of k (X.1 ⊗[k] X.2)
  map f := ModuleCat.ofHom (TensorProduct.map f.1.hom f.2.hom)
  map_id _ := ModuleCat.hom_ext (ext' fun _ _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (ext' fun _ _ => rfl)

abbrev seqMod : ModuleCat.{0} k := .of k (ℕ →₀ k)

variable {k}

def seqEquiv (E : ModuleCat.{0} k) : (seqMod k ⟶ E) ≃ (ℕ → E) where
  toFun v i := v.hom (.single i 1)
  invFun x := ModuleCat.ofHom (Finsupp.linearCombination k x)
  left_inv v := by ext; simp
  right_inv x := by ext; simp
end

theorem exists_fix {k : Type} [Field k] (E : ModuleCat.{0} k) {ι : Type} [Countable ι] (v : ι → (seqMod k ⟶ E)) :
    ∃ (a : E ⟶ seqMod k) (b : seqMod k ⟶ E), ∀ i, v i ≫ a ≫ b = v i := by
  obtain ⟨x, hx⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range fun i : ι × ℕ => seqEquiv E (v i.1) i.2)
  obtain ⟨b, rfl⟩ := (seqEquiv E).surjective x
  obtain ⟨s, hs⟩ := b.hom.rangeRestrict.exists_rightInverse_of_surjective b.hom.range_rangeRestrict
  obtain ⟨a, rfl⟩ := s.exists_extend
  refine ⟨ModuleCat.ofHom a, b, fun i => (seqEquiv E).injective (funext fun n => ?_)⟩
  obtain ⟨m, hm⟩ := hx ⟨(i, n), rfl⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hs ⟨seqEquiv E (v i) n, _, hm⟩)

theorem nonempty_res_tens (k : Type) [Field k] : Nonempty (Res (seqMod k, seqMod k) (tensMod k)) := by
  refine nonempty_res _ (fun E s => ?_) fun E N h x => ?_
  · obtain ⟨a, b, h⟩ := exists_fix E.1 fun v : s => v.1.1
    obtain ⟨a', b', h'⟩ := exists_fix E.2 fun v : s => v.1.2
    exact ⟨(a, a'), (b, b'), fun v hv => Prod.ext (h ⟨v, hv⟩) (h' ⟨v, hv⟩)⟩
  · induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y a b => exact add_mem a b
    | tmul x y => simpa [seqEquiv] using h ((seqEquiv _).symm fun _ => x, (seqEquiv _).symm fun _ => y) (.single 0 1 ⊗ₜ .single 0 1)

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A] [CharP A p] [PerfectRing A p] [Algebra (ZMod p) A] {P : MeanSpace p}

namespace FreeData
variable (D : FreeData p A P)

def η : seqMod (ZMod p) ⟶ .of _ P := (seqEquiv _).symm D.y

theorem η_comp {E : ModuleCat.{0} (ZMod p)} (f : .of _ P ⟶ E) : seqEquiv _ (D.η ≫ f) = fun i => f.hom (D.y i) := by
  ext i; simp [η, seqEquiv]

def subHom (v : seqMod (ZMod p) ⟶ .of _ A) : ModuleCat.of (ZMod p) A ⟶ .of _ A := ModuleCat.ofHom (D.sub (seqEquiv _ v)).toLinearMap

theorem η_subHom (v) : (D.η ≫ ModuleCat.ofHom D.ι.f) ≫ D.subHom v = v :=
  (seqEquiv _).injective (by rw [Category.assoc, η_comp]; exact funext (D.sub_y _))

theorem subHom_subHom (v w) : D.subHom (v ≫ D.subHom w) = D.subHom v ≫ D.subHom w :=
  ModuleCat.hom_ext (LinearMap.ext (D.sub_sub (seqEquiv _ v) (seqEquiv _ w)))

variable (p) in
def mulHom (a : A) : ModuleCat.of (ZMod p) A ⟶ .of _ A := ModuleCat.ofHom (LinearMap.mulLeft _ a)

theorem mulHom_subHom (a w) : mulHom p a ≫ D.subHom w = D.subHom w ≫ mulHom p (D.sub (seqEquiv _ w) a) :=
  ModuleCat.hom_ext (LinearMap.ext (map_mul (D.sub _) a))

def ring : FreeRing (tensMod (ZMod p)) (seqMod _, seqMod _) (.of _ A, .of _ A) (A × A) (A ⊗[ZMod p] A) where
  η := (D.η ≫ ModuleCat.ofHom D.ι.f, D.η ≫ ModuleCat.ofHom D.ι.f)
  sub v := (D.subHom v.1, D.subHom v.2)
  η_sub v := Prod.ext (D.η_subHom v.1) (D.η_subHom v.2)
  sub_sub v w := Prod.ext (D.subHom_subHom v.1 w.1) (D.subHom_subHom v.2 w.2)
  mul m := (mulHom p m.1, mulHom p m.2)
  mul_sub m w := ⟨(_, _), Prod.ext (D.mulHom_subHom m.1 w.1) (D.mulHom_subHom m.2 w.2)⟩
  perfect := (bijective_frobenius A p).prodMap (bijective_frobenius A p)
  e := ((seqEquiv (.of _ A)).prodCongr (seqEquiv (.of _ A))).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm
  e_mul _ _ _ := rfl
  θ := .refl _ _
  reduced := by
    have := MeanSpace.perfect_tensor (p := p) A A
    exact (isReduced_iff_pow_one_lt p hp.out.one_lt).2 fun x h => pow_inj p (by rw [h, zero_pow hp.out.ne_zero])
  Φ := MonoidAlgebra.lift _ _ _ ⟨⟨fun m => m.1 ⊗ₜ m.2, rfl⟩, fun _ _ => (Algebra.TensorProduct.tmul_mul_tmul ..).symm⟩
  surj x := by
    induction x with
    | zero => exact ⟨0, map_zero _⟩
    | add x y a b => obtain ⟨a, rfl⟩ := a; obtain ⟨b, rfl⟩ := b; exact ⟨a + b, map_add ..⟩
    | tmul x y => exact ⟨.single (x, y) 1, by simp⟩
  θ_mul m x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y a b => simp only [map_add, a, b, mul_add]
    | tmul x y => simp [mulHom]
  one := by
    let o := (seqEquiv (.of (ZMod p) A)).symm fun _ => 1
    have h (w) : o ≫ D.subHom w = o := (seqEquiv _).injective (by ext i; simp [o, seqEquiv, subHom])
    exact ⟨(o, o), .single 0 1 ⊗ₜ .single 0 1, fun w => Prod.ext (h w.1) (h w.2), by simp [o, seqEquiv]; rfl⟩

theorem univ' (X : MeanSpace p) : Function.Bijective fun f : P ⟶ X => D.η ≫ ModuleCat.ofHom f.f := by
  rw [← (seqEquiv _).comp_bijective]
  simpa [Function.comp_def, η_comp] using D.univ X

theorem subHom_π (g : P ⟶ P) : D.subHom ((D.η ≫ ModuleCat.ofHom g.f) ≫ ModuleCat.ofHom D.ι.f) ≫ ModuleCat.ofHom D.π =
    ModuleCat.ofHom D.π ≫ ModuleCat.ofHom g.f := by
  rw [subHom, Category.assoc, η_comp]
  exact ModuleCat.hom_ext (LinearMap.ext (D.π_sub g))

def pair : FreePair (tensMod (ZMod p)) (seqMod _, seqMod _) (A × A) (A ⊗[ZMod p] A) ((MeanSpace.toMod p).prod (MeanSpace.toMod p))
    (P, P) (.ofRing p A, .ofRing p A) where
  S := D.ring
  sub w := ⟨(MeanSpace.ofAlgHom (D.sub (seqEquiv _ w.1)), MeanSpace.ofAlgHom (D.sub (seqEquiv _ w.2))), rfl⟩
  mul m := ⟨(MeanSpace.mulLeft m.1, MeanSpace.mulLeft m.2), rfl⟩
  η := (D.η, D.η)
  univ X := (D.univ' X.1).prodMap (D.univ' X.2)
  ι := (D.ι, D.ι)
  η_ι := rfl
  π := (ModuleCat.ofHom D.π, ModuleCat.ofHom D.π)
  ι_π := Prod.ext (ModuleCat.hom_ext (LinearMap.ext D.π_ι)) (ModuleCat.hom_ext (LinearMap.ext D.π_ι))
  sub_π g := Prod.ext (D.subHom_π g.1) (D.subHom_π g.2)

end FreeData

abbrev sq {α : Type} (m : α → MeanSpace p) : InducedCategory (MeanSpace p) m × InducedCategory (MeanSpace p) m ⥤ MeanSpace p :=
  (inducedFunctor m).prod (inducedFunctor m) ⋙ MeanSpace.tensorF p

def Rigid {C : Type} [SmallCategory C] (V : C ⥤ ModuleCat.{0} (ZMod p)) : Prop :=
  ∀ [HasExt.{1} (C ⥤ ModuleCat.{0} (ZMod p))] (n : ℕ) (x : Abelian.Ext.{1} V V (n + 1)), x = 0

variable (p) in
theorem exists_rigid : ∃ s : Bool → MeanSpace p, ∀ (α : Type) (m : α → MeanSpace p), Rigid (sq (Sum.elim m s) ⋙ MeanSpace.toMod p) := by
  obtain ⟨A, _, _, _, x, h⟩ := exists_isPerfPoly p
  have := ZMod.algebra A p
  obtain ⟨P, ⟨D⟩⟩ : ∃ P, Nonempty (FreeData p A P) := ⟨_, h.freeData⟩
  obtain ⟨R⟩ := nonempty_res_tens (ZMod p)
  refine ⟨(cond · P (.ofRing p A)), fun α m _ n => ?_⟩
  let G := inducedFunctor (Sum.elim m (cond · P (.ofRing p A)))
  exact (FreePair.comap (G.prod G) ⟨fun f => (InducedCategory.homMk f.1, InducedCategory.homMk f.2), fun _ => rfl, fun _ => rfl⟩
    (P := (Sum.inr true, Sum.inr true)) (A := (Sum.inr false, Sum.inr false)) D.pair).ext_eq_zero R n

end ArtinAllFields.GammaSpaceModel.Witt
