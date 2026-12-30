import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.Defs
noncomputable section
namespace ArtinAllFields.ComplexKTheory.Simp
open CategoryTheory Limits Filter SSet.Subcomplex

variable {X Y Z Z' : SSet.{0}} [X.Finite] [Y.Finite]

scoped instance instFiniteToSSetValSubcomplex (A : FinSub Z) : A.1.toSSet.Finite := A.2

abbrev ran (a : X ⟶ Z) : FinSub Z := ⟨range a, inferInstance⟩

abbrev union (A B : FinSub Z) : FinSub Z := ⟨A.1 ⊔ B.1, by
  rw [sup_eq_iSup, SSet.finite_iSup_iff]; rintro (_ | _); exacts [B.2, A.2]⟩

scoped instance : Nonempty (FinSub Z) := ⟨ran (initial.to Z)⟩
scoped instance : IsDirectedOrder (FinSub Z) := ⟨fun A B => ⟨union A B, le_sup_left (a := A.1), le_sup_right (a := A.1)⟩⟩

theorem ev_factor (a : X ⟶ Z) : ∀ᶠ A : FinSub Z in atTop, ∃ k, k ≫ A.1.ι = a :=
  (eventually_ge_atTop (ran a)).mono fun _ h => ⟨SSet.Subcomplex.lift a h, rfl⟩

structure FinFun (R : Type) [CommRing R] where
  obj : ∀ (X : SSet.{0}) [X.Finite], ModuleCat.{0} R
  map : ∀ {X Y : SSet.{0}} [X.Finite] [Y.Finite], (X ⟶ Y) → obj X →ₗ[R] obj Y
  map_id : ∀ {X : SSet.{0}} [X.Finite] x, map (𝟙 X) x = x
  map_map : ∀ {X Y Z : SSet.{0}} [X.Finite] [Y.Finite] [Z.Finite] (f : X ⟶ Y) (g : Y ⟶ Z) x, map g (map f x) = map (f ≫ g) x

variable {R : Type} [CommRing R] (F : FinFun R)

structure FinitaryExtension where
  L : SSet.{0} ⥤ ModuleCat.{0} R
  of : ∀ {X Z : SSet.{0}} [X.Finite], (X ⟶ Z) → F.obj X →ₗ[R] L.obj Z
  of_map : ∀ {X Y Z : SSet.{0}} [X.Finite] [Y.Finite] (f : X ⟶ Y) (a : Y ⟶ Z) x, of a (F.map f x) = of (f ≫ a) x
  map_of : ∀ {X Y Z : SSet.{0}} [X.Finite] (a : X ⟶ Y) (f : Y ⟶ Z) x, L.map f (of a x) = of (a ≫ f) x
  exists_of : ∀ {Z} w, ∃ (A : FinSub Z) (x : _), of A.1.ι x = w
  exists_zero : ∀ {Z} (A : FinSub Z) x, of A.1.ι x = 0 → ∃ (B : FinSub Z) (h : A.1 ≤ B.1), F.map (SSet.Subcomplex.homOfLE h) x = 0

namespace FinFun
open Classical

abbrev tr (Z : SSet.{0}) (A B : FinSub Z) (h : A ≤ B) : F.obj A.1 →ₗ[R] F.obj B.1 := F.map (SSet.Subcomplex.homOfLE h)

instance : DirectedSystem (fun A : FinSub Z => F.obj A.1) (F.tr Z · · ·) :=
  ⟨fun _ x => F.map_id x, fun _ _ _ _ _ x => F.map_map _ _ x⟩

abbrev Lim (Z : SSet.{0}) := Module.DirectLimit (fun A : FinSub Z => F.obj A.1) (F.tr Z)

def inc (a : X ⟶ Z) : F.obj X →ₗ[R] F.Lim Z := Module.DirectLimit.of R _ _ (F.tr Z) (ran a) ∘ₗ F.map (toRange a)

theorem inc_eq (A : FinSub Z) (k : X ⟶ A.1) (x) : F.inc (k ≫ A.1.ι) x = Module.DirectLimit.of R _ _ (F.tr Z) A (F.map k x) := by
  have h : ran (k ≫ A.1.ι) ≤ A := by rintro n _ ⟨y, rfl⟩; exact (k.app n y).2
  refine (Module.DirectLimit.of_f (f := F.tr Z) (hij := h)).symm.trans ?_
  congr 1; exact F.map_map _ _ _

theorem inc_ι (A : FinSub Z) (x) : F.inc A.1.ι x = Module.DirectLimit.of R _ _ (F.tr Z) A x := by
  simpa [F.map_id] using F.inc_eq A (𝟙 _) x

theorem inc_map (f : X ⟶ Y) (a : Y ⟶ Z) (x) : F.inc a (F.map f x) = F.inc (f ≫ a) x := by
  have := F.inc_eq (ran a) (f ≫ toRange a) x
  rw [← F.map_map] at this; exact this.symm

theorem exists_inc (w : F.Lim Z) : ∃ (A : FinSub Z) (x : _), F.inc A.1.ι x = w := by
  simpa only [inc_ι] using Module.DirectLimit.exists_of w

def push (f : Z ⟶ Z') : F.Lim Z →ₗ[R] F.Lim Z' :=
  Module.DirectLimit.lift R _ _ _ (fun A => F.inc (A.1.ι ≫ f)) fun _ _ _ _ => F.inc_map _ _ _

theorem push_inc (a : X ⟶ Z) (f : Z ⟶ Z') (x) : F.push f (F.inc a x) = F.inc (a ≫ f) x :=
  (Module.DirectLimit.lift_of (f := F.tr Z) _ _ _).trans (F.inc_map _ _ _)

def colimitExtension : FinitaryExtension F where
  L.obj Z := .of R (F.Lim Z)
  L.map f := ModuleCat.ofHom (F.push f)
  L.map_id Z := ModuleCat.hom_ext <| LinearMap.ext fun w => by obtain ⟨A, x, rfl⟩ := F.exists_inc w; simp [push_inc]
  L.map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun w => by obtain ⟨A, x, rfl⟩ := F.exists_inc w; simp [push_inc]
  of := F.inc
  of_map := F.inc_map
  map_of := F.push_inc
  exists_of := F.exists_inc
  exists_zero A x h := Module.DirectLimit.of.zero_exact ((F.inc_ι A x).symm.trans h)

end FinFun

namespace FinitaryExtension
variable {F} (E : FinitaryExtension F)

theorem ev_of (w : E.L.obj Z) : ∀ᶠ A : FinSub Z in atTop, ∃ x, E.of A.1.ι x = w := by
  obtain ⟨A, x, rfl⟩ := E.exists_of w
  filter_upwards [ev_factor A.1.ι] with B ⟨k, hk⟩
  exact ⟨F.map k x, by rw [E.of_map, hk]⟩

theorem ev_zero {a : X ⟶ Z} {x} (h : E.of a x = 0) : ∀ᶠ A : FinSub Z in atTop, ∀ k, k ≫ A.1.ι = a → F.map k x = 0 := by
  obtain ⟨A, k, rfl⟩ := (ev_factor a).exists
  obtain ⟨B, hB, h⟩ := E.exists_zero A (F.map k x) (by rwa [E.of_map])
  filter_upwards [ev_factor B.1.ι] with C ⟨l, hl⟩ m hm
  obtain rfl : m = k ≫ SSet.Subcomplex.homOfLE hB ≫ l := by rw [← cancel_mono C.1.ι]; simp [hm, hl]
  rw [← F.map_map, ← F.map_map, h, map_zero]

theorem ev_eq {a : X ⟶ Z} {b : Y ⟶ Z} {x y} (h : E.of a x = E.of b y) :
    ∀ᶠ A : FinSub Z in atTop, ∀ k l, k ≫ A.1.ι = a → l ≫ A.1.ι = b → F.map k x = F.map l y := by
  obtain ⟨A, ⟨a, rfl⟩, b, rfl⟩ := ((ev_factor a).and (ev_factor b)).exists
  rw [← E.of_map, ← E.of_map, ← sub_eq_zero, ← map_sub] at h
  filter_upwards [ev_factor A.1.ι, E.ev_zero h] with C ⟨m, hm⟩ h k l hk hl
  obtain rfl : k = a ≫ m := by rw [← cancel_mono C.1.ι]; simp [hm, hk]
  obtain rfl : l = b ≫ m := by rw [← cancel_mono C.1.ι]; simp [hm, hl]
  simpa [F.map_map, sub_eq_zero] using h m hm

theorem bijective_of : Function.Bijective (E.of (𝟙 X)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x h => ?_, fun w => ?_⟩
  · obtain ⟨A, ⟨k, hk⟩, h⟩ := ((ev_factor (𝟙 X)).and (E.ev_zero h)).exists
    rw [← F.map_id x, ← hk, ← F.map_map, h k hk, map_zero]
  · obtain ⟨A, x, rfl⟩ := E.exists_of w
    exact ⟨F.map A.1.ι x, E.of_map _ _ _⟩

theorem isIso_map (f : X ⟶ Y) (h : Function.Bijective (F.map f)) : IsIso (E.L.map f) := by
  rw [ConcreteCategory.isIso_iff_bijective, ← Function.Bijective.of_comp_iff _ E.bijective_of]
  convert E.bijective_of.comp h using 1
  ext x; simp [E.map_of, E.of_map]

theorem finitary : PreservesFilteredColimits E.L := by
  refine ⟨fun J _ _ => ⟨fun {D} => ⟨fun {c} hc => ⟨isColimitOfReflects (forget _) (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)⟩⟩⟩⟩
  · intro w
    obtain ⟨A, x, rfl⟩ := E.exists_of (Z := c.pt) w
    obtain ⟨j, q, hq⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc A.1.ι
    exact ⟨j, E.of q x, ((E.map_of q (c.ι.app j) x).trans (congrArg (E.of · x) hq)).symm⟩
  · intro i (x : E.L.obj (D.obj i)) (y : E.L.obj (D.obj i)) (h : E.L.map (c.ι.app i) x = E.L.map (c.ι.app i) y)
    obtain ⟨A, z, hz⟩ := E.exists_of (x - y)
    rw [← sub_eq_zero, ← map_sub, ← hz, E.map_of] at h
    obtain ⟨B, ⟨k, hk⟩, h⟩ := ((ev_factor (A.1.ι ≫ c.ι.app i)).and (E.ev_zero h)).exists
    obtain ⟨j, q, hq⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (X := B.1.toSSet) hc B.1.ι
    obtain ⟨l, u, v, huv⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hc A.1.ι (k ≫ q) (by rw [Category.assoc, hq]; exact hk.symm)
    refine ⟨l, u, (?_ : E.L.map (D.map u) x = E.L.map (D.map u) y)⟩
    rw [← sub_eq_zero, ← map_sub, ← hz, E.map_of, huv, Category.assoc, ← E.of_map, h k hk, map_zero]

theorem exists_desc {ι M : Type} [AddCommGroup M] [Module R M] {l : Filter ι} [l.NeBot] {A : ι → FinSub Z} (hA : Tendsto A l atTop)
    (φ : ∀ t, F.obj (A t).1 →ₗ[R] M) (h : ∀ t, ∀ᶠ t' in l, ∃ k, k ≫ (A t').1.ι = (A t).1.ι ∧ ∀ x, φ t' (F.map k x) = φ t x) :
    ∃ ψ : E.L.obj Z →ₗ[R] M, ∀ t x, ψ (E.of (A t).1.ι x) = φ t x := by
  have (w : _) : ∃ m, ∀ t x, E.of (A t).1.ι x = w → m = φ t x := by
    obtain ⟨t, x, rfl⟩ := (hA.eventually (E.ev_of w)).exists
    refine ⟨φ t x, fun t' x' e => ?_⟩
    obtain ⟨r, ⟨k, hk, h₁⟩, ⟨k', hk', h₂⟩, e⟩ := ((h t).and ((h t').and (hA.eventually (E.ev_eq e)))).exists
    rw [← h₁, ← h₂, e k' k hk' hk]
  choose ψ hψ using this
  replace hψ := fun t x => hψ _ t x rfl
  refine ⟨⟨⟨ψ, fun w w' => ?_⟩, fun c w => ?_⟩, hψ⟩
  · obtain ⟨t, ⟨x, rfl⟩, y, rfl⟩ := (hA.eventually ((E.ev_of w).and (E.ev_of w'))).exists
    rw [← map_add, hψ, hψ, hψ, map_add]
  · obtain ⟨t, x, rfl⟩ := (hA.eventually (E.ev_of w)).exists
    change ψ _ = c • ψ _
    rw [← map_smul, hψ, hψ, map_smul]

end FinitaryExtension
end ArtinAllFields.ComplexKTheory.Simp
