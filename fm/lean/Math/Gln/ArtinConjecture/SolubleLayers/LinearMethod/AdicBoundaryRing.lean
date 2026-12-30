import Mathlib
open Filter Topology
noncomputable section
namespace ArtinSoluble.L
variable {R B : Type} [CommRing R] [CommRing B]

def Bdry (I : Ideal R) (T : R) : Type :=
  AdicCompletion (I.map (algebraMap R (Localization.Away T))) (Localization.Away T)

namespace Bdry
variable (I : Ideal R) (T : R)

instance instCommRing : CommRing (Bdry I T) := inferInstanceAs (CommRing (AdicCompletion _ _))

def ofAway : Localization.Away T →+* Bdry I T :=
  algebraMap (Localization.Away T) (AdicCompletion (I.map (algebraMap R (Localization.Away T))) (Localization.Away T))

instance instAlgebra {S : Type} [CommRing S] [Algebra S R] : Algebra S (Bdry I T) :=
  inferInstanceAs (Algebra S (AdicCompletion (I.map (algebraMap R (Localization.Away T))) (Localization.Away T)))

instance instIsScalarTower {S : Type} [CommRing S] [Algebra S R] : IsScalarTower S R (Bdry I T) := .of_algebraMap_eq fun _ => rfl

theorem ofAway_algebraMap (a : R) : ofAway I T (algebraMap R _ a) = algebraMap R _ a := rfl

def ideal : Ideal (Bdry I T) := I.map (algebraMap R _)

theorem isUnit_T : IsUnit (algebraMap R (Bdry I T) T) :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away T) T).map (ofAway I T)

def inv : Bdry I T := ↑(isUnit_T I T).unit⁻¹

@[simp] theorem T_mul_inv : algebraMap R (Bdry I T) T * inv I T = 1 := (isUnit_T I T).mul_val_inv

variable {I T}

theorem lift_aux {J : Ideal B} {f : R →+* B} (hI : I.map f ≤ J) (hT : IsUnit (f T)) (n : ℕ) :
    I.map (algebraMap R (Localization.Away T)) ^ n ≤ (J ^ n).comap (IsLocalization.Away.lift T hT) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_map, IsLocalization.Away.lift_comp]
  exact Ideal.pow_right_mono hI n

theorem exists_lift (J : Ideal B) [IsAdicComplete J B] (f : R →+* B) (hI : I.map f ≤ J) (hT : IsUnit (f T)) :
    ∃ F : Bdry I T →+* B, ∀ a, F (algebraMap R _ a) = f a := by
  let I' := I.map (algebraMap R (Localization.Away T))
  let g : ∀ n, AdicCompletion I' (Localization.Away T) →+* B ⧸ J ^ n := fun n =>
    (Ideal.quotientMap _ _ (lift_aux hI hT n)).comp (AdicCompletion.evalₐ I' n).toRingHom
  have hg : ∀ {m n : ℕ} (h : m ≤ n), (Ideal.Quotient.factorPow J h).comp (g n) = g m := by
    intro m n h
    ext x
    obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I' _ x
    have := congrArg (Ideal.quotientMap _ _ (lift_aux hI hT m)) (AdicCompletion.Ideal.mk_eq_mk I' h s)
    simp only [g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AdicCompletion.evalₐ_mk]
    exact this
  refine ⟨IsAdicComplete.liftRingHom J g hg, fun a => ?_⟩
  refine (IsHausdorff.eq_iff_smodEq (I := J)).2 fun n => ?_
  rw [smul_eq_mul, Ideal.mul_top]
  refine (IsAdicComplete.mk_liftRingHom J g hg n _).trans ?_
  change Ideal.quotientMap _ _ (lift_aux hI hT n) (AdicCompletion.evalₐ I' n
    (algebraMap (Localization.Away T) _ (algebraMap R _ a))) = Ideal.Quotient.mk _ (f a)
  rw [AlgHom.commutes, Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk, IsLocalization.Away.lift_eq]

def lift (J : Ideal B) [IsAdicComplete J B] (f : R →+* B) (hI : I.map f ≤ J) (hT : IsUnit (f T)) : Bdry I T →+* B :=
  (exists_lift J f hI hT).choose

@[simp] theorem lift_algebraMap (J : Ideal B) [IsAdicComplete J B] (f : R →+* B) (hI : I.map f ≤ J)
    (hT : IsUnit (f T)) (a : R) : lift J f hI hT (algebraMap R _ a) = f a := (exists_lift J f hI hT).choose_spec a

variable (T) in
theorem isAdicComplete (h : I.FG) : IsAdicComplete (ideal I T) (Bdry I T) := by
  let I' := I.map (algebraMap R (Localization.Away T))
  have := (IsAdicComplete.map_algebraMap_iff (S := AdicCompletion I' (Localization.Away T)) I'
    (AdicCompletion I' (Localization.Away T))).2 (AdicCompletion.isAdicComplete (h.map _))
  rw [Ideal.map_map] at this
  exact this

instance [IsNoetherianRing R] : IsAdicComplete (ideal I T) (Bdry I T) := isAdicComplete T I.fg_of_isNoetherianRing

structure HasExp (c m : ℕ) (x : Bdry I T) (b : ℕ → R) : Prop where
  mem : ∀ k, b k ∈ I ^ k
  sub_mem : ∀ K, x - ∑ k ∈ Finset.range K, algebraMap R _ (b k) * inv I T ^ (c * k + m) ∈ ideal I T ^ K

def Over (c m : ℕ) (x : Bdry I T) : Prop := ∃ b, HasExp c m x b

def IsOver (x : Bdry I T) : Prop := ∃ c m, Over c m x

structure Null {α : Type} (c : ℕ) (x : α → Bdry I T) : Prop where
  bdd : ∃ m, ∀ i, Over c m (x i)
  null : ∀ j : ℕ, ∀ᶠ i in cofinite, Over c 0 (inv I T ^ j * x i)

open Classical in
def val {C A : Type} [NormedField C] [NormedAddCommGroup A] [NormedSpace C A] (e : R → A) (t : C) (x : Bdry I T) : A :=
  if h : IsOver x then
    ∑' k, (t ^ (Nat.find h * k + (Nat.find_spec h).choose))⁻¹ • e ((Nat.find_spec h).choose_spec.choose k)
  else 0

def OrderZero (x : Bdry I T) : Prop := ∃ u : Rˣ, x - algebraMap R _ u ∈ ideal I T

def Balanced (x y : Bdry I T) : Prop := OrderZero (x * y)

def Primitive (x : Bdry I T) : Prop := x ∉ (ideal I T).radical

end Bdry
end ArtinSoluble.L
