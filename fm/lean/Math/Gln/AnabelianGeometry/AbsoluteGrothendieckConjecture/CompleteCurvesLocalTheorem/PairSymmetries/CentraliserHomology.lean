import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Pr
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section

@[ext] structure He (R : Type) where
  a : R
  b : R
  c : R
  deriving Fintype

variable {R : Type} [CommRing R]
instance : Mul (He R) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One (He R) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (He R) := ⟨fun x => ⟨-x.a, -x.b, x.a * x.b - x.c⟩⟩
theorem heisenberg_mul_def (x y : He R) : x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl
theorem he_one : (1 : He R) = ⟨0, 0, 0⟩ := rfl
theorem heisenberg_inv_def (x : He R) : x⁻¹ = ⟨-x.a, -x.b, x.a * x.b - x.c⟩ := rfl
instance instGroupHe : Group (He R) := Group.ofLeftAxioms
  (fun x y z => by ext <;> simp only [heisenberg_mul_def] <;> ring)
  (fun x => by ext <;> simp [heisenberg_mul_def, he_one]) (fun x => by ext <;> simp [heisenberg_mul_def, he_one, heisenberg_inv_def])
theorem heisenberg_exists_pow_eq (x : He R) (n : ℕ) : ∃ w : R, x ^ n = ⟨n * x.a, n * x.b, n * x.c + w * (x.a * x.b)⟩ ∧
    2 * w = n * (n - 1) := by
  induction n with
  | zero => exact ⟨0, by simp [he_one], by simp⟩
  | succ n ih =>
    obtain ⟨w, h1, h2⟩ := ih
    refine ⟨w + n, ?_, by push_cast; linear_combination h2⟩
    rw [pow_succ, h1, heisenberg_mul_def]
    ext <;> simp only <;> push_cast <;> ring

variable {p : ℕ} [Fact p.Prime]
theorem heisenberg_zmod_isPGroup (N : ℕ) : IsPGroup p (He (ZMod (p ^ N))) := by
  refine IsPGroup.of_card (n := 3 * N) ?_
  have e : He (ZMod (p ^ N)) ≃ ZMod (p ^ N) × ZMod (p ^ N) × ZMod (p ^ N) :=
    ⟨fun x => (x.a, x.b, x.c), fun y => ⟨y.1, y.2.1, y.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

theorem exists_hom_pow_mul_eq_zero_of_centralises {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {g : ℕ} {a b : Fin g → V}
    (hS : SurfSys p V g a b) (N k : ℕ) (κ : V) (hc : ∀ i, κ * a i ^ p ^ k = a i ^ p ^ k * κ) (j : Fin g)
    (s t : Fin g → ZMod (p ^ N)) (hs : s j = 0) (ht : t j = 0) :
    ∃ f : V →* Multiplicative (ZMod (p ^ N)), IsLocallyConstant f ∧ (∀ i, f (a i) = Multiplicative.ofAdd (s i)) ∧
      (∀ i, f (b i) = Multiplicative.ofAdd (t i)) ∧ (p : ZMod (p ^ N)) ^ k * Multiplicative.toAdd (f κ) = 0 := by
  classical
  have : NeZero (p ^ N) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨φ, ⟨h1, h2, h3⟩, -⟩ := hS.2.2 (He (ZMod (p ^ N))) (heisenberg_zmod_isPGroup N)
    (fun i => ⟨s i, if i = j then 1 else 0, 0⟩) (fun i => ⟨t i, 0, 0⟩) (by
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      by_cases h : i = j
      · subst h
        ext <;> simp [heisenberg_mul_def, heisenberg_inv_def, he_one, hs, ht]
      · ext <;> simp [heisenberg_mul_def, heisenberg_inv_def, he_one, h])
  let q : He (ZMod (p ^ N)) →* Multiplicative (ZMod (p ^ N)) :=
    ⟨⟨fun x => Multiplicative.ofAdd x.a, rfl⟩, fun _ _ => rfl⟩
  refine ⟨q.comp φ, h1.comp q, fun i => by simp [q, h2], fun i => by simp [q, h3], ?_⟩
  have e := congrArg (fun x => (φ x).c) (hc j)
  obtain ⟨w, hw, -⟩ := heisenberg_exists_pow_eq (φ (a j)) (p ^ k)
  simp only [map_mul, map_pow] at e
  rw [hw] at e
  simp only [heisenberg_mul_def, h2, hs, if_true] at e
  simp only [q, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  push_cast at e
  linear_combination e

theorem hom_eq_zero_of_centralises_pow {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {g : ℕ} {a b : Fin g → V}
    (hS : SurfSys p V g a b) (k : ℕ) (κ : V) (hc : ∀ i, κ * a i ^ p ^ k = a i ^ p ^ k * κ)
    (l : F → ℤ_[p]) (hl : IsHom p V l) : l κ = 0 := by
  classical
  have hp : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine (mul_eq_zero.1 (PadicInt.ext_of_toZModPow.1 fun N => ?_ : (p : ℤ_[p]) ^ k * l κ = 0)).resolve_left hp
  have : NeZero (p ^ N) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hg := hS.1
  let j0 : Fin g := ⟨0, by omega⟩
  let j1 : Fin g := ⟨1, by omega⟩
  have hj : j1 ≠ j0 := fun h => by simpa [j0, j1] using congrArg Fin.val h
  let r : F → ZMod (p ^ N) := fun v => PadicInt.toZModPow N (l v)
  obtain ⟨f1, c1, a1, b1, e1⟩ := exists_hom_pow_mul_eq_zero_of_centralises hS N k κ hc j1 (fun i => if i = j0 then r (a i) else 0)
    (fun i => if i = j0 then r (b i) else 0) (if_neg hj) (if_neg hj)
  obtain ⟨f2, c2, a2, b2, e2⟩ := exists_hom_pow_mul_eq_zero_of_centralises hS N k κ hc j0 (fun i => if i = j0 then 0 else r (a i))
    (fun i => if i = j0 then 0 else r (b i)) (if_pos rfl) (if_pos rfl)
  let f : V →* Multiplicative (ZMod (p ^ N)) := MonoidHom.mk' (fun v => Multiplicative.ofAdd (r v)) fun u v => by
    simp only [r, Subgroup.coe_mul, hl.2 _ u.2 _ v.2, map_add, ofAdd_add]
  have cf : IsLocallyConstant f :=
    ((AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.isLocallyConstant_toZModPow₃ N).comp_continuous hl.1.domRestrict).comp Multiplicative.ofAdd
  have hP : IsPGroup p (Multiplicative (ZMod (p ^ N))) := IsPGroup.of_card (n := N) (by simp)
  have hu := (hS.2.2 _ hP (fun i => f (a i)) (fun i => f (b i)) (by
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    simp [mul_assoc])).unique (y₁ := f) (y₂ := f1 * f2) ⟨cf, fun _ => rfl, fun _ => rfl⟩
    ⟨c1.mul c2, fun i => by by_cases h : i = j0 <;> simp [a1, a2, h, f],
      fun i => by by_cases h : i = j0 <;> simp [b1, b2, h, f]⟩
  have e : r κ = Multiplicative.toAdd (f1 κ) + Multiplicative.toAdd (f2 κ) :=
    congrArg Multiplicative.toAdd (DFunLike.congr_fun hu κ)
  rw [map_mul, map_pow, map_natCast, map_zero]
  change _ * r κ = 0
  rw [e, mul_add, e1, e2, add_zero]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Pr
