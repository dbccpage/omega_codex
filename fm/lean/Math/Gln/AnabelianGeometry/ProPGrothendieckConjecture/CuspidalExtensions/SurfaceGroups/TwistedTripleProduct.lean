import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

@[ext] structure TwistedTripleGroup {R D : Type} [CommRing R] [Group D] (ζ : Multiplicative R →* Subgroup.center D) where
  d : D
  e : R
  m : R

section
variable {R D : Type} [CommRing R] [Group D] (ζ : Multiplicative R →* Subgroup.center D)
def centralCharacter (r : R) : D := ζ (ofAdd r)
theorem centralCharacter_add (r s : R) : centralCharacter ζ (r + s) = centralCharacter ζ r * centralCharacter ζ s := by simp [centralCharacter, ofAdd_add]
theorem centralCharacter_zero : centralCharacter ζ 0 = 1 := by simp [centralCharacter]
theorem centralCharacter_comm (d : D) (r : R) : d * centralCharacter ζ r = centralCharacter ζ r * d := Subgroup.mem_center_iff.1 (ζ (ofAdd r)).2 d
theorem centralCharacter_mul_mul (r s : R) (d d' : D) : centralCharacter ζ r * d * (centralCharacter ζ s * d') = centralCharacter ζ (r + s) * (d * d') := by
  rw [centralCharacter_add, mul_assoc, ← mul_assoc d, centralCharacter_comm ζ d s]; simp only [mul_assoc]
theorem centralCharacter_mul_assoc (r s : R) (d : D) : centralCharacter ζ r * (centralCharacter ζ s * d) = centralCharacter ζ (r + s) * d := by
  rw [centralCharacter_add, mul_assoc]

instance twistedTriple_mul : Mul (TwistedTripleGroup ζ) := ⟨fun x y => ⟨centralCharacter ζ (x.e * y.m) * (x.d * y.d), x.e + y.e, x.m + y.m⟩⟩
instance twistedTriple_one : One (TwistedTripleGroup ζ) := ⟨⟨1, 0, 0⟩⟩
instance twistedTriple_inv : Inv (TwistedTripleGroup ζ) := ⟨fun x => ⟨centralCharacter ζ (x.e * x.m) * x.d⁻¹, -x.e, -x.m⟩⟩
theorem twistedTripleGroup_mul_def (x y : TwistedTripleGroup ζ) : x * y = ⟨centralCharacter ζ (x.e * y.m) * (x.d * y.d), x.e + y.e, x.m + y.m⟩ := rfl
theorem twistedTripleGroup_one_def : (1 : TwistedTripleGroup ζ) = ⟨1, 0, 0⟩ := rfl
theorem twistedTripleGroup_inv_def (x : TwistedTripleGroup ζ) : x⁻¹ = ⟨centralCharacter ζ (x.e * x.m) * x.d⁻¹, -x.e, -x.m⟩ := rfl

instance twistedTriple_group : Group (TwistedTripleGroup ζ) := Group.ofLeftAxioms
  (fun x y w => by
    simp only [twistedTripleGroup_mul_def]
    ext
    · have h : ∀ s, x.d * (centralCharacter ζ s * (y.d * w.d)) = centralCharacter ζ s * (x.d * (y.d * w.d)) := fun s => by
        rw [← mul_assoc, centralCharacter_comm ζ x.d, mul_assoc]
      simp only [mul_assoc, h, centralCharacter_mul_assoc]
      congr 2; ring
    · simp [add_assoc]
    · simp [add_assoc])
  (fun x => by simp [twistedTripleGroup_mul_def, twistedTripleGroup_one_def, centralCharacter_zero])
  (fun x => by simp [twistedTripleGroup_mul_def, twistedTripleGroup_one_def, twistedTripleGroup_inv_def, ← centralCharacter_add, centralCharacter_zero])

theorem twistedTripleGroup_commutator (x y : TwistedTripleGroup ζ) : x * y * x⁻¹ * y⁻¹ = ⟨centralCharacter ζ (x.e * y.m - y.e * x.m) * (x.d * y.d * x.d⁻¹ * y.d⁻¹), 0, 0⟩ := by
  simp only [twistedTripleGroup_mul_def, twistedTripleGroup_inv_def, centralCharacter_mul_mul, centralCharacter_mul_assoc]
  ext
  · simp only
    congr 2; ring
  · simp
  · simp

theorem twistedTripleGroup_relator {g : ℕ} (a b : Fin g → TwistedTripleGroup ζ) (c : Fin 0 → TwistedTripleGroup ζ) (c' : Fin 0 → D) :
    rel a b c = ⟨centralCharacter ζ (∑ i, ((a i).e * (b i).m - (b i).e * (a i).m)) * rel (fun i => (a i).d) (fun i => (b i).d) c', 0, 0⟩ := by
  simp only [rel, List.ofFn_zero, List.prod_nil, mul_one]
  induction g with
  | zero => simp [centralCharacter_zero, twistedTripleGroup_one_def]
  | succ g ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, twistedTripleGroup_commutator, twistedTripleGroup_mul_def]
    simp [centralCharacter_mul_mul, centralCharacter_zero]

def twistedTripleEquivProd : TwistedTripleGroup ζ ≃ D × R × R := ⟨fun x => (x.d, x.e, x.m), fun x => ⟨x.1, x.2.1, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩
end
end ProPGrothendieck.CuspidalExtension
