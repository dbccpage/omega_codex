import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements

namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelProjectivity
noncomputable section
variable {P R : Type} [Group P] [CommRing R]

@[ext] structure CupProductExtension (ζ : Multiplicative R →* Subgroup.center P) : Type where
  x : P
  a : R
  b : R

variable (ζ : Multiplicative R →* Subgroup.center P)
def pz (r : R) : P := ζ (Multiplicative.ofAdd r)
theorem pz_zero_eq_one : pz ζ 0 = 1 := congrArg Subtype.val ζ.map_one
theorem mul_centralPow_mul_mul_centralPow (x y : P) (r s : R) : x * pz ζ r * (y * pz ζ s) = x * y * pz ζ (r + s) := by
  have h1 : pz ζ (r + s) = pz ζ r * pz ζ s := congrArg Subtype.val (ζ.map_mul _ _)
  have h2 : y * pz ζ r = pz ζ r * y := Subgroup.mem_center_iff.1 (ζ (Multiplicative.ofAdd r)).2 y
  rw [h1, mul_assoc x (pz ζ r), ← mul_assoc (pz ζ r), ← h2]
  simp only [mul_assoc]
theorem mul_pz_mul_mul_pz (x y : P) (r s : R) : x * pz ζ r * y * pz ζ s = x * y * pz ζ (r + s) := by
  rw [mul_assoc (x * pz ζ r), mul_centralPow_mul_mul_centralPow]
theorem mul_pz_mul_pz (x : P) (r s : R) : x * pz ζ r * pz ζ s = x * pz ζ (r + s) := by
  have := mul_centralPow_mul_mul_centralPow ζ x 1 r s
  rwa [one_mul, mul_one] at this
theorem mul_paren_mul_pz_mul_pz (x y : P) (r s : R) : x * (y * pz ζ r) * pz ζ s = x * y * pz ζ (r + s) := by
  rw [← mul_assoc, mul_pz_mul_pz]

instance : Mul (CupProductExtension ζ) := ⟨fun h k => ⟨h.x * k.x * pz ζ (h.a * k.b), h.a + k.a, h.b + k.b⟩⟩
instance : One (CupProductExtension ζ) := ⟨⟨1, 0, 0⟩⟩
instance : _root_.Inv (CupProductExtension ζ) := ⟨fun h => ⟨h.x⁻¹ * pz ζ (h.a * h.b), -h.a, -h.b⟩⟩
variable {ζ}
theorem cupProductExtension_mul_def (h k : CupProductExtension ζ) : h * k = ⟨h.x * k.x * pz ζ (h.a * k.b), h.a + k.a, h.b + k.b⟩ := rfl
theorem cupProductExtension_one_def : (1 : CupProductExtension ζ) = ⟨1, 0, 0⟩ := rfl
theorem cupProductExtension_inv_def (h : CupProductExtension ζ) : h⁻¹ = ⟨h.x⁻¹ * pz ζ (h.a * h.b), -h.a, -h.b⟩ := rfl
instance : Group (CupProductExtension ζ) := Group.ofLeftAxioms
  (fun h k l => by
    simp only [cupProductExtension_mul_def]
    refine CupProductExtension.ext ?_ (add_assoc _ _ _) (add_assoc _ _ _)
    dsimp only
    rw [mul_pz_mul_mul_pz, mul_paren_mul_pz_mul_pz, mul_assoc h.x]
    congr 2
    ring)
  (fun h => by
    simp only [cupProductExtension_mul_def, cupProductExtension_one_def]
    refine CupProductExtension.ext ?_ (zero_add _) (zero_add _)
    simp [pz_zero_eq_one])
  (fun h => by
    simp only [cupProductExtension_mul_def, cupProductExtension_one_def, cupProductExtension_inv_def]
    refine CupProductExtension.ext ?_ (neg_add_cancel _) (neg_add_cancel _)
    dsimp only
    rw [mul_pz_mul_mul_pz]
    simp [pz_zero_eq_one])

theorem cupProductExtension_commutator (h k : CupProductExtension ζ) :
    h * k * h⁻¹ * k⁻¹ = ⟨h.x * k.x * h.x⁻¹ * k.x⁻¹ * pz ζ (h.a * k.b - k.a * h.b), 0, 0⟩ := by
  simp only [cupProductExtension_mul_def, cupProductExtension_inv_def]
  refine CupProductExtension.ext ?_ (by ring) (by ring)
  dsimp only
  simp only [mul_centralPow_mul_mul_centralPow, mul_pz_mul_pz]
  congr 2
  ring

theorem cupProductExtension_prod_commutator (g : ℕ) (h k : Fin g → CupProductExtension ζ) :
    (List.ofFn fun i => h i * k i * (h i)⁻¹ * (k i)⁻¹).prod =
      ⟨(List.ofFn fun i => (h i).x * (k i).x * (h i).x⁻¹ * (k i).x⁻¹).prod *
        pz ζ (∑ i : Fin g, ((h i).a * (k i).b - (k i).a * (h i).b)), 0, 0⟩ := by
  induction g with
  | zero => simp [pz_zero_eq_one, cupProductExtension_one_def]
  | succ g ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, cupProductExtension_commutator, cupProductExtension_mul_def, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    refine CupProductExtension.ext ?_ (add_zero _) (add_zero _)
    dsimp only
    rw [mul_centralPow_mul_mul_centralPow, zero_mul, pz_zero_eq_one, mul_one]

def hzE : CupProductExtension ζ ≃ P × R × R := ⟨fun h => (h.x, h.a, h.b), fun t => ⟨t.1, t.2.1, t.2.2⟩, fun _ => rfl, fun _ => rfl⟩
def hzA : CupProductExtension ζ →* Multiplicative R := MonoidHom.mk' (fun h => Multiplicative.ofAdd h.a) fun _ _ => rfl
def hzQ {Q : Type} [Group Q] (q : P →* Q) (hq : ∀ r : R, q (pz ζ r) = 1) : CupProductExtension ζ →* Q :=
  MonoidHom.mk' (fun h => q h.x) fun h k => by
    show q (h.x * k.x * pz ζ (h.a * k.b)) = _
    rw [map_mul, map_mul, hq, mul_one]

end
end AbsoluteGrothendieck.ClosedGroupLevels.LevelProjectivity
