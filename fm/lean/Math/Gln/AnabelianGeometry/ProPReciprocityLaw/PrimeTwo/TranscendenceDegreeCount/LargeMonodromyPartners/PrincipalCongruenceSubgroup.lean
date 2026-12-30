import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.LevelGroup
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Profinite
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Theta
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Symplectic.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Partners
open Matrix ProP.Family ProP.Count ProP.Index.Continuation
open ProP.Motives.Adelic (ofForms toForms_mulVec ofForms_ofInt theta_eq_realTheta)

variable {g : ℕ} {Ω : Mat g ℂ} {U : GL (Fin (g + g)) ℤ}

variable (g) in
def congruenceGroup : Subgroup (GL (Fin (g + g)) ℤ) :=
  symplectic g ⊓ ((Int.castRingHom (ZMod 32)).mapMatrix.toMonoidHom.comp (Units.coeHom _)).ker

theorem mem_congruenceGroup :
    U ∈ congruenceGroup g ↔ HasMultiplier U.val 1 ∧ U.val.map (Int.castRingHom (ZMod 32)) = 1 := by
  rw [HasMultiplier, one_smul]
  rfl

theorem exists_theta_mulVec {V X : Mat (g + g) ℤ} (hV : HasMultiplier V 1) (hX : V = 1 + (2 : ℤ) • X)
    (hΩ : IsPeriodMatrix Ω) : ∃ Ω', IsPeriodMatrix Ω' ∧ ∃ κ ≠ 0,
      ∀ x, theta Ω' (V.map (Int.cast : ℤ → ℝ) *ᵥ x) = κ * theta Ω x := by
  obtain ⟨γ, rfl⟩ := ofForms.surjective V
  obtain ⟨X, rfl⟩ := ofForms.surjective X
  replace hX : γ = 1 + (2 : ℤ) • X := ofForms.injective (by rwa [map_add, _root_.map_smul, map_one])
  obtain ⟨hΩ', κ, hκ, -, law, -⟩ := Forms.Siegel.transformation 2 (Fin g) γ
    ⟨Varieties.Profinite.scales_iff_riemannForm.2 hV, fun y => by
      rw [hX, Units.val_one, one_mul]
      exact Forms.Siegel.Approximation.two_dvd_of_congr .one X y⟩ Ω hΩ
  refine ⟨_, hΩ', κ, hκ, fun x => ?_⟩
  rw [theta_eq_realTheta, theta_eq_realTheta, ← ofForms_ofInt, toForms_mulVec]
  exact law _

theorem coord_eq_of_characteristic (x : Fin (g + g) → ℝ) (β : Quarter g) (w : Fin (g + g) → ℤ) {b}
    (hb : b = (fun i => ((β i : ℕ) : ℝ) / 4) + Int.cast ∘ fun i => 8 * w i) :
    coord Ω x β = Complex.exp (Real.pi * Complex.I * riemannPairing b x) * theta Ω (x + b) := by
  rw [hb, ← add_assoc, Reduction.theta_add_intCast, ← mul_assoc, ← Complex.exp_add, coord, riemannPairing_apply]
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨∑ i, (32 * w (Fin.castAdd g i) * w (Fin.natAdd g i) -
    (β (Fin.castAdd g i) : ℕ) * w (Fin.natAdd g i) + (β (Fin.natAdd g i) : ℕ) * w (Fin.castAdd g i)), ?_⟩
  simp only [Reduction.dotProduct_riemannForm_mulVec, Pi.add_apply, Function.comp_apply]
  push_cast
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem exists_transforms_left (hU : U ∈ congruenceGroup g) (hΩ : IsPeriodMatrix Ω) :
    ∃ Ω', IsPeriodMatrix Ω' ∧ Transforms U Ω Ω' := by
  obtain ⟨hU, one⟩ := mem_congruenceGroup.1 hU
  have dvd (i j) : (32 : ℤ) ∣ U.val i j - (1 : Mat (g + g) ℤ) i j :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 32).1 (by simpa [one_apply] using congrFun₂ one.symm i j)
  choose X hX using dvd
  simp only [sub_eq_iff_eq_add'] at hX
  obtain ⟨Ω', hΩ', κ, hκ, law⟩ := exists_theta_mulVec (X := of fun i j => 16 * X i j) hU
    (by ext i j; rw [hX, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]; ring) hΩ
  refine ⟨Ω', hΩ', κ⁻¹, fun x => funext fun β => ?_⟩
  have keeps : HasMultiplier (U.val.map (Int.cast : ℤ → ℝ)) 1 := by simpa using hU.map (Int.castRingHom ℝ)
  rw [Pi.smul_apply, coord_eq_of_characteristic (Ω := Ω') _ β (fun i => ∑ j, X i j * (β j : ℕ))
    (b := U.val.map (Int.cast : ℤ → ℝ) *ᵥ fun i => ((β i : ℕ) : ℝ) / 4), ← mulVec_add, law,
    hasMultiplier_iff.1 keeps, one_mul, riemannPairing_apply, smul_eq_mul, mul_left_comm, inv_mul_cancel_left₀ hκ, coord]
  ext i
  suffices ∑ j, 32 * (X i j : ℝ) * ((β j : ℕ) / 4) = ∑ j, 8 * ((X i j : ℝ) * (β j : ℕ)) by
    simpa [mulVec, dotProduct, hX, one_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem exists_transforms_right (hU : U ∈ congruenceGroup g) (hΩ : IsPeriodMatrix Ω) :
    ∃ Ω', IsPeriodMatrix Ω' ∧ Transforms U Ω' Ω :=
  (exists_transforms_left (inv_mem hU) hΩ).imp fun _ h => ⟨h.1, inv_inv U ▸ h.2.inv hΩ⟩

theorem exists_mem_congruenceGroup {l n : ℕ} [prime : Fact l.Prime] (hl : l ≠ 2) (hn : n ≠ 0)
    {u : Mat (g + g) (ZMod (l ^ n))} (hu : HasMultiplier u 1) : ∃ U ∈ congruenceGroup g, U.val.map Int.cast = u := by
  have : Fact (1 < l ^ n) := ⟨Nat.one_lt_pow hn prime.out.one_lt⟩
  have : IsLocalRing (ZMod (l ^ n)) := .of_surjective' (PadicInt.toZModPow n) (ZMod.ringHom_surjective _)
  have unit : IsUnit ((2 ^ 5 : ℕ) : ZMod (l ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (Nat.coprime_pow_primes _ _ Nat.prime_two prime.out hl.symm)
  obtain ⟨k, generate⟩ := transvectionsGenerate g
  obtain ⟨v, a, rfl⟩ := generate _ u hu
  refine ((congruenceGroup g).toSubmonoid.map ((Int.castRingHom (ZMod (l ^ n))).mapMatrix.toMonoidHom.comp
    (Units.coeHom _))).list_prod_mem (List.forall_mem_ofFn_iff.2 fun x => ?_)
  obtain ⟨w, hw⟩ := Varieties.exists_intCast_eq (v x)
  obtain ⟨b, hb⟩ := unit.dvd (a := a x)
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
  have keeps := hasMultiplier_symplecticTransvection w (32 * b)
  refine ⟨(keeps.isUnit isUnit_one).unit, mem_congruenceGroup.2 ⟨keeps, ?_⟩, ?_⟩
  · rw [IsUnit.unit_spec, map_symplecticTransvection, map_mul, show Int.castRingHom (ZMod 32) 32 = 0 from rfl,
      zero_mul, symplecticTransvection_zero]
  · refine (map_symplecticTransvection w (32 * b) (Int.castRingHom (ZMod (l ^ n)))).trans ?_
    simp [hb, ← hw, Function.comp_def]

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Partners
