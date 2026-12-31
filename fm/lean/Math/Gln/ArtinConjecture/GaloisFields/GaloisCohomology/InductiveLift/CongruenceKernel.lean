import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.TwistedHomomorphism
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section cont
variable {n : ℕ} {R : Type} [CommRing R]

theorem mat_ideal {I : Ideal R} {X : Matrix (Fin n) (Fin n) R} (hX : ∀ i j, X i j ∈ I)
    (A B : Matrix (Fin n) (Fin n) R) : ∀ i j, (A * X * B) i j ∈ I := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hX l k))

theorem conj_sub_one (Y X : GL (Fin n) R) :
    (Y * X * Y⁻¹).val - 1 = Y.val * (X.val - 1) * (Y⁻¹).val := by
  have h1 : Y.val * (Y⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  simp only [Units.val_mul]
  rw [mul_sub, sub_mul, mul_one, h1]

theorem cont_conj {H : Subgroup G} {𝔞 : Ideal R} {ρ : Rep n R} (hc : Cont H 𝔞 ρ) (Y : GL (Fin n) R) :
    Cont H 𝔞 (fun h => Y * ρ h * Y⁻¹) := by
  intro N
  obtain ⟨U, hU, h⟩ := hc N
  refine ⟨U, hU, fun g hg hgH i j => ?_⟩
  rw [conj_sub_one]
  exact mat_ideal (h g hg hgH) _ _ i j

theorem inv_sub_one (X : GL (Fin n) R) : (X⁻¹).val - 1 = -((X⁻¹).val * (X.val - 1)) := by
  rw [mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]; abel

theorem cont_th {H : Subgroup G} {𝔞 : Ideal R} {ρ : Rep n R} (hc : Cont H 𝔞 ρ) (u : G → ℤˣ) :
    Cont H 𝔞 (fun h => th (u h) (ρ h)) := by
  intro N
  obtain ⟨U, hU, h⟩ := hc N
  refine ⟨U, hU, fun g hg hgH i j => ?_⟩
  show ((th (u g) (ρ g)).val - 1) i j ∈ _
  unfold th; split_ifs
  · exact h g hg hgH i j
  · have : ((inverseTranspose₆ (ρ g)).val - 1) i j = ((ρ g)⁻¹.val - 1) j i := by
      simp [inverseTranspose₆, Matrix.sub_apply, Matrix.one_apply, eq_comm]
    rw [this, inv_sub_one, Matrix.neg_apply, neg_mem_iff]
    have := mat_ideal (h g hg hgH) ((ρ g)⁻¹.val) 1 j i
    simpa using this

theorem cont_comp {H H' : Subgroup G} {𝔞 : Ideal R} {ρ : Rep n R} (hc : Cont H 𝔞 ρ) (f : G → G)
    (hf : ContinuousAt f 1) (h1 : f 1 = 1) (hH : ∀ g ∈ H', f g ∈ H) : Cont H' 𝔞 (fun g => ρ (f g)) := by
  intro N
  obtain ⟨U, hU, h⟩ := hc N
  refine ⟨f ⁻¹' U, hf.preimage_mem_nhds (by rw [h1]; exact hU), fun g hg hgH i j => h (f g) hg (hH g hgH) i j⟩

theorem cont_mono {H H' : Subgroup G} {𝔞 : Ideal R} {ρ : Rep n R} (hc : Cont H 𝔞 ρ) (hle : H' ≤ H) :
    Cont H' 𝔞 ρ := fun N => (hc N).elim fun U hU => ⟨U, hU.1, fun g hg hgH => hU.2 g hg (hle hgH)⟩

theorem cont_ideal {H : Subgroup G} {𝔞 𝔞' : Ideal R} {ρ : Rep n R} (hc : Cont H 𝔞 ρ) (hle : 𝔞 ≤ 𝔞') :
    Cont H 𝔞' ρ := fun N => (hc N).elim fun U hU =>
  ⟨U, hU.1, fun g hg hgH i j => Ideal.pow_right_mono hle N (hU.2 g hg hgH i j)⟩

theorem conj_cont (c : G) : ContinuousAt (fun g : G => c⁻¹ * g * c) 1 :=
  ((continuous_const.mul continuous_id).mul continuous_const).continuousAt

theorem ghom_of_subgroup_le {δ : Qb} {H H' : Subgroup G} {ρ : Rep n R} (h : IsTwistedGroupHom (chi δ) H ρ) (hle : H' ≤ H) :
    IsTwistedGroupHom (chi δ) H' ρ := fun a ha b hb => h a (hle ha) b (hle hb)

theorem locHom_mono {δ : Qb} {H H' : Subgroup G} {ρ : Rep n R} (h : LocHom δ H ρ) (hle : H' ≤ H) :
    LocHom δ H' ρ := ⟨ghom_of_subgroup_le h.1 hle, cont_mono h.2 hle⟩

end cont

section op
variable {n : ℕ} {A A' : Type} [CommRing A] [CommRing A']

theorem op_val (J : Ideal A) (x : Matrix (Fin n) (Fin n) J) : op J x = 1 + x.map fun a => (a : A) := rfl

theorem op_map (f : A →+* A') (J : Ideal A) (J' : Ideal A') (x : Matrix (Fin n) (Fin n) J)
    (x' : Matrix (Fin n) (Fin n) J') (h : ∀ i j, f (x i j) = x' i j) : (op J x).map f = op J' x' := by
  ext i j
  simp [op_val, Matrix.add_apply, Matrix.one_apply, h]

theorem op_zero (J : Ideal A) : op J (0 : Matrix (Fin n) (Fin n) J) = 1 := by
  ext i j; simp [op_val]

theorem op_add (J : Ideal A) (hJ : J * J = ⊥) (x y : Matrix (Fin n) (Fin n) J) :
    op J (x + y) = op J x * op J y := by
  have h0 : (x.map fun a => (a : A)) * (y.map fun a => (a : A)) = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := Ideal.mul_mem_mul (x i k).2 (y k j).2
    rw [hJ, Ideal.mem_bot] at this
    exact this
  simp only [op_val, add_mul, mul_add, one_mul, mul_one, h0, add_zero]
  rw [add_assoc]; congr 1

theorem op_mk (J : Ideal A) (x : Matrix (Fin n) (Fin n) J) :
    (op J x).map (Ideal.Quotient.mk J) = 1 := by
  ext i j
  simp [op_val, Matrix.add_apply, Matrix.one_apply, Ideal.Quotient.eq_zero_iff_mem.2 (x i j).2]

end op
end ArtinGaloisProofs.LiftingIterationStep
