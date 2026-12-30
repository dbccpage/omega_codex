import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.DerivationBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.X2
open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial
open scoped IntermediateField
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC]

theorem subfield_closure_union_singleton_eq_adjoin (K : Subfield CC) (x : CC) :
    (Subfield.closure ((K : Set CC) ∪ {x}) : Set CC) = ((K⟮x⟯).toSubfield : Set CC) := by
  rw [IntermediateField.adjoin_toSubfield]
  congr 3
  ext a
  constructor
  · intro ha; exact ⟨⟨a, ha⟩, rfl⟩
  · rintro ⟨b, rfl⟩; exact b.2

theorem norm_derivative_cube_mul_derivation_le_one {p : ℕ} [Fact p.Prime] (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (K L : Subfield CC) (x : CC)
    (F : Polynomial CC) (hKc : IsClosed (K : Set CC)) (hGO : GaussFieldAbelConverse.GenOver K L x F) (E : CC → CC)
    (hEL : ∀ a ∈ L, E a ∈ L) (hadd : ∀ a ∈ L, ∀ b ∈ L, E (a + b) = E a + E b)
    (hmul : ∀ a ∈ L, ∀ b ∈ L, E (a * b) = a * E b + b * E a) (hEK : ∀ a ∈ K, E a ∈ K)
    (hK : ∀ a ∈ K, ‖E a‖ ≤ ‖a‖) :
    F.derivative.eval x ≠ 0 ∧ ∀ z ∈ L, ‖z‖ ≤ 1 → ‖(F.derivative.eval x) ^ 3 * E z‖ ≤ 1 := by
  obtain ⟨hFm, hFc, hFx, hFmin, hLeq⟩ := hGO
  have hLK : ∀ z, z ∈ L ↔ z ∈ K⟮x⟯ := fun z => by
    rw [← SetLike.mem_coe, hLeq, subfield_closure_union_singleton_eq_adjoin]; rfl
  have hKL : ∀ a ∈ K, a ∈ L := fun a ha => by
    rw [hLeq]; exact Subfield.subset_closure (Or.inl ha)
  let _ : NontriviallyNormedField K :=
    { (inferInstance : NormedField K) with
      non_trivial := ⟨(p : K)⁻¹, by
        change 1 < ‖(((p : K)⁻¹ : K) : CC)‖
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
        have hc : ((p : K) : CC) = p := by simp
        rw [Subfield.coe_inv, hc, norm_inv, hp, inv_inv]
        exact hp1⟩ }
  have : CompleteSpace K := hKc.completeSpace_coe
  have : CharZero K := (algebraMap K CC).charZero
  have hl : F ∈ Polynomial.lifts (algebraMap K CC) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨F.coeff n, (hFc n).1⟩, rfl⟩
  obtain ⟨FK, hmapF, hFKdeg, hFKm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hFm
  have hxK : IsIntegral K x := ⟨FK, hFKm, by rw [← eval_map, hmapF]; exact hFx⟩
  have hFKx : aeval x FK = 0 := by rw [aeval_def, ← eval_map, hmapF]; exact hFx
  have : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional hxK
  let pb := IntermediateField.adjoin.powerBasis hxK
  have hFKc : ∀ j, ‖FK.coeff j‖ ≤ 1 := fun j => by
    have := (hFc j).2
    rw [← hmapF, coeff_map] at this
    exact this
  have hcoe : ∀ q : K[X], ((aeval pb.gen q : K⟮x⟯) : CC) = aeval x q := fun q =>
    (aeval_algebraMap_apply CC pb.gen q).symm
  have hFKgen : aeval pb.gen FK = 0 := by
    apply Subtype.ext
    rw [hcoe, hFKx]; rfl
  have hde : F.derivative.eval x = aeval x (derivative FK) := by
    rw [aeval_def, ← eval_map, ← derivative_map, hmapF]
  have hmin : FK = minpoly K x := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxK) hFKm
      (minpoly.dvd _ _ hFKx) ?_
    rw [hFKdeg]
    have h := hFmin ((minpoly K x).map (algebraMap K CC))
      ((Polynomial.map_ne_zero_iff (algebraMap K CC).injective).2 (minpoly.ne_zero hxK))
      (fun n => by rw [coeff_map]; exact ((minpoly K x).coeff n).2)
      (by rw [eval_map, ← aeval_def, minpoly.aeval])
    rwa [natDegree_map] at h
  have hde0 : F.derivative.eval x ≠ 0 := by
    rw [hde, hmin]
    exact (minpoly.irreducible hxK).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
  refine ⟨hde0, ?_⟩
  let D0 := subfieldDerivation K E hEK (fun a ha b hb => hadd a (hKL a ha) b (hKL b hb))
    (fun a ha b hb => hmul a (hKL a ha) b (hKL b hb))
  let D' := intermediateFieldDerivation K⟮x⟯ E
    (fun a ha => (hLK _).1 (hEL a ((hLK a).2 ha)))
    (fun a ha b hb => hadd a ((hLK a).2 ha) b ((hLK b).2 hb))
    (fun a ha b hb => hmul a ((hLK a).2 ha) b ((hLK b).2 hb))
  have hD0 : ∀ a : K, ‖a‖ ≤ 1 → ‖D0 a‖ ≤ 1 := fun a ha => (hK a a.2).trans ha
  have hD' : ∀ a : K, D' (algebraMap K K⟮x⟯ a) = algebraMap K K⟮x⟯ (D0 a) := fun a => rfl
  let f : AbsoluteValue K⟮x⟯ ℝ :=
    { toFun := fun b => ‖(b : CC)‖
      map_mul' := fun a b => by simp
      nonneg' := fun a => norm_nonneg _
      eq_zero' := fun a => by simp
      add_le' := fun a b => by simpa using norm_add_le (a : CC) b }
  have hsn : ∀ v : K⟮x⟯, spectralNorm K K⟮x⟯ v = ‖(v : CC)‖ := fun v =>
    (spectralNorm_unique_field_norm_ext (K := K) (L := K⟮x⟯) (f := f) (fun k => rfl) v).symm
  intro z hz hz1
  have hzL := (hLK z).1 hz
  have h := spectralNorm_derivative_cube_mul_derivation_le_one pb.gen FK hFKm hFKc hFKgen pb.adjoin_gen_eq_top D0 hD0 D' hD'
    ⟨z, hzL⟩ (by rw [hsn]; exact hz1)
  rw [hsn] at h
  have e : ((aeval pb.gen (derivative FK) ^ 3 * D' ⟨z, hzL⟩ : K⟮x⟯) : CC) =
      (F.derivative.eval x) ^ 3 * E z := by
    rw [IntermediateField.coe_mul, IntermediateField.coe_pow, hcoe, ← hde]; rfl
  rwa [e] at h

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.X2
