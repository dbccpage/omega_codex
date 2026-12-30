import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.MarkingLevels
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
variable {p : ℕ} [Fact p.Prime]

theorem isReps_of_conj {K : Subgroup (𝔾 p)} {S : Set (Place p)} {ι : Type} {v w : ι → Place p} (hv : IsReps K S v)
    (hS : IsStable K S) (h : ∀ i, ∃ g ∈ K, g • v i = w i) : IsReps K S w := by
  choose a ha e using h
  refine ⟨fun i => e i ▸ hS _ (ha i) _ (hv.mem i), fun z hz => ?_, fun i j g hg hij => ?_⟩
  · obtain ⟨i, g, hg, rfl⟩ := hv.surj z hz
    exact ⟨i, g * (a i)⁻¹, mul_mem hg (inv_mem (ha i)), by rw [← e i, mul_smul, inv_smul_smul]⟩
  · refine hv.inj i j ((a j)⁻¹ * g * a i) (mul_mem (mul_mem (inv_mem (ha j)) hg) (ha i)) ?_
    rw [mul_smul, mul_smul, e i, hij, ← e j, inv_smul_smul]

theorem F_fixed (D : Setting p) : IsFixedField (D.F : Subgroup (𝔾 p)) := fun g h => D.galois.le (D.fixed g h)

theorem place_ofAbsGaloisRat (B : ArtinSoluble.L.Base p) (y : GQ) : B.place (ofAbsGaloisRat p y) = Place.ofQ p (y⁻¹ • B.v₀) := by
  rw [ArtinSoluble.L.Base.place, ← map_inv, Place.ofAbsGaloisRat_smul_ofQ]

theorem exists_good (D : Setting p) {w : Place p} (hw : w ∈ pPlaces p) :
    ∃ z, (∃ g ∈ (D.F : Subgroup (𝔾 p)), g • w = z) ∧ z ∈ Set.range (Place.ofQ p) ∧ z ∈ D.E.P := by
  obtain ⟨g, -, rfl⟩ := D.B.exists_place hw
  have hx : g⁻¹ * ofAbsGaloisRat p (toAbsoluteGalois p g) ∈ (D.F : Subgroup (𝔾 p)) := F_fixed D _ (by simp)
  by_cases hE : ofAbsGaloisRat p (toAbsoluteGalois p g) ∈ (D.E.E : Subgroup (𝔾 p))
  · refine ⟨D.B.place (ofAbsGaloisRat p (toAbsoluteGalois p g)), ⟨(g⁻¹ * ofAbsGaloisRat p (toAbsoluteGalois p g))⁻¹, inv_mem hx, ?_⟩, ⟨_, (place_ofAbsGaloisRat _ _).symm⟩,
      (D.toConst.place_mem_P).2 hE⟩
    rw [← ArtinSoluble.L.Base.place_mul, mul_inv_cancel_left]
  · have hc : complexConjugation p ∈ (D.F : Subgroup (𝔾 p)) := D.c_mem
    have hcE : complexConjugation p ∉ (D.E.E : Subgroup (𝔾 p)) := fun h => D.c_notMem ⟨hc, h⟩
    have hE' : ofAbsGaloisRat p (toAbsoluteGalois p g) * complexConjugation p ∈ (D.E.E : Subgroup (𝔾 p)) :=
      (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).2 (iff_of_false hE hcE)
    refine ⟨D.B.place (ofAbsGaloisRat p (toAbsoluteGalois p g) * complexConjugation p), ⟨(g⁻¹ * ofAbsGaloisRat p (toAbsoluteGalois p g) * complexConjugation p)⁻¹, inv_mem (mul_mem hx hc), ?_⟩,
      ⟨(toAbsoluteGalois p g * Qb.conj)⁻¹ • D.B.v₀, by rw [← place_ofAbsGaloisRat, map_mul]; rfl⟩, (D.toConst.place_mem_P).2 hE'⟩
    rw [← ArtinSoluble.L.Base.place_mul, mul_assoc, mul_inv_cancel_left]

theorem exists_wild (D : Setting p) : ∃ (V : Type) (_ : Fintype V) (w : V → Place p),
    (∀ i, w i ∈ Set.range (Place.ofQ p)) ∧ (∀ i, w i ∈ D.E.P) ∧ IsReps (D.F : Subgroup (𝔾 p)) (pPlaces p) w := by
  obtain ⟨n, v, hv⟩ := (isLevel_pPlaces (D.F : Subgroup (𝔾 p))).toIsPrimeSet.exists_reps (K := D.F)
  choose z hz hs hP using fun i => exists_good D (hv.mem i)
  exact ⟨Fin n, inferInstance, z, hs, hP, isReps_of_conj hv (fun g _ w h => Place.smul_mem_pPlaces.2 h) hz⟩

end ArtinAllFields.EF.MC.ParallelDensity.MarkingLevels
