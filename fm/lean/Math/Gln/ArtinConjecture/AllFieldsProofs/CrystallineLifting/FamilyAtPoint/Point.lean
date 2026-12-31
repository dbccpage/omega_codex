import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.TorsionLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ResidueDegreeElements
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FamilyAtPoint.RefinedPoint

open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath

namespace ArtinAllFieldsProofs.FamilyAtPoint
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem resDeg_exactResidueDegree (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] : PeriodModule.RDx 𝒦.fixingSubgroup (resDeg 𝒦) := by
  have hO := IntermediateField.fixingSubgroup_isOpen 𝒦
  obtain ⟨f, hf⟩ := PeriodModule.ResidueDegreeRestriction.exists_least_residueDegree hO
  obtain ⟨g, hg, hd⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hO hf
  have hmem : f ∈ {f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f} :=
    ⟨hf.1.1, g, hg, fun x hx => by simpa using hd x hx⟩
  have e : resDeg 𝒦 = f := by
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨f, hmem⟩ ?_)
    rintro b ⟨hb, s, hs, hsd⟩
    exact Nat.le_of_dvd hb (hf.2 b (PeriodModule.UnitValueMap.residueDegree_of_frobenius hs hb fun x hx => by simpa using hsd x hx))
  rwa [e]

theorem isUnit_det {E : PField p} {B : Dom E} {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] {ρ : G → Mat n B.R}
    (h : IsLift ρ) (s : G) : IsUnit (ρ s).det := by
  have e : (IsLocalRing.residue B.R).mapMatrix (ρ s) = 1 := by
    ext a c
    have h0 : IsLocalRing.residue B.R ((ρ s - 1) a c) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 (h.res s a c)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h0
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, h0]
    by_cases hac : a = c
    · subst hac; simp
    · simp [Matrix.one_apply_ne hac]
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, e, Matrix.det_one]
  exact one_ne_zero

theorem integers_isUnit_of_norm_eq_one₂ {E : PadicHodge.PadicCoeffField p} (a : PadicHodge.OE E) (h : ‖(a : PadicHodge.Qp p)‖ = 1) : IsUnit a := by
  have h0 : (a : PadicHodge.Qp p) ≠ 0 := fun e => by simp [e] at h
  exact isUnit_iff_exists_inv.2 ⟨⟨(a : PadicHodge.Qp p)⁻¹, inv_mem a.2.1, by rw [norm_inv, h, inv_one]⟩,
    Subtype.ext (mul_inv_cancel₀ h0)⟩

theorem norm_unit {E : PField p} {B : Dom E} (b : B.Pt) {u : B.R} (hu : IsUnit u) : ‖b.f u‖ = 1 := by
  obtain ⟨v, rfl⟩ := hu
  have h : ‖b.f v‖ * ‖b.f ((v⁻¹ : B.Rˣ) : B.R)‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
  nlinarith [b.le v, b.le ((v⁻¹ : B.Rˣ) : B.R), norm_nonneg (b.f v)]

variable {E E' : PField p} {Z : Dom E} {𝒦 : PField p} {n : ℕ} {R : Type} [CommRing R]
  {j : CharactersWithLocalConditions.Qb →+* PadicHodge.Qp p} {T : CharactersWithLocalConditions.G → Matrix (Fin (n + 1)) (Fin (n + 1)) R}
  {ρ : 𝒦.fixingSubgroup → Mat n Z.R} (b : Z.Pt) (x : R →+* PadicHodge.OE E')

theorem unit_T (hx : ∀ s : 𝒦.fixingSubgroup, ((T (PadicHodge.res j s.1)).map x).map (PadicHodge.OE E').val = pt ρ b s) {γ : PadicHodge.Γ p}
    (hγ : γ ∈ 𝒦.fixingSubgroup) (hL : IsLift ρ) : IsUnit ((T (PadicHodge.res j γ)).map x).det := by
  refine integers_isUnit_of_norm_eq_one₂ _ ?_
  have h1 : ((((T (PadicHodge.res j γ)).map x).det : PadicHodge.OE E') : PadicHodge.Qp p) = b.f (ρ ⟨γ, hγ⟩).det := by
    change (PadicHodge.OE E').val.toRingHom _ = _
    rw [RingHom.map_det, RingHom.map_det]
    exact congrArg Matrix.det (hx ⟨γ, hγ⟩)
  rw [h1]
  exact norm_unit b (isUnit_det hL _)

theorem mL_at_point_eq_toL (hx : ∀ s : 𝒦.fixingSubgroup, ((T (PadicHodge.res j s.1)).map x).map (PadicHodge.OE E').val = pt ρ b s)
    (h1 : ∀ γ, γ ∉ 𝒦.fixingSubgroup → T (PadicHodge.res j γ) = 1) (hL : IsLift ρ) :
    PeriodModule.mL (fun γ => (T (PadicHodge.res j γ)).map x) = ArtinAllFieldsProofs.CrystallinePath.toL (pt ρ b) := by
  funext γ
  by_cases hγ : γ ∈ 𝒦.fixingSubgroup
  · have hu : IsUnit (pt ρ b ⟨γ, hγ⟩).det := by
      have := (isUnit_det hL ⟨γ, hγ⟩).map b.f
      rwa [RingHom.map_det] at this
    refine Units.ext ?_
    rw [PeriodModule.PointMatrixEntries.matrixToQpBarRep_val _ (unit_T b x hx hγ hL)]
    simp only [ArtinAllFieldsProofs.CrystallinePath.toL, dif_pos hγ, dif_pos hu]
    exact hx ⟨γ, hγ⟩
  · refine Units.ext ?_
    have e : (T (PadicHodge.res j γ)).map x = 1 := by rw [h1 γ hγ]; exact Matrix.map_one x (map_zero x) (map_one x)
    have hu : IsUnit ((T (PadicHodge.res j γ)).map x).det := by rw [e, Matrix.det_one]; exact isUnit_one
    rw [PeriodModule.PointMatrixEntries.matrixToQpBarRep_val _ hu]
    simp only [ArtinAllFieldsProofs.CrystallinePath.toL, dif_neg hγ, e]
    exact Matrix.map_one _ (map_zero _) (map_one _)

end
end ArtinAllFieldsProofs.FamilyAtPoint
