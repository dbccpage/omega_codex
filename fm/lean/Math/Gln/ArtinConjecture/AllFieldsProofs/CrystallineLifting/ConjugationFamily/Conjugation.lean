import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.HeckePolynomialWeights
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies.Disc
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineConjugationSeries
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem crys_conjugate {𝒦 : PField p} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {V W : 𝒦.fixingSubgroup → Mat n (PadicAlgCl p)}
    {γ : Mat n (PadicAlgCl p)} (u : IsUnit γ) (e : ∀ s, W s * γ = γ * V s) (h : IsCrys 𝒦 m (toL V)) : IsCrys 𝒦 m (toL W) := by
  let X : GL (Fin (n + 1)) (PadicAlgCl p) := u.unit
  have he : ∀ g ∈ 𝒦.fixingSubgroup, toL W g = X * toL V g * X⁻¹ := fun g hg => by
    have d : (W ⟨g, hg⟩).det = (V ⟨g, hg⟩).det := by
      have := congrArg Matrix.det (e ⟨g, hg⟩)
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm γ.det] at this
      exact (γ.isUnit_iff_isUnit_det.1 u).mul_right_cancel this
    rw [eq_mul_inv_iff_mul_eq]
    by_cases hu : IsUnit (V ⟨g, hg⟩).det
    · ext1
      simp only [toL, dif_pos hg, dif_pos hu, dif_pos (d.symm ▸ hu : IsUnit (W ⟨g, hg⟩).det)]
      exact e ⟨g, hg⟩
    · have hu' : ¬ IsUnit (W ⟨g, hg⟩).det := by rwa [d]
      simp [toL, dif_pos hg, dif_neg hu, dif_neg hu']
  exact ⟨DworkFamily.SatakeParameterLemmas.crys_conj X he h.1, fun δ => DworkFamily.SatakeParameterLemmas.hasHodgeTateWeights_conj X he (h.2 δ)⟩

theorem exists_series {E : PField p} (B : Dom E) (σ : Type) [Finite σ] :
    ∃ (S : Dom E) (i : B →+* S) (T : σ → S), IsLocalHom i ∧ (∀ a, i (algebraMap (IntegerSubring₂ E) B a) = algebraMap _ S a) ∧
      (∀ k, ¬ IsUnit (T k)) ∧
      ∀ (b : B.Pt) (t : σ → PadicAlgCl p), (∀ k, ‖t k‖ < 1) → ∃ c : S.Pt, c.f.comp i = b.f ∧ ∀ k, c.f (T k) = t k := by
  classical
  have := B.fd
  have : CA.IsCNL (MvPowerSeries σ B) := { isAdicComplete := by apply CA.isAdicComplete_mvPowerSeries }
  have : IsLocalHom (MvPowerSeries.constantCoeff (σ := σ) (R := B)) := ⟨fun _ => MvPowerSeries.isUnit_iff_constantCoeff.2⟩
  have : IsLocalHom (MvPowerSeries.C (σ := σ) (R := B)) := ⟨fun a h => by simpa using h.map MvPowerSeries.constantCoeff⟩
  have : IsLocalHom (algebraMap (IntegerSubring₂ E) (MvPowerSeries σ B)) :=
    ⟨fun a h => IsUnit.of_map (algebraMap (IntegerSubring₂ E) B) a (by simpa [MvPowerSeries.algebraMap_apply] using h.map (MvPowerSeries.constantCoeff (σ := σ) (R := B)))⟩
  have := Finite.of_injective _ (ResidueField.map (MvPowerSeries.constantCoeff (σ := σ) (R := B))).injective
  have : CharZero (MvPowerSeries σ B) := (MvPowerSeries.constantCoeff (σ := σ) (R := B)).charZero
  let S : Dom E := ⟨MvPowerSeries σ B⟩
  refine ⟨S, MvPowerSeries.C (σ := σ) (R := B), MvPowerSeries.X, ‹_›, fun a => (MvPowerSeries.algebraMap_apply (σ := σ) (R := IntegerSubring₂ E) (A := B) (r := a)).symm, fun k h => ?_, fun b t l => ?_⟩
  · simpa using (show IsUnit (MvPowerSeries.X k : MvPowerSeries σ B) from h).map MvPowerSeries.constantCoeff
  obtain ⟨E₁, le₁, _, hb⟩ := b.finite
  obtain ⟨E₂, le₂, _, ht⟩ := DomainFamilyAlgebra.exists_fld (n := 0) (fun k _ _ => t k) E₁
  let g : B →+* IntegerSubring₂ E₂ := b.f.codRestrict (IntegerSubring₂ E₂) fun a => ⟨le₂ (hb a), b.le a⟩
  let _ := g.toAlgebra
  obtain ⟨f, hf⟩ := CA.exists_eval (R := B) (maximalIdeal (IntegerSubring₂ E₂)) (fun k => ⟨t k, ht k 0 0, (l k).le⟩)
    fun k => DomainFamilyAlgebra.not_isUnit.2 (l k)
  let F : MvPowerSeries σ B →+* PadicAlgCl p := (IntegerSubring₂ E₂).subtype.comp f.toRingHom
  have hF : ∀ a : B, F (MvPowerSeries.C (σ := σ) a) = b.f a := fun a => congrArg Subtype.val (f.commutes a)
  obtain ⟨c, hc⟩ := S.exists_pt F fun a => ((congrArg F (MvPowerSeries.algebraMap_apply (σ := σ) (R := IntegerSubring₂ E) (A := B) (r := a))).trans (hF _)).trans (b.lin a)
  exact ⟨c, by rw [hc]; exact RingHom.ext hF, fun k => by rw [hc]; exact congrArg Subtype.val (hf k)⟩

end ArtinAllFieldsProofs.CrystallineConjugationSeries
