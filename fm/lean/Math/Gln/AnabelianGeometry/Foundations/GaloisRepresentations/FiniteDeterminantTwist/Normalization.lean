import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.PureRoots
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TraceUniqueness.Part01
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LocalSystems.Reduction
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TwistClasses.Representatives
noncomputable section
open Classical Matrix
namespace PadicSections.G.PurityGeneralLinear
open HE FunctionFieldLanglands LocalSystemEquidistribution SimpleSystemsOnChart GeometricEquivalenceCharacter SystemDescentIntertwiner ArtinSchreierMonodromy DegreeCharacterDensity
variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S)
include h
theorem exists_character_inv_eq_pow_degree (u : LadicAlgebraicClosure₂ l) (hu : ‖u‖ = 1) : ∃ χ : GK K →* (LadicAlgebraicClosure₂ l)ˣ, (Continuous fun g => (χ g).val) ∧
    (∃ E : IntermediateField ℚ_[l] (LadicAlgebraicClosure₂ l), FiniteDimensional ℚ_[l] E ∧ ∀ g, (χ g).val ∈ E) ∧ ∀ g n, HasDegreeOnConstants C g n → (χ g⁻¹).val = u ^ n := by
  choose dg d1 d2 d3 using deg h (le_refl 1)
  obtain ⟨χ, ⟨c1, ⟨E', _, c2⟩, -⟩, c3, -⟩ := TraceDivisibilityCharacters.KOfC.exists_character_eq_pow_profiniteDegree dg d2 (((Homeomorph.inv _).surjective.denseRange.dense_image continuous_inv (dense h le_rfl)).mono (by
      rintro _ ⟨g, ⟨k, z, s, a, b, c, d⟩, rfl⟩; exact ⟨k, fun n => d3 n g k (hasDegreeOnConstants_of_frobenius h d)⟩)) _ hu
    (KrasnerApproximation.exists_norm_pow_sub_one_le_of_isCompact _ hu _ (TraceDivisibilityCharacters.KOfC.cpt _ (TraceDivisibilityCharacters.KOfC.fd1 u)) fun n => ⟨pow_mem (IntermediateField.mem_adjoin_simple_self _ _) n, by simp [hu]⟩)
  have m := mem_constantExtensionSubgroup_one h
  refine ⟨χ.comp ((MonoidHom.id _).codRestrict _ m), c1.comp (continuous_id.subtype_mk m), ⟨E', inferInstance, fun g => c2 _⟩, fun g n hg => ?_⟩
  exact c3 (⟨g, m g⟩ : ConstantExtensionFixingSubgroup C 1)⁻¹ n fun j => d3 j ⟨g, m g⟩ n (by simpa [HasDegreeOnConstants] using hg)
theorem exists_twist_det_isOfFinOrder {d : ℕ} (hd : 1 ≤ d) (τ : Gal K l d) {m : ℕ} (m1 : 1 ≤ m) (m3 : ∀ w ∈ N C, (τ.ρ w).val.det ^ m = 1)
    (hs : Submodule.span (LadicAlgebraicClosure₂ l) (Set.range fun g => (τ.ρ g).val) = ⊤) : ∃ (T : Gal K l d) (la : LadicAlgebraicClosure₂ l), ‖la‖ = 1 ∧
    Submodule.span (LadicAlgebraicClosure₂ l) (Set.range fun g => (T.ρ g).val) = ⊤ ∧ IsOfFinOrder (Matrix.GeneralLinearGroup.det.comp T.ρ) ∧
    ∀ g n, HasDegreeOnConstants C g n → (τ.ρ g⁻¹).val = la ^ n • (T.ρ g⁻¹).val := by
  obtain ⟨f, hF⟩ := exF h
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (τ.ρ f).val.det hd
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds _
  have n1 : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega : d ≠ 0)).1 (by
    rw [← norm_pow, hu]; exact NrmA.nm (detMonoidHom.comp ((Units.coeHom _).comp τ.ρ)) τ.cont.matrix_det _)
  have u0 : u ≠ 0 := norm_pos_iff.1 (by simp [n1])
  obtain ⟨χ, c1, ⟨E', _, c2⟩, c3⟩ := exists_character_inv_eq_pow_degree h u n1
  let T : Gal K l d := ⟨MonoidHom.toHomUnits ⟨⟨fun g => (χ g).val • (τ.ρ g).val, by simp⟩, fun g g' => by simp [smul_smul, mul_comm]⟩,
    c1.smul τ.cont, by
      obtain ⟨E, _, hE⟩ := τ.fin
      exact ⟨E' ⊔ E, inferInstance, fun g i j => mul_mem (le_sup_left (b := E) (c2 g)) (le_sup_right (b := E) (hE _ i j))⟩⟩
  have t : ∀ g, (T.ρ g).val = (χ g).val • (τ.ρ g).val := fun _ => rfl
  refine ⟨T, u⁻¹, by simp [n1], eq_top_iff.2 (hs.ge.trans (Submodule.span_le.2 ?_)), ?_, fun g n hg => ?_⟩
  · rintro _ ⟨g, rfl⟩
    have : (τ.ρ g).val = (χ g).val⁻¹ • (T.ρ g).val := by rw [t, inv_smul_smul₀ (Units.ne_zero _)]
    exact Set.mem_of_eq_of_mem this (Submodule.smul_mem (Submodule.span (LadicAlgebraicClosure₂ l) (Set.range fun g => (T.ρ g).val)) _ (Submodule.subset_span ⟨g, rfl⟩))
  · have := Continuous.ext_on (dense h (le_refl 1)) (f := fun g => (T.ρ g.1⁻¹).val.det ^ m) (g := fun _ => 1)
      ((T.cont.comp continuous_subtype_val.inv).matrix_det.pow _) continuous_const (by
      rintro g ⟨j, z, s, -, hz, hs, hg⟩
      have q := hasDegreeOnConstants_of_frobenius h hg
      dsimp only
      rw [t, c3 _ _ q, ← m3 _ (HasDegreeOnConstants.geo (hF.pow j) q), map_mul τ.ρ, map_pow τ.ρ, Units.val_mul, det_mul, Units.val_pow_eq_pow_val, det_pow, ← hu,
        det_smul, Fintype.card_fin]
      ring)
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨m, m1, MonoidHom.ext fun g => Units.ext ?_⟩
    simpa using congrFun this ⟨g⁻¹, mem_constantExtensionSubgroup_one h _⟩
  · rw [t, c3 g n hg, inv_pow, inv_smul_smul₀ (pow_ne_zero _ u0)]
end PadicSections.G.PurityGeneralLinear
