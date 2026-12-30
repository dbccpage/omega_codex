import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.ArchimedeanCoordinates
set_option autoImplicit false
open scoped NumberField Matrix Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)
open LocallySymmetricDeRham (latticeImage)
open AutomorphicCohomology (GfN standardParabolic)
open ArtinGalois.ArchimedeanStandardDatum (A0 GiN GeneralLinearDatum₂)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.cohn
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ}
abbrev c2 (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) := AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2))
def xA (γ : GLq E (n + 1)) (k : ℤ) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) := AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * c2 E n ^ k
theorem xA_mul (a b : GLq E (n + 1)) (i j : ℤ) : xA a i * xA b j = xA (a * b) (i + j) := by
  have : c2 E n ^ i * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin (n + 1)) b = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ b * c2 E n ^ i :=
    Commute.zpow_left (show Commute (c2 E n) _ from AutomorphicRepresentationsGL.adelicScalar_comm _ _) i
  show AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a * _ * (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ b * _) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (a * b) * c2 E n ^ (i + j)
  rw [map_mul, _root_.zpow_add, ← mul_assoc, mul_assoc (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a), this]; simp only [mul_assoc]
theorem xA_one : xA (1 : GLq E (n + 1)) 0 = 1 := by simp [xA]
abbrev t2 (k : ℤ) : ℂˣ := Units.mk0 (2 : ℂ) two_ne_zero ^ k
theorem adelicSplit_fst_rational_two_pow (γ : GLq E (n + 1)) (k : ℤ) (i : AutomorphicRepresentationsGL.CP E) : (ArtinGalois.ArchimedeanStandardDatum.eH E n (xA γ k)).1 i =
    Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ * Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) (t2 k) := by
  have h1 := archCoord_rational_eq_conj (A0 E n) 1 γ i
  have h2 := archCoord_scalar_two_pow (A0 E n) (N := n + 1) 1 k i
  show ArtinGalois.ArchimedeanStandardDatum.eI (A0 E n) 1 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * c2 E n ^ k).1 i = _
  rw [Prod.fst_mul, map_mul]
  show ArtinGalois.ArchimedeanStandardDatum.eI (A0 E n) 1 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ).1 i * ArtinGalois.ArchimedeanStandardDatum.eI (A0 E n) 1 (c2 E n ^ k).1 i = _
  rw [h1, h2, map_zpow]
  simp only [mul_left_inj]
  have e : ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) i) = 1 := rfl
  rw [e, inv_one, one_mul, mul_one]
  rfl
theorem adelicSplit_snd (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) : (ArtinGalois.ArchimedeanStandardDatum.eH E n x).2 = (UnitaryTraceFormula.e0 E (n + 1)).symm x.2 := rfl
theorem e0_xA (γ : GLq E (n + 1)) (k : ℤ) : UnitaryTraceFormula.e0 E (n + 1) (ArtinGalois.ArchimedeanStandardDatum.eH E n (xA γ k)).2 = rationalToAdelicGL₅ E _ γ := by
  rw [adelicSplit_snd, ContinuousMulEquiv.apply_symm_apply]
  have h : (c2 E n).2 = 1 := map_one (Matrix.GeneralLinearGroup.scalar (Fin (n + 1)))
  show (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ).2 * (c2 E n).2 ^ k = _
  rw [h, _root_.one_zpow, mul_one]
  rfl
theorem rat_inj : Function.Injective (rationalToAdelicGL₅ E (n + 1)) := fun a b h => Units.ext (Matrix.ext fun i j => by
  have h2 : (rationalToAdelicGL₅ E (n + 1) a).val i j = (rationalToAdelicGL₅ E (n + 1) b).val i j := by rw [h]
  exact (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).injective h2)
theorem nonempty_complexPlaces₄ : Nonempty (AutomorphicRepresentationsGL.CP E) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  exact ⟨⟨w, IsTotallyComplex.isComplex w⟩⟩
theorem archCoord_mem_parabolic_iff (i : AutomorphicRepresentationsGL.CP E) (σ : Finset ℕ) (γ : GLq E (n + 1)) (k : ℤ) :
    (ArtinGalois.ArchimedeanStandardDatum.eH E n (xA γ k)).1 i ∈ standardParabolic ℂ (n + 1) σ ↔ γ ∈ standardParabolic E (n + 1) σ := by
  rw [adelicSplit_fst_rational_two_pow, Subgroup.mul_mem_cancel_right _ (AutomorphicCohomology.ParabolicMapInjective.sc_par σ _)]
  exact AutomorphicCohomology.ParabolicMapInjective.par_map _ (AutomorphicRepresentationsGL.coE i).injective σ γ
section lat
variable [LG (GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
theorem mem_Γ (u : GeneralLinearDatum₂ l) (x : GiN E n × GfN E n) : x ∈ u.Γ ↔ ∃ γ k, x = ArtinGalois.ArchimedeanStandardDatum.eH E n (xA γ k) := by
  constructor
  · rintro ⟨g, hg, e⟩
    obtain ⟨p, rfl⟩ := SimpleTraceFormula.Soft.mem_Gam.1 hg
    exact ⟨p.1, p.2, e.symm⟩
  · rintro ⟨γ, k, rfl⟩
    exact ⟨_, SimpleTraceFormula.Soft.mem_Gam.2 ⟨(γ, k), rfl⟩, rfl⟩
def fw (n : ℕ) (σ : Finset ℕ) : standardParabolic E (n + 1) σ × Multiplicative ℤ →* GiN E n × GfN E n where
  toFun p := ArtinGalois.ArchimedeanStandardDatum.eH E n (xA p.1.1 (Multiplicative.toAdd p.2))
  map_one' := by
    show ArtinGalois.ArchimedeanStandardDatum.eH E n (xA (1 : GLq E (n + 1)) 0) = 1
    rw [xA_one, map_one]
  map_mul' p q := by
    rw [← map_mul, xA_mul]; rfl
theorem parabolicParam_injective (σ : Finset ℕ) : Function.Injective (fw (E := E) n σ) := by
  refine (injective_iff_map_eq_one _).2 fun p hp => ?_
  have hp' : ArtinGalois.ArchimedeanStandardDatum.eH E n (xA p.1.1 (Multiplicative.toAdd p.2)) = 1 := hp
  have h1 : rationalToAdelicGL₅ E (n + 1) p.1.1 = 1 := by
    rw [← e0_xA p.1.1 (Multiplicative.toAdd p.2), hp']; exact map_one _
  have h2 : p.1.1 = 1 := rat_inj (by rw [h1, map_one])
  obtain ⟨i⟩ := nonempty_complexPlaces₄ (E := E)
  have h3 := adelicSplit_fst_rational_two_pow p.1.1 (Multiplicative.toAdd p.2) i
  rw [hp', h2, map_one, one_mul] at h3
  have h3' : (1 : GL (Fin (n + 1)) ℂ) = Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) (t2 (Multiplicative.toAdd p.2)) := h3
  have h4 : (2 : ℂ) ^ (Multiplicative.toAdd p.2) = 1 := by
    have h5 : (Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) (t2 (Multiplicative.toAdd p.2))).val 0 0 = 1 := by rw [← h3']; simp
    rw [AutomorphicCohomology.AdelicNormEmbeddingSum.sc_val] at h5
    simpa [t2] using h5
  have h6 : (2 : ℝ) ^ (Multiplicative.toAdd p.2) = 1 := by
    have := congrArg norm h4
    simpa using this
  have h7 : Multiplicative.toAdd p.2 = 0 := by
    exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) (h6.trans (zpow_zero _).symm)
  exact Prod.ext (Subtype.ext h2) h7
theorem ex_p (u : GeneralLinearDatum₂ l) (σ : Finset ℕ) (Δ : Subgroup (GiN E n × GfN E n))
    (hΔ : ∀ x, x ∈ Δ ↔ x ∈ u.Γ ∧ ∀ i, x.1 i ∈ standardParabolic ℂ (n + 1) σ) :
    ∃ p : Δ ≃* standardParabolic E (n + 1) σ × Multiplicative ℤ, ∀ x : Δ, x.1 = ArtinGalois.ArchimedeanStandardDatum.eH E n (xA (p x).1.1 (Multiplicative.toAdd (p x).2)) := by
  have hm : ∀ y, fw (E := E) n σ y ∈ Δ := fun y => (hΔ _).2 ⟨(mem_Γ u _).2 ⟨_, _, rfl⟩, fun i => (archCoord_mem_parabolic_iff i σ _ _).2 y.1.2⟩
  let f : standardParabolic E (n + 1) σ × Multiplicative ℤ →* Δ := (fw (E := E) n σ).codRestrict Δ hm
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => parabolicParam_injective σ (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨h1, h2⟩ := (hΔ _).1 x.2
    obtain ⟨γ, k, e⟩ := (mem_Γ u _).1 h1
    obtain ⟨i⟩ := nonempty_complexPlaces₄ (E := E)
    have hγ : γ ∈ standardParabolic E (n + 1) σ := (archCoord_mem_parabolic_iff i σ γ k).1 (e ▸ h2 i)
    exact ⟨(⟨γ, hγ⟩, Multiplicative.ofAdd k), Subtype.ext e.symm⟩
  refine ⟨(MulEquiv.ofBijective f hf).symm, fun x => ?_⟩
  have := (MulEquiv.ofBijective f hf).apply_symm_apply x
  exact (congrArg Subtype.val this).symm
end lat
theorem S1 (γ : GLq E (n + 1)) (ex : ℝ) : ∏ i : AutomorphicRepresentationsGL.CP E, ‖(Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ).val.det‖ ^ (-ex) = abD (rationalToAdelicGL₅ E (n + 1) γ) ^ (ex / 2) := by
  have e1 : ∀ i : AutomorphicRepresentationsGL.CP E, (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ).val.det = AutomorphicRepresentationsGL.coE i γ.val.det := fun i => by
    show (γ.val.map (AutomorphicRepresentationsGL.coE i)).det = _
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simp only [e1]
  rw [Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)]
  have hd := absDet_rational_product_formula γ
  set P := ∏ i : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE i γ.val.det‖ with hP
  have hpos : 0 < P := Finset.prod_pos fun i _ => norm_pos_iff.2 (by
    rw [Ne, map_eq_zero]
    exact (Matrix.isUnit_iff_isUnit_det _).1 γ.isUnit |>.ne_zero)
  have hD : abD (rationalToAdelicGL₅ E (n + 1) γ) = (P ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hd
  rw [hD, Real.inv_rpow (pow_pos hpos 2).le, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, Real.rpow_neg hpos.le]
  congr 2
  push_cast
  ring
theorem S2 (l : ArtinGalois.RCt.WeightWithModels E (n + 1)) (r : ℝ) (hr : 0 < r) : ∏ i : AutomorphicRepresentationsGL.CP E, ((r ^ (n + 1)) ^ (-l.ex) *
    (r ^ (∑ j, l.a (AutomorphicRepresentationsGL.coE i) j) * r ^ (∑ j, l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) j))) = 1 := by
  have hc : (Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ) ≠ 0 := by
    have := nonempty_complexPlaces₄ (E := E)
    exact_mod_cast Fintype.card_ne_zero
  have e : ∀ i : AutomorphicRepresentationsGL.CP E, (r ^ (n + 1)) ^ (-l.ex) * (r ^ (∑ j, l.a (AutomorphicRepresentationsGL.coE i) j) * r ^ (∑ j, l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) j)) =
      r ^ (((n + 1 : ℕ) : ℝ) * -l.ex + ((∑ j, (l.a (AutomorphicRepresentationsGL.coE i) j : ℝ)) + ∑ j, (l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) j : ℝ))) := fun i => by
    rw [Real.rpow_add hr, Real.rpow_add hr, Real.rpow_mul hr.le, Real.rpow_natCast]
    congr 2
    · rw [← Int.cast_sum, Real.rpow_intCast]
    · rw [← Int.cast_sum, Real.rpow_intCast]
  simp only [e]
  rw [← Real.rpow_sum_of_pos hr, Finset.sum_add_distrib, ← sum_emb (fun τ => ∑ j, (l.a τ j : ℝ))]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ArtinGalois.RCt.WeightWithModels.ex]
  have : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [show (Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ) * (((n + 1 : ℕ) : ℝ) * -((∑ τ, ∑ j, (l.a τ j : ℝ)) / (((n + 1 : ℕ) : ℝ) * Fintype.card (AutomorphicRepresentationsGL.CP E)))) = -∑ τ, ∑ j, (l.a τ j : ℝ) by
    field_simp]
  simp
end ArtinGaloisProofs.cohn
