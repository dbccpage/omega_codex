import Gln.ArtinConjecture.GaloisFields.TraceFormula.IrrelevantOrbits.OrbitEquivalence
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.NoncontributingOrbits
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OBad
variable {k : Fld} [NumberField k] [IsCMField k]

def orbSetoid (g : GlobalChoices k) {N : ℕ} (A : Set (g.RationalSymmetricSpaceModCenter N)) : Setoid A where
  r a b := b.1 ∈ Orb g a.1
  iseqv := ⟨fun a => orb_refl g a.1, fun h => orb_symm g h, fun h h' => orb_trans g h h'⟩

def fibEquiv (g : GlobalChoices k) {N : ℕ} (A : Set (g.RationalSymmetricSpaceModCenter N)) (hA : ArtinGalois.AutomorphicHeckeAnalysis.Vn.IsUnipotentStable g A) (q : Quotient (orbSetoid g A)) :
    {a : A // Quotient.mk (orbSetoid g A) a = q} ≃ Orb g q.out.1 where
  toFun a := ⟨a.1.1, orb_symm g (Quotient.exact (a.2.trans (Quotient.out_eq q).symm))⟩
  invFun b := ⟨⟨b.1, by
      obtain ⟨u, v, z, h1, h2, h3, h4⟩ := b.2
      exact hA _ q.out.2 _ u v z h1 h2 h3 h4⟩,
    (Quotient.sound (s := orbSetoid g A) (a := q.out) b.2).symm.trans (Quotient.out_eq q)⟩
  left_inv a := Subtype.ext (Subtype.ext rfl)
  right_inv b := Subtype.ext rfl

theorem tsum_regroup (g : GlobalChoices k) {N : ℕ} (A : Set (g.RationalSymmetricSpaceModCenter N)) (hA : ArtinGalois.AutomorphicHeckeAnalysis.Vn.IsUnipotentStable g A) (f : g.RationalSymmetricSpaceModCenter N → ℂ)
    (hf : Summable fun s => ‖f s‖) :
    ∑' a : A, f a.1 = ∑' q : Quotient (orbSetoid g A), ∑' b : Orb g q.out.1, f b.1 := by
  have hsA : Summable fun a : A => f a.1 := (Summable.of_norm hf).subtype A
  let e := Equiv.sigmaFiberEquiv (Quotient.mk (orbSetoid g A))
  have hsig : Summable fun p : (Σ q, {a : A // Quotient.mk (orbSetoid g A) a = q}) => f (e p).1 :=
    (e.summable_iff (f := fun a : A => f a.1)).mpr hsA
  calc ∑' a : A, f a.1 = ∑' p : (Σ q, {a : A // Quotient.mk (orbSetoid g A) a = q}), f (e p).1 :=
        (e.tsum_eq (fun a : A => f a.1)).symm
    _ = ∑' q, ∑' c : {a : A // Quotient.mk (orbSetoid g A) a = q}, f c.1.1 :=
        hsig.tsum_sigma' (fun q => hsA.subtype {a | Quotient.mk (orbSetoid g A) a = q})
    _ = _ := by
        congr 1; funext q
        exact (fibEquiv g A hA q).tsum_eq (fun b : Orb g q.out.1 => f b.1)

theorem partialIntegral_eq_zero_of_orbits (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (A : Set (g.RationalSymmetricSpaceModCenter N)) (hA : ArtinGalois.AutomorphicHeckeAnalysis.Vn.IsUnipotentStable g A)
    (hc : OrbitSumAbsolutelyConverges g Φ) (h0 : ∀ s ∈ A, partI g Φ (Orb g s) = 0) : partI g Φ A = 0 := by
  have hD : NullMeasurableSet (g.Z N).DU (g.Z N).μU := (g.Z N).fdU.nullMeasurableSet
  let F : Quotient (orbSetoid g A) → AdelicUpperUnipotent k N → ℂ := fun q u =>
    (∑' b : Orb g q.out.1, Φ (g.act b.1.out.1.1 u.1)) * ((g.Z N).χ u.1)⁻¹
  have hχ : ∀ u : AdelicUpperUnipotent k N, ‖((g.Z N).χ u.1)⁻¹‖ₑ = 1 := fun u => by
    have hn : ‖((g.Z N).χ u.1)⁻¹‖ = 1 := by rw [norm_inv, Fix.χ, Circle.norm_coe, inv_one]
    rw [← ofReal_norm, hn, ENNReal.ofReal_one]
  have step1 : partI g Φ A = ∫ u in (g.Z N).DU, ∑' q, F q u ∂(g.Z N).μU := by
    unfold partI
    refine integral_congr_ae ((ae_restrict_mem₀ hD).mono fun u hu => ?_)
    simp only [F]
    rw [tsum_mul_right, tsum_regroup g A hA (fun s => Φ (g.act s.out.1.1 u.1)) (hc.1 u hu)]
  have hmeas : ∀ q, AEStronglyMeasurable (F q) ((g.Z N).μU.restrict (g.Z N).DU) :=
    fun q => hc.2.2 (Orb g q.out.1)
  have hfin : ∑' q, ∫⁻ u, ‖F q u‖ₑ ∂((g.Z N).μU.restrict (g.Z N).DU) ≠ ⊤ := by
    rw [← lintegral_tsum fun q => (hmeas q).enorm]
    refine ne_top_of_le_ne_top (hc.2.1.2).ne (lintegral_mono_ae ((ae_restrict_mem₀ hD).mono fun u hu => ?_))
    have hs := hc.1 u hu
    let f : g.RationalSymmetricSpaceModCenter N → ℂ := fun s => Φ (g.act s.out.1.1 u.1)
    let e := Equiv.sigmaFiberEquiv (Quotient.mk (orbSetoid g A))
    let G : (Σ q, {a : A // Quotient.mk (orbSetoid g A) a = q}) → ℝ≥0∞ := fun p => ‖f (e p).1‖ₑ
    calc ∑' q, ‖F q u‖ₑ ≤ ∑' q, ∑' b : Orb g q.out.1, ‖f b.1‖ₑ := ENNReal.tsum_le_tsum fun q => by
          simp only [F]; rw [enorm_mul, hχ, mul_one]
          exact enorm_tsum_le_tsum_enorm
      _ = ∑' q, ∑' c : {a : A // Quotient.mk (orbSetoid g A) a = q}, ‖f c.1.1‖ₑ := by
          congr 1; funext q
          exact ((fibEquiv g A hA q).tsum_eq (fun b : Orb g q.out.1 => ‖f b.1‖ₑ)).symm
      _ = ∑' p, G p := (ENNReal.tsum_sigma' G).symm
      _ = ∑' a : A, ‖f a.1‖ₑ := e.tsum_eq (fun a : A => ‖f a.1‖ₑ)
      _ ≤ ∑' s, ‖f s‖ₑ := (by first | simpa using! (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _) | (convert (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _) using 2 <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (convert (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _) using 3 <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (convert (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _) <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (have hh := (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _); simp_all; done) | with_unfolding_all exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _))
      _ = ‖∑' s, ‖f s‖‖ₑ := by
          rw [Real.enorm_eq_ofReal (tsum_nonneg fun _ => norm_nonneg _),
            ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs]
          simp [ofReal_norm, f]
  rw [step1, integral_tsum hmeas hfin]
  have h1 : ∀ q, ∫ u, F q u ∂((g.Z N).μU.restrict (g.Z N).DU) = 0 := fun q => h0 q.out.1 q.out.2
  simp only [h1, tsum_zero]
end ArtinGaloisProofs.NoncontributingOrbits
