import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketIntegral.IntegralBound
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.CoefficientwiseIntegrals
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.EmptyConfigurationTerm
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

variable {h : ℕ}

abbrev InnerVariables (h : ℕ) := (Fin h → ℝ) × ℝ

def eJ (h : ℕ) : (J h → ℝ) ≃ᵐ InnerVariables h :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : J h => ℝ).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.funUnique (Fin 1) ℝ))

def eK (h : ℕ) : (K2 h → ℝ) ≃ᵐ InnerVariables h × InnerVariables h :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : K2 h => ℝ).trans (MeasurableEquiv.prodCongr (eJ h) (eJ h))

lemma measurePreserving_eJ (h : ℕ) : MeasurePreserving (eJ h) volume volume :=
  ((MeasurePreserving.id _).prod (volume_preserving_funUnique (Fin 1) ℝ)).comp
    (volume_measurePreserving_sumPiEquivProdPi fun _ : J h => ℝ)

lemma measurePreserving_eK (h : ℕ) : MeasurePreserving (eK h) volume volume :=
  ((measurePreserving_eJ h).prod (measurePreserving_eJ h)).comp (volume_measurePreserving_sumPiEquivProdPi fun _ : K2 h => ℝ)

def negRightCoords (h : ℕ) (s : K2 h → ℝ) : K2 h → ℝ := fun m => Sum.elim (fun _ => (id : ℝ → ℝ)) (fun _ r => -r) m (s m)

lemma measurePreserving_negRightCoords (h : ℕ) : MeasurePreserving (negRightCoords h) volume volume :=
  volume_preserving_pi (f := fun m : K2 h => Sum.elim (fun _ => (id : ℝ → ℝ)) (fun _ r => -r) m) (fun m => by
    rcases m with m | m
    · exact MeasurePreserving.id _
    · exact Measure.measurePreserving_neg _)

def prodProdSwap {A Z : Type} (p : (A × A) × (Z × Z)) : (A × Z) × (A × Z) := ((p.1.1, p.2.1), (p.1.2, p.2.2))

lemma measurePreserving_shuf {A Z : Type} [MeasureSpace A] [MeasureSpace Z] [SigmaFinite (volume : Measure A)]
    [SigmaFinite (volume : Measure Z)] :
    MeasurePreserving (prodProdSwap : (A × A) × (Z × Z) → (A × Z) × (A × Z)) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (A × A) × (Z × Z) ≃ᵐ A × A × Z × Z) volume volume :=
    measurePreserving_prodAssoc _ _ _
  have hsw : MeasurePreserving (fun p : A × Z × Z => (p.2.1, (p.1, p.2.2))) volume volume := by
    have a1 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : A × Z × Z ≃ᵐ (A × Z) × Z) volume volume :=
      (measurePreserving_prodAssoc (volume : Measure A) (volume : Measure Z) (volume : Measure Z)).symm _
    have a2 : MeasurePreserving (Prod.map Prod.swap id : (A × Z) × Z → (Z × A) × Z) volume volume :=
      Measure.measurePreserving_swap.prod (MeasurePreserving.id _)
    have a3 : MeasurePreserving (MeasurableEquiv.prodAssoc : (Z × A) × Z ≃ᵐ Z × A × Z) volume volume :=
      measurePreserving_prodAssoc _ _ _
    exact (a3.comp (a2.comp a1))
  have h4 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : A × Z × A × Z ≃ᵐ (A × Z) × A × Z) volume volume :=
    (measurePreserving_prodAssoc (volume : Measure A) (volume : Measure Z) (volume : Measure (A × Z))).symm _
  exact h4.comp (((MeasurePreserving.id (volume : Measure A)).prod hsw).comp h1)

def assembleLineVariables (h : ℕ) (p : (ℝ × ℝ) × (K2 h → ℝ)) : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h := prodProdSwap (p.1, eK h (negRightCoords h p.2))

lemma measurePreserving_unpair (h : ℕ) : MeasurePreserving (assembleLineVariables h) volume volume :=
  measurePreserving_shuf.comp ((MeasurePreserving.id _).prod ((measurePreserving_eK h).comp (measurePreserving_negRightCoords h)))

lemma int_le {f : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h → ℂ} (hf : Integrable f) {b : ℝ × ℝ → ℝ} (hb : Integrable b)
    (hin : ∀ τ, ‖∫ s, f (assembleLineVariables h (τ, s))‖ ≤ b τ) : ‖∫ t, f t‖ ≤ ∫ τ, b τ := by
  have hm := measurePreserving_unpair h
  have hi : Integrable (fun p => f (assembleLineVariables h p)) := hm.integrable_comp_of_integrable hf
  have he : ∫ t, f t = ∫ p, f (assembleLineVariables h p) := by
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable]
    rw [hm.map_eq]; exact hf.aestronglyMeasurable
  rw [he, Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  exact norm_integral_le_of_norm_le hb (Eventually.of_forall hin)

variable {B : Places}

def BracketCopyData.cj (C : BracketCopyData B h) : BracketCopyData B h := ⟨st C.f, fun a => st (C.g a), fun a ν => conj (C.η a ν), conj C.u⟩

lemma conj_hat (η : ℝ → ℂ) (z : ℂ) : conj (hat η z) = hat (fun ν => conj (η ν)) (conj z) := by
  simp only [hat]
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun ν => ?_)
  simp [← Complex.exp_conj]

lemma conj_mellinKernel_comm (α : ℂ) : conj (kk α) = kk (conj α) := by
  simp only [kk, conj_hat, Complex.conj_ofReal]

variable (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.HasBoundedNormMultiplicity)
include hm hB

lemma st_comb {S : Type} [Fintype S] (cf : S → ℂ) (d : S → B.P → ℂ) (w : S → ℂ) :
    st (comb cf d w) = comb (fun s => conj (cf s)) (fun s => st (d s)) fun s => conj (w s) := by
  funext p
  simp only [comb]
  simp only [← st_sh hm hB]
  simp [st, comb]

lemma conj_D (a a' : B.P → ℂ) : conj (D a a') = D (st a) (st a') := by
  simp only [D, pairing_star_star hm hB, ← Complex.exp_conj]

lemma conj_exponent_eq_conj (C : BracketCopyData B h) (q : J h → ℂ) (s : ThetaPartIndex h) : C.cj.w (fun m => conj (q m)) s = conj (C.w q s) := by
  obtain ⟨_ | a, b⟩ := s <;> cases b <;> simp [BracketCopyData.w, BracketCopyData.cj, qα, leftCoordinates]

lemma conj_datum_eq_star (C : BracketCopyData B h) (s : ThetaPartIndex h) : C.cj.d s = st (C.d s) := by
  obtain ⟨_ | a, b⟩ := s <;> rfl

lemma star_part_eq_conj_part (C : BracketCopyData B h) (x : Bool) (q : J h → ℂ) : st (C.P x q) = C.cj.P x (fun m => conj (q m)) := by
  rw [BracketCopyData.P, st_comb hm hB, BracketCopyData.P]
  congr 1
  · funext s; simp only [cfP, sgn]; split <;> [split; skip] <;> simp
  · funext s; exact (conj_datum_eq_star hm hB C s).symm
  · funext s; exact (conj_exponent_eq_conj hm hB C q s).symm

lemma conj_ker0 (C : BracketCopyData B h) (vdm : Bool) (j : ℝ) {Y : ℝ} (hY : 0 < Y) (q : J h → ℂ) :
    conj (C.uncutKernel vdm j Y q) = C.cj.uncutKernel vdm j Y (fun m => conj (q m)) := by
  simp only [BracketCopyData.uncutKernel, map_mul]
  congr 1
  · congr 1
    · simp only [kz', map_mul, map_prod, conj_hat, ← Complex.exp_conj, Complex.conj_ofReal]
      congr 1
      cases vdm
      · simp
      · simp only [if_true, RingHom.map_det]
        congr 1
        ext a b
        simp [Matrix.vandermonde_apply, leftCoordinates, ← Complex.exp_conj]
    · simp only [BracketCopyData.dz, conj_D hm hB]
      congr 1
      funext p
      simp only [← st_sh hm hB, BracketCopyData.cj, leftCoordinates]
      simp [st, st_sh hm hB]
  · rw [qα, qα, Complex.cpow_conj, Complex.conj_ofReal]
    rw [Complex.arg_ofReal_of_nonneg hY.le]; exact Real.pi_ne_zero.symm

end ArtinGaloisProofs.EmptyConfigurationTerm
