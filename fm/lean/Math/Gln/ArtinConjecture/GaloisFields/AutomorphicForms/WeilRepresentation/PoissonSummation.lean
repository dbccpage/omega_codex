import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeilRepresentation.GlobalKudlaAction
import Gln.ArtinConjecture.GaloisFields.Adeles.UnitaryGroups.QuadraticExtensionAdeles
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.AdelicPoissonSummation
open NumberField MeasureTheory Filter Topology Set
open ArtinGalois.UGrp ArtinGalois.GlobalWeilTheta ArtinGalois.GlobalKudlaAction
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK)
open RankinSelbergTheory (AdelicRowVector)
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

theorem nrm_one (χ : AddChar (AdeleRingProduct K) ℂ) (hc : Continuous χ) (hr : ∀ q, χ (φK K q) = 1) (x : AdeleRingProduct K) : ‖χ x‖ = 1 := by
  obtain ⟨C, hC, hcov⟩ := LocalHarmonicAnalysis.FlathNumberField.cocompact_field_in_adeles (K := K)
  obtain ⟨B, hB⟩ := (hC.image (hc.norm)).bddAbove
  have bd : ∀ y, ‖χ y‖ ≤ B := fun y => by
    obtain ⟨q, hq⟩ := hcov y
    have := hB ⟨_, hq, rfl⟩
    simpa [AddChar.map_add_eq_mul, hr] using this
  have le : ∀ y, ‖χ y‖ ≤ 1 := fun y => not_lt.1 fun h => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B h
    have := bd (n • y)
    rw [AddChar.map_nsmul_eq_pow, norm_pow] at this
    exact (hn.trans_le this).false
  refine le_antisymm (le x) ?_
  have h1 : ‖χ x‖ * ‖χ (-x)‖ = 1 := by
    rw [← norm_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, norm_one]
  nlinarith [le (-x), norm_nonneg (χ x)]

theorem classify (χ : AddChar (AdeleRingProduct K) ℂ) (hc : Continuous χ) (hr : ∀ q, χ (φK K q) = 1) (hnt : ∃ x, χ x ≠ 1) :
    ∃ a : K, a ≠ 0 ∧ ∀ x, χ x = χK K (φK K a * x) := by
  let f : (Fin 1 → AdeleRingProduct K) → ℂ := fun x => χ (x 0)
  have fc : Continuous f := hc.comp (continuous_apply 0)
  have fp : ∀ (q : Fin 1 → K) x, f ((fun i => φK K (q i)) + x) = f x := fun q x => by
    simp [f, AddChar.map_add_eq_mul, hr]
  have : IsFiniteMeasure ((RankinSelbergTheory.μV K (Fin 1)).restrict (RankinSelbergTheory.AdelicVectorFundamentalDomain K (Fin 1))) := inferInstance
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin 1 → K, ∫ u in RankinSelbergTheory.AdelicVectorFundamentalDomain K (Fin 1), f u * χK K (RankinSelbergTheory.rv ξ ⬝ᵥ u) ∂(RankinSelbergTheory.μV K (Fin 1)) ≠ 0 := by
    by_contra! h
    have z := psK.complete ((RankinSelbergTheory.μV K (Fin 1)).restrict (RankinSelbergTheory.AdelicVectorFundamentalDomain K (Fin 1))) (p := id)
      (fun g hg => hg.aestronglyMeasurable) fc fp h
    have e : ∀ u : Fin 1 → AdeleRingProduct K, f (id u) * conj (f (id u)) = 1 := fun u => by
      rw [Complex.mul_conj', show ‖f (id u)‖ = 1 from nrm_one χ hc hr _]; simp
    simp only [e] at z
    simp at z
  let g : Fin 1 → AdeleRingProduct K → ℂ := fun _ t => χ t * χK K (φK K (ξ 0) * t)
  have hg : ∀ t, g 0 t = 1 := fun t => by
    by_contra c
    apply hξ
    have hd : ∀ u : AdelicRowVector K (Fin 1), f u * χK K (RankinSelbergTheory.rv ξ ⬝ᵥ u) = g 0 (u 0) := fun u => by
      simp [f, g, RankinSelbergTheory.rv, dotProduct]
    simp only [hd]
    let y : AdelicRowVector K (Fin 1) := fun _ => t
    let : AddAction (Fin 1 → K) (AdelicRowVector K (Fin 1)) := RankinSelbergTheory.ra
    have h := (RankinSelbergTheory.fdT (RankinSelbergTheory.μV K (Fin 1)) (.refl _) (measurable_add_const y) fun _ _ => add_assoc _ _ _)
    have : MeasurableConstVAdd (Fin 1 → K) (AdelicRowVector K (Fin 1)) := ⟨fun ξ => measurable_const_add (RankinSelbergTheory.rv ξ)⟩
    have : VAddInvariantMeasure (Fin 1 → K) (AdelicRowVector K (Fin 1)) (RankinSelbergTheory.μV K (Fin 1)) :=
      ⟨fun ξ s _ => measure_preimage_add _ (RankinSelbergTheory.rv ξ) s⟩
    have per : ∀ (η : Fin 1 → K) (u : AdelicRowVector K (Fin 1)), g 0 ((RankinSelbergTheory.rv η + u) 0) = g 0 (u 0) := fun η u => by
      simp [g, RankinSelbergTheory.rv, mul_add, AddChar.map_add_eq_mul, hr, ← map_mul, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_rat]
    have h2 := h.setIntegral_eq RankinSelbergTheory.fdV (f := fun u => g 0 ((u + y) 0)) fun η u => by
      show g 0 ((RankinSelbergTheory.rv η + u + y) 0) = _
      rw [add_assoc, per]
    rw [(measurePreserving_add_right (RankinSelbergTheory.μV K (Fin 1)) y).setIntegral_preimage_emb (measurableEmbedding_addRight y)
      fun u => g 0 (u 0)] at h2
    have gm : ∀ u : AdelicRowVector K (Fin 1), g 0 ((u + y) 0) = g 0 (u 0) * g 0 t := fun u => by
      simp [g, y, mul_add, AddChar.map_add_eq_mul]; ring
    simp only [gm, integral_mul_const] at h2
    exact by_contra fun z => c (mul_left_cancel₀ z (h2.symm.trans (mul_one _).symm))
  have ev : ∀ x, χ x = χK K (φK K (-ξ 0) * x) := fun x => by
    rw [map_neg, neg_mul, AddChar.map_neg_eq_inv]
    exact eq_inv_of_mul_eq_one_left (hg x)
  refine ⟨-ξ 0, fun e => ?_, ev⟩
  obtain ⟨x, hx⟩ := hnt
  exact hx (by rw [ev x, e, map_zero, zero_mul, AddChar.map_zero_eq_one])

variable {Kp : Type} [Field Kp] [NumberField Kp] {m : ℕ}

def E (Kp : Type) [Field Kp] [NumberField Kp] (m : ℕ) : (Fin m → A Kp) ≃ₜ+ AdelicRowVector Kp (Fin m) where
  toFun x i := ArtinGaloisProofs.QuadraticAdeleIso.psi Kp (x i)
  invFun x i := (ArtinGaloisProofs.QuadraticAdeleIso.psi Kp).symm (x i)
  left_inv x := funext fun i => (ArtinGaloisProofs.QuadraticAdeleIso.psi Kp).symm_apply_apply _
  right_inv x := funext fun i => (ArtinGaloisProofs.QuadraticAdeleIso.psi Kp).apply_symm_apply _
  map_add' x y := funext fun i => map_add _ _ _
  continuous_toFun := continuous_pi fun i => (ArtinGaloisProofs.QuadraticAdeleIso.psi_cont Kp).comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i => (ArtinGaloisProofs.QuadraticAdeleIso.psi_symm_cont Kp).comp (continuous_apply i)

theorem E_rat (l : Fin m → Kp) : E Kp m (fun i => algebraMap Kp (A Kp) (l i)) = RankinSelbergTheory.rv l :=
  funext fun i => ArtinGaloisProofs.QuadraticAdeleIso.psi_alg Kp (l i)

theorem coordEquiv_symm_rationalVector (l : Fin m → Kp) : (E Kp m).symm (RankinSelbergTheory.rv l) = fun i => algebraMap Kp (A Kp) (l i) := by
  rw [← E_rat, (E Kp m).symm_apply_apply]

theorem psi_eq (ψ : AdelicAdditiveCharacter Kp) : ∃ a : Kp, a ≠ 0 ∧ ∀ x y : Fin m → A Kp,
    ψ.ψ (∑ i, x i * y i) = χK Kp (E Kp m x ⬝ᵥ φK Kp a • E Kp m y) := by
  let χ : AddChar (AdeleRingProduct Kp) ℂ := ψ.ψ.compAddMonoidHom (ArtinGaloisProofs.QuadraticAdeleIso.psi Kp).symm.toAddMonoidHom
  have hap : ∀ z, χ (ArtinGaloisProofs.QuadraticAdeleIso.psi Kp z) = ψ.ψ z := fun z => congrArg ψ.ψ ((ArtinGaloisProofs.QuadraticAdeleIso.psi Kp).symm_apply_apply z)
  obtain ⟨a, ha, he⟩ := classify χ (ψ.cont.comp (ArtinGaloisProofs.QuadraticAdeleIso.psi_symm_cont Kp))
    (fun q => by rw [← ArtinGaloisProofs.QuadraticAdeleIso.psi_alg, hap, ψ.rat]) (by
      obtain ⟨x, hx⟩ := ψ.nontriv
      exact ⟨ArtinGaloisProofs.QuadraticAdeleIso.psi Kp x, by rwa [hap]⟩)
  refine ⟨a, ha, fun x y => ?_⟩
  rw [← hap, he, dotProduct_smul, smul_eq_mul]
  refine congrArg _ (congrArg _ ?_)
  simp [E, dotProduct, map_sum, map_mul]

theorem poisson_a {a : Kp} (ha : a ≠ 0) {Φ : AdelicRowVector Kp (Fin m) → ℂ} (hΦ : RankinSelbergTheory.RapidDecayWithFourier Φ) :
    Summable (fun ξ => Φ (RankinSelbergTheory.rv ξ)) ∧ Summable (fun l => RankinSelbergTheory.FT Φ (φK Kp a • RankinSelbergTheory.rv l)) ∧
    ∑' l, RankinSelbergTheory.FT Φ (φK Kp a • RankinSelbergTheory.rv l) = ∑' ξ, Φ (RankinSelbergTheory.rv ξ) := by
  obtain ⟨⟨hc, N, hN, hb⟩, -, N', hN', hb'⟩ := hΦ
  have hk : RankinSelbergTheory.nd Kp (Fin m) < RankinSelbergTheory.nd Kp (Fin m) + 1 := lt_add_one _
  obtain ⟨C, hC⟩ := hb (RankinSelbergTheory.nd Kp (Fin m) + 1)
  obtain ⟨C', hC'⟩ := hb' (RankinSelbergTheory.nd Kp (Fin m) + 1)
  have s' := hC'.sum hN' hk
  let σ : (Fin m → Kp) ≃ (Fin m → Kp) := (LinearEquiv.smulOfUnit (Units.mk0 a ha)).toEquiv
  have hσ : ∀ l, φK Kp a • RankinSelbergTheory.rv l = RankinSelbergTheory.rv (σ l) := fun l => (RankinSelbergTheory.rationalVector_smul a l).symm
  simp only [hσ]
  refine ⟨hC.sum hN hk, s'.comp_injective σ.injective, ?_⟩
  rw [RankinSelbergTheory.poisson0 hc hC hN hk s']
  exact σ.tsum_eq fun η => RankinSelbergTheory.FT Φ (RankinSelbergTheory.rv η)

theorem integrable_of_schwartzBruhat {Φ : AdelicRowVector Kp (Fin m) → ℂ} (hΦ : RankinSelbergTheory.RapidDecayWithFourier Φ) : Integrable Φ (RankinSelbergTheory.μV Kp (Fin m)) := by
  obtain ⟨⟨hc, N, hN, hb⟩, -⟩ := hΦ
  obtain ⟨C, hC⟩ := hb (RankinSelbergTheory.nd Kp (Fin m) + 1)
  exact hC.int hN (lt_add_one _) hc.aestronglyMeasurable

end ArtinGaloisProofs.AdelicPoissonSummation
