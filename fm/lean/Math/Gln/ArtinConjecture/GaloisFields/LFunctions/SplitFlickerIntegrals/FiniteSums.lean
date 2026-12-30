import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitFlickerIntegrals.ZetaAbsoluteConvergence
import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitFlickerIntegrals.FourierSubstitution
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.Folding
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceFold
open SymplecticTransfer LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} {Q : QS G} {n r : ℕ}

theorem tilde_apply_eq {x : LocalCorrespondence.LF} {r : ℕ} (W : x.G (r + 1) → ℂ) (g : x.G (r + 1)) : LocalCorrespondence.tilde W g = W (th g) := by
  show LocalCorrespondence.ev _ _ = _
  rw [show ((g⁻¹).valᵀ).submatrix Fin.rev id = (th g).val from Matrix.ext fun i j => ?_, LocalCorrespondence.LocalFunctionalEquation.ev_val]
  rw [th, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i.rev (fun c _ hc => by simp [Jn_val, hc]) (by simp)]
  simp [Jn_val]
  rw [← Matrix.coe_units_inv]
  rfl

theorem fold_q (Q : QS G) (r : ℕ) : ∃ C : ℂ, ∀ K : Q.x.G r × Q.x.G r → ℂ, Continuous K →
    Integrable K ((hG Q.x r).prod (μN Q.x r)) →
    LocalCorrespondence.iwasawaIntegral₂ Q.D (fun a₁ => LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₂ =>
      ∫ b, K (uM b * a₁, a₂) ∂Measure.pi fun _ : QL.Tri r => Q.splitQuotientMeasure) =
      C * ∫ a, ∫ c, K (c, a) ∂hG Q.x r ∂μN Q.x r := by
  obtain ⟨ρ, -, hρ⟩ := integral_pi_splitQuotientMeasure Q r
  obtain ⟨c, -, hc⟩ := LocalCorrespondence.jacquet_piatetski_shapiro_shalika_first_property Q.x Q.D r
  obtain ⟨κ, hκ⟩ := fold Q.D r
  refine ⟨c * c * ρ * κ, fun K hK hI => ?_⟩
  simp only [hρ, unipotentQuotientIntegral_const_mul_eq]
  simp only [hc, intN_mul]
  erw [intN_mul, hκ K hK hI]
  ring

theorem partialOrbital_eq_lastRowFunction (hr : r < n) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (c a : Q.x.G r) (xr : Fin r → Q.y.K) :
    Q.SplitPartialOrbitalIntegral n r Φ c.val a.val xr = lastRowFunction Q n Φ (a⁻¹ * c) (xr ᵥ* (pG Q a).val) := by
  have := Fa_mul_left_eq_Fa_vecMul (Q := Q) hr Φ a (a⁻¹ * c) 1 xr
  rw [mul_inv_cancel_left, mul_one, Units.val_one] at this
  exact this

theorem hat_partialOrbital_eq_lastRowFunctionFourier (hr : r < n) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (c a : Q.x.G r) (b : Fin r → Q.y.K) :
    LocalCorrespondence.hat Q.Dy (Q.SplitPartialOrbitalIntegral n r Φ c.val a.val) b =
      (((nn a)⁻¹ : ℝ) : ℂ) * lastRowFunctionFourier Q n Φ (a⁻¹ * c) ((pG Q a⁻¹).val *ᵥ b) := by
  rw [show Q.SplitPartialOrbitalIntegral n r Φ c.val a.val = fun v => lastRowFunction Q n Φ (a⁻¹ * c) (v ᵥ* (pG Q a).val) from
    funext fun v => partialOrbital_eq_lastRowFunction hr Φ c a v, hat_mul]
  rfl

theorem locallyConstant_compactSupport_comp_pv {φ : (Fin r → Q.y.K) → ℂ} (h1 : IsLocallyConstant φ) (h2 : HasCompactSupport φ) :
    IsLocallyConstant (fun v => φ (pv Q v)) ∧ HasCompactSupport fun v => φ (pv Q v) := by
  refine ⟨h1.comp_continuous (continuous_embeddingPreimage_vector Q), HasCompactSupport.intro
    (h2.image (f := fun (w : Fin r → Q.y.K) i => Q.e.f (w i))
      (continuous_pi fun i => Q.e.cont.comp (continuous_apply i))) fun v hv => ?_⟩
  by_contra hne
  exact hv ⟨pv Q v, subset_tsupport _ hne, funext fun i => embedding_apply_preimage Q (v i)⟩

theorem term₁ {φ : Q.x.G (r + 1) → (Fin (r + 1) → Q.y.K) → ℂ} {g : Q.x.G (r + 1)}
    (h1 : IsLocallyConstant (φ g)) (h2 : HasCompactSupport (φ g))
    {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r + 1)} {W₁ W₂ : Q.x.G (r + 1) → ℂ}
    (hW₁ : W₁ ∈ σ₁.Wh Q.D.ψ⁻¹) (hW₂ : W₂ ∈ σ₂.Wh Q.D.ψ) {κ : ℂ}
    (hκ : ∀ (V₁ V₂ : Q.x.G (r + 1) → ℂ) (Fs : (Fin (r + 1) → Q.y.K) → ℂ) (z : ℂ),
      Q.flickerIntegral V₁ V₂ Fs z = κ * AutomorphicRepresentationsGL.intN (v := Q.x.v) fun a : Q.x.G (r + 1) =>
        V₁ a * V₂ a * Fs (p₁ Q a) * ((‖a.val.det‖ : ℝ) : ℂ) ^ z) :
    ∃ C : ℝ, ∀ s : ℂ, C < s.re → Integrable (term φ (p₁ Q) W₁ W₂ s g) (μN Q.x (r + 1)) ∧
      κ * ∫ a, term φ (p₁ Q) W₁ W₂ s g a ∂μN Q.x (r + 1) =
        ((nn g : ℝ) : ℂ) ^ s * Q.flickerIntegral (fun h => W₁ (h * g)) W₂ (φ g) (2 * s) := by
  obtain ⟨l, c⟩ := locallyConstant_compactSupport_comp_pv (Q := Q) h1 h2
  obtain ⟨-, -, C, hC⟩ := (convergesForLargeRe_whittaker_and_tilde Q.D hW₂ (rightTranslate_mem_whittakerModel₃ hW₁ g) l c).1
  refine ⟨|C|, fun s hs => ?_⟩
  have i := hC (2 * s) (by simp [Complex.mul_re]; linarith [le_abs_self C, abs_nonneg C])
  have e : ∀ a, term φ (p₁ Q) W₁ W₂ s g a = ((nn g : ℝ) : ℂ) ^ s *
      (W₁ (a * g) * W₂ a * φ g (p₁ Q a) * ((‖a.val.det‖ : ℝ) : ℂ) ^ (2 * s)) := fun a => by
    simp only [term, nn]; ring
  have i' : Integrable (fun a => W₁ (a * g) * W₂ a * φ g (p₁ Q a) * ((‖a.val.det‖ : ℝ) : ℂ) ^ (2 * s))
      (μN Q.x (r + 1)) := i.congr (.of_forall fun a => by simp only [p₁]; ring)
  refine ⟨(i'.const_mul _).congr (.of_forall fun a => (e a).symm), ?_⟩
  rw [hκ, unipotentQuotientIntegral_eq_of_integrable i', integral_congr_ae (.of_forall e), integral_const_mul]
  ring

theorem term₂ {φ : Q.x.G (r + 1) → (Fin (r + 1) → Q.y.K) → ℂ} {g : Q.x.G (r + 1)}
    (h1 : IsLocallyConstant (φ g)) (h2 : HasCompactSupport (φ g))
    {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r + 1)} {W₁ W₂ : Q.x.G (r + 1) → ℂ}
    (hW₁ : W₁ ∈ σ₁.Wh Q.D.ψ⁻¹) (hW₂ : W₂ ∈ σ₂.Wh Q.D.ψ) {κ : ℂ}
    (hκ : ∀ (V₁ V₂ : Q.x.G (r + 1) → ℂ) (Fs : (Fin (r + 1) → Q.y.K) → ℂ) (z : ℂ),
      Q.flickerIntegral V₁ V₂ Fs z = κ * AutomorphicRepresentationsGL.intN (v := Q.x.v) fun a : Q.x.G (r + 1) =>
        V₁ a * V₂ a * Fs (p₁ Q a) * ((‖a.val.det‖ : ℝ) : ℂ) ^ z) :
    ∃ C : ℝ, ∀ s : ℂ, s.re < -C →
      Integrable (term φ (p₂ Q) W₁ (fun a => (((nn a)⁻¹ : ℝ) : ℂ) * W₂ a) s g) (μN Q.x (r + 1)) ∧
      κ * ∫ a, term φ (p₂ Q) W₁ (fun a => (((nn a)⁻¹ : ℝ) : ℂ) * W₂ a) s g a ∂μN Q.x (r + 1) =
        ((nn g : ℝ) : ℂ) ^ s *
          Q.flickerIntegral (LocalCorrespondence.tilde fun h => W₁ (h * g)) (LocalCorrespondence.tilde W₂) (φ g) (1 - 2 * s) := by
  obtain ⟨l, c⟩ := locallyConstant_compactSupport_comp_pv (Q := Q) h1 h2
  obtain ⟨bc, bN, C, hC⟩ := (convergesForLargeRe_whittaker_and_tilde Q.D hW₂ (rightTranslate_mem_whittakerModel₃ hW₁ g) l c).2
  refine ⟨|C|, fun s hs => ?_⟩
  set I : Q.x.G (r + 1) → ℂ := fun a => φ g (pv Q (eA (r + 1) _ ᵥ* a.val)) * LocalCorrespondence.tilde W₂ a *
    LocalCorrespondence.tilde (fun h => W₁ (h * g)) a * ((nn a : ℝ) : ℂ) ^ (1 - 2 * s) with hI
  have i : Integrable I (μN Q.x (r + 1)) :=
    hC (1 - 2 * s) (by simp [Complex.mul_re]; linarith [le_abs_self C, abs_nonneg C])
  have ic : Continuous I := bc.mul ((Complex.continuous_ofReal.comp nn_cont).cpow continuous_const
    fun a => Complex.ofReal_mem_slitPlane.2 (nn_pos a))
  have iN : ∀ u, UniT u → ∀ a, I (u * a) = I a := fun u hu a => by
    have := bN u hu a
    simp only [hI, this, nn_mul, nn, uni_det hu, norm_one, one_mul]
  obtain ⟨j1, j2⟩ := integrable_and_integral_comp_invTranspose I ic iN
  have e : ∀ a, term φ (p₂ Q) W₁ (fun a => (((nn a)⁻¹ : ℝ) : ℂ) * W₂ a) s g a =
      ((nn g : ℝ) : ℂ) ^ s * I (th a) := fun a => by
    have p : pv Q (eA (r + 1) _ ᵥ* (th a).val) = p₂ Q a := by
      show p₁ Q (th a) = _
      rw [← p₂_th, th_th]
    have q : (((nn a)⁻¹ : ℝ) : ℂ) ^ (1 - 2 * s) = (((nn a)⁻¹ : ℝ) : ℂ) * ((nn a : ℝ) : ℂ) ^ (2 * s) := by
      have n0 : ((nn a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (nn_pos a).ne'
      rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg (nn_pos a).le]; exact Real.pi_ne_zero.symm),
        ← Complex.cpow_neg, neg_sub, Complex.cpow_sub _ _ n0, Complex.cpow_one, div_eq_mul_inv, mul_comm]
    simp only [hI, p, tilde_apply_eq, th_th, nn_th, q, term]
    ring
  refine ⟨((j1 i).const_mul _).congr (.of_forall fun a => (e a).symm), ?_⟩
  have i' : Integrable (fun a => LocalCorrespondence.tilde (fun h => W₁ (h * g)) a * LocalCorrespondence.tilde W₂ a * φ g (p₁ Q a) *
      ((‖a.val.det‖ : ℝ) : ℂ) ^ (1 - 2 * s)) (μN Q.x (r + 1)) :=
    i.congr (.of_forall fun a => by simp only [hI, p₁, nn]; ring)
  rw [hκ, unipotentQuotientIntegral_eq_of_integrable i', integral_congr_ae (.of_forall e), integral_const_mul,
    show (∫ a, I (th a) ∂μN Q.x (r + 1)) = ∫ a, I a ∂μN Q.x (r + 1) from j2,
    integral_congr_ae (.of_forall fun a => show I a = LocalCorrespondence.tilde (fun h => W₁ (h * g)) a * LocalCorrespondence.tilde W₂ a *
      φ g (p₁ Q a) * ((‖a.val.det‖ : ℝ) : ℂ) ^ (1 - 2 * s) by simp only [hI, p₁, nn]; ring)]
  ring

end ArtinGaloisProofs.SplitPlaceFold
