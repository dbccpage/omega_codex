import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.ColumnGluing
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnipotentFourier.TriangularChange
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.GroupChunk
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5x_four
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF SymplecticTransfer LocalHarmonicAnalysis.WeilRepresentationPresentation AdelicSymplecticBasics

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QS G)

theorem ann_eq {c : ℤ} (h : Cond (v := Q.w) Q.D.ψ c) :
    {b : Q.x.K | ∀ a : Q.x.K, ‖a‖ ≤ 1 → Q.D.ψ (a * b) = 1} = {b | ‖b‖ ≤ qv Q.w ^ c} := by
  ext b
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hb
    by_contra hlt
    push Not at hlt
    obtain ⟨t, ht, e⟩ := h.exists_dot (n := 1) (k := 0) (y := fun _ => b) (by simpa using hlt)
    refine e ?_
    have := hb (t 0) ((norm_le_pi_norm t 0).trans (by simpa using ht))
    simpa [dotProduct] using this
  · intro hb a ha
    refine h.1 _ ?_
    rw [norm_mul]
    calc ‖a‖ * ‖b‖ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ = ‖b‖ := one_mul _
      _ ≤ _ := hb

theorem kappa_sq {c : ℤ} (h : Cond (v := Q.w) Q.D.ψ c) :
    ((Measure.addHaarScalarFactor Q.D.dx (localFieldHaar Q.w) : NNReal) : ℝ) ^ 2 * qv Q.w ^ c = 1 := by
  have := (localVolume_spec (v := Q.w)).1
  set κ := Measure.addHaarScalarFactor Q.D.dx (localFieldHaar Q.w)
  have hκ : Q.D.dx = κ • localFieldHaar Q.w := Measure.isAddLeftInvariant_eq_smul _ _
  have s := Q.D.self
  rw [ann_eq Q h, hκ] at s
  simp only [Measure.smul_apply, localVolume_unitBall, localVolume_ball, ENNReal.smul_def, smul_eq_mul, mul_one] at s
  have s2 := congrArg ENNReal.toReal s
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (residueCard_zpow_pos _).le,
    ENNReal.toReal_one] at s2
  rw [← s2]; ring

theorem pi_smul_meas {a : ℕ} (κ : NNReal) (ν : Measure Q.x.K) [SigmaFinite ν] :
    (Measure.pi fun _ : Fin a => κ • ν) = (κ ^ a) • Measure.pi fun _ : Fin a => ν := by
  refine Measure.pi_eq fun s _ => ?_
  rw [Measure.smul_apply, Measure.pi_pi]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.coe_pow]

theorem vecMul_neg_one {a : ℕ} (c : Fin a → Q.x.K) :
    c ᵥ* (dg fun _ : Fin a => (-1 : Q.x.Kˣ)).val = -c := by
  funext i
  simp [diagonalGL_val, vecMul_diagonal]

theorem four_inv {c0 : ℤ} (h : Cond (v := Q.w) Q.D.ψ c0) {a : ℕ} (H : SchwartzBruhatSpace a Q.w) :
    ∫ c, (∫ s, H.1 s * (Q.D.ψ (-(s ⬝ᵥ c)) : ℂ) ∂(Measure.pi fun _ => Q.D.dx)) ∂(Measure.pi fun _ => Q.D.dx) =
      H.1 0 := by
  have := (localVolume_spec (v := Q.w)).1
  set κ := Measure.addHaarScalarFactor Q.D.dx (localFieldHaar Q.w)
  have hκ : Q.D.dx = κ • localFieldHaar Q.w := Measure.isAddLeftInvariant_eq_smul _ _
  have hμ : (Measure.pi fun _ : Fin a => Q.D.dx) = (κ ^ a) • integralVectorHaar a Q.w := by
    rw [vectorVolume_eq_pi, ← pi_smul_meas, hκ]
  set g : GL (Fin a) Q.x.K := dg fun _ : Fin a => (-1 : Q.x.Kˣ)
  have e1 : ∀ c, (∫ s, H.1 s * (Q.D.ψ (-(s ⬝ᵥ c)) : ℂ) ∂(Measure.pi fun _ => Q.D.dx)) =
      ((κ ^ a : NNReal) : ℂ) * (h.W H).1 (c ᵥ* g.val) := by
    intro c
    rw [hμ, integral_smul_nnreal_measure, h.W_apply, vecMul_neg_one, NNReal.smul_def]
    simp only [dotProduct_neg, Complex.real_smul, NNReal.coe_pow, Complex.ofReal_pow]
    try rfl
  simp_rw [e1]
  rw [integral_const_mul, hμ, integral_smul_nnreal_measure, vec_integral_vecMul (integralVectorHaar a Q.w) g
    (fun c => (h.W H).1 c)]
  have hg : ‖g.val.det‖ = 1 := by
    simp [g, diagonalGL_val, det_diagonal]
  have e2 : (∫ c, (h.W H).1 c ∂integralVectorHaar a Q.w) = (h.W (h.W H)).1 0 := by
    rw [h.W_apply]; try simp
  have e3 : (h.W (h.W H)).1 0 = ((qv Q.w ^ ((a : ℤ) * c0) : ℝ) : ℂ) * H.1 0 := by
    have := congrArg (fun T : Module.End ℂ (SchwartzBruhatSpace a Q.w) => (T H).1 0) h.WW
    simp only [Module.End.mul_apply] at this
    rw [this]
    simp [leviOperator_apply]
  rw [hg, e2, e3]
  have k2 := kappa_sq Q h
  have k3 : ((κ : ℝ) ^ 2 * qv Q.w ^ c0) ^ a = 1 := by rw [k2, one_pow]
  have k4 : (((κ : ℝ) : ℂ) ^ 2 * ((qv Q.w ^ c0 : ℝ) : ℂ)) ^ a = 1 := by exact_mod_cast k3
  have eq : qv Q.w ^ ((a : ℤ) * c0) = (qv Q.w ^ c0) ^ a := by rw [mul_comm, _root_.zpow_mul, zpow_natCast]
  rw [eq]
  simp only [NNReal.smul_def, Complex.real_smul, Complex.ofReal_pow, NNReal.coe_pow, Complex.ofReal_one, inv_one,
    one_mul, smul_eq_mul]
  linear_combination (H.1 0) * k4

theorem unif_lc {X : Type*} [SeminormedAddCommGroup X] (f : X → ℂ) (hf : IsLocallyConstant f)
    (hc : HasCompactSupport f) : ∃ δ > 0, ∀ x t, ‖t‖ ≤ δ → f (x + t) = f x := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := tsupport f)
    (c := fun c : ℂ => f ⁻¹' {c}) hc.isCompact (fun c => hf.isOpen_fiber _) (fun x _ => by simp)
  have key : ∀ x t, ‖t‖ ≤ δ / 2 → f x ≠ 0 → f (x + t) = f x := fun x t ht hx => by
    obtain ⟨c, hc⟩ := h x (subset_tsupport _ hx)
    have h1 : f x = c := hc (Metric.mem_ball_self hδ)
    have h2 : f (x + t) = c := hc (by simp [dist_eq_norm]; linarith)
    rw [h1, h2]
  refine ⟨δ / 2, half_pos hδ, fun x t ht => ?_⟩
  by_cases hx : f x = 0
  · by_contra e
    have := key (x + t) (-t) (by rwa [norm_neg]) (by rwa [← hx])
    exact e (by simpa using this.symm)
  · exact key x t ht hx

theorem partial_integral_mem_schwartzBruhat {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ν : Measure E) {a : ℕ}
    (f : (Fin a → Q.x.K) × E → ℂ) (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    (fun s => ∫ e, f (s, e) ∂ν) ∈ SchwartzBruhatSpace a Q.w := by
  obtain ⟨δ, hδ, hper⟩ := unif_lc f hf hc
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
  obtain ⟨k, hk⟩ := exists_residueCard_zpow_le (v := Q.w) hδ
  obtain ⟨l, hl⟩ := exists_le_residueCard_zpow (v := Q.w) R
  refine mem_schwartzBruhat_of_periodic_of_support (k := k) (l := l) (fun s t ht => ?_) (fun s hs => ?_)
  · congr 1; funext e
    have := hper (s, e) (t, 0) (by
      refine le_trans (le_of_eq ?_) (ht.trans hk)
      simp [Prod.norm_def])
    simpa using this
  · have : ∀ e, f (s, e) = 0 := fun e => by
      by_contra ne
      have h1 := hR _ (subset_tsupport _ ne)
      have h2 : ‖(s, e).1‖ ≤ ‖(s, e)‖ := norm_fst_le _
      have h3 : ‖s‖ ≤ ‖(s, e)‖ := h2
      linarith
    simp [this]

end ArtinGaloisProofs.a5x_four
