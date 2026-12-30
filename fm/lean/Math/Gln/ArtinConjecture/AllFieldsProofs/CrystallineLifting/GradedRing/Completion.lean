import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.ScalarExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.CompletedGradedRing
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : PField p}

section
variable [FiniteDimensional ℚ_[p] E]

instance isCNL_powerSeries_integers : CA.IsCNL (IntegralPowerSeries₄ E) := CA.IsCNL.mk (R := MvPowerSeries Unit (IntegerSubring₂ E))

theorem varpi_mem {ϖ : IntegerSubring₂ E} (h : IsUniformiserCubeDvd ϖ) : ϖ ∈ maximalIdeal (IntegerSubring₂ E) :=
  (mem_maximalIdeal _).2 (mem_nonunits_iff.2 (IntegerSubring₂.not_isUnit.2 h.1))

theorem varpi_ne {ϖ : IntegerSubring₂ E} (h : IsUniformiserCubeDvd ϖ) : ϖ ≠ 0 := by
  rintro rfl
  have h3 := h.2.2
  rw [zero_pow (by norm_num), zero_dvd_iff] at h3
  exact NeZero.ne (p : PadicAlgCl p) (by simpa using congrArg (fun o : IntegerSubring₂ E => (o : PadicAlgCl p)) h3)

theorem eq_zero_of_dvd {ϖ a : IntegerSubring₂ E} (h : IsUniformiserCubeDvd ϖ) (d : ∀ n : ℕ, ϖ ^ n ∣ a) : a = 0 :=
  (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal (IntegerSubring₂ E)).ne_top).le
    (Ideal.mem_iInf.2 fun n => Ideal.mem_of_dvd _ (d n) (Ideal.pow_mem_pow (varpi_mem h) n))

theorem powerSeriesConst_mem_maximalIdeal {a : IntegerSubring₂ E} (h : a ∈ maximalIdeal (IntegerSubring₂ E)) : cX a ∈ maximalIdeal (IntegralPowerSeries₄ E) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
  simpa [cX, mem_nonunits_iff] using (mem_maximalIdeal _).1 h

theorem xX_mem_maximalIdeal : (xX : IntegralPowerSeries₄ E) ∈ maximalIdeal (IntegralPowerSeries₄ E) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
  simp [xX]

theorem exists_powerSeries_evalRingHom {θ : IntegerSubring₂ E} (h : θ ∈ maximalIdeal (IntegerSubring₂ E)) :
    ∃ e : IntegralPowerSeries₄ E →+* IntegerSubring₂ E, (∀ a, e (cX a) = a) ∧ e xX = θ ∧ ∀ f v, AtX θ f v → e f = v := by
  obtain ⟨e, he⟩ := CA.exists_eval (R := IntegerSubring₂ E) (maximalIdeal (IntegerSubring₂ E)) (fun _ : Unit => θ) fun _ => h
  refine ⟨e.toRingHom, fun a => e.commutes a, he (), fun f v hv => ?_⟩
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hv
  have := congrArg e.toRingHom hq
  simp only [map_sub, map_mul] at this
  rw [show e.toRingHom (cX v) = v from e.commutes v, show e.toRingHom (cX θ) = θ from e.commutes θ,
    show e.toRingHom xX = θ from he (), sub_self, zero_mul, sub_eq_zero] at this
  exact this
end

theorem poly_near {σ O : Type} [Finite σ] [CommRing O] (f : MvPowerSeries σ O) (n : ℕ) :
    ∃ g : MvPolynomial σ O, ∀ (T : Type) [CommRing T] (F : MvPowerSeries σ O →+* T) (J : Ideal T),
      (∀ i, F (.X i) ∈ J) → F f - F g ∈ J ^ n := by
  classical
  refine ⟨MvPowerSeries.trunc' O (Finsupp.equivFunOnFinite.symm fun _ => n) f, fun T _ F J h => ?_⟩
  rw [← map_sub]
  refine Ideal.le_comap_pow F n (Ideal.pow_right_mono ?_ n (CA.mem_pow_of_coeff ⊥ n fun d hd => by simp [MvPowerSeries.coeff_trunc', hd]))
  simpa [CA.comap_constantCoeff, Ideal.span_le, Set.range_subset_iff] using h

theorem ext_of_X {σ R : Type} [Finite σ] [CommRing R] {O : Type} [CommRing O]
    {f g : MvPowerSeries σ R →+* PowerSeries O} (hC : ∀ r, f (MvPowerSeries.C r) = g (MvPowerSeries.C r))
    (hX : ∀ i, f (MvPowerSeries.X i) = g (MvPowerSeries.X i)) (h0 : ∀ i, PowerSeries.X ∣ f (MvPowerSeries.X i)) : f = g := by
  ext Φ : 1
  refine sub_eq_zero.1 (PowerSeries.ext fun n => ?_)
  obtain ⟨P, hP⟩ := CA.exists_poly_near (T := PowerSeries O) Φ (n + 1)
  have hf := hP f (Ideal.span {PowerSeries.X}) fun i => Ideal.mem_span_singleton.2 (h0 i)
  have hg := hP g (Ideal.span {PowerSeries.X}) fun i => Ideal.mem_span_singleton.2 (hX i ▸ h0 i)
  have e : f.comp MvPolynomial.coeToMvPowerSeries.ringHom = g.comp MvPolynomial.coeToMvPowerSeries.ringHom :=
    MvPolynomial.ringHom_ext (fun r => by simpa using hC r) (fun i => by simpa using hX i)
  have eP : f P = g P := RingHom.congr_fun e P
  have h := sub_mem hf hg
  rw [eP, sub_sub_sub_cancel_right, Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at h
  simpa using h n n.lt_succ_self

variable [FiniteDimensional ℚ_[p] E] {n : ℕ}

theorem eval_one_eq_zero {ϖ : IntegerSubring₂ E} (h : IsUniformiserCubeDvd ϖ) (χ : MvPowerSeries (Fin n ⊕ Fin n) (IntegerSubring₂ E) →ₐ[IntegerSubring₂ E] PowerSeries (IntegerSubring₂ E))
    (hs : ∀ d, χ (MvPowerSeries.X (Sum.inl d)) = PowerSeries.C ϖ * PowerSeries.X ^ (d.val + 1))
    (hv : ∀ d, χ (MvPowerSeries.X (Sum.inr d)) = 0)
    (ev : MvPowerSeries (Fin n ⊕ Fin n) (IntegerSubring₂ E) →ₐ[IntegerSubring₂ E] IntegerSubring₂ E)
    (es : ∀ d, ev (MvPowerSeries.X (Sum.inl d)) = ϖ) (ee : ∀ d, ev (MvPowerSeries.X (Sum.inr d)) = 0)
    {Ψ : MvPowerSeries (Fin n ⊕ Fin n) (IntegerSubring₂ E)} (z : χ Ψ = 0) : ev Ψ = 0 := by
  refine eq_zero_of_dvd h fun N => ?_
  obtain ⟨P, hP⟩ := poly_near Ψ N
  let γ : MvPolynomial (Fin n ⊕ Fin n) (IntegerSubring₂ E) →ₐ[IntegerSubring₂ E] Polynomial (IntegerSubring₂ E) :=
    MvPolynomial.aeval (Sum.elim (fun d => Polynomial.C ϖ * Polynomial.X ^ (d.val + 1)) fun _ => 0)
  have e1 : χ.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom = Polynomial.coeToPowerSeries.ringHom.comp γ.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C]
      exact (χ.commutes r).trans (by simp [γ])
    · rcases i with d | d <;> simp [γ, hs, hv]
  have e2 : ev.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom = (Polynomial.evalRingHom 1).comp γ.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C]
      exact (ev.commutes r).trans (by simp [γ])
    · rcases i with d | d <;> simp [γ, es, ee]
  have h1 := hP _ χ.toRingHom (Ideal.span {PowerSeries.C ϖ}) fun i => by
    rcases i with d | d
    · exact Ideal.mem_span_singleton.2 (by simp [hs])
    · simp [hv]
  have h2 := hP _ ev.toRingHom (Ideal.span {ϖ}) fun i => by
    rcases i with d | d
    · exact Ideal.mem_span_singleton.2 (by simp [es])
    · simp [ee]
  have eP : χ.toRingHom P = ((γ P : Polynomial (IntegerSubring₂ E)) : PowerSeries (IntegerSubring₂ E)) := RingHom.congr_fun e1 P
  have eQ : ev.toRingHom P = (γ P).eval 1 := RingHom.congr_fun e2 P
  rw [eP, show χ.toRingHom Ψ = 0 from z, zero_sub, neg_mem_iff, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← map_pow] at h1
  obtain ⟨q, hq⟩ := h1
  have hc : ∀ m, ϖ ^ N ∣ (γ P).coeff m := fun m =>
    ⟨PowerSeries.coeff m q, by rw [← Polynomial.coeff_coe, hq, PowerSeries.coeff_C_mul]⟩
  have hd : ϖ ^ N ∣ (γ P).eval 1 := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact Finset.dvd_sum fun m _ => Dvd.dvd.mul_right (hc m) _
  rw [eQ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
  simpa using dvd_add h2 hd

end ArtinAllFieldsProofs.CompletedGradedRing
