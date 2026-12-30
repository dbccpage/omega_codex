import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.DualTwist.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Topology
open NumberField Filter
namespace ArtinAllFieldsProofs.EfAuto.AdelicPolynomialDensity
open ArtinAllFields.Cx

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E] {T : Set (Pl E)}

theorem map_idem_compl (hT : ∀ w, w ∈ T ↔ ((p : 𝓞 E) ∈ w.asIdeal)) (σ : Af E →+* PadicAlgCl p) (hσ : Continuous σ) :
    σ (idem Tᶜ) = 0 := by
  by_contra hne
  have h1 : σ (idem Tᶜ) = 1 := by
    have e : σ (idem Tᶜ) * σ (idem Tᶜ) = σ (idem Tᶜ) * 1 := by rw [← map_mul, idem_mul, Set.inter_self, mul_one]
    exact mul_left_cancel₀ hne e
  let y : Af E := ArtinSoluble.Z.K.Ad.str fun w =>
    if h : Valued.v ((if w ∈ T then 0 else (p : w.adicCompletion E)⁻¹)) ≤ 1 then ⟨_, h⟩ else ⟨0, (w.adicCompletionIntegers E).zero_mem⟩
  have hy : ∀ w, w ∉ T → ev w y = (p : w.adicCompletion E)⁻¹ := by
    intro w hw
    have hv : Valued.v ((p : w.adicCompletion E)) = 1 := by
      have : (p : w.adicCompletion E) = algebraMap E _ (algebraMap (𝓞 E) E (p : 𝓞 E)) := by simp
      rw [this, ArtinSoluble.Z.K.Ad.v_alg]
      exact w.valuation_eq_one_iff_notMem.2 (mt (hT w).2 hw)
    show ((if h : _ then _ else _ : (w.adicCompletionIntegers E)) : w.adicCompletion E) = _
    rw [dif_pos (by rw [if_neg hw, map_inv₀, hv, inv_one])]
    simp [hw]
  have hpy : (p : Af E) * y * idem Tᶜ = idem Tᶜ := by
    refine ArtinSoluble.Z.K.Ad.ev_ext fun w => ?_
    by_cases hw : w ∈ T
    · simp [ArtinSoluble.Z.K.Ad.ev_idem, hw]
    · have : (p : w.adicCompletion E) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      simp [ArtinSoluble.Z.K.Ad.ev_idem, hw, hy w hw, this]
  have hsy : (p : PadicAlgCl p) * σ y = 1 := by
    have := congrArg σ hpy
    rwa [map_mul, map_mul, map_natCast, h1, mul_one] at this
  have yint : y ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E := fun w => Subtype.prop (_ : (w.adicCompletionIntegers E))
  obtain ⟨C, hC⟩ := ((ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles (k := E)).image hσ).isBounded.exists_norm_le
  have hb : ∀ k : ℕ, ‖σ y‖ ^ k ≤ C := fun k => by
    rw [← norm_pow, ← map_pow]; exact hC _ ⟨_, pow_mem yint k, rfl⟩
  have hp : ‖(p : PadicAlgCl p)‖ < 1 := by
    have : (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) p := (map_natCast _ p).symm
    rw [this, norm_algebraMap']; exact Padic.norm_p_lt_one
  have hgt : 1 < ‖σ y‖ := by
    by_contra hle
    have e := congrArg norm hsy
    rw [norm_mul, norm_one] at e
    nlinarith [norm_nonneg (σ y), norm_nonneg (p : PadicAlgCl p), not_lt.1 hle]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hgt
  exact absurd (hb k) (not_le.2 hk)

theorem map_idem (hT : ∀ w, w ∈ T ↔ ((p : 𝓞 E) ∈ w.asIdeal)) (σ : Af E →+* PadicAlgCl p) (hσ : Continuous σ) :
    σ (idem T) = 1 := by
  simpa [map_idem_compl hT σ hσ] using congrArg σ (idem_add_compl (K := E) T)

omit [Fact p.Prime] in
theorem finite_T (hT : ∀ w, w ∈ T ↔ ((p : 𝓞 E) ∈ w.asIdeal)) (hp : p ≠ 0) : T.Finite := by
  have h : Ideal.span {(p : 𝓞 E)} ≠ 0 := by simpa using hp
  refine (Ideal.finite_factors h).subset fun w hw => ?_
  exact Ideal.dvd_span_singleton.2 ((hT w).1 hw)

theorem exists_seq {N : ℕ} (hfin : T.Finite) (X : Matrix (Fin N) (Fin N) (Af E)) :
    ∃ u : ℕ → GA E N, Tendsto u atTop (𝓝 1) ∧ ∀ᶠ j in atTop, (u j).val = 1 + (idem T * (j.factorial : Af E)) • X := by
  let M : ℕ → Matrix (Fin N) (Fin N) (Af E) := fun j => 1 + (idem T * (j.factorial : Af E)) • X
  have hM : Tendsto M atTop (𝓝 1) := by
    have h0 : Tendsto (fun j : ℕ => idem T * (j.factorial : Af E)) atTop (𝓝 0) := by
      simpa using (ArtinSoluble.Z.K.Ad.tendsto_factorial (k := E)).const_mul (idem T)
    have := (h0.smul_const X).const_add (1 : Matrix (Fin N) (Fin N) (Af E))
    simpa [M] using this
  let d : ℕ → Af E := fun j => (M j).det
  have hd : Tendsto d atTop (𝓝 1) := by
    simpa [d, Function.comp_def] using ((continuous_id.matrix_det).tendsto (1 : Matrix (Fin N) (Fin N) (Af E))).comp hM
  have hd1 : ∀ j w, w ∉ T → ev w (d j) = 1 := by
    intro j w hw
    rw [RingHom.map_det]
    have : (ev w).mapMatrix (M j) = 1 := by
      ext a b
      by_cases hab : a = b <;> simp [M, Matrix.one_apply, hab, ArtinSoluble.Z.K.Ad.ev_idem, hw]
    rw [this, Matrix.det_one]
  have hev : ∀ w, Tendsto (fun j => ev w (d j)) atTop (𝓝 1) := fun w => by
    simpa [Function.comp_def] using ((ArtinSoluble.Z.K.Ad.continuous_ev w).tendsto 1).comp hd
  have hval : ∀ w, ∀ᶠ j in atTop, Valued.v (ev w (d j)) = 1 := fun w => by
    have := Valued.locally_const (R := w.adicCompletion E) (x := 1) (by simp)
    simpa using (hev w).eventually this
  let y : ℕ → Af E := fun j => ArtinSoluble.Z.K.Ad.str fun w =>
    if h : Valued.v ((ev w (d j))⁻¹) ≤ 1 then ⟨_, h⟩ else ⟨0, (w.adicCompletionIntegers E).zero_mem⟩
  have hy : ∀ j w, Valued.v (ev w (d j)) = 1 → ev w (y j) = (ev w (d j))⁻¹ := by
    intro j w h
    show ((if h : _ then _ else _ : (w.adicCompletionIntegers E)) : w.adicCompletion E) = _
    rw [dif_pos (by rw [map_inv₀, h, inv_one])]
  have hyt : Tendsto y atTop (𝓝 1) := by
    have e : (1 : Af E) = ArtinSoluble.Z.K.Ad.str fun w => ⟨1, (w.adicCompletionIntegers E).one_mem⟩ := ArtinSoluble.Z.K.Ad.ev_ext fun w => by
      rw [map_one]; rfl
    rw [e]
    refine (ArtinSoluble.Z.K.Ad.continuous_str.tendsto _).comp (tendsto_pi_nhds.2 fun w => tendsto_subtype_rng.2 ?_)
    have := (hev w).inv₀ one_ne_zero
    rw [inv_one] at this
    refine this.congr' ((hval w).mono fun j h => ?_)
    exact (hy j w h).symm
  have hdy : ∀ᶠ j in atTop, d j * y j = 1 := by
    refine ((eventually_all_finite hfin).2 fun w _ => hval w).mono fun j h => ArtinSoluble.Z.K.Ad.ev_ext fun w => ?_
    have hv : Valued.v (ev w (d j)) = 1 := by
      by_cases hw : w ∈ T
      · exact h w hw
      · rw [hd1 j w hw, map_one]
    rw [map_mul, map_one, hy j w hv, mul_inv_cancel₀]
    intro h0; rw [h0, map_zero] at hv; exact zero_ne_one hv
  let V : ℕ → Matrix (Fin N) (Fin N) (Af E) := fun j => y j • (M j).adjugate
  have hV : Tendsto V atTop (𝓝 1) := by
    simpa [V, Function.comp_def] using hyt.smul (((continuous_id.matrix_adjugate).tendsto (1 : Matrix (Fin N) (Fin N) (Af E))).comp hM)
  have hMV : ∀ᶠ j in atTop, M j * V j = 1 ∧ V j * M j = 1 := hdy.mono fun j h => by
    constructor
    · simp only [V, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]; rw [mul_comm, h, one_smul]
    · simp only [V, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]; rw [mul_comm, h, one_smul]
  let u : ℕ → GA E N := fun j => if h : M j * V j = 1 ∧ V j * M j = 1 then ⟨M j, V j, h.1, h.2⟩ else 1
  refine ⟨u, ?_, hMV.mono fun j h => by simp only [u, dif_pos h]; rfl⟩
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  refine (hM.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp hV)).congr' (hMV.mono fun j h => ?_)
  simp only [Function.comp_apply, u, dif_pos h]; rfl

end ArtinAllFieldsProofs.EfAuto.AdelicPolynomialDensity

namespace ArtinAllFieldsProofs.EfAuto.CohomologyComparison
open ArtinAllFields.Cx ArtinAllFieldsProofs.EfAuto.AdelicPolynomialDensity

theorem dTDense_holds : CompactOpenZariskiDensity := by
  intro p N _ E _ T J ιc m σ P hT hJ hσ hP g
  let X : Matrix (Fin N) (Fin N) (Af E) := g.val - 1
  obtain ⟨u, hu, hu'⟩ := exists_seq (finite_T hT (Fact.out : p.Prime).ne_zero) X
  have hU : ∀ᶠ j in atTop, part T (u j) ∈ J := hu.eventually
    (hJ.isOpen.mem_nhds (show part T (1 : GA E N) ∈ J by rw [map_one]; exact J.one_mem))
  let Q : Polynomial ℂ := MvPolynomial.aeval
    (fun z : Fin m × Fin N × Fin N => Polynomial.C (ιc (σ z.1 ((1 : Matrix (Fin N) (Fin N) (Af E)) z.2.1 z.2.2)))
      + Polynomial.X * Polynomial.C (ιc (σ z.1 (X z.2.1 z.2.2)))) P
  have hQ : ∀ t : ℂ, Q.eval t = MvPolynomial.eval
      (fun z => ιc (σ z.1 ((1 : Matrix (Fin N) (Fin N) (Af E)) z.2.1 z.2.2)) + t * ιc (σ z.1 (X z.2.1 z.2.2))) P := by
    intro t
    rw [← Polynomial.coe_aeval_eq_eval, ← MvPolynomial.aeval_eq_eval]
    change ((Polynomial.aeval t).comp (MvPolynomial.aeval _)) P = _
    rw [MvPolynomial.comp_aeval]
    simp [mul_comm t]
  have hroot : ∀ᶠ j : ℕ in atTop, Q.IsRoot (j.factorial : ℂ) := (hU.and hu').mono fun j ⟨hj, he⟩ => by
    rw [Polynomial.IsRoot, hQ, ← hP _ hj]
    refine congrArg (fun f => MvPolynomial.eval f P) (funext fun z => ?_)
    have hi := map_idem hT (σ z.1) (hσ z.1)
    have hc := map_idem_compl hT (σ z.1) (hσ z.1)
    show _ = ιc (σ z.1 ((idem T • (u j).val + idem Tᶜ • (1 : Matrix (Fin N) (Fin N) (Af E))) z.2.1 z.2.2))
    rw [he]
    simp [hi, hc, map_natCast]
  have hz : Q = 0 := by
    obtain ⟨j₀, h⟩ := eventually_atTop.1 hroot
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono (s := (fun j : ℕ => (j.factorial : ℂ)) '' Set.Ici (j₀ + 2)) ?_ ?_)
    · rintro _ ⟨j, hj, rfl⟩; exact h j (le_trans (Nat.le_add_right _ 2) hj)
    · refine (Set.Ici_infinite _).image fun a ha b _ e => ?_
      exact (Nat.factorial_inj (by have : j₀ + 2 ≤ a := ha; omega)).1 (Nat.cast_injective e)
  have h1 := hQ 1
  rw [hz, Polynomial.eval_zero] at h1
  rw [h1]
  refine congrArg (fun f => MvPolynomial.eval f P) (funext fun z => ?_)
  simp [X]

end ArtinAllFieldsProofs.EfAuto.CohomologyComparison
