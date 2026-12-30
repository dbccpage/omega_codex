import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.LevelCocycles.DifferenceCocycle
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSimpArgs false
open scoped Matrix Classical
open IsLocalRing LocalLiftingRing CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33
open ArtinGaloisProofs.RigidityModEta ArtinGaloisProofs.RigidityLimitStep Filter
noncomputable section
open ArtinGaloisProofs.TwistedCocycleResidueSpan

theorem ArtinGaloisProofs.LevelCocyclesUnramified.pinLevQ_holds : ArtinGaloisProofs.LevelCocyclesUnramified.PinLevQ := by
  unfold ArtinGaloisProofs.LevelCocyclesUnramified.PinLevQ ArtinGaloisProofs.RigidityLimitStep.Data
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q hQP hOk hFull A _ _ _ hJet d hd ρ ρ' hρ hρ' η hη0 hηm
    hηk X hX Y hY hτ j
  have hF : S.F = d9.F := hAt.F
  have hFd : FiniteDimensional ℚ d9.F := by
    have h := d11.fin 0
    have := h.1
    exact FiniteDimensional.of_injective (IntermediateField.inclusion h.2.1).toLinearMap
      (IntermediateField.inclusion_injective h.2.1)
  have hdq : S.δ ^ 2 = -((d2.q1 : ℚ) : Qb) := by
    rw [hAt.δ]
    unfold ArtinGalois.Data.sq
    rw [Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb (-(d2.q1 : ℚ))) two_pos), map_neg,
      map_natCast]
    simp
  have hδ : ∃ q : ℚ, S.δ ^ 2 = algebraMap ℚ Qb q :=
    ⟨-(d2.q1 : ℚ), by rw [hdq, map_neg, map_natCast]; simp⟩
  have hd' : ∃ q : ℚ, S.δ ^ 2 = -(q : Qb) := ⟨_, hdq⟩
  have hl0 : IsLift S.δ S.s d9.F r₀ := hF ▸ hAt.l0
  have hunr0 := ArtinGaloisProofs.DualModuleBound.r0_unr S x₀ r₀ hAt.pts.at0
  rw [hF] at hunr0
  obtain ⟨res, hres, hresE⟩ := res_exists hJet.res
  obtain ⟨ℓ, hℓ⟩ := ell_exists (E := S.E) hη0
  obtain ⟨A₀, f, ρ₀, hfo, hfin, hlim, hmap, -⟩ := hρ.model
  obtain ⟨A₁, f', ρ₁, hfo', hfin', hlim', hmap', -⟩ := hρ'.model
  let w : (ℕ → G) → Matrix (Fin p) (Fin p) S.E := fun g => (TwistedConjugationDifference S.δ Y ρ ρ' g).map ℓ
  have hWd : ∀ g ∈ EventuallyGaloisSequences d9.F, ∀ a b, TwistedConjugationDifference S.δ Y ρ ρ' g a b = η * algebraMap S.E A (w g a b) := by
    intro g hg a b
    have hs : TwistedConjugationDifference S.δ Y ρ ρ' g a b ∈ Ideal.span {η} := span_cong hX hY hg a b
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hs
    have h0 : η * t = η * algebraMap S.E A (res t) := by
      have := hηk _ (hres t)
      rwa [mul_sub, sub_eq_zero] at this
    show TwistedConjugationDifference S.δ Y ρ ρ' g a b = η * algebraMap S.E A (ℓ (TwistedConjugationDifference S.δ Y ρ ρ' g a b))
    rw [← ht, mul_comm t η, h0, hℓ]
  choose! Ro hRo hRr using fun g hg => red_gl hρ res hres (g := g) hg
  have hRo' : ∀ g ∈ EventuallyGaloisSequences d9.F, Matrix.GeneralLinearGroup.map (oE S.E) (Ro g) =
      Matrix.GeneralLinearGroup.map res (ρ' g) := by
    intro g hg
    obtain ⟨u, hu, hur⟩ := red_gl hρ' res hres hg
    have : Ro g = u := gl_sep fun N => by
      obtain ⟨n, h1, h2⟩ := ((hRr g hg N).and (hur N)).exists
      exact h1.trans h2.symm
    rw [this, hu]
  let resL : A →ₗ[S.E] S.E :=
    { toFun := res, map_add' := map_add res, map_smul' := fun e x => by
        simp [Algebra.smul_def, hresE] }
  let φY : ℤˣ → Fin p → Fin p → (Matrix (Fin p) (Fin p) A →ₗ[S.E] S.E) := fun u a b =>
    (ℓ.comp (Matrix.entryLinearMap S.E A a b)).comp
      ((LinearMap.mulRight S.E (th u Y⁻¹).val).comp (LinearMap.mulLeft S.E Y.val))
  let φ₁ : Fin p → Fin p → (Matrix (Fin p) (Fin p) A →ₗ[S.E] S.E) := fun a b =>
    ℓ.comp (Matrix.entryLinearMap S.E A a b)
  let φ₂ : Fin p → Fin p → (Matrix (Fin p) (Fin p) A →ₗ[S.E] S.E) := fun a b =>
    resL.comp (Matrix.entryLinearMap S.E A a b)
  have hwe : ∀ g ∈ EventuallyGaloisSequences d9.F, ∀ a b,
      w g a b = φ₁ a b ((ρ₁ g).val.map f') - φY (ultralimitQuadraticCharacter S.δ g) a b ((ρ₀ g).val.map f) := by
    intro g hg a b
    show ℓ (((ρ' g).val - (Y * ρ g * th (ultralimitQuadraticCharacter S.δ g) Y⁻¹).val) a b) = _
    rw [Matrix.sub_apply, map_sub, hmap' g hg, hmap g hg]
    rfl
  obtain ⟨C, hC0, hCY, hC1, hC2⟩ : ∃ C : ℝ, 0 ≤ C ∧
      (∀ u a b (M : Matrix (Fin p) (Fin p) A₀.R), ‖((φY u a b (M.map f) : S.E) : Ql p)‖ ≤ C) ∧
      (∀ a b (M : Matrix (Fin p) (Fin p) A₁.R), ‖((φ₁ a b (M.map f') : S.E) : Ql p)‖ ≤ C) ∧
      (∀ a b (M : Matrix (Fin p) (Fin p) A₀.R), ‖((φ₂ a b (M.map f) : S.E) : Ql p)‖ ≤ C) := by
    choose CY hCY using fun i : ℤˣ × Fin p × Fin p => bound2 f hfo hfin (φY i.1 i.2.1 i.2.2)
    choose C1 hC1 using fun i : Fin p × Fin p => bound2 f' hfo' hfin' (φ₁ i.1 i.2)
    choose C2 hC2 using fun i : Fin p × Fin p => bound2 f hfo hfin (φ₂ i.1 i.2)
    obtain ⟨BY, hBY⟩ := Finite.exists_le CY
    obtain ⟨B1, hB1⟩ := Finite.exists_le C1
    obtain ⟨B2, hB2⟩ := Finite.exists_le C2
    refine ⟨max (max BY B1) (max B2 0), le_max_of_le_right (le_max_right _ _),
      fun u a b M => ((hCY (u, a, b) M).trans (hBY _)).trans (le_max_of_le_left (le_max_left _ _)),
      fun a b M => ((hC1 (a, b) M).trans (hB1 _)).trans (le_max_of_le_left (le_max_right _ _)),
      fun a b M => ((hC2 (a, b) M).trans (hB2 _)).trans (le_max_of_le_right (le_max_left _ _))⟩
  have hq0 : 0 < ‖(p : Ql p)‖ := norm_pos_iff.2 ArtinGaloisProofs.SquareZeroLineRigidity.p_ne'
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ‖(p : Ql p)‖ ^ M * C ≤ 1 := by
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (x := 1 / (C + 1)) (by positivity) (p_norm_lt (p := p))
    refine ⟨M, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hM
    nlinarith [pow_nonneg hq0.le M]
  let μ : S.E := (p : S.E) ^ M
  have hμ : ‖((μ : S.E) : Ql p)‖ = ‖(p : Ql p)‖ ^ M := by simp [μ, norm_pow]
  have hwb : ∀ g ∈ EventuallyGaloisSequences d9.F, ∀ a b, ‖((w g a b : S.E) : Ql p)‖ ≤ C := by
    intro g hg a b
    rw [hwe g hg, sub_eq_add_neg]
    push_cast
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hC1 _ _ _) ?_)
    rw [norm_neg]
    exact hCY _ _ _ _
  have hwoe : ∀ g ∈ EventuallyGaloisSequences d9.F, ∃ wo : Matrix (Fin p) (Fin p) (OE S.E), wo.map (oE S.E) = μ • w g := by
    intro g hg
    choose o ho using fun a b => exists_oE_eq_of_norm_le_one (x := μ * w g a b) (by
      push_cast
      rw [norm_mul, hμ]
      exact (mul_le_mul_of_nonneg_left (hwb g hg a b) (by positivity)).trans hM)
    exact ⟨o, Matrix.ext ho⟩
  choose! wo hwo using hwoe
  let N := j + M
  let π := Ideal.Quotient.mk (Ideal.span {(p : OE S.E) ^ N})
  haveI : Finite (OE S.E ⧸ Ideal.span {(p : OE S.E) ^ N}) := ArtinGaloisProofs.JetCocycleConstruction.finite_integers_quotient_prime_pow₂ S.fd N
  let rh : Rep p (OE S.E ⧸ Ideal.span {(p : OE S.E) ^ N}) := fun g => Matrix.GeneralLinearGroup.map π (r₀ g)
  have hrh : IsTwistedGroupHom (chi S.δ) (Gal d9.F) rh := fun a ha b hb => by
    simp only [rh]
    rw [hl0.hom a ha b hb, map_mul, ArtinGaloisProofs.SquareZeroLineRigidity.map_th]
  have hK : ∀ P : Ideal Zb, P.IsMaximal → ¬ (p : Zb) ∈ P → Ine P ⊓ Gal d9.F ≤ twistedHomKernel hrh := fun P hP hS u hu =>
    ⟨hu.2, (hunr0 P hP hS u hu).2, by simp only [rh]; rw [(hunr0 P hP hS u hu).1, map_one]⟩
  let act : G → Matrix (Fin p) (Fin p) (OE S.E ⧸ Ideal.span {(p : OE S.E) ^ N}) →
      Matrix (Fin p) (Fin p) (OE S.E ⧸ Ideal.span {(p : OE S.E) ^ N}) :=
    fun g x => (rh g).val * LieAlgebraInvolution (chi S.δ g) x * ((rh g)⁻¹).val
  let rq : (ℕ → G) → GL (Fin p) (OE S.E ⧸ Ideal.span {(p : OE S.E) ^ N}) := fun g =>
    Matrix.GeneralLinearGroup.map π (Ro g)
  let Zq : (ℕ → G) → Matrix (Fin p) (Fin p) (OE S.E ⧸ Ideal.span {(p : OE S.E) ^ N}) := fun g =>
    (wo g).map π * ((rq g)⁻¹).val
  have hcoc : ∀ g ∈ EventuallyGaloisSequences d9.F, ∀ k ∈ EventuallyGaloisSequences d9.F,
      Zq (g * k) = Zq g + (rq g).val * LieAlgebraInvolution (ultralimitQuadraticCharacter S.δ g) (Zq k) * ((rq g)⁻¹).val := by
    intro g hg k hk
    have hgk := mul_mem_galSequences hg hk
    have hw : ∀ x ∈ [g, k, g * k], (ρ' x).val = (Y * ρ x * th (ultralimitQuadraticCharacter S.δ x) Y⁻¹).val +
        ArtinGaloisProofs.SquareZeroLineRigidity.K (ArtinGaloisProofs.SquareZeroLineRigidity.lineEta η hη0 hηm hηk) (w x) := by
      intro x hx
      have hxU : x ∈ EventuallyGaloisSequences d9.F := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      refine Matrix.ext fun a b => ?_
      rw [Matrix.add_apply, ArtinGaloisProofs.SquareZeroLineRigidity.K_apply, ArtinGaloisProofs.SquareZeroLineRigidity.lineEta_k, ← hWd x hxU a b]
      simp [TwistedConjugationDifference]
    have h1 := twisted_cocycle_identity_diff hδ hη0 hηm hηk res hres (type_hom hρ hg hk) (type_hom hρ' hg hk) hw
    have h2 : Cid (ultralimitQuadraticCharacter S.δ g) (Ro g) (Ro k) (wo g) (wo k) (wo (g * k)) := by
      refine twistedCocycleIdentity_of_map_injective (oE S.E) (ArtinGaloisProofs.SquareZeroLineRigidity.integersToField_injective₅ S.E) ?_
      rw [hRo' g hg, hRo' k hk, hwo g hg, hwo k hk, hwo _ hgk]
      unfold Cid at h1 ⊢
      have hD : ∀ (u : ℤˣ) (ri U : Matrix (Fin p) (Fin p) S.E), InvolutionDerivative u ri (μ • U) = μ • InvolutionDerivative u ri U := fun u ri U => by
        unfold InvolutionDerivative
        split_ifs
        · rfl
        · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul, smul_neg]
      rw [h1, smul_add, hD, Matrix.smul_mul, Matrix.mul_smul]
    have e : rq (g * k) = rq g * th (ultralimitQuadraticCharacter S.δ g) (rq k) := by
      have e0 : Ro (g * k) = Ro g * th (ultralimitQuadraticCharacter S.δ g) (Ro k) := by
        refine Units.ext (Matrix.map_injective (ArtinGaloisProofs.SquareZeroLineRigidity.integersToField_injective₅ S.E) ?_)
        show (Matrix.GeneralLinearGroup.map (oE S.E) (Ro (g * k))).val =
          (Matrix.GeneralLinearGroup.map (oE S.E) (Ro g * th (ultralimitQuadraticCharacter S.δ g) (Ro k))).val
        rw [map_mul, ArtinGaloisProofs.SquareZeroLineRigidity.map_th, hRo' _ hgk, hRo' g hg, hRo' k hk, type_hom hρ' hg hk, map_mul,
          ArtinGaloisProofs.SquareZeroLineRigidity.map_th]
      simp only [rq, e0, map_mul, ArtinGaloisProofs.SquareZeroLineRigidity.map_th]
    simp only [Zq]
    rw [e]
    exact twisted_cocycle_of_Cid (twistedCocycleIdentity_map π h2)
  obtain ⟨l, hl, hcl⟩ := close f hfo hfin S.fd (m := p) (N + M)
  obtain ⟨l', hl', hcl'⟩ := close f' hfo' hfin' S.fd (m := p) (N + M)
  obtain ⟨σ, hσ, hσg⟩ := hlim.lev l
  obtain ⟨σ', hσ', hσg'⟩ := hlim'.lev l'
  have hpM : ((p : S.E) ^ (N + M) : S.E) = (p : S.E) ^ N * μ := pow_add _ _ _
  have hpk : ‖(((p : S.E) ^ (N + M) : S.E) : Ql p)‖ = ‖(p : Ql p)‖ ^ N * ‖(p : Ql p)‖ ^ M := by
    simp [norm_pow, pow_add]
  have hsmall : ∀ x : S.E, ‖(x : Ql p)‖ ≤ C →
      ‖(((p : S.E) ^ (N + M) * x : S.E) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ N := by
    intro x hx
    push_cast
    rw [norm_mul, norm_pow, pow_add, mul_assoc]
    exact mul_le_of_le_one_right (by positivity) ((mul_le_mul_of_nonneg_left hx (by positivity)).trans hM)
  have hwd : ∀ g ∈ EventuallyGaloisSequences d9.F, ∀ g' ∈ EventuallyGaloisSequences d9.F, ultralimitQuadraticCharacter S.δ g = ultralimitQuadraticCharacter S.δ g' →
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ring.jacobson A₀.R ^ l)) (ρ₀ g) =
        Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ring.jacobson A₀.R ^ l)) (ρ₀ g') →
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ring.jacobson A₁.R ^ l')) (ρ₁ g) =
        Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ring.jacobson A₁.R ^ l')) (ρ₁ g') →
      Zq g = Zq g' := by
    intro g hg g' hg' hχ h0 h1
    obtain ⟨D, hD⟩ := hcl (ρ₀ g).val (ρ₀ g').val (congrArg Units.val h0)
    obtain ⟨D', hD'⟩ := hcl' (ρ₁ g).val (ρ₁ g').val (congrArg Units.val h1)
    have e1 : rq g = rq g' := Units.ext (Matrix.ext fun a b => by
      refine mk_eq N ?_
      have ea : ∀ x ∈ EventuallyGaloisSequences d9.F, oE S.E ((Ro x).val a b) = φ₂ a b ((ρ₀ x).val.map f) := fun x hx => by
        have := congrArg (fun z : GL (Fin p) S.E => z.val a b) (hRo x hx)
        rw [hmap x hx] at this
        exact this
      rw [ea g hg, ea g' hg', ← map_sub, hD, map_smul, smul_eq_mul]
      exact hsmall _ (hC2 _ _ _))
    have e2 : (wo g).map π = (wo g').map π := Matrix.ext fun a b => by
      refine mk_eq N ?_
      have ea : ∀ x ∈ EventuallyGaloisSequences d9.F, oE S.E ((wo x) a b) = μ * w x a b := fun x hx =>
        congrFun (congrFun (hwo x hx) a) b
      rw [ea g hg, ea g' hg', hwe g hg, hwe g' hg', ← hχ, ← mul_sub, sub_sub_sub_comm, ← map_sub, ← map_sub, hD, hD',
        map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub]
      push_cast
      rw [norm_mul, hμ, norm_mul, norm_pow, pow_add, mul_assoc]
      have h3 : ‖((φ₁ a b (D'.map f') : S.E) : Ql p) - ((φY (ultralimitQuadraticCharacter S.δ g) a b (D.map f) : S.E) : Ql p)‖ ≤ C := by
        rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hC1 _ _ _) ?_)
        rw [norm_neg]
        exact hCY _ _ _ _
      refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hq0.le (p_norm_lt (p := p)).le)).trans ?_
      exact mul_le_of_le_one_right (by positivity) ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans hM)
    simp only [Zq, e1, e2]
  let Φ : ℤˣ → GL (Fin p) (A₀.R ⧸ Ring.jacobson A₀.R ^ l) → GL (Fin p) (A₁.R ⧸ Ring.jacobson A₁.R ^ l') →
      Matrix (Fin p) (Fin p) (OE S.E ⧸ Ideal.span {(p : OE S.E) ^ N}) := fun u s s' =>
    if h : ∃ g ∈ EventuallyGaloisSequences d9.F, ultralimitQuadraticCharacter S.δ g = u ∧
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ring.jacobson A₀.R ^ l)) (ρ₀ g) = s ∧
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ring.jacobson A₁.R ^ l')) (ρ₁ g) = s' then Zq h.choose else 0
  let z : ℕ → G → Matrix (Fin p) (Fin p) (OE S.E ⧸ Ideal.span {(p : OE S.E) ^ N}) := fun n g =>
    if g ∈ Gal d9.F then Φ (chi S.δ g) (σ n g) (σ' n g) else 0
  have hzg : ∀ g ∈ EventuallyGaloisSequences d9.F, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), z n (g n) = Zq g := by
    intro g hg
    filter_upwards [hg, ArtinGaloisProofs.UltralimitLink.eventually_ultralimitChi_eq_chi S.δ g, hσg g hg, hσg' g hg] with n h1 h2 h3 h4
    simp only [z, Φ]
    have hex : ∃ k ∈ EventuallyGaloisSequences d9.F, ultralimitQuadraticCharacter S.δ k = chi S.δ (g n) ∧
        Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ring.jacobson A₀.R ^ l)) (ρ₀ k) = σ n (g n) ∧
        Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ring.jacobson A₁.R ^ l')) (ρ₁ k) = σ' n (g n) :=
      ⟨g, hg, h2, h3, h4⟩
    rw [if_pos h1, dif_pos hex]
    obtain ⟨k1, k2, k3, k4⟩ := hex.choose_spec
    exact hwd _ k1 g hg (k2.trans h2.symm) (k3.trans h3.symm) (k4.trans h4.symm)
  have hag : ∀ g ∈ EventuallyGaloisSequences d9.F, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), rh (g n) = rq g :=
    fun g hg => (hRr g hg N).mono fun n hn => hn.symm
  have hact1 : ∀ x, act 1 x = x := fun x => by
    have h1 : rh 1 = 1 := ArtinGaloisProofs.LiftingIterationStep.twistedHom_map_one hrh
    simp [act, h1, LieAlgebraInvolution, chi]
  refine ⟨_, inferInstance, inferInstance, act, z, ?_, ⟨N, fun x => ?_⟩, hact1,
    fun g _ => by simp [act, Th_zero], ?_, ?_⟩
  · refine levelSmooth_of_invariant_subgroup hFd _ act (twistedHomKernel hrh) (fun u hu => hu.1) ?_ (conj_mem_twistedHomKernel hd' hrh) hK fun g hg u hu => ?_
    · exact exists_gal_le_twistedHomKernel hFd hrh (ArtinGaloisProofs.JetCocycleConstruction.r0_smooth hl0 π)
    · obtain ⟨h1, h2⟩ := apply_mul_of_mem_twistedHomKernel hrh hg hu
      funext x
      simp only [act, h1, h2]
  · have h0 : ((p : OE S.E ⧸ Ideal.span {(p : OE S.E) ^ N})) ^ N = 0 := by
      rw [← map_natCast π, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    refine Matrix.ext fun a b => ?_
    rw [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow, h0, zero_mul]
    rfl
  · have hZ1 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ g ∈ Gal d9.F, ∀ k ∈ Gal d9.F,
        z n (g * k) = z n g + act g (z n k) := by
      refine los_theorem_two_variables (fun n g k => z n (g * k) = z n g + act g (z n k)) fun g hg k hk => ?_
      filter_upwards [hzg g hg, hzg k hk, hzg _ (mul_mem_galSequences hg hk), hag g hg, ArtinGaloisProofs.UltralimitLink.eventually_ultralimitChi_eq_chi S.δ g] with n a1 a2 a3 a4 a5
      rw [a1, a2, show g n * k n = (g * k) n from rfl, a3, hcoc g hg k hk]
      simp only [act, a4, ← a5]
    have hzτ : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ i, z n ((Q n).τ i) = 0 := by
      refine Filter.eventually_all.2 fun i => ?_
      have hg : (fun n => (Q n).τ i) ∈ EventuallyGaloisSequences d9.F :=
        Filter.Eventually.of_forall fun n => (Subgroup.mem_inf.1 ((hOk n).tame i).1).2
      refine (hzg _ hg).mono fun n hn => hn.trans ?_
      have h0 : w (fun n => (Q n).τ i) = 0 := by
        simp only [w, TwistedConjugationDifference, ← hτ i, sub_self]
        ext a b; simp
      have h1 : wo (fun n => (Q n).τ i) = 0 := Matrix.map_injective (ArtinGaloisProofs.SquareZeroLineRigidity.integersToField_injective₅ S.E) (by
        show (wo _).map (oE S.E) = Matrix.map 0 (oE S.E)
        rw [hwo _ hg, h0, smul_zero, Matrix.map_zero _ (map_zero _)])
      simp only [Zq, h1, Matrix.map_zero _ (map_zero π), Matrix.zero_mul]
    filter_upwards [hZ1, hzτ, hσ, hσ'] with n h1 h2 h3 h4
    refine ⟨h1, ?_, fun g hg => by simp [z, hg], h2, fun i u hu x => ?_⟩
    · refine levelSmooth_of_invariant_subgroup hFd _ (z n) (twistedHomKernel h3.1.hom ⊓ twistedHomKernel h4.1.hom) (fun u hu => hu.1.1) ?_ ?_ ?_ ?_
      · exact open_inf (exists_gal_le_twistedHomKernel hFd h3.1.hom (level_smooth hl h3.1))
          (exists_gal_le_twistedHomKernel hFd h4.1.hom (level_smooth hl' h4.1))
      · exact fun g hg u hu => ⟨conj_mem_twistedHomKernel hd' _ g hg u hu.1, conj_mem_twistedHomKernel hd' _ g hg u hu.2⟩
      · exact fun P hP hS u hu => ⟨⟨hu.2, (h3.2 P hP hS u hu).2, (h3.2 P hP hS u hu).1⟩,
          ⟨hu.2, (h4.2 P hP hS u hu).2, (h4.2 P hP hS u hu).1⟩⟩
      · intro g hg u hu
        obtain ⟨a1, a2⟩ := apply_mul_of_mem_twistedHomKernel h3.1.hom hg hu.1
        obtain ⟨a3, -⟩ := apply_mul_of_mem_twistedHomKernel h4.1.hom hg hu.2
        simp only [z, a1, a2, a3, if_pos hg, if_pos (mul_mem hg hu.1.1)]
    · obtain ⟨-, b1, b2⟩ := hK _ ((hOk n).max i).1 ((hOk n).max i).2 hu
      simp [act, b2, LieAlgebraInvolution, show chi S.δ u = 1 from if_pos b1]
  · intro g hg
    filter_upwards [hg, hag g hg] with n hn hnr hz a b
    have hc : (fun _ => g n : ℕ → G) ∈ EventuallyGaloisSequences d9.F := Filter.Eventually.of_forall fun _ => hn
    obtain ⟨m, ⟨m1, m2⟩, m3, m4⟩ := ((hz.and (hzg g hg)).and ((hzg _ hc).and (hag _ hc))).exists
    have eZ : Zq g = Zq fun _ => g n := by rw [← m2, m1, m3]
    have eR : rq g = rq fun _ => g n := hnr.symm.trans m4
    have eW : (wo g).map π = (wo fun _ => g n).map π := by
      have := congrArg (fun x => x * (rq g).val) eZ
      simp only [Zq, ← eR, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] at this
      exact this
    refine ⟨w g a b - w (fun _ => g n) a b, ?_, ?_⟩
    · have h := norm_of_mk N (congrFun (congrFun eW a) b)
      have ea : ∀ x ∈ EventuallyGaloisSequences d9.F, oE S.E ((wo x) a b) = μ * w x a b := fun x hx =>
        congrFun (congrFun (hwo x hx) a) b
      rw [ea g hg, ea _ hc, ← mul_sub] at h
      push_cast at h
      rw [norm_mul, hμ, pow_add, mul_comm (‖(p : Ql p)‖ ^ j)] at h
      have h5 := le_of_mul_le_mul_left h (by positivity)
      rw [← inv_pow, ← p_norm_eq]
      push_cast
      exact h5
    · rw [map_sub, mul_sub, ← hWd g hg, ← hWd _ hc]
