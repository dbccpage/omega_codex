import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Pencil.Capacity

open NumberField IsDedekindDomain ValuedModule RankModule Matrix Finset RealFiltration
  ParabolicBundle PowerSeries
open MvPolynomial (isHomogeneous_C_mul_X)
open scoped NNReal House

noncomputable section

variable {K G ι : Type} [Field K] [NumberField K] [Monoid G] [Fintype ι] {M : RankModule K}
  {action : M.Action G} {L : GlobalLattices action} {𝒟 : M.toValuedModule.SubspaceFamily}

theorem ParabolicBundle.isSmallOnDisc_monomials {p : OnePoint K} {x : Fin 2 → (𝓞 K)⟦X⟧} {R : ℝ≥0}
    (pos : 0 < R) {H a : ℝ} (small : ∀ i, SizeLE R (x i) H) {E : ℕ}
    (le : ∀ n : ℕ, n + 1 = E → H ^ n ≤ a) : letI x' (i) := (x i).map (algebraMap _ K)
    (localParameter p).aeval x' = X → constantCoeff ((localUnit p).aeval x') ≠ 0 →
      IsSmallOnDisc (monomials E) 1 p R a fun i => (monomials (A := 𝓞 K) E i).aeval x := by
  refine fun param ne => ⟨pos, ?disc, fun i : Fin E => ?_⟩
  case disc => exact ⟨_, 1, 1, by rwa [mul_one], by rwa [mul_one, one_mul], by simp [monomials]⟩
  have degree : H ^ i.1 * H ^ (E - 1 - i) ≤ a := pow_add H .. ▸ le _ (by omega)
  simpa [monomials] using (((small 0).pow i).mul ((small 1).pow _)).mono degree

variable {D : ParabolicStructure M ι} {b : ι → OnePoint (𝓞 K)} {s : 𝓞 K} {Q : ℕ}
  (hD : D.HasIntegralMarkedPointsAvoiding 𝒟 b s Q) {T : Finset (HeightOneSpectrum (𝓞 K))}
  {η u : HeightOneSpectrum (𝓞 K) → M.Filtration}
  (values : ∀ i ∈ T, ∀ e, (L i).MapsReesLattice
    (homogeneousEvalMatrix s Q (e + 1)) (D.sections (e + 1)) ((η i).pow _) (u i))
include hD values

omit [Fintype ι] in
theorem GlobalLattices.mapsLattices_coeff {e E n : ℕ} (he : e + 1 + n = E) :
    letI ε := MvPolynomial.aeval ![C s + X, C (Q : 𝓞 K)]
    L.MapsLattices T (formRows (fun _ => coeff n ∘ₗ ε.toLinearMap) E) (Q ^ n)
      (D.sectionMultiples (s / Q) E (e + 1)) (η · |>.pow _) u := by
  set S := D.sectionMultiples (s / Q) E (e + 1)
  set value := homogeneousEvalMatrix s Q (e + 1)
  set Γ := D.sections (e + 1)
  set x : K := s / Q
  set ε : (𝓞 K)[X,Y] →ₐ[𝓞 K] _ := MvPolynomial.aeval ![C s + X, C (Q : 𝓞 K)]
  set r := formRows (fun _ : Unit => coeff n ∘ₗ ε.toLinearMap) E
  let t : (𝓞 K)[X,Y] := .C Q * .X 0 - .C s * .X 1
  let i := mulMatrix (t ^ n) (e + 1) E
  have hQ : (Q : K) ≠ 0 := by simpa using hD.ne_zero
  have i_eq : i.mapAlgebraMap K = (Q : K) ^ n • mulMatrix
      (localParameter (.some x) ^ n) (e + 1) E := by
    have s_eq : MvPolynomial.C (σ := Fin 2) (s : K) = Q * .C x := by
      rw [← map_natCast MvPolynomial.C, ← map_mul, mul_div_cancel₀ _ hQ]
    simp [i, t, mulMatrix_map, ← mulMatrix_C_mul, ← mul_pow, localParameter, evalLocalParameter,
      mul_sub, MvPolynomial.smul_eq_C_mul, mul_assoc, s_eq]
  have S_eq : S = Γ.map (i.mapAlgebraMap K) := by
    simp [S, ParabolicStructure.sectionMultiples, Γ, x, i_eq, ← he, Sub.map_smul_of_isUnit, hQ]
  have jet_eq : r * i = (Q : 𝓞 K) ^ n • value := by
    have param : ε t = X * C (Q : 𝓞 K) := by
      simp [t, ε]
      ring
    have degree : (t ^ n).IsHomogeneous (1 * n) :=
      .pow (.sub (isHomogeneous_C_mul_X ..) (isHomogeneous_C_mul_X ..)) n
    refine (formRows_mul_formMatrix _ fun _ hF => hF.mul degree (by omega)).trans ?_
    ext1 _ j
    calc _ = Q ^ n * constantCoeff (ε (monomials (e + 1) j)) := by
          simp [formRows, param, mul_pow, mul_assoc, coeff_X_pow_mul']
      _ = _ := by simp [value, homogeneousEvalMatrix, formRows, monomials, ε]
  obtain ⟨g, divides : g * i = 1⟩ := exists_mul_mulMatrix_pow_eq_one_of_isCoprime hD.isCoprime he
  have congr : (r - (Q : 𝓞 K) ^ n • (value * g)).mapAlgebraMap K ∈ S.hom ⊥ :=
    Sub.map_le_iff_forall_onTuples_mem.1 <| by
      simp [S_eq, Sub.map_map, ← Matrix.map_mul, Matrix.sub_mul, jet_eq, Matrix.mul_assoc, divides]
  have quotients : S.map (g.mapAlgebraMap K) = Γ := by
    simp [S_eq, Sub.map_map, ← Matrix.map_mul, divides]
  exact ⟨value * g, congr, fun j hj => (values j hj e).mul quotients.le⟩

theorem SubspaceHeight.height_harderNarasimhanAt_sub_sum_pair_le (d : SubspaceHeight L 𝒟)
    {h : ℝ} (one_le : 1 ≤ h)
    (nodes_le : ∀ v, house (((b v).elim 0 id : 𝓞 K) : K) ≤ h)
    (point_le : house (s : K) ≤ h * Q) : letI y := D.harderNarasimhanAt (s / Q : K)
    d.height y - L.pair T (y.translate D.totalJumpBound) u ≤ ∑ v, (d.height (D.weightedFlag v) -
      L.pair T ((D.weightedFlag v).translate (D.jumpBound v)) η) +
        Real.log Q * (D.totalJumpBound ^ 2 - ‖y‖ ^ 2) + 40 * D.totalJumpBound ^ 2 * h := by
  set ρ := D.totalJumpBound
  set ν := Real.log Q
  let N := (2 * h) ^ (2 * ρ)
  have le_N {n} (le : n ≤ 2 * ρ) : (2 * h) ^ n ≤ N := pow_le_pow_right₀ (by linarith) le
  have one_le_N : 1 ≤ N := le_N zero_le
  have disc {a : 𝓞 K} {q : ℕ} (pos : 0 < q) (le : house (a : K) ≤ h * q) :
      IsSmallOnDisc (monomials (2 * ρ)) 1 (.some (a / q : K)) q
        (N * Real.exp ((ρ - 1 / 2) * (2 * .log q)))
        fun i => (monomials (A := 𝓞 K) _ i).aeval ![C a + X, C (q : 𝓞 K)] := by
    have radius : (q : ℝ) ≤ h * q := le_mul_of_one_le_left q.cast_nonneg one_le
    have small : ∀ i, SizeLE q (![C a + X, C (q : 𝓞 K)] i) (2 * h * q) := Fin.forall_fin_two.2
      ⟨((sizeLE_C a).add (sizeLE_X q)).mono (by simpa using by linarith),
        (sizeLE_C _).mono (by simpa [house] using by linarith)⟩
    refine isSmallOnDisc_monomials (mod_cast pos) small (fun n eq => ?_) ?_
      (by simp [localUnit, pos.ne'])
    · have exponent : (ρ - 1 / 2 : ℝ) * (2 * .log q) = n * .log q := by
        linear_combination -Real.log q * (mod_cast eq : (n + 1 : ℝ) = 2 * ρ)
      grw [exponent, Real.exp_nat_mul, Real.exp_log (mod_cast pos), mul_pow, le_N (by omega)]
    · simp [evalLocalParameter, smul_eq_C_mul, ← map_mul, -map_natCast,
        show (a / q : K) * (q : 𝓞 K) = a by simp [pos.ne']]
  have nodes (v) : ∃ g, IsSmallOnDisc (monomials (2 * ρ)) 1 (D.markedPoint v) 1
      (N * Real.exp ((D.jumpBound v - 1 / 2) * Real.log (1 : ℝ≥0))) g := by
    rw [hD.markedPoint_eq v]
    cases eq : b v with
    | coe a => exact ⟨_, by simpa using disc one_pos (by simpa [eq] using nodes_le v)⟩
    | infty =>
      have small : ∀ i, SizeLE 1 (![C (1 : 𝓞 K), X] i) 1 :=
        Fin.forall_fin_two.2 ⟨by simpa using sizeLE_C (1 : 𝓞 K), sizeLE_X 1⟩
      exact ⟨_, isSmallOnDisc_monomials one_pos small (by simp [one_le_N])
        (by simp [evalLocalParameter]) (by simp [localUnit])⟩
  set y := D.harderNarasimhanAt (s / Q : K)
  have capacity : d.height y - L.pair T (y.translate ρ) u ≤ ∑ v, (d.height (D.weightedFlag v) -
      L.pair T ((D.weightedFlag v).translate (D.jumpBound v)) η) -
        ν * (‖y‖ ^ 2 - ρ ^ 2) + 2 * (2 * ρ) * (1 + (4 + Real.log (1 + 2 * ρ * N))) := by
    have basis : coeffMatrix (2 * ρ) (monomials (A := 𝓞 K) (2 * ρ)) = 1 := by
      simpa using! substMatrix_one
    have law := d.height_harderNarasimhanAt_le isSection_monomials (A := 1) (by simp [basis])
      (fun _ => one_pos) hD.stepsIn (fun _ => le_rfl) (two_mul ρ) nodes (by simp)
      hD.notMem (c := Q) (by simp [two_mul])
      (disc (Nat.pos_of_ne_zero (mod_cast hD.ne_zero)) point_le)
      fun e n he => by simpa only [Sub.map_one] using! L.mapsLattices_coeff hD values he
    simpa using! law
  have log_le := calc Real.log (1 + 2 * ρ * N)
    _ ≤ Real.log ((2 * ρ + 1) * N) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log (2 * ρ + 1) + 2 * ρ * Real.log (2 * h) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_mul, Nat.cast_two]
    _ ≤ 2 * ρ + 1 - 1 + 2 * ρ * (2 * h - 1) := by
        gcongr <;> exact Real.log_le_sub_one_of_pos (by positivity)
  have error_le : 4 * ρ * (5 + Real.log (1 + 2 * ρ * N)) ≤ 40 * ρ ^ 2 * h := by
    grw [log_le]
    nlinarith [(mod_cast Nat.le_self_pow two_ne_zero ρ : (ρ : ℝ) ≤ ρ ^ 2), sq_nonneg (ρ : ℝ)]
  linear_combination capacity + error_le
