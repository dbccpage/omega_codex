import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.LargeGroupOfPairs.Part04

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace PowerSeries Topology
variable {p : ℕ} [Fact p.Prime]
theorem kummerExponentsMatch_coeff_prod_mul (p2 : p ≠ 2) {ζ ζ' g k} {y y' : Fin k → ℂ_[p]⟦X⟧} {π : ℂ_[p]} {W W' n} {P : MvPolynomial (Fin k) ℚ_[p]} {b} {θ : ℝ} (z : IsCompatibleRootsOfUnity₃ p ζ) (z' : IsCompatibleRootsOfUnity₃ p ζ') (hπ : π ^ (p - 1) = -p) (w : IsSumOfExpSquareSeries π W) (w' : IsSumOfExpSquareSeries π W')
    (t : ∀ i, Tendsto (coeff · (y i)) atTop (𝓝 0) ∧ Tendsto (coeff · (y' i)) atTop (𝓝 0)) (H : ∀ m (ι : Fin (m + 1) → Fin k), KummerExponentsMatch ζ ζ' g (coeff m ((∏ t, y (ι t)) * W)) (coeff m ((∏ t, y' (ι t)) * W'))) (ho : P.IsHomogeneous n)
    (dm : ∀ j ≠ 0, ‖coeff j (MvPolynomial.aeval y P)‖ < ‖coeff 0 (MvPolynomial.aeval y P)‖ ∧ ‖coeff j (y b)‖ < ‖coeff 0 (y b)‖) (lt : θ < ‖coeff 0 (MvPolynomial.aeval y P)‖) (bd : ∀ j, ‖coeff j (MvPolynomial.aeval y' P)‖ ≤ θ)
    (ν : ℕ) (ι : Fin (ν + 1) → Fin k) : KummerExponentsMatch ζ ζ' g 0 (coeff ν ((∏ t, y' (ι t)) * W')) := by
  have hp : p.Prime := Fact.out
  obtain ⟨L, c, m, -⟩ := kl_L p2 z z' (fixes_rootsOfUnity_of_kummerExponentsMatch z z' (H 0 fun _ => b)).1 (fixes_rootsOfUnity_of_kummerExponentsMatch z z' (H 0 fun _ => b)).2
  suffices h : (0, coeff ν ((∏ t, y (ι t)) * W), 0) ∈ L from (m _ _).1 (by simpa using L.sub_mem ((m _ _).2 (H ν ι)) h)
  obtain ⟨s, s0⟩ : ∃ s : List ℕ, s.length = 0 := ⟨[], rfl⟩
  let u : Fin k → ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧ := fun i => (y i, y' i)
  let V := Submodule.span ℚ_[p] (Set.range u)
  have vu i : u i ∈ V := Submodule.subset_span ⟨i, rfl⟩
  have vm {a b i j} (h : a ∈ V ^ i) (k : b ∈ V ^ j) : a * b ∈ V ^ (i + j) := pow_add V i j ▸ Submodule.mul_mem_mul h k
  have vp {a i} (h : a ∈ V ^ i) (j) : a ^ j ∈ V ^ (i * j) := pow_mul V i j ▸ Submodule.pow_mem_pow _ h j
  have v1 : 1 ∈ V ^ 0 := Submodule.pow_mem_pow V (vu b) 0
  have vL {a i} (h : a ∈ V ^ (i + 1)) : (0, coeff i (a.1 * W), coeff i (a.2 * W')) ∈ L := by
    rw [Submodule.span_pow] at h
    induction h using Submodule.span_induction with
    | mem a h =>
      obtain ⟨f, rfl⟩ := Set.mem_pow.1 h
      choose ι e using fun j => (f j).2
      simpa [← e, List.prod_ofFn, -List.ofFn_succ, Prod.fst_prod, Prod.snd_prod, u] using (m _ _).2 (H i ι)
    | zero => simpa using show (0, 0, 0) ∈ L from L.zero_mem
    | add a b _ _ h k => simpa [add_mul] using L.add_mem h k
    | smul q a _ h => simpa using L.smul_mem q h
  have vt {a i} (h : a ∈ V ^ i) : a.1 ∈ TateSubalgebra p ∧ a.2 ∈ TateSubalgebra p := by
    have l : V ≤ ((TateSubalgebra p).prod (TateSubalgebra p)).toSubmodule.restrictScalars ℚ_[p] := Submodule.span_le.2 (Set.range_subset_iff.2 t)
    exact Submodule.pow_induction_on_left V (C := (· ∈ ((TateSubalgebra p).prod (TateSubalgebra p)).restrictScalars ℚ_[p])) (Subalgebra.algebraMap_mem _) (fun _ _ => add_mem) (fun _ k _ => mul_mem (l k)) h
  have vP : MvPolynomial.aeval u P ∈ V ^ n := by
    rw [P.as_sum, map_sum]
    refine sum_mem fun d k => ?_
    rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def, ho.degree_eq_sum_deg_support k, Finsupp.prod]
    exact Submodule.smul_mem _ _ (Finset.cons_induction v1 (fun i s n h => by rw [Finset.prod_cons, Finset.sum_cons]; exact vm (Submodule.pow_mem_pow V (vu i) _) h) d.support)
  have vs : ∏ t, u (ι t) ∈ V ^ (s.length + 1 * (ν + 1)) := by
    simpa [s0] using (Finset.cons_induction v1 (fun i s n h => by rw [Finset.prod_cons, Finset.card_cons, pow_succ']; exact Submodule.mul_mem_mul (vu _) h) Finset.univ : ∏ t, u (ι t) ∈ V ^ Finset.univ.card)
  rw [show ∏ t, y (ι t) = (∏ t, u (ι t)).1 by simp only [Prod.fst_prod, u]]
  rw [← show (MvPolynomial.aeval u P).1 = MvPolynomial.aeval y P from MvPolynomial.comp_aeval_apply u (AlgHom.fst ℚ_[p] _ _) P] at dm lt
  rw [← show (MvPolynomial.aeval u P).2 = MvPolynomial.aeval y' P from MvPolynomial.comp_aeval_apply u (AlgHom.snd ℚ_[p] _ _) P] at bd
  generalize MvPolynomial.aeval u P = P at *
  generalize ∏ t, u (ι t) = Q at vs ⊢
  obtain ⟨P0, δ, d1, hP⟩ := exists_Nb_lt_one_of_dominant_constant_coeff (vt vP).1 fun j q => (dm j q).1
  obtain ⟨b0, ε, e1, hb⟩ := exists_Nb_lt_one_of_dominant_constant_coeff (t b).1 fun j q => (dm j q).2
  obtain ⟨M, M0, hM⟩ := exists_Nb_of_mem_Ta (t b).2
  have θ0 := HasCoeffNormBound.z bd
  obtain ⟨A, hA⟩ := exists_pow_lt_of_lt_one (div_pos (norm_pos_iff.2 b0) M0) ((div_lt_one (norm_pos_iff.2 P0)).2 lt)
  rw [div_pow, div_lt_div_iff₀ (by positivity) M0, mul_comm ‖_‖, ← norm_pow, ← norm_mul] at hA
  obtain ⟨a, q, a0, hq⟩ := exists_norm_smul_pow_sub_one_lt (mul_ne_zero (pow_ne_zero A P0) b0)
  replace hq : ‖(q : ℂ_[p]) * (coeff 0 P.1 ^ A * coeff 0 (y b)) ^ a - 1‖ < 1 := by rwa [Algebra.smul_def, eq_ratCast] at hq
  have sq (f : ℂ_[p]⟦X⟧) : (q : ℚ_[p]) • f = C (q : ℂ_[p]) * f := by ext; simp [Algebra.smul_def (A := ℂ_[p])]
  set Y := ((q : ℚ_[p]) • (P ^ A * u b) ^ a) ^ (2 * (p - 1)) with hY
  obtain ⟨γ, g1, gp, h1⟩ : ∃ γ < 1, (p : ℝ)⁻¹ ≤ γ ∧ HasCoeffNormBound (Y.1 - 1) γ := by
    have l := max_lt (max_lt d1 e1) (max_lt hq (l2_q1 (p := p)))
    refine ⟨_, l, by simp, coeffNormBound_pow_sub_one ?_ l.le _⟩
    have := coeffNormBound_C ((q : ℂ_[p]) * (coeff 0 P.1 ^ A * coeff 0 (y b)) ^ a - 1)
    rw [map_sub, map_one] at this
    convert Nb_mul_sub_one (this.mo (le_max_of_le_right (le_max_left _ _))) (coeffNormBound_pow_sub_one (Nb_mul_sub_one (coeffNormBound_pow_sub_one (hP.mo (by simp)) l.le A) (hb.mo (by simp)) l.le) l.le a) l.le using 2
    rw [Prod.smul_fst, sq, mul_pow (C _), mul_mul_mul_comm, mul_pow (_ * C _), ← mul_assoc, ← map_pow C, ← map_mul C, ← map_pow C, ← map_mul C, mul_assoc, ← mul_pow, inv_pow, ← mul_inv, mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero A P0) b0), one_pow, mul_one]; rfl
  obtain ⟨β, b1, h2⟩ : ∃ β < 1, HasCoeffNormBound Y.2 β := by
    have := (coeffNormBound_C (q : ℂ_[p])).mul (((HasCoeffNormBound.pow bd A).mul hM).pow a)
    refine ⟨_, pow_lt_one₀ this.z ?_ (mul_ne_zero two_ne_zero (Nat.sub_ne_zero_of_lt hp.one_lt)), (sq _ ▸ this :).pow _⟩
    refine (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hA (by positivity) a0) (norm_pos_iff.2 fun e => by simp [e] at hq)).trans_le ?_
    rw [← norm_pow, ← norm_mul]; simpa using (IsUltrametricDist.norm_add_le_max _ 1).trans (max_le hq.le norm_one.le)
  obtain ⟨D, hD⟩ := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero a0 (mul_ne_zero two_ne_zero (Nat.sub_ne_zero_of_lt hp.one_lt)))
  set G := (q : ℚ_[p]) ^ (2 * (p - 1)) • ((P ^ A * u b) ^ D * P ^ A) with hG
  have eY : Y = G * u b := by rw [hY, smul_pow, ← pow_mul, hD, pow_succ, hG, smul_mul_assoc, mul_assoc]
  have vb := (pow_one V).symm ▸ vu b
  have vG : G ∈ V ^ _ := Submodule.smul_mem _ _ (vm (vp (vm (vp vP A) vb) D) (vp vP A))
  have vY := eY ▸ vm vG vb
  have vQ := vm (vp vG s.length) vs
  obtain ⟨Z, hZ⟩ : ∃ Z, Z * Y.1 = 1 := ⟨_, PowerSeries.inv_mul_cancel _ fun e => by simpa [e, g1.not_ge] using h1 0⟩
  have tH := mul_mem (pow_mem (mem_tateAlgebra_of_mul_eq_one (vt vY).1 h1 g1 hZ) s.length) (vt vQ).1
  obtain ⟨⟨N, hN⟩, T⟩ := tendsto_normalized_coeff_mul_nhds_coeff hπ w tH (d := (n * A + 1) * a) (by positivity) ν
  obtain ⟨⟨N', hN'⟩, -⟩ := tendsto_normalized_coeff_mul_nhds_coeff hπ w' tH one_ne_zero 0
  obtain ⟨K, -, hK⟩ := exists_Nb_of_mem_Ta tH
  obtain ⟨K', -, hK'⟩ := exists_Nb_of_mem_Ta (vt vQ).2
  rw [show coeff ν (Z ^ s.length * (G ^ s.length * Q).1 * W) = coeff ν (Q.1 * W) by simp [s0]] at T
  generalize G ^ s.length * Q = R at *
  have sz {f : ℕ → ℂ_[p]⟦X⟧} {e : ℕ → ℝ} (h : ∀ j, HasCoeffNormBound (f j) (e j)) (t : Tendsto e atTop (𝓝 0)) (n : ℕ) (i : ℕ → ℕ) : Tendsto (fun j => (π ^ (n * p ^ j) / (n * p ^ j).factorial)⁻¹ * coeff (i j) (f j)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => by rw [norm_mul, norm_inv, (tateSeries_n hπ).2]; exact mul_le_mul_of_nonneg_left (h j _) (by positivity)) (mul_zero (‖π ^ n / n.factorial‖⁻¹) ▸ t.const_mul _)
  have tp := tendsto_pow_atTop_atTop_of_one_lt hp.one_lt
  refine c.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds ((add_zero (_ : ℂ_[p]) ▸ T.add (sz (fun j => (Nb_pow_pow_sub_one h1 g1.le gp j).mul (hK.mul hN)) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1.z g1).mul_const _) ((p - 1) * ((n * A + 1) * a)) fun j => ν + 2 * ((p - 1) * ((n * A + 1) * a) * p ^ j)) :).prodMk_nhds
    (sz (fun j => ((h2.pow (p ^ j - s.length)).mul hK').mul hN') (by simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one h2.z b1).comp ((tendsto_sub_atTop_nat s.length).comp tp)).mul_const _).mul_const _) ((p - 1) * ((n * A + 1) * a)) fun j => ν + 2 * ((p - 1) * ((n * A + 1) * a) * p ^ j))))
    ((tp.eventually_ge_atTop s.length).mono fun j l => ?_)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le l
  have := L.smul_mem ((-p) ^ ((n * A + 1) * a * p ^ j) / ((p - 1) * ((n * A + 1) * a) * p ^ j).factorial)⁻¹ (vL (i := ν + 2 * ((p - 1) * ((n * A + 1) * a) * p ^ j)) (by
    convert vm (vp vY r) vQ using 2
    rw [hr]; zify at hD ⊢; linear_combination (n * A + 1) * (s.length + r) * hD))
  have e1 : Y.1 ^ p ^ j * (Z ^ s.length * R.1 * W) = Y.1 ^ r * R.1 * W := by rw [hr]; linear_combination (Y.1 ^ r * R.1 * W) * congrArg (· ^ s.length) hZ
  rw [← mul_add, ← map_add, sub_one_mul, add_sub_cancel, e1, show p ^ j - s.length = r by omega, show π ^ _ = _ from by rw [mul_assoc, pow_mul, hπ]]
  simpa [Algebra.smul_def (A := ℂ_[p])] using this
theorem t5_b (p2 : p ≠ 2) {ζ ζ'} (hζ : IsCompatibleRootsOfUnity₃ p ζ) (hζ' : IsCompatibleRootsOfUnity₃ p ζ') {k n : ℕ} {G G' : Fin k → ℂ_[p]⟦X⟧} (hG : ∀ i, G i ∈ convergentSeries₂ p) (hG' : ∀ i, G' i ∈ convergentSeries₂ p) {P : MvPolynomial (Fin k) ℚ_[p]} (ho : P.IsHomogeneous n)
    (lt : ‖MvPolynomial.aeval (coeff 0 ∘ G') P‖ < ‖MvPolynomial.aeval (coeff 0 ∘ G) P‖)
    {ρ ρ' : ℕ → ℂ_[p]} (T : Tendsto ρ atTop (𝓝 0)) (T' : Tendsto ρ' atTop (𝓝 0)) :
    ∀ᶠ m in atTop, ∀ (c π : ℂ_[p]) W W' g, c ≠ 0 → π ^ (p - 1) = -p → IsSumOfExpSquareSeries π W → IsSumOfExpSquareSeries π W' → 
      (∀ j (ι : Fin (j + 1) → Fin k), KummerExponentsMatch ζ ζ' g (coeff j ((∏ t, C c * rescale (ρ m) (G (ι t))) * W)) (coeff j ((∏ t, C c * rescale (ρ' m) (G' (ι t))) * W'))) → ∀ j (ι : Fin (j + 1) → Fin k), KummerExponentsMatch ζ ζ' g 0 (coeff j ((∏ t, C c * rescale (ρ' m) (G' (ι t))) * W')) := by
  obtain ⟨b, b0⟩ : ∃ b, coeff 0 (G b) ≠ 0 := not_forall.1 fun q => lt.not_ge (by
    rw [show coeff 0 ∘ G = fun i => 0 * (coeff 0 ∘ G') i from funext fun i => (q i).trans (zero_mul _).symm, t3_ho ho, norm_mul, norm_pow, norm_zero]; exact mul_le_of_le_one_left (norm_nonneg _) (zero_pow_le_one n))
  classical
  obtain ⟨θ, l1, l2⟩ := exists_between lt
  have pm {G : Fin k → _} (h : ∀ i, G i ∈ convergentSeries₂ p) : MvPolynomial.aeval G P ∈ convergentSeries₂ p := Algebra.adjoin_le (Set.range_subset_iff.2 h) ((Algebra.adjoin_range_eq_range_aeval ℚ_[p] G).ge ⟨P, rfl⟩)
  have ev (c ρ : ℂ_[p]) (G : Fin k → ℂ_[p]⟦X⟧) j : ‖coeff j (MvPolynomial.aeval (fun i => C c * rescale ρ (G i)) P)‖ = ‖c‖ ^ n * ‖coeff j (rescale ρ (MvPolynomial.aeval G P))‖ := by
    rw [t3_ho ho, ← map_pow, coeff_C_mul, norm_mul, norm_pow]; congr 3
    exact (MvPolynomial.comp_aeval_apply G (⟨rescale ρ, fun _ => by rw [PowerSeries.algebraMap_apply]; exact t3_rc _ _⟩ : _ →ₐ[ℚ_[p]] _) P).symm
  have e0 (ρ : ℂ_[p]) (G : Fin k → ℂ_[p]⟦X⟧) : coeff 0 (rescale ρ (MvPolynomial.aeval G P)) = MvPolynomial.aeval (coeff 0 ∘ G) P := by
    rw [coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff]; exact MvPolynomial.comp_aeval_apply G (⟨constantCoeff, fun _ => by rw [PowerSeries.algebraMap_apply]; exact constantCoeff_C _⟩ : _ →ₐ[ℚ_[p]] ℂ_[p]) P
  filter_upwards [T.eventually (eventually_rescale_mem_tateAlgebra_of_convergent (pm hG) ((norm_nonneg _).trans_lt lt)), T.eventually (eventually_rescale_mem_tateAlgebra_of_convergent (hG b) (norm_pos_iff.2 b0)), T'.eventually (eventually_rescale_mem_tateAlgebra_of_convergent (pm hG') ((norm_nonneg _).trans_lt l1)), T.eventually (eventually_all.2 hG), T'.eventually (eventually_all.2 hG')]
    with m a1 a2 a3 a4 a5 c π W W' g c0 hπ w w' H
  have cp : 0 < ‖c‖ ^ n := by positivity
  exact (kummerExponentsMatch_coeff_prod_mul p2 (y := fun i => C c * rescale (ρ m) (G i)) (y' := fun i => C c * rescale (ρ' m) (G' i)) (b := b) (θ := ‖c‖ ^ n * θ) hζ hζ' hπ w w' (fun i => ⟨mul_mem ((TateSubalgebra p).algebraMap_mem c) (a4 i), mul_mem ((TateSubalgebra p).algebraMap_mem c) (a5 i)⟩) H ho
    (fun j n => ⟨by rw [ev, ev, e0]; exact mul_lt_mul_of_pos_left (a1.2 j n) cp, by simpa [c0, -coeff_zero_eq_constantCoeff] using a2.2 j n⟩) (by rw [ev, e0]; exact mul_lt_mul_of_pos_left l2 cp)
    (fun j => by rw [ev]; exact mul_le_mul_of_nonneg_left ((eq_or_ne j 0).elim (fun e => by rw [e, e0]; exact l1.le) fun e => (a3.2 j e).le) cp.le))
variable {X : ClosedCurveField p} {A : CurveWithCusps X} {d : SheetWithZero 2 X} {e : X.Au → ℤ_[p]}
theorem t5_sd (p2 : p ≠ 2) (ly : ValuesAtPointsOverPoint₂) (h : IsSimpleZeroOffCusps A e d) {k : ℕ} {b : Fin k → X.Au → ℤ_[p]} (hb : ∀ i, A.IsPadicClass p (b i)) :
    ∃ (G : Fin k → ℂ_[p]⟦X⟧) (w : ℂ_[p]), w ≠ 0 ∧ w ^ 2 = dv d.φ d.z 1 ∧ (∀ i, G i ∈ convergentSeries₂ p) ∧ (∀ (a : Fin k → ℤ_[p]) x, HasValueAtPoint₂ A (∑ i, a i • b i) d x → x = w * ∑ i, zC p (a i) * coeff 0 (G i)) ∧
      ∀ U e₁ d₁ (m : ℕ) (ϖ : ℂ_[p]), A.IsCoveringWithSameCusps U → IsSimpleZeroOffCusps U e₁ d₁ → LiesOverPoint₃ A d d₁ → Set.indicator U.J e = p ^ m • e₁ → ϖ ≠ 0 → ∃ φ : Fin k → _, (∀ i, IsFormSeriesOnSheet U (Set.indicator U.J (b i)) d₁ (φ i)) ∧ ∀ ε j (ι : Fin (j + 1) → Fin k),
        rs d₁.φ d₁.z (Fin.cons ε (φ ∘ ι)) = coeff j ((∏ t, C ((p : ℂ_[p]) ^ m / ϖ) * rescale (ϖ / w) (G (ι t))) * (C (ϖ / w) * rescale (ϖ / w) (mk (dv ε d₁.z)))) := by
  obtain ⟨o, n, z0, γ, ex⟩ := t3_z p2 h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (dv d.φ d.z 1) two_pos
  have w0 : w ≠ 0 := fun q => γ (by simp [← hw, q])
  choose φ l using fun i => ex _ (hb i)
  let G i := C w * mk (dv (φ i) d.z) * (mk fun i => dv d.φ d.z (i + 1))⁻¹
  have az (a : Fin k → ℤ_[p]) x (q : HasValueAtPoint₂ A (∑ i, a i • b i) d x) : x = w * ∑ i, zC p (a i) * coeff 0 (G i) := by
    obtain ⟨ψ, m, rfl⟩ := q
    rw [derivCoeff_formSeries_sum_smul p2 h l a m, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [G, ← hw]; field_simp
  refine ⟨G, w, w0, hw, fun i => mul_mem (mul_mem (.of_forall fun _ => rescale_C_mem_tateAlgebra _ _) (derivCoeff_shift_mem_convergentSeries (l i).1 n z0 0)) (t3_inv (derivCoeff_shift_mem_convergentSeries o.1 n z0 1) (by simpa using γ)), az,
    fun U e₁ d₁ m ϖ le z y q ϖ0 => ?_⟩
  · obtain ⟨o₁, -, -, -, ex₁⟩ := t3_z p2 z
    have L := (ly p X p2 A e d U e₁ d₁ h le z y).1
    choose φ₁ l₁ using fun i => ex₁ _ (hom_indicator_of_le (hb i) le)
    obtain ⟨ψ, c⟩ := ex₁ _ (hom_indicator_of_le o.2.2.1 le)
    have e : (p : ℂ_[p]) ^ m / ϖ * w * (ϖ / w) = p ^ m := by field_simp
    refine ⟨φ₁, l₁, fun ε j ι => coeff_eq_coeff_prod_rescale_mul (e.trans_ne (pow_ne_zero _ (NeZero.ne _))) (fun j => ?_) fun t => L _ _ _ (l _) (l₁ _)⟩
    rw [e, ← L _ _ _ o c, derivCoeff_formSeries_sum_smul p2 z (k := 1) (fun _ => o₁) (fun _ => p ^ m) (ψ := ψ) (by rwa [Fin.sum_univ_one, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← q])]; simp
end ProPGrothendieck.CurvesOverTowers
