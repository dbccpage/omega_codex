import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.Decomposition
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments

open Finset MeasureTheory ArtinGalois.AW

variable {n : ℕ}

lemma mono_add (s t : Multiset ℕ) : mono (n := n) (s + t) = mono s * mono t := by
  funext g; simp [mono]

lemma mul_mem_Vd_add {a b : ℕ} {F G : grp n False → ℂ} (hF : F ∈ WeightFiltrationSpan n a) (hG : G ∈ WeightFiltrationSpan n b) : F * G ∈ WeightFiltrationSpan n (a + b) := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    induction hG using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t, ht, rfl⟩ := hy
      rw [← mono_add]; exact mono_mem _ (by simp; omega)
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

lemma trace_gen (m : ℕ) : (fun g : grp n False => (g.val.val ^ m).trace) ∈ WeightFiltrationSpan n m := by
  have e : (fun g : grp n False => (g.val.val ^ m).trace) = mono 0 + mono {m} := by
    funext g; have := trace_pow_eq_one_add_powerSum m g; unfold tp at this; simp [mono, this]
  rw [e]; exact add_mem (mono_mem _ (by simp)) (mono_mem _ (by simp))

lemma star_trace_gen (m : ℕ) : (fun g : grp n False => star (g.val.val ^ m).trace) ∈ WeightFiltrationSpan n m := by
  have e : (fun g : grp n False => star (g.val.val ^ m).trace) = fun g : grp n False => (g.val.val ^ m).trace := by
    funext g
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_pow]
    have h1 : (g⁻¹).val.val = star g.val.val := rfl
    have h2 := trace_pow_eq_one_add_powerSum m g⁻¹
    have h3 := trace_pow_eq_one_add_powerSum m g
    unfold tp at h2 h3
    rw [h1] at h2
    rw [← Matrix.star_eq_conjTranspose, h2, h3]
    congr 1
    unfold qn; rw [h1]; exact trace_P_star_pow g m
  rw [e]; exact trace_gen m

theorem exists_mem_degreeFiltration_of_tracePolynomial {F : grp n False → ℂ} (hF : F ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n False) : ∃ d, F ∈ WeightFiltrationSpan n d := by
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, h | h⟩ := hx
    · exact ⟨m, h ▸ trace_gen m⟩
    · exact ⟨m, h ▸ star_trace_gen m⟩
  | algebraMap r =>
    refine ⟨0, ?_⟩
    have e : (algebraMap ℂ (grp n False → ℂ) r) = r • mono 0 := by
      funext g; simp [mono]
    rw [e]; exact Submodule.smul_mem _ r (mono_mem 0 (by simp))
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
    exact ⟨max a b, add_mem (Vd_le_Vd_of_le (le_max_left a b) ha) (Vd_le_Vd_of_le (le_max_right a b) hb)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, mul_mem_Vd_add ha hb⟩

lemma cont_Lap {F : grp n False → ℂ} (hF : Smooth F) : Continuous (Lap F) := by
  unfold Lap
  have : (∑ a : SymplecticCasimirIndex n, D2 a F) = fun g => ∑ a : SymplecticCasimirIndex n, D2 a F g := by funext g; simp
  rw [this]; exact continuous_finsetSum _ fun a _ => (hF a).c2

end ArtinGaloisProofs.SymplecticWeylMoments

open ArtinGaloisProofs.SymplecticWeylMoments MeasureTheory ArtinGalois.AW in
theorem ArtinGalois.BaseChangeLemmaOfInputs.weylSymplecticInput_holds : ArtinGalois.BaseChangeLemmaOfInputs.WeylSymplecticInput := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.WeylSymplecticInput ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic
  intro n sp hsp μ hμ hinv F hF
  have hsF : sp = False := eq_false hsp
  subst hsF
  have := hμ; have := hinv
  obtain ⟨d, hd⟩ := exists_mem_degreeFiltration_of_tracePolynomial hF
  obtain ⟨c, H, hH, rfl⟩ := decomp μ hd
  have hsH := smooth_of_mem hH
  have hLc := cont_Lap hsH
  obtain ⟨r, hr, hr0⟩ := torus_kill hH
  have hL : ∫ g, ((fun _ : grp n False => c) + Lap H) g ∂μ = c := by
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const c) (integrable_of_cont μ hLc), int_Lap μ hsH]
    simp
  rw [hL]
  have hT : ArtinGalois.AutomorphicAnalyticInputs.torusMean (fun x => ((fun _ : grp n False => c) + Lap H) (ArtinGalois.PW.mkG n False (Matrix.diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp x))) *
      ((‖ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorSp 0 x‖ ^ 2 : ℝ) : ℂ)) = c * (2 ^ n * n.factorial) := by
    unfold ArtinGalois.AutomorphicAnalyticInputs.torusMean
    have e : ∀ θ : Fin n → ℝ,
        ((fun _ : grp n False => c) + Lap H) (ArtinGalois.PW.mkG n False (Matrix.diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp fun i =>
          Complex.exp (2 * Real.pi * Complex.I * θ i)))) *
          ((‖ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorSp 0 (fun i => Complex.exp (2 * Real.pi * Complex.I * θ i))‖ ^ 2 : ℝ) : ℂ) =
        c * (ev θ (SymplecticWeylDenominator : Lr n) * (starRingEnd ℂ) (ev θ SymplecticWeylDenominator)) + ev θ (r * SymplecticWeylDenominator) * (starRingEnd ℂ) (ev θ SymplecticWeylDenominator) := by
      intro θ
      have hdg : ArtinGalois.PW.mkG n False (Matrix.diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp fun i =>
          Complex.exp (2 * Real.pi * Complex.I * θ i))) = dg θ := rfl
      have ha : ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorSp 0 (fun i => Complex.exp (2 * Real.pi * Complex.I * θ i)) = ev θ (SymplecticWeylDenominator : Lr n) :=
        altC_zero_eq_ev_symplecticWeylDenominator θ
      rw [hdg, ha, Pi.add_apply, hr, map_mul, Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    simp only [e]
    rw [show (Set.pi Set.univ fun _ : Fin n => Set.Ioc (0 : ℝ) 1) = box n from rfl]
    rw [integral_add ((int_pair (SymplecticWeylDenominator : Lr n) SymplecticWeylDenominator).const_mul c) (int_pair (r * SymplecticWeylDenominator) SymplecticWeylDenominator), integral_const_mul, integral_normSq_symplecticWeylDenominator]
    have : ∫ θ in box n, ev θ (r * SymplecticWeylDenominator) * (starRingEnd ℂ) (ev θ SymplecticWeylDenominator) = 0 := hr0
    rw [this, add_zero]
  have h2 : ((2 : ℂ) ^ n * n.factorial) ≠ 0 := by
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) this
  rw [hT, show ((2 ^ n * n.factorial : ℕ) : ℂ) = 2 ^ n * n.factorial by push_cast; ring, mul_comm c,
    ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
