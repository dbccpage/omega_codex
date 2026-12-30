import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.WeightFiltration
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments

open AddMonoidAlgebra Finset MeasureTheory ArtinGalois.AW

variable {n : ℕ}

lemma qn_conj_invariant (a g : grp n False) (m : ℕ) : qn (a * g * a⁻¹) m = qn g m := by
  have hv : (a * g * a⁻¹).val.val = a.val.val * g.val.val * star a.val.val := rfl
  have hu : star a.val.val * a.val.val = 1 := Matrix.mem_unitaryGroup_iff'.1 a.val.2
  have hu' : a.val.val * star a.val.val = 1 := Matrix.mem_unitaryGroup_iff.1 a.val.2
  have hpow : ∀ k : ℕ, (a.val.val * g.val.val * star a.val.val) ^ k = a.val.val * g.val.val ^ k * star a.val.val := by
    intro k; induction k with
    | zero => simp [hu']
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star a.val.val) a.val.val, hu, Matrix.one_mul]
  have hPs := P_comm_star_pow a 1
  rw [pow_one] at hPs
  unfold qn; rw [hv, hpow, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPs, Matrix.mul_assoc (ProjectionOffZeroMatrix n), hu, Matrix.mul_one]

lemma mono_conj (s : Multiset ℕ) (a g : grp n False) : mono s (a * g * a⁻¹) = mono s g := by
  simp only [mono, qn_conj_invariant]

lemma class_of_mem {d : ℕ} {F : grp n False → ℂ} (hF : F ∈ WeightFiltrationSpan n d) (a g : grp n False) : F (a * g * a⁻¹) = F g := by
  induction hF using Submodule.span_induction with
  | mem x hx => obtain ⟨s, _, rfl⟩ := hx; exact mono_conj s a g
  | zero => rfl
  | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy]
  | smul c x _ hx => simp only [Pi.smul_apply, hx]

lemma qn_mem_haarGrading_PS (m : ℕ) : (fun g : grp n False => qn g m) ∈ ArtinGaloisProofs.CompactGroupHaarGrading.PS n False m := by
  have e : (fun g : grp n False => qn g m) = (fun g : grp n False => (g.val.val ^ m).trace) - 1 := by
    funext g; have := trace_pow_eq_one_add_powerSum m g; unfold tp at this; simp only [Pi.sub_apply, Pi.one_apply, this]; ring
  rw [e]; exact sub_mem (ArtinGaloisProofs.CompactGroupHaarGrading.trace_pow_mem' m) (ArtinGaloisProofs.CompactGroupHaarGrading.one_mem_polynomialSpace m)

lemma mono_mem_PS (s : Multiset ℕ) : mono (n := n) s ∈ ArtinGaloisProofs.CompactGroupHaarGrading.PS n False s.sum := by
  induction s using Multiset.induction_on with
  | empty => rw [mono_zero]; exact ArtinGaloisProofs.CompactGroupHaarGrading.one_mem_polynomialSpace 0
  | cons m t ih =>
    rw [mono_cons, Multiset.sum_cons]; exact ArtinGaloisProofs.CompactGroupHaarGrading.mul_mem_polynomialSpace (qn_mem_haarGrading_PS m) ih

lemma Vd_le_haarGrading_PS (d : ℕ) : WeightFiltrationSpan n d ≤ ArtinGaloisProofs.CompactGroupHaarGrading.PS n False d := by
  refine Submodule.span_le.2 fun F ⟨s, hs, e⟩ => ?_
  rw [e]; exact ArtinGaloisProofs.CompactGroupHaarGrading.polynomialSpace_monotone hs (mono_mem_PS s)

instance WeightFiltration_finiteDimensional (d : ℕ) : FiniteDimensional ℂ (WeightFiltrationSpan n d) := by
  have : FiniteDimensional ℂ (ArtinGaloisProofs.CompactGroupHaarGrading.PS n False d) := by
    have := ArtinGaloisProofs.CompactGroupHaarGrading.Deg_fin (n := n) (sp := False) d
    rwa [ArtinGaloisProofs.CompactGroupHaarGrading.Deg_eq] at this
  exact Submodule.finiteDimensional_of_le (Vd_le_haarGrading_PS d)

lemma conj_symplecticRhoNormSq : (starRingEnd ℂ) (symplecticRhoNormSq n) = symplecticRhoNormSq n := by rw [symplecticRhoNormSq, map_intCast]

lemma torusPairing_Sop_Dl_eq_zero (h : Lr n) : TorusPairing (Sop h) SymplecticWeylDenominator = 0 := by
  have e : Sop h = D (h * SymplecticWeylDenominator) + (-symplecticRhoNormSq n) • (h * SymplecticWeylDenominator) := by rw [Sop, neg_smul, sub_eq_add_neg]
  rw [e, torusPairing_add_left, torusPairing_smul_left, torusPairing_D_symm, D_Dl', torusPairing_smul_right, conj_symplecticRhoNormSq]; ring

theorem torus_kill {d : ℕ} {F : grp n False → ℂ} (hF : F ∈ WeightFiltrationSpan n d) :
    ∃ r : Lr n, (∀ θ, Lap F (dg θ) = ev θ r) ∧ TorusPairing (r * SymplecticWeylDenominator) SymplecticWeylDenominator = 0 := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, _, rfl⟩ := hx
    obtain ⟨r, h1, h2⟩ := tr_Lap (n := n) s
    refine ⟨r, h1, ?_⟩
    have e : r * SymplecticWeylDenominator = (-(1 / 2) : ℂ) • Sop (hq s) := by
      rw [h2, smul_mul_assoc, smul_smul]; norm_num
    rw [e, torusPairing_smul_left, torusPairing_Sop_Dl_eq_zero, mul_zero]
  | zero =>
    refine ⟨0, fun θ => ?_, by simp [TorusPairing]⟩
    have := Smooth.Lap_const (n := n) 0
    have e : (0 : grp n False → ℂ) = fun _ => 0 := rfl
    rw [e, this]; simp
  | add x y hx' hy' hx hy =>
    obtain ⟨r1, h1, h1'⟩ := hx
    obtain ⟨r2, h2, h2'⟩ := hy
    refine ⟨r1 + r2, fun θ => ?_, ?_⟩
    · rw [(smooth_of_mem hx').Lap_add (smooth_of_mem hy'), Pi.add_apply, h1, h2, map_add]
    · rw [add_mul, torusPairing_add_left, h1', h2', add_zero]
  | smul c x hx' hx =>
    obtain ⟨r, h1, h1'⟩ := hx
    refine ⟨c • r, fun θ => ?_, ?_⟩
    · rw [(smooth_of_mem hx').Lap_smul c, Pi.smul_apply, h1, map_smul]
    · rw [smul_mul_assoc, torusPairing_smul_left, h1', mul_zero]

end ArtinGaloisProofs.SymplecticWeylMoments
