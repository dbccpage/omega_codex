import Gln.ArtinConjecture.GaloisFields.Parts.Part07
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.Fz

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
  (D : ArtinGalois.PW.WeightMassData T Tw)

theorem lengthFiltration_mono_weightMass (i : (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).Fam) {l₁ l₂ : ℝ} (h : l₁ ≤ l₂) :
    (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).LenK i l₁ ≤ (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).LenK i l₂ := by
  apply Submodule.span_mono
  rintro f ⟨μ, hμ, hl, rfl⟩
  exact ⟨μ, hμ, hl.trans h, rfl⟩

theorem len_slice (i : (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).Fam) (l : ℝ) (f : (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).Pt i → ℂ)
    (hf : f ∈ (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).Len i l) :
    (fun g => f ((), g)) ∈ (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).LenK i l := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l₁, l₂, h1, h2, h12, b, -, h, hh, rfl⟩ := hx
    have : l₂ ≤ l := by nlinarith
    exact Submodule.smul_mem _ (b ()) (lengthFiltration_mono_weightMass T Tw n gc D i this hh)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

theorem gammaProduct_zero_eq_one (i : (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).Fam) (cf : List (TowerWithFamilies.Ptc (ArtinGalois.PW.base T)))
    (o : (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).Ω i) : (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).Γs i 0 cf o = 1 := by
  unfold TowerWithFamilies.Γs
  apply List.prod_eq_one
  intro x hx
  obtain ⟨ξ, -, rfl⟩ := List.mem_map.1 hx
  show ∑' m : ℕ+, (if ((m : ℕ) = 1) then (1 : ℂ) else 0) * ((m : ℕ) : ℂ) ^ (-(0 : ℂ)) = 1
  simp [PNat.coe_eq_one_iff, tsum_ite_eq]

theorem mean_eq (i : (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).Fam) (f : (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).Pt i → ℂ)
    (cf : List (TowerWithFamilies.Ptc (ArtinGalois.PW.base T))) (a : (ArtinGalois.PW.base T).P → ℂ) :
    (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).mean i (fun z => f z * (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).Γs i 0 cf z.1) a =
      (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).placewiseMean i (fun g => f ((), g)) a := by
  unfold TowerWithFamilies.mean
  simp only [gammaProduct_zero_eq_one, mul_one]
  show ∫ o : Unit, (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).placewiseMean i (fun g => f (o, g)) a ∂(Measure.dirac ()) = _
  rw [integral_unique]
  simp

theorem nrm_eq (i : (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).Fam) (f : (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).Pt i → ℂ) :
    (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).nrm i 2 f = (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).integralLpNorm 2 (fun g => f ((), g)) := by
  unfold TowerWithFamilies.nrm
  show ⨆ o : Unit, (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).integralLpNorm 2 (fun g => f (o, g)) = _
  exact ciSup_unique

theorem twoNorm_nonneg_weightMass (f : (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).K → ℂ) : 0 ≤ (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).integralLpNorm 2 f := by
  unfold TowerWithFamilies.integralLpNorm
  exact Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
end

theorem rank_gap_exponent_bound (t : ℝ) (ht : 1 ≤ t) (N A r : ℕ) (O M : ℝ) (hr : (N : ℝ) * A + 1 ≤ r * (N - r))
    (hM : (N + N * A) * |O| + N * A + 1 ≤ M) :
    (t ^ N * (t ^ N) ^ A) ^ O * ((t ^ N) ^ A * t ^ (-(r * (N - r) : ℝ))) ^ M ≤ (t ^ N) ^ (-(A : ℝ)) := by
  have t0 : 0 < t := by linarith
  have e1 : t ^ N * (t ^ N) ^ A = t ^ ((N : ℝ) + N * A) := by
    rw [← pow_mul, ← pow_add, ← Real.rpow_natCast]; push_cast; ring_nf
  have e2 : (t ^ N) ^ A * t ^ (-(r * (N - r) : ℝ)) = t ^ ((N : ℝ) * A - r * (N - r)) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add t0]; push_cast; ring_nf
  have e3 : (t ^ N) ^ (-(A : ℝ)) = t ^ ((N : ℝ) * -A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul t0.le]
  rw [e1, e2, e3, ← Real.rpow_mul t0.le, ← Real.rpow_mul t0.le, ← Real.rpow_add t0]
  apply Real.rpow_le_rpow_of_exponent_le ht
  have hx : (N : ℝ) * A - r * (N - r) ≤ -1 := by linarith
  have hM0 : 0 ≤ M := by nlinarith [abs_nonneg O, (by positivity : (0 : ℝ) ≤ (N + N * A))]
  have h1 : ((N : ℝ) * A - r * (N - r)) * M ≤ -M := by nlinarith
  have h2 : ((N : ℝ) + N * A) * O ≤ (N + N * A) * |O| :=
    mul_le_mul_of_nonneg_left (le_abs_self O) (by positivity)
  nlinarith

theorem rank_gap (A n r : ℕ) (hn : (2 * A + 2) * (2 * A + 1) + A + 1 ≤ n) (hr1 : 2 * A + 2 ≤ r) (hr2 : r ≤ n) :
    ((2 * n + 1 : ℕ) : ℝ) * A + 1 ≤ r * ((2 * n + 1 : ℕ) - r) := by
  have hn' : ((2 * A + 2) * (2 * A + 1) + A + 1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr1' : (2 * A + 2 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr2' : (r : ℝ) ≤ n := by exact_mod_cast hr2
  have hA : (0 : ℝ) ≤ A := by positivity
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hr1') (sub_nonneg.2 hr2'), mul_nonneg hA (sub_nonneg.2 hr2')]

set_option maxHeartbeats 800000 in
theorem kuznetsov_of_cut_shift (pC : PCut) (pS : PShift) : PartsDef23 := by
  intro hH k k' L K _ _ _ _ hS T hb gc₀ A hA η hη Cg
  obtain ⟨C₁, hC₁, n₁, hcut⟩ := pC hH k k' L K hS T hb gc₀ A hA η hη Cg
  obtain ⟨n₂, hsh⟩ := pS hH k k' L K hS T hb A hA C₁ hC₁
  refine ⟨C₁, hC₁, max (max n₁ n₂) ((2 * A + 2) * (2 * A + 1) + A + 1), fun n hn O => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : (2 * A + 2) * (2 * A + 1) + A + 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨M₃, hcut⟩ := hcut n hn1 O
  refine ⟨max M₃ ((((2 * n + 1 : ℕ) : ℝ) + ((2 * n + 1 : ℕ) : ℝ) * A) * |O| + ((2 * n + 1 : ℕ) : ℝ) * A + 1),
    fun M₀ hM₀ => ?_⟩
  obtain ⟨g₀, hcut⟩ := hcut M₀ (le_trans (le_max_left _ _) hM₀)
  refine ⟨g₀, fun Tw hN hgap hU hTU G hsp hL m hm gc C => ?_⟩
  have hMb : (((2 * n + 1 : ℕ) : ℝ) + ((2 * n + 1 : ℕ) : ℝ) * A) * |O| + ((2 * n + 1 : ℕ) : ℝ) * A + 1 ≤ M₀ :=
    le_trans (le_max_right _ _) hM₀
  have hM0 : 0 < M₀ := by
    have : (0 : ℝ) ≤ (((2 * n + 1 : ℕ) : ℝ) + ((2 * n + 1 : ℕ) : ℝ) * A) * |O| + ((2 * n + 1 : ℕ) : ℝ) * A :=
      by positivity
    linarith
  obtain ⟨K₁, T₁, hK₁, h₁⟩ := hcut Tw hN hgap hU G hsp hL m gc C
  obtain ⟨K₂, T₂, hK₂, h₂⟩ := hsh n hn2 Tw hN m gc C
  obtain ⟨Cs, hCs⟩ := hsp.2 (3 * M₀ / 2) (by linarith) (by linarith)
  refine ⟨K₁ + K₂ + n * |Cs|, max (max T₁ T₂) 1,
    add_pos_of_pos_of_nonneg (add_pos hK₁ hK₂) (by positivity), fun i hi f hf σ hσ1 hσ2 => ?_⟩
  have hT1 : 1 ≤ (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).T i := le_trans (le_max_right _ _) hi
  have hT₁ : T₁ ≤ (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).T i :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hi
  have hT₂ : T₂ ≤ (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).T i :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hi
  have hf' := len_slice T Tw n gc _ i _ f hf
  have hX1 : 1 ≤ (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i := one_le_pow₀ hT1
  have hXA : 1 ≤ (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ A := one_le_pow₀ hX1
  have hWN : (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).N = 2 * n + 1 := rfl
  have hsplit : ∑ τ : (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).Mem i, G.m i τ * (fun g => f ((), g)) ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).ev i τ).2 = (∫ g, (fun g => f ((), g)) g ∂(ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).μK) + ∑ r ∈ Finset.Icc 1 n, G.E i r (fun g => f ((), g)) :=
    hsp.1 i ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ A) (fun g => f ((), g)) hf'
  have hE : (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).E i f = ∑ τ : (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).Mem i, G.m i τ * (fun g => f ((), g)) ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).ev i τ).2 := by
    unfold TowerWithFamilies.E
    refine Finset.sum_congr rfl fun τ _ => ?_
    calc _ = ((m i τ : ℝ) : ℂ) * f ((), ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).ev i τ).2) := rfl
      _ = _ := by rw [hm i τ]
  have hnu : ∀ s, (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).nu ⟨A, C₁, C⟩ i s (fun cf => (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).mean i (fun z => f z * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).Γs i 0 cf z.1) ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).J cf)) =
      (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).nu ⟨A, C₁, C⟩ i s (fun cf => (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).placewiseMean i (fun g => f ((), g)) ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).J cf)) := by
    intro s
    congr 1
    funext cf
    exact mean_eq T Tw n gc _ i f cf _
  have hc1 := h₁ i hT₁ (fun g => f ((), g)) hf'
  have hc2 := h₂ i hT₂ (fun g => f ((), g)) hf' σ hσ1 hσ2
  have hRn : 2 * A + 1 ≤ n := by nlinarith
  have hdec : Finset.Icc 1 n = Finset.Icc 1 (2 * A + 1) ∪ Finset.Icc (2 * A + 2) n := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdis : Disjoint (Finset.Icc 1 (2 * A + 1)) (Finset.Icc (2 * A + 2) n) := by
    rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum : ∑ r ∈ Finset.Icc 1 n, G.E i r (fun g => f ((), g)) =
      ∑ r ∈ Finset.Icc 1 (2 * A + 1), G.E i r (fun g => f ((), g)) + ∑ r ∈ Finset.Icc (2 * A + 2) n, G.E i r (fun g => f ((), g)) := by
    rw [hdec, Finset.sum_union hdis]
  have hnr := twoNorm_nonneg_weightMass T Tw n gc (Dom T Tw n gc m) (fun g => f ((), g))
  have hXn : 0 ≤ (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ (-(A : ℝ)) := Real.rpow_nonneg (by linarith) _
  have norms_le_uniformBound : ‖∑ r ∈ Finset.Icc (2 * A + 2) n, G.E i r (fun g => f ((), g))‖ ≤ n * |Cs| * ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ (-(A : ℝ)) * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).integralLpNorm 2 (fun g => f ((), g))) := by
    calc _ ≤ ∑ r ∈ Finset.Icc (2 * A + 2) n, ‖G.E i r (fun g => f ((), g))‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.Icc (2 * A + 2) n, |Cs| * ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ (-(A : ℝ)) * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).integralLpNorm 2 (fun g => f ((), g))) := by
        apply Finset.sum_le_sum
        intro r hr
        rw [Finset.mem_Icc] at hr
        have h : ‖G.E i r (fun g => f ((), g))‖ ≤ Cs * ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ A) ^ O *
            ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ A * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).T i ^ (-(r * ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).N - r) : ℝ))) ^ (3 * M₀ / 2) * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).integralLpNorm 2 (fun g => f ((), g)) :=
          hCs i ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ A) hXA (fun g => f ((), g)) hf' r (Finset.mem_Icc.2 ⟨by omega, hr.2⟩)
        have hg := rank_gap A n r hn3 hr.1 hr.2
        rw [← hWN] at hg hMb
        have hb : ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ A) ^ O * ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ A * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).T i ^ (-(r * ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).N - r) : ℝ))) ^ (3 * M₀ / 2) ≤
            (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ (-(A : ℝ)) := rank_gap_exponent_bound ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).T i) hT1 (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).N A r O (3 * M₀ / 2) hg (by linarith)
        have hP : 0 ≤ ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ A) ^ O * ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ A * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).T i ^ (-(r * ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).N - r) : ℝ))) ^ (3 * M₀ / 2) :=
          mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Real.rpow_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)) _)
        calc ‖G.E i r (fun g => f ((), g))‖ ≤ Cs * (((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ A) ^ O *
              ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ A * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).T i ^ (-(r * ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).N - r) : ℝ))) ^ (3 * M₀ / 2)) * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).integralLpNorm 2 (fun g => f ((), g)) := by
              simpa only [mul_assoc] using h
          _ ≤ |Cs| * (((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ A) ^ O *
              ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ A * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).T i ^ (-(r * ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).N - r) : ℝ))) ^ (3 * M₀ / 2)) * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).integralLpNorm 2 (fun g => f ((), g)) := by
              gcongr; exact le_abs_self Cs
          _ ≤ |Cs| * ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ (-(A : ℝ))) * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).integralLpNorm 2 (fun g => f ((), g)) := by gcongr
          _ = _ := by ring
      _ ≤ n * |Cs| * ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ (-(A : ℝ)) * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).integralLpNorm 2 (fun g => f ((), g))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        have : (((n + 1 - (2 * A + 2) : ℕ)) : ℝ) ≤ n := by exact_mod_cast (by omega : n + 1 - (2 * A + 2) ≤ n)
        have h0 : 0 ≤ |Cs| * ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ (-(A : ℝ)) * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).integralLpNorm 2 (fun g => f ((), g))) := by positivity
        nlinarith
  have key : (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).E i f - (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).nu ⟨A, C₁, C⟩ i σ (fun cf => (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).mean i (fun z => f z * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).Γs i 0 cf z.1) ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).J cf)) =
      ∑ r ∈ Finset.Icc (2 * A + 2) n, G.E i r (fun g => f ((), g)) +
        ((∫ g, (fun g => f ((), g)) g ∂(ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).μK) + ∑ r ∈ Finset.Icc 1 (2 * A + 1), G.E i r (fun g => f ((), g)) -
          (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).nu ⟨A, C₁, C⟩ i (⟨A, C₁, C⟩ : Consts).y (fun cf => (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).placewiseMean i (fun g => f ((), g)) ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).J cf))) -
        ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).nu ⟨A, C₁, C⟩ i σ (fun cf => (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).placewiseMean i (fun g => f ((), g)) ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).J cf)) -
          (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).nu ⟨A, C₁, C⟩ i (⟨A, C₁, C⟩ : Consts).y (fun cf => (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).placewiseMean i (fun g => f ((), g)) ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).J cf))) := by
    rw [hE, hnu σ, hsplit, hsum]; ring
  show ‖(ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).E i f - (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).nu ⟨A, C₁, C⟩ i σ (fun cf => (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).mean i (fun z => f z * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).Γs i 0 cf z.1) ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).J cf))‖ ≤
    (K₁ + K₂ + n * |Cs|) * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).X i ^ (-(A : ℝ)) * (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).nrm i 2 f
  rw [key, nrm_eq]
  refine le_trans (norm_sub_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_)
  exact le_trans (add_le_add (add_le_add norms_le_uniformBound hc1) hc2) (le_of_eq (by ring))
end ArtinGaloisProofs.a12_fin5z
