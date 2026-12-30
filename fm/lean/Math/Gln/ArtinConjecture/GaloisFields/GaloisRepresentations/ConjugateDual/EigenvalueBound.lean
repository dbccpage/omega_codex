import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.ParameterBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergConvexity.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)
open Matrix

section
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem family_parameter_weight_bound (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) {φ : ArtinGalois.Par.Fam k} (hφ : ArtinGalois.Par.OfForm r f φ) (w : RamanujanSelberg.Pl k)
    {Φ : (lf w).W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) : ArtinGaloisProofs.a12_ht.Gd Φ (1 / 2 - 1 / ((f.n : ℝ) ^ 2 + 1)) (φ.fin w) := by
  obtain ⟨kk, d, Vs, t, h1, h2⟩ := (hT.ms a ε r hr k f φ hf hφ).1 w
  exact ArtinGaloisProofs.a12_ht.weightBound_sum₂ h2 hΦ (fun i => ArtinGaloisProofs.a12_ht.weightBound_zero_of_ess (h1 i).1 hΦ) fun i => (h1 i).2

theorem roots_bound (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hnp : ArtinGalois.BaseChangeIntermediate.NearPar) (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ)
    (w : RamanujanSelberg.Pl k) : Multiset.card (ArtinGalois.PW.roots f w) ≤ f.n ∧
      ∀ α ∈ ArtinGalois.PW.roots f w, ‖α‖ ≤ ((lf w).q : ℝ) ^ (1 / 2 - 1 / ((f.n : ℝ) ^ 2 + 1)) := by
  obtain ⟨a, ε, r, hr⟩ := hT.llc.2.2.1
  unfold ArtinGalois.PW.roots
  split_ifs with h h'
  · have hs := h.choose_spec
    obtain ⟨φ0, θ, hθ, -⟩ := (hT.comp a ε r hr k (ArtinGalois.Par.single f) fun _ => hf).1
    have hφ : ArtinGalois.Par.OfForm r f (θ ⟨0, Nat.one_pos⟩) := hθ ⟨0, Nat.one_pos⟩
    generalize θ ⟨0, Nat.one_pos⟩ = φ at hφ
    obtain ⟨Φs, hΦs⟩ := ArtinGaloisProofs.a12_ht.exists_frobs (F := k) hT
    obtain ⟨hU, hroots⟩ := (hnp a ε r hr k f φ hφ).2.1 w _ hs
    refine ⟨le_of_eq hs.1, fun α hα => ?_⟩
    rw [← hroots (Φs w) (hΦs w)] at hα
    obtain ⟨y, hy, he⟩ := eig_of_root' _ hα
    exact ArtinGaloisProofs.a12_ht.norm_frobenius_eigenvalue_ker_monodromy_le (family_parameter_weight_bound hT hr f hf hφ w (hΦs w)) hy (by rw [hU.1, Matrix.zero_mulVec]) he
  · refine ⟨card_root _ _, fun α hα => ?_⟩
    obtain ⟨y, hyS, hy, he⟩ := eig_of_root _ _ hα
    have hN : h'.choose.N *ᵥ y = 0 := (Submodule.mem_inf.1 hyS).2
    obtain ⟨a', ε', r', hr', hP⟩ := h'.choose_spec.choose_spec.2.1
    exact par_bound hT hr' f hf w _ hP h'.choose_spec.choose_spec.1 hy hN he
  · simp

theorem placeNorm_eq_q_pow_deg (p : (ArtinGalois.PW.places k).P) :
    ((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) = ((lf (ArtinGalois.PW.wOf p)).q : ℝ) ^ (ArtinGalois.AW.Places.deg p) := by
  have e : (lf (ArtinGalois.PW.wOf p)).q = (ArtinGalois.PW.places k).q (ArtinGalois.AW.Places.pl p) := by
    show Ideal.absNorm (ArtinGalois.PW.wOf p).asIdeal = Ideal.absNorm (ArtinGalois.AW.Places.pl p).1.asIdeal
    unfold ArtinGalois.PW.wOf
    split_ifs
    · exact ArtinGaloisProofs.g1true.absNorm_conjOf _
    · rfl
  rw [e]
  unfold ArtinGalois.AW.Places.nm
  push_cast
  rfl

theorem eigenvalue_bound_holds : ArtinGalois.AutomorphicHeckeAnalysis.LocalEigenvalueBound := by
  intro hT hnp k _ _ f hN p
  have hf := hN.1
  obtain ⟨hc, hb⟩ := roots_bound hT hnp f hf (ArtinGalois.PW.wOf p)
  set w := ArtinGalois.PW.wOf p
  set m := ArtinGalois.AW.Places.deg p with hm
  set Q : ℝ := ((lf w).q : ℝ) with hQ
  set c : ℝ := 1 / ((f.n : ℝ) ^ 2 + 1) with hc'
  have hQ1 : 1 ≤ Q := by
    have : 0 < (lf w).q := Nat.pos_of_ne_zero (by
      show Ideal.absNorm w.asIdeal ≠ 0
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot)
    exact Nat.one_le_cast.2 this
  have hQ0 : 0 < Q := lt_of_lt_of_le one_pos hQ1
  have hm1 : 1 ≤ m := p.1.2.2.2
  have hQm : 0 < Q ^ m := pow_pos hQ0 m
  rw [placeNorm_eq_q_pow_deg p]
  have hS : ‖((ArtinGalois.PW.roots f w).map (· ^ m)).sum‖ ≤ f.n * (Q ^ m) ^ (1 / 2 - c) := by
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    have hle : ∀ x ∈ (ArtinGalois.PW.roots f w).map (norm ∘ fun z : ℂ => z ^ m), x ≤ (Q ^ m) ^ (1 / 2 - c) := by
      intro x hx
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hx
      simp only [Function.comp, norm_pow]
      rw [← Real.rpow_pow_comm hQ0.le]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb α hα) m
    refine (Multiset.sum_le_card_nsmul _ _ hle).trans ?_
    rw [Multiset.card_map, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have hsq : (Q ^ m) ^ (1 / 2 : ℝ) ≤ Real.sqrt (m * Q ^ m) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_sqrt
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    nlinarith
  have hpos : 0 < (Q ^ m) ^ (1 / 2 : ℝ) := by positivity
  unfold ArtinGalois.PW.normalizedPowerSumDatum
  rw [norm_div]
  have hden : ‖((Real.sqrt (m * Q ^ m) : ℝ) : ℂ)‖ = Real.sqrt (m * Q ^ m) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have e1 : (ArtinGalois.AW.Places.deg p * (Ideal.absNorm (ArtinGalois.PW.wOf p).asIdeal : ℝ) ^ ArtinGalois.AW.Places.deg p) = m * Q ^ m := rfl
  rw [e1, hden]
  rw [div_le_iff₀ (lt_of_lt_of_le hpos hsq)]
  calc ‖((ArtinGalois.PW.roots f w).map (· ^ m)).sum‖ ≤ f.n * (Q ^ m) ^ (1 / 2 - c) := hS
    _ = f.n * (Q ^ m) ^ (-c) * (Q ^ m) ^ (1 / 2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hQm]; ring_nf
    _ ≤ f.n * (Q ^ m) ^ (-c) * Real.sqrt (m * Q ^ m) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

end
end ArtinGaloisProofs.a12_b41
