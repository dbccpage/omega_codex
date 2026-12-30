import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralHeckeAction.FunctionalCalculus
set_option autoImplicit false
open NumberField MeasureTheory Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.FamilyHeckeAction
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.HeckeSpectralMeasurePair ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.FibreFamily

theorem Lv_congr_ae {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {f g : Y → ℂ} (h : f =ᵐ[ν] g) :
    SquareIntegrableClass ν f = SquareIntegrableClass ν g := by
  unfold SquareIntegrableClass
  by_cases hf : MemLp f 2 ν
  · have hg : MemLp g 2 ν := hf.ae_eq h
    rw [dif_pos hf, dif_pos hg]
    exact (MemLp.toLp_eq_toLp_iff hf hg).2 h
  · have hg : ¬ MemLp g 2 ν := fun hg => hf (hg.ae_eq h.symm)
    rw [dif_neg hf, dif_neg hg]

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem boundedMeasurable_truncate_mul {Y : Type} [MeasurableSpace Y] {φ : Dat k × ℂ → ℂ} (hφ : IsBoundedMeasurable₃ φ) (c : ℝ) :
    IsBoundedMeasurable₃ (fun y : Dat k × ℂ => (if ‖y.2‖ ≤ c then y.2 else 0) * φ y) := by
  obtain ⟨B, hB⟩ := hφ.2
  refine ⟨?_, ⟨max c 0 * B, fun y => ?_⟩⟩
  · refine Measurable.mul ?_ hφ.1
    exact Measurable.ite (measurableSet_le measurable_snd.norm measurable_const) measurable_snd measurable_const
  · rw [norm_mul]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y)
    refine mul_le_mul ?_ (hB y) (norm_nonneg _) (le_max_right _ _)
    split_ifs with h
    · exact h.trans (le_max_left _ _)
    · simp

theorem boundedMeasurable_mul₃ {φ ψ : Dat k × ℂ → ℂ} (hφ : IsBoundedMeasurable₃ φ) (hψ : IsBoundedMeasurable₃ ψ) : IsBoundedMeasurable₃ (fun y => φ y * ψ y) := by
  obtain ⟨B, hB⟩ := hφ.2
  obtain ⟨B', hB'⟩ := hψ.2
  refine ⟨hφ.1.mul hψ.1, B * B', fun y => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hB y) (hB' y) (norm_nonneg _) ((norm_nonneg _).trans (hB y))

theorem boundedMeasurable_comp_fst {G : Dat k → ℂ} (hG : IsBoundedMeasurable₃ G) : IsBoundedMeasurable₃ (fun y : Dat k × ℂ => G y.1) :=
  ⟨hG.1.comp measurable_fst, hG.2.elim fun B hB => ⟨B, fun y => hB y.1⟩⟩

variable [IsCMField k]

theorem T_comm [IsTotallyComplex k] {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)} {Φ : (Dat k → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z}
    {T : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z} {u : FundamentalDomainL2 Z} {ν : Measure (Dat k × ℂ)} {U : Lp ℂ 2 ν →L[ℂ] FundamentalDomainL2 Z}
    (hrep : IsJointSpectralRepresentation Z Sg Φ T u ν U) {G : Dat k → ℂ} (hG : IsBoundedMeasurable₃ G) {φ : Dat k × ℂ → ℂ} (hφ : IsBoundedMeasurable₃ φ) :
    T (Φ G (U (SquareIntegrableClass ν φ))) = Φ G (T (U (SquareIntegrableClass ν φ))) := by
  have hGφ : IsBoundedMeasurable₃ (fun y : Dat k × ℂ => G y.1 * φ y) := boundedMeasurable_mul₃ (boundedMeasurable_comp_fst hG) hφ
  have htr := boundedMeasurable_truncate_mul (Y := Unit) hφ ‖T‖
  have e1 : SquareIntegrableClass ν (fun y => y.2 * φ y) = SquareIntegrableClass ν (fun y => (if ‖y.2‖ ≤ ‖T‖ then y.2 else 0) * φ y) := by
    refine Lv_congr_ae ?_
    filter_upwards [hrep.2.2.2.1] with y hy
    rw [if_pos hy.2]
  have e2 : SquareIntegrableClass ν (fun y => y.2 * (G y.1 * φ y)) =
      SquareIntegrableClass ν (fun y => G y.1 * ((if ‖y.2‖ ≤ ‖T‖ then y.2 else 0) * φ y)) := by
    refine Lv_congr_ae ?_
    filter_upwards [hrep.2.2.2.1] with y hy
    rw [if_pos hy.2]; ring
  rw [← hrep.2.2.2.2.1 G φ hG hφ, ← hrep.2.2.2.2.2.1 _ hGφ, ← hrep.2.2.2.2.2.1 _ hφ, e1, e2,
    hrep.2.2.2.2.1 G _ hG htr]

theorem hecke_ae_eq_truncatedHeckeEigenvalue_calculus (hSp2 : BilinearSpectralMeasure) (hU : Unimod) (Z : Fix k r) (hr : 0 < r) {Sg : Finset (RamanujanSelberg.Pl k)} {n : ℕ}
    {m : Fin n → Dat k → ℂ} {β : Fin n → RamanujanSelberg.G k r → ℂ}
    {Φ : (Dat k → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z} {Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z} (hC : IsCalc Z Sg Φ Rop)
    (hW : ∀ G, IsBoundedMeasurable₃ G → ∀ f ∈ SphericalClosedSpan Z Sg, Φ G f ∈ SphericalClosedSpan Z Sg) {ev : RamanujanSelberg.G k r → (FundamentalDomainL2 Z →L[ℂ] ℂ)}
    (hev : IsEvaluationFamily Z Sg (KdT Z Φ Rop m β) ev) {u : FundamentalDomainL2 Z} {ν : Measure (Dat k × ℂ)} {U : Lp ℂ 2 ν →L[ℂ] FundamentalDomainL2 Z}
    (hrep : IsJointSpectralRepresentation Z Sg Φ (KdT Z Φ Rop m β) u ν U) {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg)
    (y : GL (Fin r) (v.adicCompletion k)) {R : ℝ} (hR : RamanujanSelberg.q v ^ (r : ℝ) ≤ R) {φ : Dat k × ℂ → ℂ} (hφ : IsBoundedMeasurable₃ φ) :
    ∀ᵐ g ∂Z.μ, RamanujanSelberg.hecke v y (fun g => ev g (U (SquareIntegrableClass ν φ))) g = ev g (Φ (TruncatedHeckeEigenvalue v y R) (U (SquareIntegrableClass ν φ))) := by
  haveI := (hU k r Z).1
  have hR0 : 0 < R := lt_of_lt_of_le (Real.rpow_pos_of_pos (one_pos.trans (q_gt v)) _) hR
  have hG := boundedMeasurable_truncatedHeckeEigenvalue v y hR0
  set T := KdT Z Φ Rop m β
  set f := U (SquareIntegrableClass ν φ)
  have hf : f ∈ SphericalClosedSpan Z Sg := hrep.2.2.1 _
  obtain ⟨hL, hLe⟩ := hev.2.2 f hf
  obtain ⟨hL', hLe'⟩ := hev.2.2 _ (hW _ hG f hf)
  have hh := sphericalL2_hecke Z hv y hL
  have key : hL'.2.2.2.toLp (fun g => ev g (Φ (TruncatedHeckeEigenvalue v y R) f)) = hh.2.2.2.toLp (RamanujanSelberg.hecke v y fun g => ev g f) := by
    rw [hLe', T_comm hrep hG hφ, ← hLe, hecke_functionalCalculus hSp2 hU Z hr hC hW hv y hR hL]
  have hae := (MemLp.toLp_eq_toLp_iff _ _).1 key
  set t := {g | RamanujanSelberg.hecke v y (fun g => ev g f) g ≠ ev g (Φ (TruncatedHeckeEigenvalue v y R) f)}
  have ht_open : IsOpen t := isOpen_ne_fun hh.1 hL'.1
  have hts : Z.μ (t ∩ Z.D) = 0 := by
    rw [← Measure.restrict_apply ht_open.measurableSet]
    have hae' := ae_iff.1 hae
    refine measure_mono_null (fun g hg => ?_) hae'
    exact fun e => hg e.symm
  have := Z.h
  have : SMulInvariantMeasure (RationalGeneralLinear k r) (RamanujanSelberg.G k r) Z.μ := ⟨fun c s hs => measure_preimage_mul Z.μ (c : RamanujanSelberg.G k r) s⟩
  have hinv : ∀ a : RationalGeneralLinear k r, a • t = t := by
    intro a
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    simp only [t, Set.mem_setOf_eq, Subgroup.smul_def, smul_eq_mul]
    have e := hL'.2.1 a⁻¹ x
    simp only at e
    rw [hh.2.1, e]
  have h0 := Z.fd.measure_zero_of_invariant t hinv hts
  rw [ae_iff]
  refine measure_mono_null (fun g hg => ?_) h0
  exact hg

end ArtinGaloisProofs.FamilyHeckeAction
