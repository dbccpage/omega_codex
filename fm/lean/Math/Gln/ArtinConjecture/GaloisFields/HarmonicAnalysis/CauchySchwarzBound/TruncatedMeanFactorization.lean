import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CauchySchwarzBound.LocalFactorConvergence
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open MeasureTheory Complex Filter ProbabilityTheory
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.hCS
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base} (W : TowerWithFamilies B)

theorem int_indep (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (S T : Finset B.V) (hST : Disjoint S T)
    (Φ : (∀ v : S, grp W.n (B.split v.1)) → ℂ) (Ψ : (∀ v : T, grp W.n (B.split v.1)) → ℂ)
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) :
    ∫ g, Φ (fun v => g v.1) * Ψ (fun v => g v.1) ∂W.μK =
      (∫ g, Φ (fun v => g v.1) ∂W.μK) * ∫ g, Ψ (fun v => g v.1) ∂W.μK := by
  haveI := hp
  have hind := (iIndepFun_infinitePi (P := W.hμ) (X := fun v => (id : grp W.n (B.split v) → _))
    (fun v => measurable_id)).indepFun_finset S T hST (fun v => measurable_pi_apply v)
  have h2 := hind.comp hΦ hΨ
  unfold TowerWithFamilies.μK
  exact h2.integral_fun_mul_eq_mul_integral
    (hΦ.comp (Finset.measurable_restrict S)).aestronglyMeasurable
    (hΨ.comp (Finset.measurable_restrict T)).aestronglyMeasurable

theorem int_prod (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (T : Finset B.V) (φ : ∀ v, grp W.n (B.split v) → ℂ)
    (hφ : ∀ v, Measurable (φ v)) :
    ∫ g, ∏ v : T, φ v.1 (g v.1) ∂W.μK = ∏ v ∈ T, ∫ h, φ v h ∂W.hμ v := by
  haveI : ∀ v : T, IsProbabilityMeasure (W.hμ v.1) := fun v => hp v.1
  rw [integral_restrict_eq_integral_pi W hp T (fun y => ∏ v : T, φ v.1 (y v))
    (Finset.measurable_prod _ fun v _ => (hφ v.1).comp (measurable_pi_apply v)),
    integral_fintype_prod_eq_prod (f := fun v : T => φ v.1), Finset.prod_coe_sort T (fun v => ∫ h, φ v h ∂W.hμ v)]

theorem localGroupFactor_zero (i : W.Fam) (v : B.V) (b : B.P → ℂ) (hb : ∀ p, pl p = v → b p = 0) (h : grp W.n (B.split v)) :
    LocalGroupFactor W i v b h = 1 := by
  have e : loc v b = 0 := by
    funext p; unfold loc; split_ifs with hp
    · exact hb p hp
    · rfl
  unfold LocalGroupFactor; rw [e]; simp [TowerWithFamilies.NormalizedExponentialFunction, pr]


def u (i : W.Fam) (Vs₀ : Finset B.V) (b : B.P → ℂ) (v : B.V) : ℂ :=
  if v ∈ Vs₀ then 0 else (∫ h, LocalGroupFactor W i v b h ∂W.hμ v) - 1

theorem meanTr_fact (hA : B.toPlaces.HasBoundedNormMultiplicity) (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (i : W.Fam) (a : B.P → ℂ)
    (Vs₀ : Finset B.V) (F₀ : (∀ v : Vs₀, grp W.n (B.split v.1)) → ℂ) (hF₀ : BoundedMeasurable F₀) (t : ℕ) :
    W.meanTr i (fun g => F₀ (fun v => g v.1)) t a =
      (∫ y, F₀ y * ∏ v : Vs₀, LocalGroupFactor W i v.1 (part 0 (t : ℝ) a) (y v) ∂Measure.pi (fun v : Vs₀ => W.hμ v.1)) *
      ∏' v, (1 + u W i Vs₀ (part 0 (t : ℝ) a) v) := by
  set b := part 0 (t : ℝ) a with hbdef
  set Ps := (finite_setOf_nm_le₂ hA t).toFinset with hPsdef
  have hb : ∀ p ∉ Ps, b p = 0 := part_zero hA _ a
  set Vt := Vs₀ ∪ (finV hA t).toFinset with hVt
  have hPs : ∀ p ∈ Ps, pl p ∈ Vt := by
    intro p hp'
    simp only [hPsdef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp'
    refine Finset.mem_union_right _ ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact le_trans (by exact_mod_cast residueCard_le_primeNorm p) hp'
  set T := Vt \ Vs₀ with hT
  have hsub : Vs₀ ⊆ Vt := Finset.subset_union_left
  have hVv : ∀ v, BoundedMeasurable (LocalGroupFactor W i v b) := fun v => BM_localGroupFactor W i v b Ps hb
  have hΦ : Measurable fun y : (∀ v : Vs₀, grp W.n (B.split v.1)) => F₀ y * ∏ v : Vs₀, LocalGroupFactor W i v.1 b (y v) :=
    hF₀.1.mul (Finset.measurable_prod _ fun v _ => (hVv v.1).1.comp (measurable_pi_apply v))
  have hΨ : Measurable fun y : (∀ v : T, grp W.n (B.split v.1)) => ∏ v : T, LocalGroupFactor W i v.1 b (y v) :=
    Finset.measurable_prod _ fun v _ => (hVv v.1).1.comp (measurable_pi_apply v)
  have e1 : ∀ g : W.K, F₀ (fun v => g v.1) * W.NormalizedExponentialFunction i b g =
      (F₀ (fun v => g v.1) * ∏ v : Vs₀, LocalGroupFactor W i v.1 b (g v.1)) * ∏ v : T, LocalGroupFactor W i v.1 b (g v.1) := by
    intro g
    rw [Vf_eq_prod_localGroupFactor W i b Vt Ps hb hPs g, ← Finset.prod_sdiff hsub, Finset.prod_coe_sort Vs₀ (fun v => LocalGroupFactor W i v b (g v)),
      Finset.prod_coe_sort T (fun v => LocalGroupFactor W i v b (g v))]
    ring
  unfold TowerWithFamilies.meanTr
  simp_rw [← hbdef, e1]
  rw [int_indep W hp Vs₀ T Finset.disjoint_sdiff _ _ hΦ hΨ, integral_restrict_eq_integral_pi W hp Vs₀ _ hΦ,
    int_prod W hp T (fun v => LocalGroupFactor W i v b) (fun v => (hVv v).1)]
  congr 1
  rw [tprod_eq_prod (s := T)]
  · refine Finset.prod_congr rfl fun v hv => ?_
    have hv0 : v ∉ Vs₀ := (Finset.mem_sdiff.mp hv).2
    simp [u, hv0]
  · intro v hv
    unfold u
    by_cases hv0 : v ∈ Vs₀
    · rw [if_pos hv0, add_zero]
    · rw [if_neg hv0]
      have hvt : v ∉ Vt := fun h => hv (Finset.mem_sdiff.mpr ⟨h, hv0⟩)
      have hq : (t : ℝ) < B.q v := by
        by_contra hc; push Not at hc
        exact hvt (Finset.mem_union_right _ (by simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact hc))
      have hz : ∀ p, pl p = v → b p = 0 := by
        intro p hpv
        simp only [hbdef, part]
        rw [if_neg]
        rintro ⟨-, h2⟩
        have : (B.q v : ℝ) ≤ nm p := by rw [← hpv]; exact_mod_cast residueCard_le_primeNorm p
        linarith
      simp_rw [localGroupFactor_zero W i v b hz]
      simp
end ArtinGaloisProofs.hCS
