import Gln.ArtinConjecture.GaloisFields.MeasureTheory.EulerProductMean.SmallDataFactorization
set_option autoImplicit false
open MeasureTheory Complex Filter Topology ProbabilityTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l6
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AutomorphicHeckeAnalysis.L6

lemma fact_gen {B : Base} (W : TowerWithFamilies B) [∀ v, IsProbabilityMeasure (W.hμ v)] (hq2 : ∀ v, 2 ≤ B.q v)
    (hfinP : ∀ Y : ℝ, {p : B.P | (nm p : ℝ) ≤ Y}.Finite) (i : W.Fam) (l : ℝ) (f : W.K → ℂ)
    (hf : f ∈ W.LenK i l) (Kf : ℝ) (hfb : ∀ g, ‖f g‖ ≤ Kf) (a : B.P → ℂ) (κ M : ℝ) (hκ : 0 < κ)
    (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-κ))
    (hU1 : TendstoUniformlyOn (fun t b => W.meanTr i 1 t b) (W.placewiseMean i 1) atTop
      {b | ∀ p, ‖b p‖ ≤ M * (nm p : ℝ) ^ (-κ)})
    (hUf : TendstoUniformlyOn (fun t b => W.meanTr i f t b) (W.placewiseMean i f) atTop
      {b | ∀ p, ‖b p‖ ≤ M * (nm p : ℝ) ^ (-κ)}) :
    Multipliable (fun v : Big B l => LocalFactorMean W i v.1 a) ∧
      W.placewiseMean i f a = TruncatedProductMean W i l f a * ∏' v : Big B l, LocalFactorMean W i v.1 a := by
  have hq1 : ∀ p : B.P, 1 ≤ nm p := fun p => by have := hq2 (pl p); have := residueCard_le_norm p; omega
  have hM : ∀ p, ‖a p‖ ≤ |M| := fun p => by
    have h1 : (nm p : ℝ) ^ (-κ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq1 p) (by linarith)
    have h0 : 0 ≤ (nm p : ℝ) ^ (-κ) := by positivity
    calc ‖a p‖ ≤ M * (nm p : ℝ) ^ (-κ) := ha p
      _ ≤ |M| * (nm p : ℝ) ^ (-κ) := mul_le_mul_of_nonneg_right (le_abs_self M) h0
      _ ≤ |M| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg M)
      _ = |M| := mul_one _
  have hA : ∀ v, Summable fun p => ‖rs {v} a p‖ := fun v => by
    refine ((summable_nm_rpow_above_place hq2 κ hκ v).mul_left |M|).of_nonneg_of_le (fun p => norm_nonneg _) fun p => ?_
    unfold rs
    by_cases h : pl p = v
    · have hm : pl p ∈ ({v} : Set B.V) := h
      rw [if_pos hm, if_pos h]
      exact (ha p).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity))
    · have hm : pl p ∉ ({v} : Set B.V) := h
      rw [if_neg hm, if_neg h]; simp
  have hball : ∀ s : Set B.V, rs s a ∈ {b : B.P → ℂ | ∀ p, ‖b p‖ ≤ M * (nm p : ℝ) ^ (-κ)} :=
    fun s p => (norm_restrict_le s a p).trans (ha p)
  have hHP := hasProd_big W hq2 hfinP i a |M| hM hA l _ hball hU1
  refine ⟨hHP.multipliable, ?_⟩
  rw [hHP.tprod_eq]
  have hSc : ({v | (B.q v : ℝ) ≤ l} : Set B.V)ᶜ = {v | (l : ℝ) < B.q v} := by ext v; simp [not_le]
  have T1 := hUf.tendsto_at (show a ∈ {b : B.P → ℂ | ∀ p, ‖b p‖ ≤ M * (nm p : ℝ) ^ (-κ)} from ha)
  have T2 := fp_lim W hq2 hfinP i l f Kf hfb (measurable_of_mem_lengthFiltration W i l f hf) a |M| hM hA
  have T3 := hU1.tendsto_at (hball ({v | (B.q v : ℝ) ≤ l}ᶜ))
  have T4 : Tendsto (fun t : ℕ => W.meanTr i f t a) atTop
      (𝓝 (TruncatedProductMean W i l f a * W.placewiseMean i 1 (rs {v | (B.q v : ℝ) ≤ l}ᶜ a))) :=
    (T2.mul T3).congr fun t => (split_tr W hq1 hfinP i l f hf a t).symm
  rw [← hSc]
  exact tendsto_nhds_unique T1 T4
end ArtinGaloisProofs.a12_l6

open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L6 in
theorem ArtinGalois.AutomorphicHeckeAnalysis.L6.xFact_holds : ArtinGalois.AutomorphicHeckeAnalysis.L6.MeanFactorizationInput := by
  unfold MeanFactorizationInput MeanFactorsOverPlaces
  intro hW1 hW2 hP hA k _ _ k' L K _ _ hS T gc hbk c
  obtain ⟨N₀, hN₀⟩ := hA k k' L K hS T c
  refine ⟨N₀, fun Tw n hN hN0 M i l hl f hf a ha => ?_⟩
  obtain ⟨hprob, -, ⟨Ks, hKs⟩, -, h32⟩ := hN₀ Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ hbk hN hN0
  haveI : ∀ v, MeasureTheory.IsProbabilityMeasure ((W0 T Tw n gc).hμ v) := hprob
  obtain ⟨Km, hKm⟩ := h32 M
  obtain ⟨-, hU⟩ := hKm i
  have hq2 : ∀ v, 2 ≤ (base T).q v := (hP k).1
  have hfinP : ∀ Y : ℝ, {p : (base T).P | (nm p : ℝ) ≤ Y}.Finite := fun Y =>
    ((ArtinGalois.MeanValueTheory.mono_holds _ (hP k)).2.1 Y).1
  have h1mem : (1 : (W0 T Tw n gc).K → ℂ) ∈ (W0 T Tw n gc).LenK i 1 :=
    Submodule.subset_span ⟨0, by simp, by simp [len], by funext g; simp [mono]⟩
  have hϑ : 0 < c.ϑ / 2 := by unfold Consts.ϑ; positivity
  have ha' : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-(c.ϑ / 2)) := fun p => by rw [← neg_div]; exact ha p
  have hU1 := (hU 1 le_rfl 1 h1mem).1
  have hUf := (hU l hl f hf).1
  simp only [neg_div] at hU1 hUf
  exact ArtinGaloisProofs.a12_l6.fact_gen (W0 T Tw n gc) hq2 hfinP i l f hf _ (hKs i l hl f hf) a (c.ϑ / 2) M hϑ ha' hU1 hUf
