import Gln.ArtinConjecture.GaloisFields.Topology.RelativeChains.LoewnerBalls
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix Topology
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.v6_sc
open ArtinGalois.Z ArtinGaloisProofs.RelativeWhitneyForms
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem part2 {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 3) {d : ℕ} (σ : Fin d → X.Z) (z : X.Z)
    (hσ : ArtinGalois.LoewnerFineOrderedFan.Fine X ε σ) (hz : z.1 ∈ X.cone) (hc : ArtinGalois.SmallRelativeCycleSubdivision.InC X σ z) (i : Fin d) :
    ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 (σ i).1 := by
  obtain ⟨-, t, ht, hzt⟩ := hc
  have hT0 : 0 < ∑ k, t k := by
    rcases (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht j).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : ∀ j, t j = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ht j)).1 h.symm j (Finset.mem_univ j)
      rw [hzt] at hz
      simp only [h0, zero_smul, Finset.sum_const_zero] at hz
      exact zero_not_cone X hz
  have hTne := hT0.ne'
  have hw : ∑ j, (t j / (∑ k, t k)) • (σ j).1 ∈ {y | ArtinGalois.LoewnerFineOrderedFan.Near X ε (σ i).1 y} :=
    (ArtinGaloisProofs.FineTriangulationFan.near_convex X ε (σ i).1).sum_mem (fun j _ => div_nonneg (ht j) hT0.le)
      (by rw [← Finset.sum_div, div_self hTne]) (fun j _ => hσ.2.2 i j)
  have e : z.1 = (∑ k, t k) • ∑ j, (t j / (∑ k, t k)) • (σ j).1 := by
    rw [hzt, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, show (∑ k, t k) * (t j / ∑ k, t k) = t j by field_simp]
  have hn : ArtinGalois.LoewnerFineOrderedFan.Near X ε (σ i).1 z.1 := by
    rw [e]; exact near_smul_right X hT0 hw
  have l1 : 1 - 3 * ε ≤ (1 + ε)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith
  have l2 : (1 - ε)⁻¹ ≤ 1 + 3 * ε := by
    rw [← one_div, div_le_iff₀ (by linarith)]; nlinarith
  exact nr_mono X l1 l2 hz (nr_flip X h0 (by linarith) hn)

theorem part3 {ε c c'' : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 27) (hcc : (1 + 27 * ε) * c ≤ c'') {d : ℕ}
    (ρ : Fin d → X.Z) (z : X.Z) (y : X.H) (v : Fin N → K) (hz : z.1 ∈ X.cone) (hy : y ∈ X.cone)
    (hzy : ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 y) (hv : v ≠ 0) (hl : Setup.InLat z.2.out v)
    (hlen : X.scaleFreeLength (y, z.2) v < c)
    (hρ : ∀ i, (ρ i).1 ∈ X.cone ∧ (ρ i).2 = z.2 ∧ ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 (ρ i).1) :
    X.Bdc c'' (Finset.univ.image ρ) ∧ ArtinGalois.FactorFourRemainder.Small4 X ρ ∧ ∀ i, X.Short c'' (ρ i) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 + 3 * ε) / (1 - 3 * ε) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by linarith)
  have hrr : r * r ≤ 1 + 27 * ε := by
    rw [hr, div_mul_div_comm, div_le_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg h0.le (show 0 ≤ 15 - 162 * ε + 243 * ε ^ 2 by nlinarith [sq_nonneg ε])]
  have up : ∀ (w : X.H) (u : Fin N → K), ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 w →
      X.scaleFreeLength (w, z.2) u ≤ r * X.scaleFreeLength z u := fun w u hw => by
    have := scaleFreeLength_nr X (by linarith) (by linarith) hz (nr_of_near X hw) z.2 u
    rw [← hr] at this
    exact this
  have down : ∀ (w : X.H) (u : Fin N → K), w ∈ X.cone → ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 w →
      X.scaleFreeLength z u ≤ r * X.scaleFreeLength (w, z.2) u := fun w u hw hn => by
    have := scaleFreeLength_nr X (inv_pos.2 (by linarith)) (inv_pos.2 (by linarith)) hw
      (nr_flip X (by linarith) (by linarith) hn) z.2 u
    rw [inv_div_inv, ← hr] at this
    exact this
  have hull : ∀ y' ∈ convexHull ℝ (((Finset.univ.image ρ).image Prod.fst : Finset X.H) : Set X.H),
      X.scaleFreeLength (y', z.2) v < c'' := by
    intro y' hy'
    have hn : ArtinGalois.LoewnerFineOrderedFan.Near X (3 * ε) z.1 y' := by
      refine convexHull_min ?_ (ArtinGaloisProofs.FineTriangulationFan.near_convex X (3 * ε) z.1) hy'
      intro w hw
      rw [Finset.mem_coe, Finset.mem_image] at hw
      obtain ⟨p, hp, rfl⟩ := hw
      rw [Finset.mem_image] at hp
      obtain ⟨i, -, rfl⟩ := hp
      exact (hρ i).2.2
    have hn0 := ArtinGaloisProofs.FineTriangulationFan.scaleFreeLength_nonneg X (z := (y, z.2)) hy v
    have a1 := up y' v hn
    have a2 := down y v hy hzy
    have a3 : r * X.scaleFreeLength z v ≤ r * (r * X.scaleFreeLength (y, z.2) v) := mul_le_mul_of_nonneg_left a2 hr0
    nlinarith [mul_le_mul_of_nonneg_right hrr hn0,
      mul_lt_mul_of_pos_left hlen (by linarith : (0 : ℝ) < 1 + 27 * ε)]
  have eρ : ∀ i, ρ i = ((ρ i).1, z.2) := fun i => Prod.ext rfl (hρ i).2.1
  refine ⟨⟨z.2.out, fun w hw => ?_, v, hv, hl, fun y' hy' => ?_⟩, fun i j u => ?_, fun i => ⟨v, hv, ?_, ?_⟩⟩
  · rw [Finset.mem_image] at hw
    obtain ⟨i, -, rfl⟩ := hw
    rw [QuotientGroup.out_eq']
    exact (hρ i).2.1
  · rw [QuotientGroup.out_eq']
    exact hull y' hy'
  · have b1 := up (ρ i).1 u (hρ i).2.2
    have b2 := down (ρ j).1 u (hρ j).1 (hρ j).2.2
    have b0 := ArtinGaloisProofs.FineTriangulationFan.scaleFreeLength_nonneg X (z := ((ρ j).1, z.2)) (hρ j).1 u
    rw [eρ i, eρ j]
    have b3 : r * X.scaleFreeLength z u ≤ r * (r * X.scaleFreeLength ((ρ j).1, z.2) u) := mul_le_mul_of_nonneg_left b2 hr0
    nlinarith [mul_le_mul_of_nonneg_right hrr b0]
  · rw [(hρ i).2.1]; exact hl
  · rw [eρ i]
    refine hull _ (subset_convexHull ℝ _ ?_)
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

theorem part4 {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) {d : ℕ} (σ : Fin d → X.Z) (hσ : ArtinGalois.LoewnerFineOrderedFan.Fine X ε σ) :
    ArtinGalois.FactorFourRemainder.Small4 X σ := fun i j v => by
  have h := scaleFreeLength_nr X (by linarith) (by linarith) (hσ.1 j) (nr_of_near X (hσ.2.2 j i)) (σ j).2 v
  have e : σ i = ((σ i).1, (σ j).2) := Prod.ext rfl (hσ.2.1 i j)
  have h0' := ArtinGaloisProofs.FineTriangulationFan.scaleFreeLength_nonneg X (z := σ j) (hσ.1 j) v
  have hq : (1 + ε) / (1 - ε) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [e]
  calc X.scaleFreeLength ((σ i).1, (σ j).2) v ≤ (1 + ε) / (1 - ε) * X.scaleFreeLength ((σ j).1, (σ j).2) v := h
    _ ≤ 4 * X.scaleFreeLength (σ j) v := mul_le_mul_of_nonneg_right hq h0'

theorem part5 (hS : X.Std) {c : ℝ} {d d' : ℕ} (τ : Fin d → X.Z) (ρ : Fin d' → X.Z) (hd : 0 < d)
    (hτ : ArtinGalois.SmallRelativeCycleSubdivision.Ok X τ) (hsm : ArtinGalois.SmallTriangulationOrientation.Small X τ) (hb : X.Bdc c (Finset.univ.image τ))
    (hH : ArtinGalois.SmallRelativeCycleSubdivision.VerticesInHull X τ ρ) :
    X.Bdc c (Finset.univ.image ρ) ∧ ArtinGalois.FactorFourRemainder.Small4 X ρ ∧ ∀ i, X.Short c (ρ i) := by
  obtain ⟨a, ha, v, hv, hl, hy⟩ := hb
  have hτa : ∀ j, (τ j).2 = QuotientGroup.mk a := fun j =>
    ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hρa : ∀ i, (ρ i).2 = QuotientGroup.mk a := fun i => ((hH i).1 ⟨0, hd⟩).trans (hτa _)
  have eH : (((Finset.univ.image τ).image Prod.fst : Finset X.H) : Set X.H) = Set.range fun j => (τ j).1 := by
    ext w; simp
  have hsub : convexHull ℝ (((Finset.univ.image ρ).image Prod.fst : Finset X.H) : Set X.H) ⊆
      convexHull ℝ (((Finset.univ.image τ).image Prod.fst : Finset X.H) : Set X.H) := by
    rw [eH]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro w hw
    rw [Finset.mem_coe, Finset.mem_image] at hw
    obtain ⟨p, hp, rfl⟩ := hw
    rw [Finset.mem_image] at hp
    obtain ⟨i, -, rfl⟩ := hp
    exact (hH i).2
  have eρ : ∀ i, ρ i = ((ρ i).1, QuotientGroup.mk a) := fun i => Prod.ext rfl (hρa i)
  have hl' : Setup.InLat (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out v := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U a
    rw [hu]; exact ArtinGaloisProofs.z4trunc.inLat_mul hS u.2 hl
  refine ⟨⟨a, fun w hw => ?_, v, hv, hl, fun y hy' => hy y (hsub hy')⟩, fun i j u => ?_,
    fun i => ⟨v, hv, ?_, ?_⟩⟩
  · rw [Finset.mem_image] at hw
    obtain ⟨i, -, rfl⟩ := hw
    exact hρa i
  · rw [eρ i, eρ j]
    exact ArtinGaloisProofs.SubdivisionArgument.hullSmall4_holds K N X d τ (QuotientGroup.mk a) hτ.1 hτa hsm _ (hH i).2 _ (hH j).2 u
  · rw [hρa i]; exact hl'
  · rw [eρ i]
    exact hy _ (by rw [eH]; exact (hH i).2)

end ArtinGaloisProofs.v6_sc
