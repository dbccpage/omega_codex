import Gln.ArtinConjecture.GaloisFields.Topology.Subdivision.HullForms
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SubdivisionArgument
open ArtinGalois.Z Matrix
open scoped Classical ComplexOrder

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem gen_ineq (X : Setup K N) (σ : X.Φ) (x : Fin N → ℂ) {d : ℕ} (g : Fin d → X.H)
    (hg : ∀ i k, PointHermitianValue X σ x (g k) ≤ 2 * PointHermitianValue X σ x (g i)) {z z' : X.H} (hz : z ∈ convexHull ℝ (Set.range g))
    (hz' : z' ∈ convexHull ℝ (Set.range g)) : PointHermitianValue X σ x z ≤ 2 * PointHermitianValue X σ x z' := by
  have hL := isLinearMap_Fq X σ x
  have h2 : ∀ i, PointHermitianValue X σ x (g i) ≤ 2 * PointHermitianValue X σ x z' := by
    intro i
    have e : {w | PointHermitianValue X σ x (g i) ≤ 2 * PointHermitianValue X σ x w} = {w | PointHermitianValue X σ x (g i) / 2 ≤ PointHermitianValue X σ x w} := by
      ext w; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    have : convexHull ℝ (Set.range g) ⊆ {w | PointHermitianValue X σ x (g i) ≤ 2 * PointHermitianValue X σ x w} := by
      rw [e]
      refine convexHull_min ?_ (convex_halfSpace_ge hL _)
      rintro _ ⟨k, rfl⟩
      have := hg k i
      simp only [Set.mem_ofPred_eq]
      linarith
    exact this hz'
  have : convexHull ℝ (Set.range g) ⊆ {w | PointHermitianValue X σ x w ≤ 2 * PointHermitianValue X σ x z'} :=
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact h2 i) (convex_halfSpace_le hL _)
  exact this hz

theorem cone_hull (X : Setup K N) {d : ℕ} (h g : Fin d → X.H) (M : Fin d → ℝ) (hM : ∀ i, 0 < M i)
    (hh : ∀ i, h i = M i • g i) {y : X.H} (hy : y ∈ convexHull ℝ (Set.range h)) :
    ∃ r : ℝ, 0 < r ∧ ∃ z ∈ convexHull ℝ (Set.range g), y = r • z := by
  have hP : Convex ℝ {y : X.H | ∃ r : ℝ, 0 < r ∧ ∃ z ∈ convexHull ℝ (Set.range g), y = r • z} := by
    rintro _ ⟨r1, hr1, z1, hz1, rfl⟩ _ ⟨r2, hr2, z2, hz2, rfl⟩ a b ha hb hab
    have hμ : 0 < a * r1 + b * r2 := by
      rcases ha.eq_or_lt with h0 | h0
      · subst h0
        have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hr2
      · have := mul_pos h0 hr1
        nlinarith [mul_nonneg hb hr2.le]
    refine ⟨a * r1 + b * r2, hμ, (a * r1 / (a * r1 + b * r2)) • z1 + (b * r2 / (a * r1 + b * r2)) • z2,
      convex_convexHull ℝ _ hz1 hz2 (by positivity) (by positivity) (by field_simp), ?_⟩
    simp only [smul_add, smul_smul]
    congr 1 <;> congr 1 <;> field_simp
  exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact ⟨M i, hM i, g i, subset_convexHull ℝ _ ⟨i, rfl⟩, hh i⟩) hP hy

theorem hullSmall4_of (hSF : SmallForm) : HullSmall4 := by
  intro K _ _ N X d τ q hc hq hs y hy y' hy' v
  have hadet : 0 < Setup.adet q.out := ArtinGaloisProofs.z6quo.adelicDet_pos₃ q.out
  have hmpos : ∀ x ∈ X.cone, 0 < X.m (x, q) := fun x hx => by
    rw [ArtinGaloisProofs.FineMeshShortVectors.m_out]; exact mul_pos (ArtinGaloisProofs.FineMeshShortVectors.detProduct_pos_on_cone X hx) hadet
  have hM : ∀ i, 0 < X.m ((τ i).1, q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) := fun i =>
    Real.rpow_pos_of_pos (hmpos _ (hc i)) _
  have hnl : ∀ i v, X.scaleFreeLength (τ i) v = X.columnLength (τ i).1 v * X.m ((τ i).1, q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) := by
    intro i v
    have e : X.m (τ i) = X.m ((τ i).1, q) := by rw [ArtinGaloisProofs.FineMeshShortVectors.m_out, ← hq i]; rfl
    show X.columnLength (τ i).1 v * X.m (τ i) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) = _
    rw [e]
  set M : Fin d → ℝ := fun i => X.m ((τ i).1, q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) with hMdef
  set g : Fin d → X.H := fun i => (M i)⁻¹ • (τ i).1 with hgdef
  have hgc : ∀ i, g i ∈ X.cone := fun i => smul_cone X (hc i) (inv_pos.2 (hM i))
  have hgF : ∀ σ x i k, PointHermitianValue X σ x (g k) ≤ 2 * PointHermitianValue X σ x (g i) := by
    intro σ x i k
    have hsf := hSF K N X (τ i).1 (τ k).1 (M i) (2 * M k) (hc i) (hc k) (fun v => by
      have := hs i k v; rw [hnl, hnl] at this; linarith) σ
    have hf := inv_fwd _ _ ((hc i) σ) ((hc k) σ) (M i) (2 * M k) (hM i) (by linarith [hM k]) hsf x
    have hi : M i ≠ 0 := (hM i).ne'
    have hk : M k ≠ 0 := (hM k).ne'
    simp only [PointHermitianValue, hgdef, Pi.smul_apply, ArtinGaloisProofs.CapProductCycle.hermitianOfCoords_smul]
    rw [qsmul, qsmul]
    rw [show (M k)⁻¹ * (star x ⬝ᵥ hm ((τ k).1 σ) *ᵥ x).re =
        (M i * (star x ⬝ᵥ hm ((τ k).1 σ) *ᵥ x).re) / (M i * M k) by field_simp,
      show 2 * ((M i)⁻¹ * (star x ⬝ᵥ hm ((τ i).1 σ) *ᵥ x).re) =
        (2 * M k * (star x ⬝ᵥ hm ((τ i).1 σ) *ᵥ x).re) / (M i * M k) by field_simp]
    exact div_le_div_of_nonneg_right hf (mul_pos (hM i) (hM k)).le
  have hhg : ∀ i, (τ i).1 = M i • g i := fun i => by
    simp only [hgdef]; rw [smul_smul, mul_inv_cancel₀ (hM i).ne', one_smul]
  obtain ⟨r, hr, z, hz, rfl⟩ := cone_hull X (fun i => (τ i).1) g M hM hhg hy
  obtain ⟨r', hr', z', hz', rfl⟩ := cone_hull X (fun i => (τ i).1) g M hM hhg hy'
  have hcv := ArtinGaloisProofs.CapProductCycle.cone_convex X
  have hzc : z ∈ X.cone := convexHull_min (Set.range_subset_iff.2 hgc) hcv hz
  have hz'c : z' ∈ X.cone := convexHull_min (Set.range_subset_iff.2 hgc) hcv hz'
  rw [ArtinGaloisProofs.FineMeshShortVectors.scaleFreeLength_smul₂ X hzc q hr v, ArtinGaloisProofs.FineMeshShortVectors.scaleFreeLength_smul₂ X hz'c q hr' v]
  have hF1 : ∀ σ x, PointHermitianValue X σ x z ≤ 2 * PointHermitianValue X σ x z' := fun σ x => gen_ineq X σ x g (hgF σ x) hz hz'
  have hF2 : ∀ σ x, PointHermitianValue X σ x z' ≤ 2 * PointHermitianValue X σ x z := fun σ x => gen_ineq X σ x g (hgF σ x) hz' hz
  have hv : X.columnLength z v ≤ 2 * X.columnLength z' v := by
    rw [Setup.columnLength, Setup.columnLength, Finset.mul_sum]
    exact Finset.sum_le_sum fun σ _ => inv_anti (hm (z' σ)) (hm (z σ)) (hz'c σ) (hzc σ) 2 two_pos
      (fun x => hF2 σ x) _
  have hv0 : 0 ≤ X.columnLength z' v := Finset.sum_nonneg fun σ _ =>
    (hz'c σ).inv.posSemidef.re_dotProduct_nonneg _
  have hdσ : ∀ σ : X.Φ, (hm (z σ)).det.re ≤ 2 ^ N * (hm (z' σ)).det.re := fun σ => by
    have := det_mono (hm (z σ)) (((2 : ℝ) : ℂ) • hm (z' σ)) (hzc σ) ((hz'c σ).smul (by norm_num))
      (fun x => by rw [qsmul]; exact hF1 σ x)
    rwa [det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at this
  have hdet : X.detProduct₂ z ≤ 2 ^ (N * Fintype.card X.Φ) * X.detProduct₂ z' := by
    rw [Setup.detProduct₂, Setup.detProduct₂]
    calc ∏ σ, (hm (z σ)).det.re ≤ ∏ σ : X.Φ, (2 ^ N * (hm (z' σ)).det.re) :=
          Finset.prod_le_prod₀ (fun σ _ => (Complex.pos_iff.1 (hzc σ).det_pos).1.le) fun σ _ => hdσ σ
      _ = 2 ^ (N * Fintype.card X.Φ) * ∏ σ, (hm (z' σ)).det.re := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]
  have hm1 : X.m (z, q) ≤ 2 ^ (N * Fintype.card X.Φ) * X.m (z', q) := by
    rw [ArtinGaloisProofs.FineMeshShortVectors.m_out, ArtinGaloisProofs.FineMeshShortVectors.m_out, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdet hadet.le
  have hm0 := (hmpos z' hz'c).le
  have hm0' := (hmpos z hzc).le
  have hp0 : (0 : ℝ) ≤ 1 / (N * Fintype.card X.Φ) := by positivity
  have hn : N * Fintype.card X.Φ ≠ 0 := Nat.mul_ne_zero X.pos.ne' (ArtinGaloisProofs.z4trunc.card_pos X).ne'
  have hpe : (1 : ℝ) / (N * Fintype.card X.Φ) = ((N * Fintype.card X.Φ : ℕ) : ℝ)⁻¹ := by
    push_cast; rw [one_div]
  have hpow : X.m (z, q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) ≤
      2 * X.m (z', q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) := by
    calc X.m (z, q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ))
        ≤ (2 ^ (N * Fintype.card X.Φ) * X.m (z', q)) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) :=
          Real.rpow_le_rpow hm0' hm1 hp0
      _ = ((2 : ℝ) ^ (N * Fintype.card X.Φ)) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) *
            X.m (z', q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) := Real.mul_rpow (by positivity) hm0
      _ = 2 * X.m (z', q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) := by
          rw [hpe, Real.pow_rpow_inv_natCast (by norm_num) hn]
  show X.columnLength z v * X.m (z, q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) ≤
    4 * (X.columnLength z' v * X.m (z', q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ)))
  have := mul_le_mul hv hpow (Real.rpow_nonneg hm0' _) (by linarith)
  linarith

end ArtinGaloisProofs.SubdivisionArgument
