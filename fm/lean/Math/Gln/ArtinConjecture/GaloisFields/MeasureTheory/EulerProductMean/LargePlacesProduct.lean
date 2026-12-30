import Gln.ArtinConjecture.GaloisFields.MeasureTheory.EulerProductMean.PlaceSummability
set_option autoImplicit false
open MeasureTheory Complex Filter Topology ProbabilityTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l6
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AutomorphicHeckeAnalysis.L6

section anal2
variable {B : Base} (W : TowerWithFamilies B)

lemma norm_eulerProduct_le_exp (i : W.Fam) (b A : B.P → ℂ) (M : ℝ) (hbA : ∀ p, ‖b p‖ ≤ ‖A p‖) (hM : ∀ p, ‖A p‖ ≤ M)
    (hA : Summable fun p => ‖A p‖) (g : W.K) :
    ‖W.NormalizedExponentialFunction i b g‖ ≤ Real.exp (((W.N : ℝ) + 1 + M / 2) * ∑' p, ‖A p‖) := by
  unfold TowerWithFamilies.NormalizedExponentialFunction
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hx := fun p => ArtinGaloisProofs.A6Poly.x_norm W i p g
  have hbx : ∀ p, ‖b p * W.x i p g‖ ≤ ‖A p‖ * ((W.N : ℝ) + 1) := fun p => by
    rw [norm_mul]; exact mul_le_mul (hbA p) (hx p) (norm_nonneg _) (norm_nonneg _)
  have hbb : ∀ p, ‖b p * b (bar p)‖ ≤ ‖A p‖ * M := fun p => by
    rw [norm_mul]; exact mul_le_mul (hbA p) ((hbA _).trans (hM _)) (norm_nonneg _) (norm_nonneg _)
  have s1 : Summable fun p => ‖b p * W.x i p g‖ :=
    (hA.mul_right ((W.N : ℝ) + 1)).of_nonneg_of_le (fun p => norm_nonneg _) hbx
  have s2 : Summable fun p => ‖b p * b (bar p)‖ :=
    (hA.mul_right M).of_nonneg_of_le (fun p => norm_nonneg _) hbb
  have e1 : ‖∑' p, b p * W.x i p g‖ ≤ ((W.N : ℝ) + 1) * ∑' p, ‖A p‖ := by
    calc _ ≤ ∑' p, ‖b p * W.x i p g‖ := norm_tsum_le_tsum_norm s1
      _ ≤ ∑' p, ‖A p‖ * ((W.N : ℝ) + 1) := Summable.tsum_le_tsum hbx s1 (hA.mul_right _)
      _ = _ := by rw [tsum_mul_right]; ring
  have e2 : ‖pr b b‖ ≤ M * ∑' p, ‖A p‖ := by
    unfold pr
    calc _ ≤ ∑' p, ‖b p * b (bar p)‖ := norm_tsum_le_tsum_norm s2
      _ ≤ ∑' p, ‖A p‖ * M := Summable.tsum_le_tsum hbb s2 (hA.mul_right _)
      _ = _ := by rw [tsum_mul_right]; ring
  have e3 := Complex.re_le_norm (∑' p, b p * W.x i p g - pr b b / 2)
  have e4 : ‖∑' p, b p * W.x i p g - pr b b / 2‖ ≤ ‖∑' p, b p * W.x i p g‖ + ‖pr b b‖ / 2 := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_); rw [norm_div]; simp
  nlinarith

lemma norm_rs_part_le (v : B.V) (t : ℝ) (a : B.P → ℂ) (p : B.P) : ‖rs {v} (part 0 t a) p‖ ≤ ‖rs {v} a p‖ := by
  unfold rs; split_ifs
  · exact norm_part_le t a p
  · simp

lemma tendsto_eulerProduct_part (i : W.Fam) (v : B.V) (a : B.P → ℂ) (M : ℝ) (hM : ∀ p, ‖a p‖ ≤ M)
    (hA : Summable fun p => ‖rs {v} a p‖) (hpos : ∀ p : B.P, 0 < nm p) (g : W.K) : Tendsto (fun t : ℕ => W.NormalizedExponentialFunction i (rs {v} (part 0 t a)) g) atTop (𝓝 (W.NormalizedExponentialFunction i (rs {v} a) g)) := by
  have ev : ∀ p, ∀ᶠ t : ℕ in atTop, rs {v} (part 0 t a) p = rs {v} a p := by
    intro p
    refine eventually_atTop.2 ⟨nm p, fun t ht => ?_⟩
    have h1 : (0 : ℝ) < nm p ∧ (nm p : ℝ) ≤ t := ⟨by exact_mod_cast hpos p, by exact_mod_cast ht⟩
    simp [rs, part, h1]
  have hMa : ∀ p, ‖rs {v} a p‖ ≤ M := fun p => (norm_restrict_le _ _ _).trans (hM p)
  have T1 : Tendsto (fun t : ℕ => ∑' p, rs {v} (part 0 t a) p * W.x i p g) atTop
      (𝓝 (∑' p, rs {v} a p * W.x i p g)) :=
    tendsto_tsum_of_dominated_convergence (bound := fun p => ‖rs {v} a p‖ * ((W.N : ℝ) + 1)) (hA.mul_right _)
      (fun p => tendsto_const_nhds.congr' ((ev p).mono fun t ht => by simp only [ht]))
      (Eventually.of_forall fun t p => by
        rw [norm_mul]
        exact mul_le_mul (norm_rs_part_le v t a p) (ArtinGaloisProofs.A6Poly.x_norm W i p g) (norm_nonneg _) (norm_nonneg _))
  have T2 : Tendsto (fun t : ℕ => ∑' p, rs {v} (part 0 t a) p * rs {v} (part 0 t a) (bar p)) atTop
      (𝓝 (∑' p, rs {v} a p * rs {v} a (bar p))) :=
    tendsto_tsum_of_dominated_convergence (bound := fun p => ‖rs {v} a p‖ * M) (hA.mul_right _)
      (fun p => tendsto_const_nhds.congr' (((ev p).and (ev (bar p))).mono fun t ht => by simp only [ht.1, ht.2]))
      (Eventually.of_forall fun t p => by
        rw [norm_mul]
        exact mul_le_mul (norm_rs_part_le v t a p) ((norm_rs_part_le v t a _).trans (hMa _)) (norm_nonneg _) (norm_nonneg _))
  unfold TowerWithFamilies.NormalizedExponentialFunction pr
  exact (T1.sub (T2.div_const 2)).cexp
end anal2

section main
variable {B : Base} (W : TowerWithFamilies B)

lemma finV (hfinP : ∀ Y : ℝ, {p : B.P | (nm p : ℝ) ≤ Y}.Finite) (Y : ℝ) : {v : B.V | (B.q v : ℝ) ≤ Y}.Finite := by
  let pv : B.V → B.P := fun v => ⟨(v, false, 1), fun h => by simp at h⟩
  have hinj : Function.Injective pv := fun v w h => by
    have := congrArg (fun p : B.P => p.1.1) h; simpa [pv] using this
  refine ((hfinP Y).preimage hinj.injOn).subset fun v hv => ?_
  show ((nm (pv v) : ℕ) : ℝ) ≤ Y
  have : nm (pv v) = B.q v := by
    show B.q v ^ ((1 : ℕ+) : ℕ) = B.q v
    rw [PNat.one_coe, pow_one]
  rw [this]; exact hv

lemma isProbabilityMeasure_product [∀ v, IsProbabilityMeasure (W.hμ v)] : IsProbabilityMeasure W.μK := by
  unfold TowerWithFamilies.μK; infer_instance

lemma int_prod [∀ v, IsProbabilityMeasure (W.hμ v)] (Y : B.V → W.K → ℂ) (hY : ∀ v, Measurable (Y v))
    (hd : ∀ v g g', g v = g' v → Y v g = Y v g') (s : Finset B.V) :
    ∫ g, ∏ v ∈ s, Y v g ∂W.μK = ∏ v ∈ s, ∫ g, Y v g ∂W.μK := by
  have := isProbabilityMeasure_product W
  induction s using Finset.induction_on with
  | empty => simp
  | insert w s hw ih =>
    simp only [Finset.prod_insert hw]
    rw [indep2 W {w} s (Finset.disjoint_singleton_left.mpr hw) (Y w) (fun g => ∏ v ∈ s, Y v g) (hY w)
      (Finset.measurable_prod _ fun v _ => hY v) (fun g g' h => hd w g g' (h w (Finset.mem_singleton_self w)))
      (fun g g' h => Finset.prod_congr rfl fun v hv => hd v g g' (h v hv)), ih]

lemma part_fin (hfinP : ∀ Y : ℝ, {p : B.P | (nm p : ℝ) ≤ Y}.Finite) (t : ℝ) (s : Set B.V) (a : B.P → ℂ) :
    ∀ p ∉ (hfinP t).toFinset, rs s (part 0 t a) p = 0 := by
  intro p hp
  rw [Set.Finite.mem_toFinset] at hp
  simp only [Set.mem_ofPred_eq] at hp
  simp [rs, part, hp]

lemma loc_int [∀ v, IsProbabilityMeasure (W.hμ v)] (hq2 : ∀ v, 2 ≤ B.q v)
    (hfinP : ∀ Y : ℝ, {p : B.P | (nm p : ℝ) ≤ Y}.Finite) (i : W.Fam) (v : B.V) (a : B.P → ℂ) (M : ℝ)
    (hM : ∀ p, ‖a p‖ ≤ M) (hA : Summable fun p => ‖rs {v} a p‖) :
    Tendsto (fun t : ℕ => ∫ g, W.NormalizedExponentialFunction i (rs {v} (part 0 t a)) g ∂W.μK) atTop (𝓝 (LocalFactorMean W i v a)) := by
  have := isProbabilityMeasure_product W
  have hpos : ∀ p : B.P, 0 < nm p := fun p => by
    have := hq2 (pl p); have := residueCard_le_norm p; omega
  have hHl : LocalFactorMean W i v a = ∫ g, W.NormalizedExponentialFunction i (rs {v} a) g ∂W.μK := by
    unfold LocalFactorMean; exact integral_congr_ae (Eventually.of_forall fun g => Vl_eq_Vf_rs_singleton W i v a g)
  rw [hHl]
  refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (((W.N : ℝ) + 1 + M / 2) * ∑' p, ‖rs {v} a p‖))
    (fun t => (measurable_eulerProduct W i _ _ (part_fin hfinP t {v} a)).aestronglyMeasurable) (integrable_const _)
    (fun t => Eventually.of_forall fun g => norm_eulerProduct_le_exp W i _ _ M (norm_rs_part_le v t a)
      (fun p => (norm_restrict_le _ _ _).trans (hM p)) hA g)
    (Eventually.of_forall fun g => tendsto_eulerProduct_part W i v a M hM hA hpos g)

lemma mean_restrict_eq_prod_localMean [∀ v, IsProbabilityMeasure (W.hμ v)] (hq2 : ∀ v, 2 ≤ B.q v)
    (hfinP : ∀ Y : ℝ, {p : B.P | (nm p : ℝ) ≤ Y}.Finite) (i : W.Fam) (a : B.P → ℂ) (M : ℝ)
    (hM : ∀ p, ‖a p‖ ≤ M) (hA : ∀ v, Summable fun p => ‖rs {v} a p‖) (s : Finset B.V)
    (hlim : Tendsto (fun t : ℕ => W.meanTr i 1 t (rs ↑s a)) atTop (𝓝 (W.placewiseMean i 1 (rs ↑s a)))) :
    W.placewiseMean i 1 (rs ↑s a) = ∏ v ∈ s, LocalFactorMean W i v a := by
  have e : ∀ t : ℕ, W.meanTr i 1 t (rs ↑s a) = ∏ v ∈ s, ∫ g, W.NormalizedExponentialFunction i (rs {v} (part 0 t a)) g ∂W.μK := by
    intro t
    unfold TowerWithFamilies.meanTr
    rw [part_restrict_comm]
    have h1 : ∀ g, (1 : W.K → ℂ) g * W.NormalizedExponentialFunction i (rs (↑s) (part 0 (t : ℝ) a)) g =
        ∏ v ∈ s, W.NormalizedExponentialFunction i (rs {v} (part 0 (t : ℝ) a)) g := fun g => by
      rw [Pi.one_apply, one_mul, eulerProduct_restrict_eq_prod W i s _ _ (part_fin hfinP t Set.univ a |> fun h p hp => by
        have := h p hp; simp only [rs, Set.mem_univ, if_true] at this; exact this)]
    rw [integral_congr_ae (Eventually.of_forall h1)]
    exact int_prod W (fun v g => W.NormalizedExponentialFunction i (rs {v} (part 0 (t : ℝ) a)) g)
      (fun v => measurable_eulerProduct W i _ _ (part_fin hfinP t {v} a))
      (fun v g g' h => Vf_rs_congr W i {v} _ g g' (fun v' hv' => by rw [Set.mem_singleton_iff.mp hv']; exact h)) s
  have hl2 : Tendsto (fun t : ℕ => W.meanTr i 1 t (rs ↑s a)) atTop (𝓝 (∏ v ∈ s, LocalFactorMean W i v a)) := by
    simp only [e]
    exact tendsto_finsetProd _ fun v _ => loc_int W hq2 hfinP i v a M hM (hA v)
  exact tendsto_nhds_unique hlim hl2
end main

section main2
variable {B : Base} (W : TowerWithFamilies B)

lemma hasProd_big [∀ v, IsProbabilityMeasure (W.hμ v)] (hq2 : ∀ v, 2 ≤ B.q v)
    (hfinP : ∀ Y : ℝ, {p : B.P | (nm p : ℝ) ≤ Y}.Finite) (i : W.Fam) (a : B.P → ℂ) (M : ℝ)
    (hM : ∀ p, ‖a p‖ ≤ M) (hA : ∀ v, Summable fun p => ‖rs {v} a p‖) (l : ℝ) (ball : Set (B.P → ℂ))
    (hball : ∀ s : Set B.V, rs s a ∈ ball)
    (hU1 : TendstoUniformlyOn (fun t b => W.meanTr i 1 t b) (W.placewiseMean i 1) atTop ball) :
    HasProd (fun v : Big B l => LocalFactorMean W i v.1 a) (W.placewiseMean i 1 (rs {v | (l : ℝ) < B.q v} a)) := by
  have hfp : ∀ s : Finset (Big B l), ∏ v ∈ s, LocalFactorMean W i v.1 a =
      W.placewiseMean i 1 (rs ↑(s.map (Function.Embedding.subtype _)) a) := by
    intro s
    rw [mean_restrict_eq_prod_localMean W hq2 hfinP i a M hM hA _ (hU1.tendsto_at (hball _)), Finset.prod_map]
    rfl
  unfold HasProd
  show Tendsto _ atTop _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hU1 (ε / 2) (by positivity))
  let s₀ : Finset (Big B l) := (finV hfinP (t₀ : ℝ)).toFinset.subtype (fun v => (l : ℝ) < B.q v)
  refine ⟨s₀, fun s hs => ?_⟩
  rw [hfp s]
  set s' := s.map (Function.Embedding.subtype (fun v : B.V => (l : ℝ) < B.q v))
  have hmem : ∀ p : B.P, (nm p : ℝ) ≤ t₀ → (pl p ∈ (↑s' : Set B.V) ↔ pl p ∈ {v : B.V | (l : ℝ) < B.q v}) := by
    intro p hp
    constructor
    · intro h
      obtain ⟨w, -, hwe⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h)
      rw [← hwe]; exact w.2
    · intro h
      apply Finset.mem_coe.mpr
      apply Finset.mem_map.mpr
      refine ⟨⟨pl p, h⟩, hs ?_, rfl⟩
      rw [Finset.mem_subtype, Set.Finite.mem_toFinset]
      show (B.q (pl p) : ℝ) ≤ t₀
      have := residueCard_le_norm p
      calc (B.q (pl p) : ℝ) ≤ nm p := by exact_mod_cast this
        _ ≤ t₀ := hp
  have hpe : part 0 (t₀ : ℝ) (rs ↑s' a) = part 0 (t₀ : ℝ) (rs {v | (l : ℝ) < B.q v} a) := by
    funext p
    by_cases hp : (0 : ℝ) < nm p ∧ (nm p : ℝ) ≤ t₀
    · simp only [part, if_pos hp, rs]
      by_cases hb : pl p ∈ {v : B.V | (l : ℝ) < B.q v}
      · rw [if_pos hb, if_pos ((hmem p hp.2).mpr hb)]
      · rw [if_neg hb, if_neg (fun h => hb ((hmem p hp.2).mp h))]
    · simp only [part, if_neg hp]
  have heq : W.meanTr i 1 t₀ (rs ↑s' a) = W.meanTr i 1 t₀ (rs {v | (l : ℝ) < B.q v} a) := by
    unfold TowerWithFamilies.meanTr; rw [hpe]
  have h1 := ht₀ t₀ le_rfl _ (hball ↑s')
  have h2 := ht₀ t₀ le_rfl _ (hball {v | (l : ℝ) < B.q v})
  rw [heq] at h1
  calc dist (W.placewiseMean i 1 (rs ↑s' a)) (W.placewiseMean i 1 (rs {v | (l : ℝ) < B.q v} a))
      ≤ dist (W.placewiseMean i 1 (rs ↑s' a)) (W.meanTr i 1 t₀ (rs {v | (l : ℝ) < B.q v} a)) +
        dist (W.meanTr i 1 t₀ (rs {v | (l : ℝ) < B.q v} a)) (W.placewiseMean i 1 (rs {v | (l : ℝ) < B.q v} a)) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 (by rw [dist_comm]; exact h2)
    _ = ε := by ring
end main2
end ArtinGaloisProofs.a12_l6
