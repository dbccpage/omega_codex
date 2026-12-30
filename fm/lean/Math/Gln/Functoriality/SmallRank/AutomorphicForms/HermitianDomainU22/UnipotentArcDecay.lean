import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.Koecher
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.DiscDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.BorelElements
import Gln.Functoriality.SmallRank.Lattices.Minkowski.CovolumeNoShortVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.MajorantNorms
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace SemidefiniteMonodromy
open MajorantStandardSequence MajorantFiniteness
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem act_split (E : Matrix RankFourIndex RankFourIndex F) (Z : Frame₃ F) (u : ℂ) :
    complexFrameAction₂ (unipotentAtPlaces E u) Z = Z + u • (fun w => E.map w.embedding * Z w : Frame₃ F) := by
  funext w
  simp [complexFrameAction₂, unipotentAtPlaces, Matrix.add_mul, Matrix.smul_mul]

theorem unip_succ {E : Matrix RankFourIndex RankFourIndex F} (hE : E * E = 0) (Z : Frame₃ F) (s : ℂ) :
    complexFrameAction₂ (unipotentAtPlaces E (s + 1)) Z = actF (1 + E) (complexFrameAction₂ (unipotentAtPlaces E s) Z) := by
  funext w
  have h2 : E.map w.embedding * E.map w.embedding = 0 := by
    rw [← Matrix.map_mul, hE]; simp
  simp only [complexFrameAction₂, unipotentAtPlaces, actF]
  rw [map_one_add, ← Matrix.mul_assoc]
  congr 1
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, h2, smul_zero, add_smul,
    one_smul, add_zero]
  abel

theorem decay_arc (hD : TDecay) {Γ : Subgroup (GL RankFourIndex F)} {K : ℕ} {f : Frame₃ F → ℂ} (hf : IsHermitianModularForm Γ K f)
    {E : Matrix RankFourIndex RankFourIndex F} (hE : IsMon E) {γ : GL RankFourIndex F} (hγ : γ ∈ Γ) (e : γ.val = 1 + E) {Z : Frame₃ F} (hZ : IsNeg Z)
    (hlim : ∀ u : ℕ → ℂ, (∀ m, 1 ≤ (u m).im) → (∀ m, |(u m).re| ≤ 3) → Tendsto (fun m => (u m).im) atTop atTop →
      Tendsto (fun m => f (complexFrameAction₂ (unipotentAtPlaces E (u m)) Z)) atTop (𝓝 0)) :
    ∃ M : ℝ, ∀ y : ℝ, 1 ≤ y → ‖f (complexFrameAction₂ (unipotentAtPlaces E ((y : ℂ) * Complex.I)) Z)‖ ≤
      M * Real.exp (-2 * Real.pi * (y - 1)) := by
  set Φ : ℂ → Frame₃ F := fun w => complexFrameAction₂ (unipotentAtPlaces E (w + 2 * Complex.I)) Z with hΦ
  set Q : Frame₃ F := fun w => E.map w.embedding * Z w with hQ
  set P : Frame₃ F := Z + (2 * Complex.I) • Q with hP
  have hΦe : ∀ w, Φ w = P + w • Q := fun w => by
    simp only [hΦ, hP]
    rw [act_split, add_smul]; abel
  have hneg : ∀ w : ℂ, -1 ≤ w.im → IsNeg (Φ w) := fun w hw =>
    hE.2.2 _ (by simp; linarith) Z hZ
  have hneg' : ∀ w : ℂ, -2 ≤ w.im → IsNeg (Φ w) := fun w hw =>
    hE.2.2 _ (by simp; linarith) Z hZ
  let ψ : ℂ → ℂ := fun w => if -1 ≤ w.im then f (Φ w) else 0
  have hψ : ∀ w, -1 ≤ w.im → ψ w = f (Φ w) := fun w h => if_pos h
  have hcomp : ContinuousOn (fun w => f (Φ w)) {w : ℂ | -1 ≤ w.im} :=
    (DiscMaximumDecay.cont_aff f hf.hol P Q _ fun w hw => by rw [← hΦe]; exact hneg w hw).congr fun w _ => by rw [hΦe]
  have hcont : ContinuousOn ψ {w : ℂ | -1 ≤ w.im} := hcomp.congr fun w hw => hψ w hw
  have hper : Function.Periodic ψ 1 := fun w => by
    by_cases h : -1 ≤ w.im
    · have h' : -1 ≤ (w + 1).im := by simpa using h
      rw [hψ w h, hψ _ h']
      have e1 : Φ (w + 1) = actF γ.val (Φ w) := by
        simp only [hΦ]
        rw [e, ← unip_succ hE.2.1]
        congr 2; ring
      rw [e1]
      exact hf.inv _ hγ _ (hneg w h)
    · have h' : ¬ -1 ≤ (w + 1).im := by simpa using h
      simp only [ψ, if_neg h, if_neg h']
  have hint : ∀ (w : ℂ) (n : ℤ), ψ (w - (n : ℂ)) = ψ w := fun w n => by
    have := hper.sub_zsmul_eq (x := w) n
    simpa using this
  set Kc : Set ℂ := (fun t : ℝ => (t : ℂ) - Complex.I) '' Set.Icc 0 1 with hKc
  have hKcomp : IsCompact Kc := isCompact_Icc.image (by fun_prop)
  have hKsub : Kc ⊆ {w : ℂ | -1 ≤ w.im} := by
    rintro _ ⟨t, -, rfl⟩
    simp
  obtain ⟨M, hM⟩ := hKcomp.exists_bound_of_continuousOn (hcont.mono hKsub)
  have hline : ∀ w : ℂ, w.im = -1 → ‖ψ w‖ ≤ M := by
    intro w hw
    rw [← hint w ⌊w.re⌋]
    refine hM _ ⟨Int.fract w.re, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero, Complex.intCast_re]
      rfl
    · simp [hw]
  have htend : Tendsto ψ (comap Complex.im atTop) (𝓝 0) := by
    refine tendsto_of_seq_tendsto fun s hs => ?_
    have him : Tendsto (fun m => (s m).im) atTop atTop := tendsto_comap_iff.mp hs
    obtain ⟨N, hN⟩ := eventually_atTop.1 (him.eventually_ge_atTop 0)
    refine (tendsto_add_atTop_iff_nat N).1 ?_
    set u : ℕ → ℂ := fun m => s (m + N) - (⌊(s (m + N)).re⌋ : ℂ) + 2 * Complex.I with hu
    have hre : ∀ m, (u m).re = Int.fract (s (m + N)).re := fun m => by
      have h2 : (2 * Complex.I).re = 0 := by simp
      simp only [hu, Complex.add_re, Complex.sub_re, Complex.intCast_re, h2, add_zero]
      rfl
    have hum : ∀ m, (u m).im = (s (m + N)).im + 2 := fun m => by simp [hu]
    have h0 := hlim u (fun m => by rw [hum]; linarith [hN (m + N) (by omega)])
      (fun m => by
        rw [hre, abs_of_nonneg (Int.fract_nonneg _)]
        linarith [Int.fract_lt_one (s (m + N)).re])
      (by
        simp only [hum]
        exact tendsto_atTop_add_const_right _ _ (him.comp (tendsto_add_atTop_nat N)))
    refine h0.congr fun m => ?_
    have hp : 0 ≤ (s (m + N)).im := hN (m + N) (by omega)
    have : ψ (s (m + N)) = ψ (s (m + N) - (⌊(s (m + N)).re⌋ : ℂ)) := (hint _ _).symm
    show _ = ψ (s (m + N))
    rw [this, hψ _ (by simp; linarith)]
  have hdec := hD ψ 1 M one_pos hper
    (by
      refine DifferentiableOn.congr (f := fun w => f (Φ w)) ?_ fun w hw => hψ w (le_of_lt hw)
      exact (DiscMaximumDecay.comp_aff f hf.hol P Q _ fun w hw => by rw [← hΦe]; exact hneg w (le_of_lt hw)).congr
        fun w _ => by rw [hΦe])
    hcont hline htend
  refine ⟨M, fun y hy => ?_⟩
  have hw : -1 ≤ ((y : ℂ) * Complex.I - 2 * Complex.I).im := by simp; linarith
  have := hdec _ hw
  rw [hψ _ hw] at this
  have e2 : Φ ((y : ℂ) * Complex.I - 2 * Complex.I) = complexFrameAction₂ (unipotentAtPlaces E ((y : ℂ) * Complex.I)) Z := by
    simp only [hΦ, sub_add_cancel]
  rw [e2] at this
  have e3 : ((y : ℂ) * Complex.I - 2 * Complex.I).im + 1 = y - 1 := by simp; ring
  rwa [e3] at this

theorem det_bound {a : ℝ} (M : Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ i j, ‖M i j‖ ≤ a) : M.det.re ≤ 2 * a ^ 2 := by
  rw [det_fin_two]
  have h1 := Complex.re_le_norm (M 0 0 * M 1 1 - M 0 1 * M 1 0)
  have h2 : ‖M 0 0 * M 1 1 - M 0 1 * M 1 0‖ ≤ ‖M 0 0‖ * ‖M 1 1‖ + ‖M 0 1‖ * ‖M 1 0‖ := by
    rw [← norm_mul, ← norm_mul]; exact norm_sub_le _ _
  have h3 : ‖M 0 0‖ * ‖M 1 1‖ ≤ a * a :=
    mul_le_mul (h 0 0) (h 1 1) (norm_nonneg _) ((norm_nonneg _).trans (h 0 0))
  have h4 : ‖M 0 1‖ * ‖M 1 0‖ ≤ a * a :=
    mul_le_mul (h 0 1) (h 1 0) (norm_nonneg _) ((norm_nonneg _).trans (h 0 0))
  nlinarith

theorem hC_bound {c : ℝ} (x y : RankFourIndex → ℂ) (hx : ∀ i, ‖x i‖ ≤ c) (hy : ∀ i, ‖y i‖ ≤ c) : ‖hC x y‖ ≤ 4 * c ^ 2 := by
  rw [hC_expand]
  have hc : 0 ≤ c := (norm_nonneg _).trans (hx (Sum.inl 0))
  have e : ∀ i j, ‖star (x i) * y j‖ ≤ c * c := fun i j => by
    rw [norm_mul, norm_star]
    exact mul_le_mul (hx i) (hy j) (norm_nonneg _) hc
  have a1 := norm_add_le (star (x (Sum.inl 0)) * y (Sum.inr 0) + star (x (Sum.inl 1)) * y (Sum.inr 1) +
    star (x (Sum.inr 0)) * y (Sum.inl 0)) (star (x (Sum.inr 1)) * y (Sum.inl 1))
  have a2 := norm_add_le (star (x (Sum.inl 0)) * y (Sum.inr 0) + star (x (Sum.inl 1)) * y (Sum.inr 1))
    (star (x (Sum.inr 0)) * y (Sum.inl 0))
  have a3 := norm_add_le (star (x (Sum.inl 0)) * y (Sum.inr 0)) (star (x (Sum.inl 1)) * y (Sum.inr 1))
  have b1 := e (Sum.inl 0) (Sum.inr 0)
  have b2 := e (Sum.inl 1) (Sum.inr 1)
  have b3 := e (Sum.inr 0) (Sum.inl 0)
  have b4 := e (Sum.inr 1) (Sum.inl 1)
  nlinarith

theorem det_gram_add_smul_le_pow_four (z q : Matrix RankFourIndex (Fin 2) ℂ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (y : ℝ) (s : ℂ), 1 ≤ y → ‖s‖ ≤ y →
    (-((z + s • q)ᴴ * Sfm ℂ * (z + s • q))).det.re ≤ A * y ^ 4 := by
  set c : ℝ := ∑ a, ∑ j, (‖z a j‖ + ‖q a j‖) with hc
  have nn : ∀ a j, 0 ≤ ‖z a j‖ + ‖q a j‖ := fun a j => by positivity
  have hcz : ∀ a j, ‖z a j‖ + ‖q a j‖ ≤ c := fun a j =>
    calc _ ≤ ∑ j, (‖z a j‖ + ‖q a j‖) := Finset.single_le_sum (f := fun j => ‖z a j‖ + ‖q a j‖)
          (fun b _ => nn a b) (Finset.mem_univ j)
      _ ≤ c := Finset.single_le_sum (f := fun a => ∑ j, (‖z a j‖ + ‖q a j‖))
          (fun a _ => Finset.sum_nonneg fun b _ => nn a b) (Finset.mem_univ a)
  have hc0 : 0 ≤ c := (nn (Sum.inl 0) 0).trans (hcz _ _)
  refine ⟨2 * (4 * c ^ 2) ^ 2, by positivity, fun y s hy hs => ?_⟩
  have hent : ∀ a j, ‖(z + s • q) a j‖ ≤ y * c := fun a j => by
    have h1 : ‖(z + s • q) a j‖ ≤ ‖z a j‖ + ‖s‖ * ‖q a j‖ := by
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← norm_mul]; exact norm_add_le _ _
    have h2 : ‖s‖ * ‖q a j‖ ≤ y * ‖q a j‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    have h3 := hcz a j
    have h4 := norm_nonneg (z a j)
    nlinarith
  have := det_bound (a := 4 * (y * c) ^ 2) (-((z + s • q)ᴴ * Sfm ℂ * (z + s • q))) (fun i j => by
    rw [Matrix.neg_apply, norm_neg, form_entry]
    exact hC_bound _ _ (fun a => hent a i) (fun a => hent a j))
  calc _ ≤ 2 * (4 * (y * c) ^ 2) ^ 2 := this
    _ = _ := by ring

theorem peterssonFactor_unipotent_ray_le_pow (E : Matrix RankFourIndex RankFourIndex F) (Z : Frame₃ F) (hn : ∀ y : ℝ, 1 ≤ y → IsNeg (complexFrameAction₂ (unipotentAtPlaces E ((y : ℂ) * Complex.I)) Z)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y : ℝ, 1 ≤ y → petF (complexFrameAction₂ (unipotentAtPlaces E ((y : ℂ) * Complex.I)) Z) ≤
      A * y ^ (4 * Fintype.card (InfinitePlace F)) := by
  have := fun w : InfinitePlace F => det_gram_add_smul_le_pow_four (Z w) (E.map w.embedding * Z w)
  choose A hA hb using this
  refine ⟨∏ w, A w, Finset.prod_nonneg fun w _ => hA w, fun y hy => ?_⟩
  unfold petF
  calc _ ≤ ∏ w : InfinitePlace F, (A w * y ^ 4) := by
        refine Finset.prod_le_prod₀ (fun w _ => ?_) fun w _ => ?_
        · have := (hn y hy w).det_pos
          exact ((Complex.lt_def.1 this).1).le
        · have := hb w y ((y : ℂ) * Complex.I) hy (by simp [abs_of_pos (by linarith : 0 < y)])
          rwa [act_split]
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]; rfl

theorem vanish_along_unipotent_of_cuspidal (hD : TDecay) (wit : WittIsotropicSubspaceIsCusp₂ F) {Γ : Subgroup (GL RankFourIndex F)} (hu : ∀ γ ∈ Γ, IsUni γ) {K : ℕ} {f : Frame₃ F → ℂ}
    (hf : IsHermitianModularForm Γ K f) (hc : IsCuspR f) : VanishesAtCusps Γ K f := by
  rintro E hE ⟨γ, hγ, e⟩ Z hZ
  have hM := isUnitaryMonodromy_of_unitary₂ hE (hu γ hγ) e
  obtain ⟨g, one, B, hg, hB, hD'⟩ := normal_form hM wit
  obtain ⟨ζ, h, hζ, hh, eZ⟩ := frame_std hg hZ
  have hlim : ∀ u : ℕ → ℂ, (∀ m, 1 ≤ (u m).im) → (∀ m, |(u m).re| ≤ 3) → Tendsto (fun m => (u m).im) atTop atTop →
      Tendsto (fun m => f (complexFrameAction₂ (unipotentAtPlaces E (u m)) Z)) atTop (𝓝 0) := by
    intro u h1 h2 h3
    have hp : ∀ m, 0 ≤ (u m).im := fun m => by linarith [h1 m]
    obtain ⟨δ, hδ⟩ := std_arc hD' hζ u 3 hp h2 h3
    have h4 := (hc g hg _ δ hδ).const_mul (detProd h ^ K)⁻¹
    rw [mul_zero] at h4
    refine h4.congr fun m => ?_
    have hX : IsNeg (actF g.val (standardFrame₂ (translateByMatrix ζ B (u m)))) := act_neg hg (std_neg (translate_mem_domain_of_im_nonneg hD' hζ (hp m)))
    have h5 := hf.hom _ h hX hh
    rw [eZ, arc_std hB, ← h5, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hh), one_mul]
  obtain ⟨M, hMb⟩ := decay_arc hD hf hE hγ e hZ hlim
  have hn : ∀ y : ℝ, 1 ≤ y → IsNeg (complexFrameAction₂ (unipotentAtPlaces E ((y : ℂ) * Complex.I)) Z) := fun y hy =>
    hE.2.2 _ (by simp; linarith) Z hZ
  obtain ⟨A, hA, hAb⟩ := peterssonFactor_unipotent_ray_le_pow E Z hn
  set d := Fintype.card (InfinitePlace F) with hd
  set Cn : ℝ := M ^ 2 * A ^ K * Real.exp (4 * Real.pi) with hCn
  have hCn0 : 0 ≤ Cn := by positivity
  have hT := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * d * K)).const_mul Cn
  rw [mul_zero] at hT
  refine squeeze_zero' ?_ ?_ hT
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have := DiscMaximumDecay.peterssonFactor_pos_of_isNeg₂ (hn y hy)
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hp0 := (DiscMaximumDecay.peterssonFactor_pos_of_isNeg₂ (hn y hy)).le
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hMb y hy) 2
    have h2 := pow_le_pow_left₀ hp0 (hAb y hy) K
    have h3 : Real.exp (-(4 * Real.pi * y)) ≤ Real.exp (-y) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_gt_three]
    calc _ ≤ (M * Real.exp (-2 * Real.pi * (y - 1))) ^ 2 * (A * y ^ (4 * d)) ^ K :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = Cn * (y ^ (4 * d * K) * Real.exp (-(4 * Real.pi * y))) := by
          have e2 : Real.exp (-2 * Real.pi * (y - 1)) ^ 2 = Real.exp (4 * Real.pi) * Real.exp (-(4 * Real.pi * y)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
          rw [mul_pow, e2, mul_pow, ← pow_mul, hCn]; ring
      _ ≤ _ := by
          have : 0 ≤ y ^ (4 * d * K) := by positivity
          gcongr

end SemidefiniteMonodromy
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace SemidefiniteMonodromy
open MajorantStandardSequence MajorantFiniteness
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem inv_bd {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.PosDef) {μ C X : ℝ} (hμ : 0 < μ) (hC : 0 ≤ C)
    (h1 : μ ≤ (Q 1 1).re) (h1' : (Q 1 1).re ≤ 3 * μ) (hr : ‖Q 0 1‖ ≤ 2 * C)
    (h0 : 8 * C ^ 2 / μ + 3 * μ + 4 * C + 1 ≤ (Q 0 0).re) (x : Fin 2 → ℂ) (hx0 : ‖x 0‖ ≤ X) (hx1 : ‖x 1‖ ≤ X) :
    quadFormTwo Q⁻¹ x ≤ 4 * X ^ 2 / μ := by
  have I := inv_quad hQ x
  set q := quadFormTwo Q⁻¹ x with hq
  set q0 := (Q 0 0).re with hq0
  set q1 := (Q 1 1).re with hq1
  have hqn : 0 ≤ q := quad_nonneg hQ.inv x
  have hX : 0 ≤ X := (norm_nonneg _).trans hx0
  have hc : 0 ≤ 8 * C ^ 2 / μ := by positivity
  have hq0p : 0 < q0 := by linarith
  have hcm : 8 * C ^ 2 ≤ q0 * μ := by
    have : 8 * C ^ 2 / μ ≤ q0 := by linarith
    rwa [div_le_iff₀ hμ] at this
  have hD : q0 * μ / 2 ≤ hermitianDet₂ Q := by
    unfold hermitianDet₂
    have : ‖Q 0 1‖ ^ 2 ≤ 4 * C ^ 2 := by nlinarith [norm_nonneg (Q 0 1)]
    have h3 : q0 * μ ≤ q0 * q1 := mul_le_mul_of_nonneg_left h1 hq0p.le
    linarith
  have hcr : -(2 * C * X ^ 2) ≤ (star (x 0) * Q 0 1 * x 1).re := by
    have a := Complex.abs_re_le_norm (star (x 0) * Q 0 1 * x 1)
    have b : ‖star (x 0) * Q 0 1 * x 1‖ ≤ X * (2 * C) * X := by
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul (mul_le_mul hx0 hr (norm_nonneg _) hX) hx1 (norm_nonneg _) (by positivity)
    have := neg_abs_le (star (x 0) * Q 0 1 * x 1).re
    nlinarith
  have hs0 : ‖x 0‖ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx0 2
  have hs1 : ‖x 1‖ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx1 2
  have hup : q * hermitianDet₂ Q ≤ 2 * q0 * X ^ 2 := by
    rw [I]
    have e1 : q1 * ‖x 0‖ ^ 2 ≤ 3 * μ * X ^ 2 :=
      mul_le_mul h1' hs0 (by positivity) (by positivity)
    have e2 : q0 * ‖x 1‖ ^ 2 ≤ q0 * X ^ 2 := mul_le_mul_of_nonneg_left hs1 hq0p.le
    have e3 : (3 * μ + 4 * C) * X ^ 2 ≤ q0 * X ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  have h4 : q * (q0 * μ / 2) ≤ 2 * q0 * X ^ 2 := (mul_le_mul_of_nonneg_left hD hqn).trans hup
  rw [le_div_iff₀ hμ]
  have h5 : q0 * (q * μ) ≤ q0 * (4 * X ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left h5 hq0p

theorem quad_low (Q : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) : quadFormTwo Q ![0, b] = (Q 1 1).re * ‖b‖ ^ 2 := by
  rw [quad_two]
  simp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem place_bdd {ζ : ℕ → PlacewiseMatrixTwo F} {z} (hs : IsKlingenStandardSeq ζ z) (w : InfinitePlace F) (a : Fin 2 → ℂ) (b : ℂ) :
    ∃ K : ℝ, ∀ᶠ m in atTop, majorantNormSq₂ (fromRows (ζ m w) (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Sum.elim a ![0, b]) ≤ K := by
  have hμ : 0 < -(z w).re := by have := hs.neg w; linarith
  set μ := -(z w).re with hμd
  obtain ⟨C, hC⟩ := hs.bdd
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 w).1
  set X : ℝ := ‖a 0‖ + ‖a 1‖ + (C + ‖z w‖ + 1) * ‖b‖ with hX
  have hQ1 := q1_lim hs w
  have e1 : ∀ᶠ m in atTop, μ < ((-(ζ m w + (ζ m w)ᴴ)) 1 1).re :=
    hQ1.eventually_const_lt (by rw [hμd]; linarith)
  have e2 : ∀ᶠ m in atTop, ((-(ζ m w + (ζ m w)ᴴ)) 1 1).re < 3 * μ :=
    hQ1.eventually_lt_const (by rw [hμd]; linarith)
  have e3 := (q0_top hs w).eventually_ge_atTop (8 * C ^ 2 / μ + 3 * μ + 4 * C + 1)
  have e4 : ∀ᶠ m in atTop, ‖ζ m w 1 1‖ < ‖z w‖ + 1 :=
    ((continuous_norm.tendsto _).comp (hs.lim w)).eventually_lt_const (by linarith)
  refine ⟨2 * (4 * X ^ 2 / μ) + 1 / 2 * (3 * μ * ‖b‖ ^ 2), ?_⟩
  filter_upwards [e1, e2, e3, e4] with m h1 h2 h3 h4
  have hP : (-(ζ m w + (ζ m w)ᴴ)).PosDef := hs.dom m w
  rw [majorantNormSq_fromRows_eq₂ _ hP, quad_low]
  set c := a - ((1 / 2 : ℂ) • (ζ m w - (ζ m w)ᴴ)) *ᵥ ![0, b] with hc
  have hn := norm_nonneg b
  have ent : ∀ i, ‖((1 / 2 : ℂ) • (ζ m w - (ζ m w)ᴴ)) i 1‖ ≤ C + ‖z w‖ + 1 := by
    intro i
    have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hb := hC m w
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hh, Matrix.sub_apply, conjTranspose_apply]
    have a0 := norm_sub_le (ζ m w 0 1) (star (ζ m w 1 0))
    have a1 := norm_sub_le (ζ m w 1 1) (star (ζ m w 1 1))
    rw [norm_star] at a0 a1
    have a2 := norm_nonneg (z w)
    have a3 := hb.1
    have a4 := hb.2.1
    fin_cases i
    · show 1 / 2 * ‖ζ m w 0 1 - star (ζ m w 1 0)‖ ≤ _
      linarith
    · show 1 / 2 * ‖ζ m w 1 1 - star (ζ m w 1 1)‖ ≤ _
      linarith
  have hcx : ∀ i, ‖c i‖ ≤ X := by
    intro i
    have h5 : (((1 / 2 : ℂ) • (ζ m w - (ζ m w)ᴴ)) *ᵥ ![0, b]) i = ((1 / 2 : ℂ) • (ζ m w - (ζ m w)ᴴ)) i 1 * b := by
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    have h6 : ‖c i‖ ≤ ‖a i‖ + ‖((1 / 2 : ℂ) • (ζ m w - (ζ m w)ᴴ)) i 1‖ * ‖b‖ := by
      rw [hc, Pi.sub_apply, h5, ← norm_mul]; exact norm_sub_le _ _
    have h7 := mul_le_mul_of_nonneg_right (ent i) hn
    have h8 := norm_nonneg (a 0)
    have h9 := norm_nonneg (a 1)
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue] at h6 h7 ⊢
      rw [hX]; linarith
    · simp only [Fin.mk_one, Fin.isValue] at h6 h7 ⊢
      rw [hX]; linarith
  have hb1 := inv_bd hP hμ hC0 h1.le h2.le (r_bound hC m w) h3 c (hcx 0) (hcx 1)
  have hb2 : ((-(ζ m w + (ζ m w)ᴴ)) 1 1).re * ‖b‖ ^ 2 ≤ 3 * μ * ‖b‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h2.le (by positivity)
  linarith

theorem std_bdd {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} (h : IsStandardSeq ζ δ) (t : RankFourIndex → F) (ht : t (Sum.inr 0) = 0)
    (ht2 : δ.isSome = false → t (Sum.inr 1) = 0) : ∃ K : ℝ, ∀ᶠ m in atTop, nrmF (standardFrame₂ (ζ m)) t ≤ K := by
  rcases δ with _ | z
  · have hm : t ∈ standardIsotropicSubspace₂ F (Option.isSome (none : BoundaryDatum F)) := (mem_two t).2 ⟨ht, ht2 rfl⟩
    have := short_top h t hm
    exact ⟨1, this.eventually_le_const one_pos⟩
  · have hs : IsKlingenStandardSeq ζ z := h
    have key : ∀ w : InfinitePlace F, ∃ K : ℝ, ∀ᶠ m in atTop, majorantNormSq₂ (standardFrame₂ (ζ m) w) (embedVector₂ w t) ≤ K := by
      intro w
      obtain ⟨K, hK⟩ := place_bdd hs w (fun i => w.embedding (t (Sum.inl i))) (w.embedding (t (Sum.inr 1)))
      refine ⟨K, ?_⟩
      have e : embedVector₂ w t = Sum.elim (fun i => w.embedding (t (Sum.inl i))) ![0, w.embedding (t (Sum.inr 1))] := by
        funext i
        rcases i with i | i
        · rfl
        · fin_cases i
          · simp [embedVector₂, ht]
          · simp [embedVector₂]
      rw [e]
      exact hK
    choose K hK using key
    refine ⟨∏ w, K w, ?_⟩
    have hall := (Filter.eventually_all (ι := InfinitePlace F)).2 hK
    filter_upwards [hall] with m hm
    rw [nrm_eq]
    refine Finset.prod_le_prod₀ (fun w _ => ?_) fun w _ => hm w
    exact MajorantFiniteness.majorantNormSq_nonneg₃ _ (std_neg (hs.dom m) w) _

end SemidefiniteMonodromy
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace SemidefiniteMonodromy
open MajorantStandardSequence MajorantFiniteness
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem nrm_chain {g₀ p : GL RankFourIndex F} (hg : IsUni g₀) (hp : IsUni p) {Zs : Frame₃ F} {ζ h : PlacewiseMatrixTwo F} (hh : detProd h ≠ 0)
    (heq : actF p.val Zs = changeFrame₃ (actF g₀.val (standardFrame₂ ζ)) h) {x y : RankFourIndex → F} (hxy : p.val *ᵥ x = g₀.val *ᵥ y) :
    nrmF Zs x = nrmF (standardFrame₂ ζ) y := by
  rw [← nrm_act hp Zs x, heq, hxy, nrm_inv hg _ hh]

theorem mulVec_inv (a : GL RankFourIndex F) (v : RankFourIndex → F) : a.val *ᵥ (a⁻¹.val *ᵥ v) = v := by
  rw [mulVec_mulVec, val_mul_inv, one_mulVec]
theorem inv_mulVec (a : GL RankFourIndex F) (v : RankFourIndex → F) : a⁻¹.val *ᵥ (a.val *ᵥ v) = v := by
  rw [mulVec_mulVec, val_inv_mul, one_mulVec]

def conjugateToStandardCusp (g₀ p : GL RankFourIndex F) (E : Matrix RankFourIndex RankFourIndex F) : Matrix RankFourIndex RankFourIndex F :=
  (p⁻¹ * g₀)⁻¹.val * E * (p⁻¹ * g₀).val

theorem mulVec_conjugateToStandardCusp (g₀ p : GL RankFourIndex F) (E : Matrix RankFourIndex RankFourIndex F) (t : RankFourIndex → F) :
    g₀.val *ᵥ (conjugateToStandardCusp g₀ p E *ᵥ t) = p.val *ᵥ (E *ᵥ (p⁻¹.val *ᵥ (g₀.val *ᵥ t))) := by
  unfold conjugateToStandardCusp
  rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, mulVec_inv]

theorem move_cusp (hSS : TStdShort F) {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ}
    (hA : Arith Γ Λ n) {γ : GL RankFourIndex F} (hγ : γ ∈ Γ) (hM : IsUnitaryMonodromy₂ (γ.val - 1)) {g₀ : GL RankFourIndex F} (hg₀ : IsUni g₀)
    {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} (hs : IsStandardSeq ζ δ) (Zs : ℕ → Frame₃ F) (p : ℕ → GL RankFourIndex F) (hp : ∀ m, p m ∈ Γ)
    (h : ℕ → PlacewiseMatrixTwo F) (hh : ∀ m, detProd (h m) ≠ 0)
    (heq : ∀ m, actF (p m).val (Zs m) = changeFrame₃ (actF g₀.val (standardFrame₂ (ζ m))) (h m))
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0)) (hρ0 : ∀ m, 0 ≤ ρ m)
    (hop : ∀ᶠ m in atTop, ∀ v, nrmF (Zs m) ((γ.val - 1) *ᵥ v) ≤ ρ m * nrmF (Zs m) v) :
    ∃ m, ∀ v, ((p m).val * (γ.val - 1) * (p m)⁻¹.val) *ᵥ v ∈ cuspSubspace₂ g₀ δ.isSome := by
  classical
  obtain ⟨wt⟩ := exists_place (F := F)
  set E := γ.val - 1 with hE
  set Λ₀ : Submodule (𝓞 F) (RankFourIndex → F) := Λ.map (g₀⁻¹.val.mulVecLin.restrictScalars (𝓞 F)) with hΛ₀
  have hfg : Λ₀.FG := hA.fg.map _
  have hmem : ∀ t, g₀.val *ᵥ t ∈ Λ → t ∈ Λ₀ := fun t ht => ⟨_, ht, inv_mulVec g₀ t⟩
  obtain ⟨c, hc, hlow⟩ := (hSS Λ₀ ζ δ hfg hs).2
  have hun : ∀ m, IsUni (p m) := fun m => hA.uni _ (hp m)
  have key : ∀ t, g₀.val *ᵥ t ∈ Λ → (∃ K : ℝ, ∀ᶠ m in atTop, nrmF (standardFrame₂ (ζ m)) t ≤ K) →
      ∀ᶠ m in atTop, conjugateToStandardCusp g₀ (p m) E *ᵥ t ∈ standardIsotropicSubspace₂ F δ.isSome := by
    rintro t ht ⟨K, hK⟩
    have hsmall : ∀ᶠ m in atTop, ρ m * K < c := by
      have := hρ.mul_const K
      rw [zero_mul] at this
      exact this.eventually_lt_const hc
    filter_upwards [hlow, hK, hop, hsmall] with m h1 h2 h3 h4
    by_contra hnot
    set v := (p m)⁻¹.val *ᵥ (g₀.val *ᵥ t) with hv
    have hvΛ : v ∈ Λ := lat_pres hA (Γ.inv_mem (hp m)) ht
    have hEv : E *ᵥ v ∈ Λ := by
      rw [hE, sub_mulVec, one_mulVec]
      exact Λ.sub_mem (lat_pres hA hγ hvΛ) hvΛ
    have hin : conjugateToStandardCusp g₀ (p m) E *ᵥ t ∈ Λ₀ := hmem _ (by
      rw [mulVec_conjugateToStandardCusp]; exact lat_pres hA (hp m) hEv)
    have n1 : nrmF (Zs m) v = nrmF (standardFrame₂ (ζ m)) t := nrm_chain hg₀ (hun m) (hh m) (heq m) (mulVec_inv _ _)
    have n2 : nrmF (Zs m) (E *ᵥ v) = nrmF (standardFrame₂ (ζ m)) (conjugateToStandardCusp g₀ (p m) E *ᵥ t) :=
      nrm_chain hg₀ (hun m) (hh m) (heq m) (mulVec_conjugateToStandardCusp g₀ (p m) E t).symm
    have h5 := h1 _ hin hnot
    have h6 := h3 v
    rw [n1, n2] at h6
    have h7 : ρ m * nrmF (standardFrame₂ (ζ m)) t ≤ ρ m * K := mul_le_mul_of_nonneg_left h2 (hρ0 m)
    linarith
  have basis : ∀ j : RankFourIndex, j ≠ Sum.inr 0 → (j = Sum.inr 1 → δ.isSome = true) →
      ∀ᶠ m in atTop, conjugateToStandardCusp g₀ (p m) E *ᵥ bas j ∈ standardIsotropicSubspace₂ F δ.isSome := by
    intro j hj0 hj1
    obtain ⟨d, hd, hdΛ⟩ := den_span hA.span (g₀.val *ᵥ bas j)
    have hdF : (d : F) ≠ 0 := by simpa using hd
    have hdv : ∀ x : RankFourIndex → F, d • x = (d : F) • x := fun x => rfl
    rw [hdv, ← mulVec_smul] at hdΛ
    have hb := std_bdd hs ((d : F) • bas j) (by simp [bas, Pi.single_apply, hj0.symm]) (fun hf => by
      have : j ≠ Sum.inr 1 := fun e => by simp [hj1 e] at hf
      simp [bas, Pi.single_apply, this.symm])
    filter_upwards [key _ hdΛ hb] with m hm
    rw [mulVec_smul] at hm
    have := (standardIsotropicSubspace₂ F δ.isSome).smul_mem (d : F)⁻¹ hm
    rwa [inv_smul_smul₀ hdF] at this
  obtain ⟨m, h0, h1, h2⟩ := ((basis (Sum.inl 0) (by simp) (by simp)).and
    ((basis (Sum.inl 1) (by simp) (by simp)).and
      (show ∀ᶠ m in atTop, δ.isSome = true → conjugateToStandardCusp g₀ (p m) E *ᵥ bas (Sum.inr 1) ∈ standardIsotropicSubspace₂ F δ.isSome by
        by_cases hd : δ.isSome = true
        · filter_upwards [basis (Sum.inr 1) (by simp) (fun _ => hd)] with m hm _ using hm
        · exact Eventually.of_forall fun m e => absurd e hd))).exists
  refine ⟨m, fun v => ?_⟩
  have hk : IsUni ((p m)⁻¹ * g₀) := uni_prod (uni_inverse (hun m)) hg₀
  have hw := (hM.conj hk).wide wt δ.isSome h0 h1 h2 (g₀⁻¹.val *ᵥ v)
  have e : g₀.val *ᵥ (conjugateToStandardCusp g₀ (p m) E *ᵥ (g₀⁻¹.val *ᵥ v)) = ((p m).val * E * (p m)⁻¹.val) *ᵥ v := by
    rw [mulVec_conjugateToStandardCusp, mulVec_inv, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [← e, mem_cusp]
  exact hw

end SemidefiniteMonodromy
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace SemidefiniteMonodromy
open MajorantStandardSequence MajorantFiniteness
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem std_cont (g : GL RankFourIndex F) : Continuous fun ζ : PlacewiseMatrixTwo F => actF g.val (standardFrame₂ ζ) := by
  refine continuous_pi fun w => continuous_const.matrix_mul ?_
  refine continuous_matrix fun i j => ?_
  rcases i with i | i
  · exact (continuous_apply_apply i j).comp (continuous_apply w)
  · exact continuous_const

theorem norm_le_familySup {M : ℕ} (s : Fin M → Frame₃ F → ℂ) (Z : Frame₃ F) (j : Fin M) : ‖s j Z‖ ≤ familySup s Z :=
  le_ciSup (f := fun i => ‖s i Z‖) (Set.finite_range _).bddAbove j

theorem tendsto_of_pow {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {m : ℕ}
    (h : Tendsto (fun i => a i ^ m) atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro e he
  filter_upwards [h (e ^ m) (by positivity)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (ha i) m)] at hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha i)]
  exact lt_of_pow_lt_pow_left₀ m he.le hi

theorem series_ratio {Γ Γ' : Subgroup (GL RankFourIndex F)} (hle : Γ' ≤ Γ) {k m M : ℕ} {s : Fin M → Frame₃ F → ℂ}
    (hs : ∀ j, IsHermitianModularForm Γ k (s j)) {e : Frame₃ F → ℂ} (he : IsHermitianModularForm Γ' (k * m) e) {ε : ℝ} (hε : 0 < ε) {Z G : Frame₃ F} (hZ : IsNeg Z)
    (hG : IsNeg G) {q : GL RankFourIndex F} (hq : q ∈ Γ') {h : PlacewiseMatrixTwo F} (hh : detProd h ≠ 0) (heq : actF q.val Z = changeFrame₃ G h)
    (hlow : ε * familySup s Z ^ m ≤ ‖e Z‖) (j : Fin M) : ε * ‖s j G‖ ^ m ≤ ‖e G‖ := by
  have a1 : e Z = e (changeFrame₃ G h) := by rw [← heq]; exact (he.inv q hq Z hZ).symm
  have a2 := he.hom G h hG hh
  have b1 : s j Z = s j (changeFrame₃ G h) := by rw [← heq]; exact ((hs j).inv q (hle hq) Z hZ).symm
  have b2 := (hs j).hom G h hG hh
  rw [← a2, ← a1, norm_mul, norm_pow]
  rw [← b2, ← b1, norm_mul, norm_pow]
  have hD := norm_nonneg (detProd h)
  have h1 : ‖s j Z‖ ^ m ≤ familySup s Z ^ m := pow_le_pow_left₀ (norm_nonneg _) (norm_le_familySup s Z j) m
  calc ε * (‖detProd h‖ ^ k * ‖s j Z‖) ^ m = ‖detProd h‖ ^ (k * m) * (ε * ‖s j Z‖ ^ m) := by
        rw [mul_pow, ← pow_mul]; ring
    _ ≤ ‖detProd h‖ ^ (k * m) * ‖e Z‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (mul_le_mul_of_nonneg_left h1 hε.le).trans hlow

theorem cusp_found (hSS : TStdShort F) (hSieg : TSiegA F) (hEis : EisensteinModerateGrowth₂ F) (hBV : SeriesBoundaryValues₂ F)
    {Γ Γ' : Subgroup (GL RankFourIndex F)} {Λ Λ' : Submodule (𝓞 F) (RankFourIndex → F)} {n n' : ℕ} (hA : Arith Γ Λ n) (hA' : Arith Γ' Λ' n')
    (hle : Γ' ≤ Γ) {k m M : ℕ} {s : Fin M → Frame₃ F → ℂ} (hs : IsBoundedBelowFormFamily Γ k s) {L : Matrix RankFourIndex (Fin 2) F} (hL : IsSemi L)
    (hw : IsWt (k * m)) (Zx : ℕ → Frame₃ F) (hneg : ∀ i, IsNeg (Zx i)) (hnl : NoLimR Γ Zx) {ε : ℝ} (hε : 0 < ε)
    (hlow : ∀ i, ε * familySup s (Zx i) ^ m ≤ ‖poincareEisenstein Γ' L (k * m) (Zx i)‖) {γ : GL RankFourIndex F} (hγ : γ ∈ Γ) (hM : IsUnitaryMonodromy₂ (γ.val - 1))
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0)) (hρ0 : ∀ i, 0 ≤ ρ i)
    (hop : ∀ᶠ i in atTop, ∀ v, nrmF (Zx i) ((γ.val - 1) *ᵥ v) ≤ ρ i * nrmF (Zx i) v) :
    ∃ δ₁ ∈ Γ', ∀ v, (δ₁.val * (γ.val - 1) * δ₁⁻¹.val) *ᵥ v ∈ planeRadical₂ L := by
  classical
  obtain ⟨G₀, S, hS⟩ := hSieg Γ' Λ' n' hA'
  have hcov := fun i => hS.cov (Zx i) (hneg i)
  choose q hq gi hgi ζ hζ h hh heq using hcov
  obtain ⟨g₀, hg₀, hfreq⟩ : ∃ g₀ ∈ G₀, ∃ᶠ i in atTop, gi i = g₀ := by
    by_contra hcon
    push Not at hcon
    have : ∀ᶠ i in atTop, ∀ g ∈ G₀, gi i ≠ g := (Finset.eventually_all G₀).2 fun g hg => by
      have := hcon g hg
      simpa [Filter.Frequently] using this
    obtain ⟨i, hi⟩ := this.exists
    exact hi _ (hgi i) rfl
  obtain ⟨φ, hφ, hφg⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨φ₂, hφ₂, hcase⟩ := hS.sub (ζ ∘ φ) (fun m => hζ _)
  set Φ := φ ∘ φ₂ with hΦd
  have hΦ : StrictMono Φ := hφ.comp hφ₂
  have hgΦ : ∀ i, gi (Φ i) = g₀ := fun i => hφg _
  have hug := hS.uni g₀ hg₀
  have heqΦ : ∀ i, actF (q (Φ i)).val (Zx (Φ i)) = changeFrame₃ (actF g₀.val (standardFrame₂ (ζ (Φ i)))) (h (Φ i)) := fun i => by
    rw [heq, hgΦ]
  rcases hcase with ⟨ζ₀, hd, hlim⟩ | ⟨δ, hstd⟩
  · exfalso
    have hplace : ∀ i w, IsUnit (h (Φ i) w).det := fun i w => isUnit_iff_ne_zero.mpr (det_place (hh _) w)
    refine hnl (actF g₀.val (standardFrame₂ ζ₀)) Φ (fun i => q (Φ i)) (fun i w => (h (Φ i) w)⁻¹)
      (act_neg hug (std_neg hd)) hΦ (fun i => hle (hq _)) (fun i => ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun w _ => (Matrix.isUnit_nonsing_inv_det _ (hplace i w)).ne_zero
    · have e : ∀ i, changeFrame₃ (actF (q (Φ i)).val (Zx (Φ i))) (fun w => (h (Φ i) w)⁻¹) = actF g₀.val (standardFrame₂ (ζ (Φ i))) := by
        intro i
        rw [heqΦ]
        funext w
        exact Matrix.mul_nonsing_inv_cancel_right _ _ (hplace i w)
      simp only [e]
      exact ((std_cont g₀).tendsto ζ₀).comp hlim
  · have hstd' : IsStandardSeq (ζ ∘ Φ) δ := hstd
    have hE := (hEis hSieg Γ' Λ' n' hA' L hL (k * m) hw).1
    have hnon : ¬ Tendsto (fun i => poincareEisenstein Γ' L (k * m) (actF g₀.val (standardFrame₂ ((ζ ∘ Φ) i)))) atTop (𝓝 0) := by
      intro hz
      obtain ⟨j, hj⟩ := hs.boundary₂ g₀ hug (ζ ∘ Φ) δ hstd'
      apply hj
      have hb : ∀ i, ε * ‖s j (actF g₀.val (standardFrame₂ ((ζ ∘ Φ) i)))‖ ^ m ≤ ‖poincareEisenstein Γ' L (k * m) (actF g₀.val (standardFrame₂ ((ζ ∘ Φ) i)))‖ :=
        fun i => series_ratio hle hs.mf hE hε (hneg (Φ i)) (act_neg hug (std_neg (std_dom hstd' i))) (hq (Φ i)) (hh (Φ i))
          (heqΦ i) (hlow (Φ i)) j
      have h1 : Tendsto (fun i => ‖s j (actF g₀.val (standardFrame₂ ((ζ ∘ Φ) i)))‖ ^ m) atTop (𝓝 0) := by
        have h2 := (hz.norm.const_mul ε⁻¹)
        simp only [norm_zero, mul_zero] at h2
        refine squeeze_zero (fun i => by positivity) (fun i => ?_) h2
        rw [le_inv_mul_iff₀ hε]
        exact hb i
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_pow (fun i => norm_nonneg _) h1)
    obtain ⟨γ'', hγ'', hc⟩ := (hBV Γ' Λ' n' hA' L hL (k * m) hw).2 g₀ hug (ζ ∘ Φ) δ hstd' hnon
    obtain ⟨mm, hmm⟩ := move_cusp hSS hA hγ hM hug hstd' (Zx ∘ Φ) (q ∘ Φ) (fun i => hle (hq _)) (h ∘ Φ) (fun i => hh _)
      heqΦ (ρ ∘ Φ) (hρ.comp hΦ.tendsto_atTop) (fun i => hρ0 _) (hΦ.tendsto_atTop.eventually hop)
    refine ⟨γ'' * q (Φ mm), Γ'.mul_mem hγ'' (hq _), fun v => ?_⟩
    apply hc
    refine Submodule.mem_map.2 ⟨_, hmm (γ''⁻¹.val *ᵥ v), ?_⟩
    simp only [mulVecLin_apply, Function.comp]
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mulVec_mulVec, Matrix.mul_assoc]

end SemidefiniteMonodromy
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace SemidefiniteMonodromy
open MajorantStandardSequence MajorantFiniteness
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem majorantNormSq_smul₃ (z : Matrix RankFourIndex (Fin 2) ℂ) (c : ℂ) (x : RankFourIndex → ℂ) : majorantNormSq₂ z (c • x) = ‖c‖ ^ 2 * majorantNormSq₂ z x := by
  unfold majorantNormSq₂
  rw [mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def,
    Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem nrm_scale (d : F) (hd : d ≠ 0) : ∃ D : ℝ, 0 < D ∧ ∀ (Z : Frame₃ F) (v : RankFourIndex → F), nrmF Z (d • v) = D * nrmF Z v := by
  refine ⟨∏ w : InfinitePlace F, ‖w.embedding d‖ ^ 2, Finset.prod_pos fun w _ => ?_, fun Z v => ?_⟩
  · have : w.embedding d ≠ 0 := by simpa using hd
    have := norm_pos_iff.mpr this
    positivity
  · unfold nrmF
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    have : (fun i => w.embedding ((d • v) i)) = w.embedding d • fun i => w.embedding (v i) := by
      funext i; simp
    rw [this, majorantNormSq_smul₃]

theorem lat_into {Λ Λ₁ : Submodule (𝓞 F) (RankFourIndex → F)} (hs : Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤) (hf : Λ₁.FG) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ v ∈ Λ₁, d • v ∈ Λ := by
  classical
  obtain ⟨S, rfl⟩ := hf
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun v hv => by simp at hv; simp [hv]⟩
  | insert a S ha ih =>
    obtain ⟨d, hd, hS⟩ := ih
    obtain ⟨d', hd', hda⟩ := den_span hs a
    refine ⟨d * d', mul_ne_zero hd hd', fun v hv => ?_⟩
    rw [Finset.coe_insert, Submodule.mem_span_insert] at hv
    obtain ⟨c, z, hz, rfl⟩ := hv
    rw [smul_add]
    refine Λ.add_mem ?_ ?_
    · have : (d * d') • c • a = (d * c) • d' • a := by
        simp only [smul_smul]; congr 1; ring
      rw [this]
      exact Λ.smul_mem _ hda
    · have : (d * d') • z = d' • d • z := by
        simp only [smul_smul]; congr 1; ring
      rw [this]
      exact Λ.smul_mem _ (hS z hz)

theorem nrm_nonneg {Z : Frame₃ F} (hZ : IsNeg Z) (v : RankFourIndex → F) : 0 ≤ nrmF Z v :=
  Finset.prod_nonneg fun w _ => MajorantFiniteness.majorantNormSq_nonneg₃ _ (hZ w) _

theorem fam_growth {Λ₁ : Submodule (𝓞 F) (RankFourIndex → F)} {k M : ℕ} {s : Fin M → Frame₃ F → ℂ} (h : ∀ i, HasModerateGrowth₂ Λ₁ k (s i)) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ Z, IsNeg Z → ∀ H : ℝ, 1 ≤ H → (∀ v ∈ Λ₁, v ≠ 0 → 1 ≤ H * nrmF Z v) →
      ∀ i, ‖s i Z‖ ^ 2 * petF Z ^ k ≤ C * H ^ c := by
  choose C c hb using h
  refine ⟨∑ i, max (C i) 0, ∑ i, max (c i) 0, Finset.sum_nonneg fun i _ => le_max_right _ _,
    Finset.sum_nonneg fun i _ => le_max_right _ _, fun Z hZ H hH hv i => (hb i Z hZ H hH hv).trans ?_⟩
  have h1 : C i ≤ ∑ i, max (C i) 0 := (le_max_left _ _).trans
    (Finset.single_le_sum (f := fun i => max (C i) 0) (fun j _ => le_max_right _ _) (Finset.mem_univ i))
  have h2 : c i ≤ ∑ i, max (c i) 0 := (le_max_left _ _).trans
    (Finset.single_le_sum (f := fun i => max (c i) 0) (fun j _ => le_max_right _ _) (Finset.mem_univ i))
  have h3 : H ^ c i ≤ H ^ ∑ i, max (c i) 0 := Real.rpow_le_rpow_of_exponent_le hH h2
  have h4 : 0 < H ^ c i := Real.rpow_pos_of_pos (by linarith) _
  have h5 : 0 ≤ ∑ i, max (C i) 0 := Finset.sum_nonneg fun i _ => le_max_right _ _
  calc C i * H ^ c i ≤ (∑ i, max (C i) 0) * H ^ c i := mul_le_mul_of_nonneg_right h1 h4.le
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 h5

theorem moderateGrowth_of_le_familySup_pow {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (hsp : Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤)
    {k e M : ℕ} {s : Fin M → Frame₃ F → ℂ} (hs : IsBoundedBelowFormFamily Γ k s) {f : Frame₃ F → ℂ}
    (hb : ∃ C : ℝ, ∀ Z, IsNeg Z → ‖f Z‖ ≤ C * familySup s Z ^ e) : HasModerateGrowth₂ Λ (k * e) f := by
  obtain ⟨Λ₁, hfg, -, hmod⟩ := hs.mod
  obtain ⟨Cf, hCf⟩ := hb
  obtain ⟨C, c, hC, hc, hG⟩ := fam_growth hmod
  obtain ⟨d, hd, hdΛ⟩ := lat_into hsp hfg
  have hdF : (d : F) ≠ 0 := by simpa using hd
  obtain ⟨D, hD, hDn⟩ := nrm_scale (d : F) hdF
  set D' := max D 1 with hD'
  have hD1 : 1 ≤ D' := le_max_right _ _
  refine ⟨Cf ^ 2 * (C * D' ^ c) ^ e, c * e, fun Z hZ H hH hv => ?_⟩
  have hH0 : 0 < H := by linarith
  have hv1 : ∀ v ∈ Λ₁, v ≠ 0 → 1 ≤ (H * D') * nrmF Z v := by
    intro v hv' h0
    have h1 : d • v ≠ 0 := by
      intro h2
      have : (d : F) • v = 0 := h2
      rcases smul_eq_zero.mp this with h3 | h3
      · exact hdF h3
      · exact h0 h3
    have h2 := hv _ (hdΛ v hv') h1
    have h3 : nrmF Z (d • v) = D * nrmF Z v := hDn Z v
    rw [h3] at h2
    have h4 := nrm_nonneg hZ v
    have h5 : H * (D * nrmF Z v) ≤ H * D' * nrmF Z v := by
      have : D * nrmF Z v ≤ D' * nrmF Z v := mul_le_mul_of_nonneg_right (le_max_left _ _) h4
      calc _ ≤ H * (D' * nrmF Z v) := mul_le_mul_of_nonneg_left this hH0.le
        _ = _ := by ring
    linarith
  have hH1 : 1 ≤ H * D' := by nlinarith
  have hall := hG Z hZ (H * D') hH1 hv1
  obtain ⟨i₀⟩ : Nonempty (Fin M) := by
    obtain ⟨i, -⟩ := hs.int Z hZ
    exact ⟨i⟩
  have : Nonempty (Fin M) := ⟨i₀⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖s i Z‖)
  have hsup : familySup s Z = ‖s j Z‖ := hj.symm
  have hp := (DiscMaximumDecay.peterssonFactor_pos_of_isNeg₂ hZ).le
  have h1 : ‖f Z‖ ^ 2 ≤ Cf ^ 2 * ‖s j Z‖ ^ (2 * e) := by
    have := pow_le_pow_left₀ (norm_nonneg _) (hCf Z hZ) 2
    rw [hsup] at this
    calc _ ≤ (Cf * ‖s j Z‖ ^ e) ^ 2 := this
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm e 2]
  have h2 : (‖s j Z‖ ^ 2 * petF Z ^ k) ^ e ≤ (C * (H * D') ^ c) ^ e :=
    pow_le_pow_left₀ (by positivity) (hall j) e
  have e1 : (H * D') ^ c = H ^ c * D' ^ c := Real.mul_rpow hH0.le (by linarith)
  have e2 : H ^ (c * (e : ℝ)) = (H ^ c) ^ e := by rw [Real.rpow_mul hH0.le, Real.rpow_natCast]
  calc ‖f Z‖ ^ 2 * petF Z ^ (k * e) ≤ Cf ^ 2 * ‖s j Z‖ ^ (2 * e) * petF Z ^ (k * e) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Cf ^ 2 * (‖s j Z‖ ^ 2 * petF Z ^ k) ^ e := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ Cf ^ 2 * (C * (H * D') ^ c) ^ e := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [e1, e2, mul_pow C, mul_pow (H ^ c), mul_pow C]; ring

end SemidefiniteMonodromy
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace SemidefiniteMonodromy
open MajorantStandardSequence MajorantFiniteness
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem peterssonFactor_act_unitary₃ {g : GL RankFourIndex F} (hg : IsUni g) (Z : Frame₃ F) : petF (actF g.val Z) = petF Z := by
  unfold petF
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [actF]
  rw [form_act _ (MajorantStandardSequence.uni_place hg w)]

theorem act_mul (A B : Matrix RankFourIndex RankFourIndex F) (Z : Frame₃ F) : actF (A * B) Z = actF A (actF B Z) := by
  funext w
  simp only [actF]
  rw [Matrix.map_mul, Matrix.mul_assoc]

theorem act_chg (A : Matrix RankFourIndex RankFourIndex F) (Z : Frame₃ F) (h : PlacewiseMatrixTwo F) : actF A (changeFrame₃ Z h) = changeFrame₃ (actF A Z) h := by
  funext w
  simp only [actF, changeFrame₃]
  rw [Matrix.mul_assoc]

theorem act_diff (g : Matrix RankFourIndex RankFourIndex F) {Zf : ℂ → Frame₃ F} {s : Set ℂ} (h : DifferentiableOn ℂ Zf s) :
    DifferentiableOn ℂ (fun u => actF g (Zf u)) s := by
  let _ : NormedAddCommGroup (Matrix RankFourIndex (Fin 2) ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix RankFourIndex (Fin 2) ℂ) := Matrix.normedSpace
  let L : Frame₃ F →ₗ[ℂ] Frame₃ F :=
    { toFun := actF g
      map_add' := fun a b => by funext w; simp [actF, Matrix.mul_add]
      map_smul' := fun c a => by funext w; simp [actF] }
  exact (LinearMap.toContinuousLinearMap L).differentiable.comp_differentiableOn h

theorem aff_comp {Zf : ℂ → Frame₃ F} {t s : Set ℂ} (hZ : DifferentiableOn ℂ Zf t) (a b : ℂ) (hm : ∀ u ∈ s, a * u + b ∈ t) :
    DifferentiableOn ℂ (fun u => Zf (a * u + b)) s := by
  let _ : NormedAddCommGroup (Matrix RankFourIndex (Fin 2) ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix RankFourIndex (Fin 2) ℂ) := Matrix.normedSpace
  have hL : Differentiable ℂ fun u : ℂ => a * u + b := by fun_prop
  intro u hu
  exact DifferentiableWithinAt.comp (t := t) u (hZ _ (hm u hu)) (hL u).differentiableWithinAt hm

theorem scaled_arc {Z : ℂ → Frame₃ F} {γ : GL RankFourIndex F} {p : ℝ} (hp : 0 < p) (hZ : DifferentiableOn ℂ Z {v | 0 < v.im})
    (hn : ∀ v : ℂ, 0 < v.im → IsNeg (Z v))
    (hm : ∀ v : ℂ, 0 < v.im → ∃ h, detProd h ≠ 0 ∧ Z (v + p) = changeFrame₃ (actF γ.val (Z v)) h) :
    IsArc (fun u => Z ((p : ℂ) * u)) 0 γ.val := by
  have him : ∀ u : ℂ, ((p : ℂ) * u).im = p * u.im := fun u => by simp
  refine ⟨?_, fun u hu => hn _ ?_, fun u hu => ?_⟩
  · refine (aff_comp hZ (p : ℂ) 0 fun u hu => ?_).congr fun u _ => by simp
    have hu' : 0 < u.im := hu
    show 0 < ((p : ℂ) * u + 0).im
    rw [add_zero, him]; positivity
  · rw [him]; positivity
  · obtain ⟨h, hh, e⟩ := hm ((p : ℂ) * u) (by rw [him]; positivity)
    refine ⟨h, hh, ?_⟩
    have e1 : (p : ℂ) * (u + 1) = (p : ℂ) * u + p := by ring
    show Z ((p : ℂ) * (u + 1)) = _
    rw [e1]; exact e

theorem moved_arc {Zf : ℂ → Frame₃ F} {γ δ₁ : GL RankFourIndex F} (ha : IsArc Zf 0 γ.val) (hδ : IsUni δ₁) (j : ℤ) :
    IsArc (fun u => actF δ₁.val (Zf (u + j))) 0 (δ₁ * γ * δ₁⁻¹).val := by
  have him : ∀ u : ℂ, (u + (j : ℂ)).im = u.im := fun u => by simp
  refine ⟨?_, fun u hu => act_neg hδ (ha.neg _ (by rw [him]; exact hu)), fun u hu => ?_⟩
  · refine act_diff _ ((aff_comp ha.hol 1 (j : ℂ) fun u hu => ?_).congr fun u _ => by simp)
    show 0 < (1 * u + (j : ℂ)).im
    simpa using hu
  · obtain ⟨h, hh, e⟩ := ha.mon (u + j) (by rw [him]; exact hu)
    refine ⟨h, hh, ?_⟩
    have e1 : u + 1 + (j : ℂ) = u + j + 1 := by ring
    have e2 : (δ₁ * γ * δ₁⁻¹).val * δ₁.val = δ₁.val * γ.val := by
      rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, val_inv_mul, Matrix.mul_one]
    show actF δ₁.val (Zf (u + 1 + j)) = changeFrame₃ (actF (δ₁ * γ * δ₁⁻¹).val (actF δ₁.val (Zf (u + j)))) h
    rw [e1, e, act_chg, ← act_mul, ← act_mul, e2]

theorem sq_mul_pow_le_of_lower_upper_bounds {k e : ℕ} {R P S c₂ Q : ℝ} (hS : 0 ≤ S) (hc : 0 < c₂)
    (hlow : c₂ ≤ S ^ 2 * P ^ k) (hq : R ^ 2 * P ^ (k * e) ≤ Q) : R ^ 2 * c₂ ^ e ≤ Q * S ^ (2 * e) := by
  have h1 : c₂ ^ e ≤ (S ^ 2 * P ^ k) ^ e := pow_le_pow_left₀ hc.le hlow e
  calc R ^ 2 * c₂ ^ e ≤ R ^ 2 * (S ^ 2 * P ^ k) ^ e := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = R ^ 2 * P ^ (k * e) * S ^ (2 * e) := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hq (by positivity)

theorem decay_bound {a b C c' c₂ : ℝ} (hκ : 0 < a - 2 * b) (hc : 0 < c₂) (e : ℕ) :
    ∃ A Y : ℝ, 0 ≤ A ∧ 1 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → ∀ R S : ℝ, 0 ≤ R → 0 ≤ S →
      R ^ 2 * c₂ ^ e ≤ C * y ^ c' * Real.exp (-a * y) * S ^ (2 * e) → R ≤ A * Real.exp (-b * y) * S ^ e := by
  have hT := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero c' (a - 2 * b) hκ
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.1 (hT.eventually_le_const one_pos)
  set A := Real.sqrt (max C 0 / c₂ ^ e) with hA
  have hc2 : 0 < c₂ ^ e := pow_pos hc e
  have hA2 : A ^ 2 = max C 0 / c₂ ^ e := Real.sq_sqrt (div_nonneg (le_max_right _ _) hc2.le)
  refine ⟨A, max Y₀ 1, Real.sqrt_nonneg _, le_max_right _ _, fun y hy R S hR hS h => ?_⟩
  have hy1 : 1 ≤ y := (le_max_right _ _).trans hy
  have hb := hY₀ y ((le_max_left _ _).trans hy)
  have hy0 : 0 < y := by linarith
  have hr : 0 ≤ y ^ c' := Real.rpow_nonneg hy0.le _
  have e1 : Real.exp (-a * y) = Real.exp (-(a - 2 * b) * y) * Real.exp (-b * y) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hE := Real.exp_pos (-b * y)
  have hE2 := Real.exp_pos (-(a - 2 * b) * y)
  have h1 : C * y ^ c' * Real.exp (-a * y) ≤ max C 0 * Real.exp (-b * y) ^ 2 := by
    rw [e1]
    have h2 : y ^ c' * Real.exp (-(a - 2 * b) * y) ≤ 1 := hb
    have h3 : C * (y ^ c' * Real.exp (-(a - 2 * b) * y)) ≤ max C 0 * 1 :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h2 (le_max_right _ _))
    calc _ = (C * (y ^ c' * Real.exp (-(a - 2 * b) * y))) * Real.exp (-b * y) ^ 2 := by ring
      _ ≤ (max C 0 * 1) * Real.exp (-b * y) ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring
  have h4 : R ^ 2 * c₂ ^ e ≤ max C 0 * Real.exp (-b * y) ^ 2 * S ^ (2 * e) :=
    h.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  have h5 : R ^ 2 ≤ (A * Real.exp (-b * y) * S ^ e) ^ 2 := by
    rw [mul_pow, mul_pow, hA2, ← pow_mul, mul_comm e 2]
    rw [show max C 0 / c₂ ^ e * Real.exp (-b * y) ^ 2 * S ^ (2 * e) =
      max C 0 * Real.exp (-b * y) ^ 2 * S ^ (2 * e) / c₂ ^ e by ring, le_div_iff₀ hc2]
    exact h4
  exact (pow_le_pow_iff_left₀ hR (by positivity) (by norm_num)).1 h5

end SemidefiniteMonodromy
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace SemidefiniteMonodromy
open MajorantStandardSequence MajorantFiniteness
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem fin_comb {p B N : ℝ} (hp : 0 < p) {e : ℕ} (G Sp : ℂ → ℝ) (x : ℕ → ℂ) (hS : ∀ i, 0 < Sp (x i))
    (hx : ∀ i, |(x i).re| ≤ B) (hxi : Tendsto (fun i => (x i).im) atTop atTop)
    (hj : ∀ j : ℤ, ∃ A Y : ℝ, 0 ≤ A ∧ ∀ x' : ℂ, Y ≤ x'.im → |x'.re / p - j| ≤ 1 →
      G x' ≤ A * Real.exp (-N * x'.im) * Sp x' ^ e) :
    ∃ C : ℝ, ∀ i, G (x i) ≤ C * Real.exp (-N * (x i).im) * Sp (x i) ^ e := by
  choose A Y hA hY using hj
  set J : ℤ := ⌈B / p⌉ + 1 with hJ
  set S := Finset.Icc (-J) J with hSd
  set A₀ := ∑ j ∈ S, A j with hA₀
  set Y₀ := ∑ j ∈ S, |Y j| with hY₀
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hxi.eventually_ge_atTop Y₀)
  set den : ℕ → ℝ := fun i => Real.exp (-N * (x i).im) * Sp (x i) ^ e with hden
  have hd : ∀ i, 0 < den i := fun i => mul_pos (Real.exp_pos _) (pow_pos (hS i) e)
  set C₁ := ∑ i ∈ Finset.range i₀, |G (x i)| / den i with hC₁
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hd i).le
  have hA₀0 : 0 ≤ A₀ := Finset.sum_nonneg fun j _ => hA j
  refine ⟨A₀ + C₁, fun i => ?_⟩
  rw [mul_assoc]
  by_cases hi : i < i₀
  · have h1 : |G (x i)| / den i ≤ C₁ :=
      Finset.single_le_sum (f := fun i => |G (x i)| / den i) (fun a _ => div_nonneg (abs_nonneg _) (hd a).le)
        (Finset.mem_range.2 hi)
    have h2 : |G (x i)| ≤ C₁ * den i := (div_le_iff₀ (hd i)).1 h1
    calc G (x i) ≤ |G (x i)| := le_abs_self _
      _ ≤ C₁ * den i := h2
      _ ≤ (A₀ + C₁) * den i := mul_le_mul_of_nonneg_right (by linarith) (hd i).le
  · have hge := hi₀ i (not_lt.1 hi)
    set r := (x i).re / p with hr
    set j := round r with hjd
    have hr1 : |r - j| ≤ 1 / 2 := abs_sub_round r
    have hrB : |r| ≤ B / p := by
      rw [hr, abs_div, abs_of_pos hp]
      exact div_le_div_of_nonneg_right (hx i) hp.le
    have hc := Int.le_ceil (B / p)
    have hb := abs_le.1 hrB
    have hb1 := abs_le.1 hr1
    have hjS : j ∈ S := by
      rw [hSd, Finset.mem_Icc]
      constructor
      · have : ((-J : ℤ) : ℝ) ≤ (j : ℝ) := by
          rw [hJ]; push_cast; linarith
        exact_mod_cast this
      · have : (j : ℝ) ≤ ((J : ℤ) : ℝ) := by
          rw [hJ]; push_cast; linarith
        exact_mod_cast this
    have hYj : Y j ≤ Y₀ := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |Y j|) (fun _ _ => abs_nonneg _) hjS)
    have hAj : A j ≤ A₀ := Finset.single_le_sum (f := A) (fun a _ => hA a) hjS
    have := hY j (x i) (hYj.trans hge) (hr1.trans (by norm_num))
    rw [mul_assoc] at this
    calc G (x i) ≤ A j * den i := this
      _ ≤ (A₀ + C₁) * den i := mul_le_mul_of_nonneg_right (by linarith) (hd i).le

theorem small_rho (C₀ p : ℝ) (hp : 0 < p) (x : ℕ → ℂ) (hxi : Tendsto (fun i => (x i).im) atTop atTop) {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun i => ((C₀ / ((x i).im / p - 0)) ^ 2) ^ d) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i => (x i).im / p - 0) atTop atTop := by
    simpa using hxi.atTop_div_const hp
  have h2 := h1.const_div_atTop C₀
  have h3 := (h2.pow 2).pow d
  simpa [hd] using h3

end SemidefiniteMonodromy
open SemidefiniteMonodromy MajorantStandardSequence MajorantFiniteness

theorem arc_estimate_of_decay_monodromy_eisenstein (F : Type) [Field F] [NumberField F] [IsCMField F] (hU : TDecArcU F) (hMon : DiscMonodromyDichotomy₂ F) (hSS : TStdShort F)
    (hBV : SeriesBoundaryValues₂ F) (hEis : EisensteinModerateGrowth₂ F) : TArc F := by
  intro hSieg
  obtain ⟨c₁, hc₁, hDU⟩ := hU
  obtain ⟨C₀, hC₀, hMo⟩ := hMon
  refine ⟨c₁ / 2, by positivity, ?_⟩
  intro Γ Γ' Λ n Λ' n' hA hA' hle g one T p N hg hT hp hN k e m M s f L hs hf hcusp hbd hinv hL hrad hw Z γ x ε B hZ hneg
    hγ hmon hx hxi hnl hε hlow
  set Zf : ℂ → Frame₃ F := fun u => Z ((p : ℂ) * u) with hZf
  have harc : IsArc Zf 0 γ.val := scaled_arc hp hZ hneg hmon
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hxp : ∀ i, Zf (x i / p) = Z (x i) := fun i => by
    simp only [hZf]; rw [mul_div_cancel₀ _ hpC]
  have him : ∀ y : ℂ, (y / p).im = y.im / p := fun y => by simp
  have hre : ∀ y : ℂ, (y / p).re = y.re / p := fun y => by simp
  have hT0 := hMo Γ Λ n hA Zf 0 ⟨γ, hγ⟩ harc
  have hxneg : ∀ i, IsNeg (Z (x i)) := fun i => hneg _ (hx i).1
  by_cases h1 : (⟨γ, hγ⟩ : Γ) = 1
  · exfalso
    obtain ⟨Z₀, hh, hZ₀, hdet, hlim⟩ := hT0.1 h1
    refine hnl Z₀ id (fun _ => 1) (fun i => hh (x i / p)) hZ₀ strictMono_id (fun _ => Γ.one_mem) (fun i => hdet _) ?_
    have ht : Tendsto (fun i => x i / (p : ℂ)) atTop (comap Complex.im atTop) := by
      rw [tendsto_comap_iff]
      have := hxi.atTop_div_const hp
      simpa [Function.comp_def, him] using this
    have := hlim.comp ht
    refine this.congr fun i => ?_
    simp only [Function.comp, id]
    rw [hxp]
    congr 1
    funext w
    simp [actF]
  obtain ⟨hIM, hb⟩ := hT0.2 h1
  have hM : IsUnitaryMonodromy₂ (γ.val - 1) := isUnitaryMonodromy_of_unitary₂ hIM (hA.uni γ hγ) (by simp)
  obtain ⟨wt⟩ := exists_place (F := F)
  set d := Fintype.card (InfinitePlace F) with hdd
  have hd0 : d ≠ 0 := Fintype.card_ne_zero
  have hop : ∀ᶠ i in atTop, ∀ v, nrmF (Z (x i)) ((γ.val - 1) *ᵥ v) ≤
      ((C₀ / ((x i).im / p - 0)) ^ 2) ^ d * nrmF (Z (x i)) v := by
    filter_upwards [hxi.eventually_ge_atTop p] with i hi v
    have hu : 0 + 1 ≤ (x i / p).im := by
      rw [him, zero_add, le_div_iff₀ hp]; linarith
    rw [nrm_eq, nrm_eq, ← hxp i]
    calc _ ≤ ∏ w : InfinitePlace F, ((C₀ / ((x i).im / p - 0)) ^ 2 * majorantNormSq₂ (Zf (x i / p) w) (embedVector₂ w v)) := by
          refine Finset.prod_le_prod₀ (fun w _ => MajorantFiniteness.majorantNormSq_nonneg₃ _ (harc.neg _ (by linarith) w) _) fun w _ => ?_
          have := hb (x i / p) hu w (embedVector₂ w v)
          rw [him] at this
          rw [embedVector_mulVec]
          exact this
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]; rfl
  obtain ⟨δ₁, hδ₁, hcu⟩ := cusp_found hSS hSieg hEis hBV hA hA' hle hs hL hw (fun i => Z (x i)) hxneg hnl hε hlow hγ hM _
    (small_rho C₀ p hp x hxi hd0) (fun i => by positivity) hop
  have hδu : IsUni δ₁ := hA'.uni _ hδ₁
  have hδΓ := hle hδ₁
  have hγ₁ : δ₁ * γ * δ₁⁻¹ ∈ Γ := Γ.mul_mem (Γ.mul_mem hδΓ hγ) (Γ.inv_mem hδΓ)
  have hne : (⟨δ₁ * γ * δ₁⁻¹, hγ₁⟩ : Γ) ≠ 1 := fun e0 => h1 (Subtype.ext (conj_eq_one_iff.1 (congrArg Subtype.val e0)))
  have hE : ∀ v, ((⟨δ₁ * γ * δ₁⁻¹, hγ₁⟩ : Γ).1.val - 1) *ᵥ v ∈ cuspSubspace₂ g one := by
    intro v
    have e1 : (δ₁ * γ * δ₁⁻¹).val - 1 = δ₁.val * (γ.val - 1) * δ₁⁻¹.val := by
      rw [Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, val_mul_inv]
    rw [← hrad]
    show ((δ₁ * γ * δ₁⁻¹).val - 1) *ᵥ v ∈ _
    rw [e1]
    exact hcu v
  have hMod := moderateGrowth_of_le_familySup_pow (Γ := Γ) hA.span hs hbd
  have hVan := vanish_along_unipotent_of_cuspidal decayA witt_isotropic_subspace_eq_cusp hA.uni hf hcusp
  obtain ⟨c₂, hc₂, hlowS⟩ := hs.low
  have hκ : 0 < c₁ * (T : ℝ) ^ 2 - 2 * (N * p) := by linarith
  have hj : ∀ j : ℤ, ∃ A Y : ℝ, 0 ≤ A ∧ ∀ x' : ℂ, Y ≤ x'.im → |x'.re / p - j| ≤ 1 →
      ‖f (actF (leviMatrix₂ g one T) (Z x'))‖ ≤ A * Real.exp (-N * x'.im) * familySup s (Z x') ^ e := by
    intro j
    obtain ⟨C, c', y₀, hbd'⟩ := hDU Γ Λ n hA (k * e) f hf hMod hVan _ 0 ⟨δ₁ * γ * δ₁⁻¹, hγ₁⟩ (moved_arc harc hδu j) hne
      g one T hg hT hE
    obtain ⟨A, Y, hA0, hY1, hAY⟩ := decay_bound (C := C) (c' := c') hκ hc₂ e
    refine ⟨A, p * max y₀ Y, hA0, fun x' hx1 hx2 => ?_⟩
    set u : ℂ := x' / p - j with hu
    have hUim : u.im = x'.im / p := by simp [hu]
    have hUre : u.re = x'.re / p - j := by simp [hu]
    have hy : max y₀ Y ≤ u.im := by
      rw [hUim, le_div_iff₀ hp]; linarith
    have hYu : Y ≤ u.im := (le_max_right _ _).trans hy
    have hxpos : 0 < x'.im := by
      have : 0 < u.im := by linarith
      rw [hUim] at this
      exact (div_pos_iff_of_pos_right hp).1 this
    have hnegX := hneg x' hxpos
    have huj : Zf (u + j) = Z x' := by
      simp only [hZf, hu, sub_add_cancel]; rw [mul_div_cancel₀ _ hpC]
    have hb' := hbd' u ((le_max_left _ _).trans hy) (by rw [hUre]; exact hx2)
    simp only [huj] at hb'
    rw [peterssonFactor_act_unitary₃ hδu, hinv δ₁ hδ₁ (Z x') hnegX] at hb'
    obtain ⟨i, hi⟩ := hlowS (Z x') hnegX
    have hS0 : 0 ≤ familySup s (Z x') := (norm_nonneg _).trans (norm_le_familySup s _ i)
    have hlow2 : c₂ ≤ familySup s (Z x') ^ 2 * petF (Z x') ^ k := hi.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_le_familySup s _ i) 2)
        (pow_nonneg (DiscMaximumDecay.peterssonFactor_pos_of_isNeg₂ hnegX).le k))
    have h2 := sq_mul_pow_le_of_lower_upper_bounds hS0 hc₂ hlow2 hb'
    have e2 : -c₁ * (T : ℝ) ^ 2 * u.im = -(c₁ * (T : ℝ) ^ 2) * u.im := by ring
    rw [e2] at h2
    have h3 := hAY u.im hYu _ _ (norm_nonneg _) hS0 h2
    have e3 : -(N * p) * u.im = -N * x'.im := by rw [hUim]; field_simp
    rwa [e3] at h3
  have hSp : ∀ i, 0 < familySup s (Z (x i)) := by
    intro i
    obtain ⟨a, ha⟩ := hlowS _ (hxneg i)
    have h0 : 0 < ‖s a (Z (x i))‖ := by
      by_contra h0
      have : ‖s a (Z (x i))‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
      rw [this] at ha
      simp at ha
      linarith
    exact h0.trans_le (norm_le_familySup s _ a)
  exact fin_comb hp (fun x' => ‖f (actF (leviMatrix₂ g one T) (Z x'))‖) (fun x' => familySup s (Z x')) x hSp (fun i => (hx i).2) hxi hj

end UniformisedCompactification
end
end
section
open NumberField Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace PeterssonGrowthMinkowski
open MajorantStandardSequence

theorem quad_fact (B : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    quadFormTwo (Bᴴ * B) x = ‖(B *ᵥ x) 0‖ ^ 2 + ‖(B *ᵥ x) 1‖ ^ 2 := by
  have e : star x ⬝ᵥ ((Bᴴ * B) *ᵥ x) = star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    rw [star_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  unfold quadFormTwo
  rw [e]
  generalize B *ᵥ x = y
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    Complex.add_re]
  norm_cast

theorem place_fact (Q : Matrix (Fin 2) (Fin 2) ℂ) (hQ : Q.PosDef) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ, Q⁻¹ = Bᴴ * B ∧ ‖B.det‖ ^ 2 * Q.det.re = 1 := by
  obtain ⟨B, -, hB⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hQ.inv.isStrictlyPositive
  have hB' : Q⁻¹ = Bᴴ * B := hB
  refine ⟨B, hB', ?_⟩
  have hu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have h1 : (Q⁻¹).det * Q.det = 1 := by
    rw [← det_mul, Matrix.nonsing_inv_mul _ hu, det_one]
  have h2 : (Q⁻¹).det = ((‖B.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [hB', det_mul, det_conjTranspose, Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  rw [h2] at h1
  have h3 := congrArg Complex.re h1
  rwa [Complex.re_ofReal_mul, Complex.one_re] at h3

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def upperHalfVector (x : Fin 2 → 𝓞 F) : RankFourIndex → F := Sum.elim (fun i => (x i : F)) 0

theorem majorantNormSq_upperHalfVector {ζ : PlacewiseMatrixTwo F} (hζ : InDom ζ) (x : Fin 2 → 𝓞 F) (w : InfinitePlace F) :
    majorantNormSq₂ (standardFrame₂ ζ w) (fun i => w.embedding (upperHalfVector x i)) = 2 * quadFormTwo (-(ζ w + (ζ w)ᴴ))⁻¹ (embedIntegerPair x w) := by
  have e : (fun i => w.embedding (upperHalfVector x i)) = Sum.elim (embedIntegerPair x w) 0 := by
    funext i
    rcases i with i | i <;> simp [upperHalfVector, embedIntegerPair]
  rw [e]
  exact majorantNormSq_fromRows_elim_zero _ (hζ w) _

def tS (B : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (Real.sqrt ‖B.det‖)⁻¹

theorem auxQuantity_pos {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.det ≠ 0) : 0 < tS B :=
  inv_pos.2 (Real.sqrt_pos.2 (norm_pos_iff.2 hB))

theorem tS_sq_mul_norm_det {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.det ≠ 0) : tS B ^ 2 * ‖B.det‖ = 1 := by
  have h : 0 < ‖B.det‖ := norm_pos_iff.2 hB
  rw [tS, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem scale_det {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.det ≠ 0) :
    ‖(((tS B : ℝ) : ℂ) • B).det‖ = 1 := by
  rw [det_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (auxQuantity_pos hB).le]
  simpa using tS_sq_mul_norm_det hB

theorem scale_quad {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.det ≠ 0) (a : Fin 2 → ℂ) {R : ℝ}
    (h : ∀ i, ‖((((tS B : ℝ) : ℂ) • B) *ᵥ a) i‖ ≤ R) : quadFormTwo (Bᴴ * B) a ≤ 2 * R ^ 2 * ‖B.det‖ := by
  have ht := auxQuantity_pos hB
  have hs := tS_sq_mul_norm_det hB
  have key : ∀ i, ‖(B *ᵥ a) i‖ ^ 2 ≤ R ^ 2 * ‖B.det‖ := by
    intro i
    have h1 := h i
    rw [smul_mulVec, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le] at h1
    have h2 : (tS B * ‖(B *ᵥ a) i‖) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    calc ‖(B *ᵥ a) i‖ ^ 2 = (tS B ^ 2 * ‖B.det‖) * ‖(B *ᵥ a) i‖ ^ 2 := by rw [hs, one_mul]
      _ = (tS B * ‖(B *ᵥ a) i‖) ^ 2 * ‖B.det‖ := by ring
      _ ≤ R ^ 2 * ‖B.det‖ := by gcongr
  rw [quad_fact]
  linarith [key 0, key 1]

theorem top_decomp (x : Fin 2 → 𝓞 F) : upperHalfVector x =
    (x 0 : F) • (Pi.single (Sum.inl 0) 1 : RankFourIndex → F) + (x 1 : F) • (Pi.single (Sum.inl 1) 1 : RankFourIndex → F) := by
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [upperHalfVector, Algebra.smul_def]
  · simp [upperHalfVector]

theorem top_ne {x : Fin 2 → 𝓞 F} (hx : x ≠ 0) : upperHalfVector x ≠ 0 := by
  intro h
  apply hx
  funext i
  have := congrFun h (Sum.inl i)
  simpa [upperHalfVector] using this

theorem mulVec_ne {g : GL RankFourIndex F} {y : RankFourIndex → F} (hy : y ≠ 0) : g.val *ᵥ y ≠ 0 := by
  intro h
  apply hy
  have e : g⁻¹.val *ᵥ (g.val *ᵥ y) = y := by
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel]
    simp
  rw [← e, h, mulVec_zero]

theorem ringOfIntegers_smul_eq_coe_smul₂ (a : 𝓞 F) (y : RankFourIndex → F) : a • y = (a : F) • y := by
  funext i
  simp [Algebra.smul_def]

theorem peterssonFactor_le_of_no_short_vector₂ {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (hs : Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤)
    {g : GL RankFourIndex F} (hg : IsUni g) : ∃ C : ℝ, 0 < C ∧ ∀ ζ : PlacewiseMatrixTwo F, InDom ζ → ∀ H : ℝ, 0 ≤ H →
      (∀ v ∈ Λ, v ≠ 0 → 1 ≤ H * nrmF (actF g.val (standardFrame₂ ζ)) v) →
        petF (actF g.val (standardFrame₂ ζ)) ≤ C * H ^ 2 := by
  obtain ⟨R, hR, hM⟩ := minkowski_exists_bounded_nonzero_vector (F := F)
  obtain ⟨d₀, hd₀, m₀⟩ := lat_mul hs (g.val *ᵥ (Pi.single (Sum.inl 0) 1 : RankFourIndex → F))
  obtain ⟨d₁, hd₁, m₁⟩ := lat_mul hs (g.val *ᵥ (Pi.single (Sum.inl 1) 1 : RankFourIndex → F))
  have hδ : ((d₀ * d₁ : 𝓞 F) : F) ≠ 0 := by
    simpa using mul_ne_zero hd₀ hd₁
  obtain ⟨D, hD, hDn⟩ := SemidefiniteMonodromy.nrm_scale _ hδ
  set r := Fintype.card (InfinitePlace F) with hr
  set K : ℝ := D * (4 * R ^ 2) ^ r with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K ^ 2, by positivity, fun ζ hζ H hH hv => ?_⟩
  choose B hB1 hB2 using fun w => place_fact _ (hζ w)
  have hdet : ∀ w, (B w).det ≠ 0 := by
    intro w h0
    have := hB2 w
    rw [h0, norm_zero] at this
    norm_num at this
  obtain ⟨x, hx0, hxb⟩ := hM (fun w => ((tS (B w) : ℝ) : ℂ) • B w) fun w => scale_det (hdet w)
  have hq : ∀ w, quadFormTwo (-(ζ w + (ζ w)ᴴ))⁻¹ (embedIntegerPair x w) ≤ 2 * R ^ 2 * ‖(B w).det‖ := by
    intro w
    rw [hB1]
    exact scale_quad (hdet w) _ (hxb w)
  set u := upperHalfVector x with hu
  set v : RankFourIndex → F := g.val *ᵥ (((d₀ * d₁ : 𝓞 F) : F) • u) with hvd
  have hvL : v ∈ Λ := by
    have e : v = (x 0 * d₁) • (d₀ • (g.val *ᵥ (Pi.single (Sum.inl 0) 1 : RankFourIndex → F))) +
        (x 1 * d₀) • (d₁ • (g.val *ᵥ (Pi.single (Sum.inl 1) 1 : RankFourIndex → F))) := by
      simp only [ringOfIntegers_smul_eq_coe_smul₂]
      rw [hvd, hu, top_decomp, ← mulVec_smul, ← mulVec_smul, ← mulVec_smul, ← mulVec_smul, ← mulVec_add]
      congr 1
      simp only [smul_add, smul_smul]
      push_cast
      congr 2 <;> ring
    rw [e]
    exact Λ.add_mem (Λ.smul_mem _ m₀) (Λ.smul_mem _ m₁)
  have hv0 : v ≠ 0 := mulVec_ne (smul_ne_zero hδ (top_ne hx0))
  have hn : nrmF (actF g.val (standardFrame₂ ζ)) v = D * nrmF (standardFrame₂ ζ) u := by
    rw [hvd, nrm_act hg, hDn]
  set bb : ℝ := ∏ w, ‖(B w).det‖ with hbb
  have hbb0 : 0 < bb := Finset.prod_pos fun w _ => norm_pos_iff.2 (hdet w)
  have hub : nrmF (standardFrame₂ ζ) u ≤ (4 * R ^ 2) ^ r * bb := by
    have e : (4 * R ^ 2) ^ r * bb = ∏ w : InfinitePlace F, (4 * R ^ 2 * ‖(B w).det‖) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [e]
    unfold nrmF
    refine Finset.prod_le_prod₀ (fun w _ => ?_) fun w _ => ?_
    · rw [hu, majorantNormSq_upperHalfVector hζ]
      have := quad_nonneg (hζ w).inv (embedIntegerPair x w)
      linarith
    · rw [hu, majorantNormSq_upperHalfVector hζ]
      linarith [hq w]
  have hpet : petF (actF g.val (standardFrame₂ ζ)) = ∏ w, (-(ζ w + (ζ w)ᴴ)).det.re := by
    rw [SemidefiniteMonodromy.peterssonFactor_act_unitary₃ hg]
    unfold petF
    refine Finset.prod_congr rfl fun w _ => ?_
    simp only [standardFrame₂]
    rw [std_form]
  have hone : bb ^ 2 * petF (actF g.val (standardFrame₂ ζ)) = 1 := by
    rw [hpet, hbb, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun w _ => hB2 w
  have hp0 : 0 ≤ petF (actF g.val (standardFrame₂ ζ)) := by
    have : 0 < bb ^ 2 := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith
  have h1 : 1 ≤ H * (K * bb) := by
    refine (hv v hvL hv0).trans ?_
    rw [hn]
    apply mul_le_mul_of_nonneg_left _ hH
    calc D * nrmF (standardFrame₂ ζ) u ≤ D * ((4 * R ^ 2) ^ r * bb) := by gcongr
      _ = K * bb := by rw [hK]; ring
  have h2 : 1 ≤ (H * (K * bb)) ^ 2 := one_le_pow₀ h1
  calc petF (actF g.val (standardFrame₂ ζ)) = 1 * petF (actF g.val (standardFrame₂ ζ)) := by rw [one_mul]
    _ ≤ (H * (K * bb)) ^ 2 * petF (actF g.val (standardFrame₂ ζ)) := by gcongr
    _ = K ^ 2 * H ^ 2 * (bb ^ 2 * petF (actF g.val (standardFrame₂ ζ))) := by ring
    _ = K ^ 2 * H ^ 2 := by rw [hone, mul_one]

end PeterssonGrowthMinkowski
end UniformisedCompactification
end
end
