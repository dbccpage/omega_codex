import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketIntegral.CutoffTransform
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.EmptyConfigurationTerm
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma sh_zero' (a : B.P → ℂ) : sh a 0 = a := by funext p; simp [sh]

lemma tame_one {d : B.P → ℂ} (hd : d = W.φ ∨ d = st W.φ ∨ ∃ π, W.Pool c i π ∧ d = W.dat π) (J : Set ℝ) (hJ : J.OrdConnected) :
    Tame W c i 1 (fun p => if (nm p : ℝ) ∈ J then d p else 0) :=
  ⟨1, fun _ => 1, fun _ => d, fun _ => 0, fun _ => J, le_rfl, fun _ => ⟨Or.inl rfl, by simp, hJ, hd⟩, by
    funext p; simp [sh_zero']⟩

lemma tame_self {d : B.P → ℂ} (hd : d = W.φ ∨ d = st W.φ ∨ ∃ π, W.Pool c i π ∧ d = W.dat π) : Tame W c i 1 d := by
  simpa using tame_one hd Set.univ Set.ordConnected_univ

lemma tame_part (t : ℝ) (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) : Tame W c i 1 (part 0 t W.φ) := by
  have h := tame_one (c := c) (i := i) (Or.inl rfl : W.φ = W.φ ∨ _) (Set.Iic t) Set.ordConnected_Iic
  convert h using 1
  funext p
  have : (0 : ℝ) < nm p := by have := ((hm _ hB).1 p).2.2.2; exact_mod_cast (by omega : 0 < nm p)
  simp [part, this]

lemma st_off (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (S : Finset B.V) (a : B.P → ℂ) : st (off S a) = off S (st a) := by
  funext p
  simp only [st, off, ((hm _ hB).1 p).2.2.1]
  split <;> simp

lemma st_st' (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) : st (st a) = a := by
  funext p; simp [st, ((hm _ hB).1 p).1]

lemma tame_testForm_datum (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (hT : 1 ≤ W.T i) {Y : Set (Option B.Form)} (hY : IsFormClass₂ B c.R Y)
    {ψ : Option B.Form} (hψ : ψ ∈ Y) (hc : cd B ψ ≤ W.T i) :
    Tame W c i 1 (off W.S (dt B ψ)) ∧ Tame W c i 1 (st (off W.S (dt B ψ))) := by
  rcases hY with rfl | rfl
  · obtain ⟨π, rfl, hr⟩ := hψ
    have hH : B.cond π ≤ W.H c i := hc.trans (by
      simpa [TowerWithFamilies.H] using Real.rpow_le_rpow_of_exponent_le hT ax.A1.2.1)
    obtain ⟨-, s1, s2, s3⟩ := ax.a4.star π
    refine ⟨tame_self (Or.inr (Or.inr ⟨π, ⟨hr, hH⟩, rfl⟩)),
      tame_self (Or.inr (Or.inr ⟨B.star π, ⟨by rw [s1]; exact hr, by rw [s2]; exact hH⟩, ?_⟩))⟩
    rw [st_off hm ax.pl, TowerWithFamilies.dat, s3]; rfl
  · simp only [Yφ, Set.mem_singleton_iff] at hψ
    subst hψ
    exact ⟨tame_self (Or.inl rfl), tame_self (Or.inr (Or.inl rfl))⟩

lemma one_mem_compactLengthSpace_one : (1 : W.K → ℂ) ∈ W.LenK i 1 :=
  Submodule.subset_span ⟨0, by simp, by simp [len], by funext g; simp [mono]⟩

lemma norm_two_le_mul_of_norm_le (hp : IsProbabilityMeasure W.μK) {F g : W.K → ℂ} {S : ℝ} (hS : 0 ≤ S)
    (hF : Measurable F) (hg : Measurable g) (hgb : ∃ M, ∀ x, ‖g x‖ ≤ M) (hle : ∀ x, ‖F x‖ ≤ S * ‖g x‖) :
    W.integralLpNorm 2 F ≤ S * W.integralLpNorm 2 g := by
  obtain ⟨M, hM⟩ := hgb
  have hib : ∀ (f : W.K → ℂ) (b : ℝ), Measurable f → (∀ x, ‖f x‖ ≤ b) → Integrable (fun x => ‖f x‖ ^ (2 : ℝ)) W.μK :=
    fun f b hf hb => Integrable.of_bound (hf.norm.pow_const _).aestronglyMeasurable (b ^ (2 : ℝ)) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hb x) (by norm_num))
  have iF := hib F (S * M) hF fun x => (hle x).trans (mul_le_mul_of_nonneg_left (hM x) hS)
  have ig := hib g M hg hM
  have h1 : ∫ x, ‖F x‖ ^ (2 : ℝ) ∂W.μK ≤ S ^ (2 : ℝ) * ∫ x, ‖g x‖ ^ (2 : ℝ) ∂W.μK := by
    rw [← integral_const_mul]
    exact integral_mono iF (ig.const_mul _) fun x => by
      show ‖F x‖ ^ (2 : ℝ) ≤ S ^ (2 : ℝ) * ‖g x‖ ^ (2 : ℝ)
      rw [← Real.mul_rpow hS (norm_nonneg _)]; exact Real.rpow_le_rpow (norm_nonneg _) (hle x) (by norm_num)
  have h0 : 0 ≤ ∫ x, ‖g x‖ ^ (2 : ℝ) ∂W.μK := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  refine (Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) h1 (by norm_num)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (Real.rpow_nonneg hS _) h0, ← Real.rpow_mul hS]
  norm_num [TowerWithFamilies.integralLpNorm]

lemma prod_facts (hpo : ArtinGalois.MeanValueSeriesProperties.Poly) (hB : B.toPlaces.HasBoundedNormMultiplicity) (h3 : W.A3 c) {g b b' : W.K → ℂ} {lg lb S : ℝ} (hlg : 1 ≤ lg)
    (hlb : 1 ≤ lb) (hS : 1 ≤ S) (hg : g ∈ W.LenK i lg) (hgn : W.integralLpNorm 2 g ≤ 1) (hb : b ∈ W.LenK i lb) (hb' : b' ∈ W.LenK i lb)
    (hbS : ∀ x, ‖b x‖ ≤ S) (hbS' : ∀ x, ‖b' x‖ ≤ S) {k k' n : ℕ} (hk : k + k' ≤ n) :
    g * b ^ k * star b' ^ k' ∈ W.LenK i (lg * lb ^ n) ∧ W.integralLpNorm 2 (g * b ^ k * star b' ^ k') ≤ S ^ n := by
  obtain ⟨hp, hW⟩ := hpo B c W hB h3
  obtain ⟨hmon, -, -, hK, -, -, -⟩ := hW i
  have hpow : ∀ f ∈ W.LenK i lb, ∀ m : ℕ, f ^ m ∈ W.LenK i (lb ^ m) := fun f hf m => by
    induction m with
    | zero => simpa using one_mem_compactLengthSpace_one
    | succ m ih => rw [pow_succ, pow_succ]; exact (hK _ _ ih).2.2.2.2 _ _ hf
  have hs : star b' ∈ W.LenK i lb := (hK _ _ hb').2.2.1
  have hmem : g * b ^ k * star b' ^ k' ∈ W.LenK i (lg * lb ^ k * lb ^ k') :=
    (hK _ _ ((hK _ _ hg).2.2.2.2 _ _ (hpow b hb k))).2.2.2.2 _ _ (hpow _ hs k')
  refine ⟨hmon (by rw [mul_assoc, ← pow_add]; gcongr) hmem, ?_⟩
  refine (norm_two_le_mul_of_norm_le hp (zero_le_one.trans (one_le_pow₀ hS)) (hK _ _ hmem).1 (hK _ _ hg).1 (hK _ _ hg).2.1
    (S := S ^ n) fun x => ?_).trans (mul_le_of_le_one_right (zero_le_one.trans (one_le_pow₀ hS)) hgn)
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.star_apply, norm_mul, norm_pow, norm_star]
  calc ‖g x‖ * ‖b x‖ ^ k * ‖b' x‖ ^ k' ≤ ‖g x‖ * S ^ k * S ^ k' := by
        have := hbS x; have := hbS' x; gcongr
    _ = ‖g x‖ * S ^ (k + k') := by rw [pow_add, mul_assoc]
    _ ≤ ‖g x‖ * S ^ n := by gcongr
    _ = S ^ n * ‖g x‖ := mul_comm _ _

end ArtinGaloisProofs.EmptyConfigurationTerm
