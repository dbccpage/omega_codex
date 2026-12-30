import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.BoundedMeasurableNorms
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.A6Poly
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

variable {B : Base} (W : TowerWithFamilies B)

lemma compactLengthSpace_monotone (i : W.Fam) : Monotone (W.LenK i) := fun _ _ h =>
  Submodule.span_mono fun _ ⟨μ, h1, h2, h3⟩ => ⟨μ, h1, h2.trans h, h3⟩

lemma len_mono (i : W.Fam) : Monotone (W.Len i) := fun _ _ h =>
  Submodule.span_mono fun _ ⟨a, b, h1, h2, h3, h4⟩ => ⟨a, b, h1, h2, h3.trans h, h4⟩

lemma measurableBounded_of_mem_compactLengthSpace (i : W.Fam) {l : ℝ} {f : W.K → ℂ} (hf : f ∈ W.LenK i l) : IsMeasurableBounded f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, -, -, rfl⟩ := hf
    have e : (fun g => mono (fun p => W.x i p g) μ) = ∏ p ∈ μ.support, (W.x i p) ^ μ p := by
      funext g; simp [mono, Finsupp.prod, Finset.prod_apply]
    rw [e]
    refine Finset.prod_induction _ IsMeasurableBounded (fun _ _ => IsMeasurableBounded.mul) (IsMeasurableBounded.const 1) fun p _ => ?_
    induction μ p with
    | zero => rw [pow_zero]; exact IsMeasurableBounded.const 1
    | succ n ih => rw [pow_succ]; exact ih.mul ⟨meas_x W i p, _, x_norm W i p⟩
  | zero => exact IsMeasurableBounded.const 0
  | add _ _ _ _ h1 h2 => exact h1.add h2
  | smul c _ _ h => exact h.smul c

variable (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity)
include hM hB

lemma len_one_le (μ : B.P →₀ ℕ) : (1 : ℝ) ≤ len μ := by
  exact_mod_cast ((hM _ hB).2.2.2.1 μ μ).2.1

lemma len_add (μ μ' : B.P →₀ ℕ) : (len (μ + μ') : ℝ) = len μ * len μ' := by
  exact_mod_cast ((hM _ hB).2.2.2.1 μ μ').1

lemma star_mem_compactLengthSpace (i : W.Fam) {l : ℝ} {f : W.K → ℂ} (hf : f ∈ W.LenK i l) : star f ∈ W.LenK i l := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, h1, h2, rfl⟩ := hf
    have hbar := (hM _ hB).1
    have hinj : Function.Injective (bar : B.P → B.P) :=
      Function.LeftInverse.injective (g := bar) fun p => (hbar p).1
    refine Submodule.subset_span ⟨μ.mapDomain bar, ?_, ?_, ?_⟩
    · intro p hp
      rw [Finsupp.mapDomain_support_of_injective hinj, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rw [(hbar q).2.2.1]
      exact h1 q hq
    · refine le_of_eq_of_le ?_ h2
      unfold len
      rw [Finsupp.prod_mapDomain_index_inj hinj]
      simp [(hbar _).2.1]
    · funext g
      unfold mono
      rw [Finsupp.prod_mapDomain_index_inj hinj]
      simp [Finsupp.prod, x_conj, map_prod]
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [star_add]; exact add_mem h1 h2
  | smul c _ _ h => rw [star_smul]; exact Submodule.smul_mem _ _ h

lemma mul_mem_compactLengthSpace (i : W.Fam) {l l' : ℝ} {f f' : W.K → ℂ} (hf : f ∈ W.LenK i l) (hf' : f' ∈ W.LenK i l') :
    f * f' ∈ W.LenK i (l * l') := by
  have h := Submodule.mul_mem_mul hf hf'
  simp only [TowerWithFamilies.LenK, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨μ, h1, h2, rfl⟩, _, ⟨μ', h1', h2', rfl⟩, rfl⟩
  refine ⟨μ + μ', fun p hp => ?_, ?_, ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hp) with h | h
    · exact h1 p h
    · exact h1' p h
  · rw [len_add hM hB]
    exact mul_le_mul h2 h2' (Nat.cast_nonneg _) ((len_one_le hM hB μ).trans h2 |> zero_le_one.trans)
  · funext g
    exact (((hM _ hB).2.2.2.1 μ μ').2.2 _).symm

variable {c : Consts} (hW : W.A3 c)
include hW

lemma lift (i : W.Fam) {l : ℝ} {f : W.K → ℂ} (hf : f ∈ W.LenK i l) :
    (fun z : W.Pt i => f z.2) ∈ W.Len i l := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, h1, h2, rfl⟩ := hf
    refine Submodule.subset_span ⟨1, l, le_rfl, (len_one_le hM hB μ).trans h2, (one_mul l).le,
      1, hW.one i, _, Submodule.subset_span ⟨μ, h1, h2, rfl⟩, ?_⟩
    funext z
    simp
  | zero => exact zero_mem _
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | smul c _ _ h => exact Submodule.smul_mem _ c h

lemma one_mem_len (i : W.Fam) {l : ℝ} (hl : 1 ≤ l) : (1 : W.Pt i → ℂ) ∈ W.Len i l := by
  refine lift W hM hB hW i (f := 1) (Submodule.subset_span ⟨0, by simp, by simpa [len] using hl, ?_⟩)
  funext g
  simp [mono]

lemma measurableBounded_of_mem_lengthSpace (i : W.Fam) {l : ℝ} {f : W.Pt i → ℂ} (hf : f ∈ W.Len i l) : IsMeasurableBounded f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l₁, l₂, -, -, -, b, hb, h, hh, rfl⟩ := hf
    obtain ⟨b1, M, b2⟩ := hW.meas i l₁ b hb
    obtain ⟨h1, M', h2⟩ := measurableBounded_of_mem_compactLengthSpace W i hh
    exact IsMeasurableBounded.mul (f := fun z : W.Pt i => b z.1) (g := fun z : W.Pt i => h z.2)
      ⟨b1.comp measurable_fst, M, fun z => b2 z.1⟩ ⟨h1.comp measurable_snd, M', fun z => h2 z.2⟩
  | zero => exact IsMeasurableBounded.const 0
  | add _ _ _ _ h1 h2 => exact h1.add h2
  | smul c _ _ h => exact h.smul c

lemma len_star (i : W.Fam) {l : ℝ} {f : W.Pt i → ℂ} (hf : f ∈ W.Len i l) : star f ∈ W.Len i l := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l₁, l₂, a1, a2, a3, b, hb, h, hh, rfl⟩ := hf
    refine Submodule.subset_span ⟨l₁, l₂, a1, a2, a3, star b, hW.cj i l₁ b hb, star h, star_mem_compactLengthSpace W hM hB i hh, ?_⟩
    funext z
    simp [mul_comm]
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [star_add]; exact add_mem h1 h2
  | smul c _ _ h => rw [star_smul]; exact Submodule.smul_mem _ _ h

lemma len_slice (i : W.Fam) {l : ℝ} {f : W.Pt i → ℂ} (hf : f ∈ W.Len i l) (o : W.Ω i) :
    (fun g => f (o, g)) ∈ W.LenK i l := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l₁, l₂, a1, a2, a3, b, hb, h, hh, rfl⟩ := hf
    have hl : l₂ ≤ l := (le_mul_of_one_le_left (zero_le_one.trans a2) a1).trans a3
    exact Submodule.smul_mem _ (b o) (compactLengthSpace_monotone W i hl hh)
  | zero => exact zero_mem _
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | smul c _ _ h => exact Submodule.smul_mem _ c h

lemma len_mul (i : W.Fam) {l l' : ℝ} {f f' : W.Pt i → ℂ} (hf : f ∈ W.Len i l) (hf' : f' ∈ W.Len i l') :
    f * f' ∈ W.Len i (l * l') := by
  have h := Submodule.mul_mem_mul hf hf'
  simp only [TowerWithFamilies.Len, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨l₁, l₂, a1, a2, a3, b, hb, h, hh, rfl⟩, _, ⟨m₁, m₂, c1, c2, c3, b', hb', h', hh', rfl⟩, rfl⟩
  refine ⟨l₁ * m₁, l₂ * m₂, one_le_mul_of_one_le_of_one_le a1 c1, one_le_mul_of_one_le_of_one_le a2 c2, ?_,
    b * b', hW.mul i l₁ m₁ a1 c1 b hb b' hb', h * h', mul_mem_compactLengthSpace W hM hB i hh hh', ?_⟩
  · calc l₁ * m₁ * (l₂ * m₂) = (l₁ * l₂) * (m₁ * m₂) := by ring
      _ ≤ l * l' := mul_le_mul a3 c3 (by positivity) ((by positivity : 0 ≤ l₁ * l₂).trans a3)
  · funext z
    simp [mul_mul_mul_comm]

lemma compactLengthSpace_fg (i : W.Fam) (l : ℝ) : (W.LenK i l).FG := by
  refine Submodule.fg_span (Set.Finite.subset (((hM _ hB).2.1 l).2.image
    fun μ => fun g => mono (fun p => W.x i p g) μ) ?_)
  rintro _ ⟨μ, -, h2, rfl⟩
  exact ⟨μ, h2, rfl⟩

lemma len_finite (i : W.Fam) (l : ℝ) : Module.Finite ℂ (W.Len i l) := by
  obtain ⟨M, hdim⟩ := hW.dim
  have := (hdim i (max l 1) (le_max_right _ _)).1
  have hb : (W.Bern i (max l 1)).FG := Module.Finite.iff_fg.1 this
  have hk := compactLengthSpace_fg W hM hB hW i (max l 1)
  let u := LinearMap.funLeft ℂ ℂ (Prod.fst : W.Pt i → W.Ω i)
  let v := LinearMap.funLeft ℂ ℂ (Prod.snd : W.Pt i → W.K)
  have hfg := (hb.map u).mul (hk.map v)
  have : Module.Finite ℂ ↥((W.Bern i (max l 1)).map u * (W.LenK i (max l 1)).map v) := Module.Finite.iff_fg.2 hfg
  refine Submodule.finiteDimensional_of_le (S₂ := (W.Bern i (max l 1)).map u * (W.LenK i (max l 1)).map v)
    (Submodule.span_le.2 ?_)
  rintro _ ⟨l₁, l₂, a1, a2, a3, b, hb, h, hh, rfl⟩
  have e1 : l₁ ≤ max l 1 := ((le_mul_of_one_le_right (zero_le_one.trans a1) a2).trans a3).trans (le_max_left _ _)
  have e2 : l₂ ≤ max l 1 := ((le_mul_of_one_le_left (zero_le_one.trans a2) a1).trans a3).trans (le_max_left _ _)
  exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem (f := u) (hW.mono i e1 hb))
    (Submodule.mem_map_of_mem (f := v) (compactLengthSpace_monotone W i e2 hh))

def Good (i : W.Fam) (L : MvPowerSeries B.P (W.Pt i → ℂ)) : Prop :=
  ∀ μ : B.P →₀ ℕ, (∀ p ∈ μ.support, pl p ∉ W.S) → MvPowerSeries.coeff μ L ∈ W.Len i (len μ)

lemma good_one (i : W.Fam) : Good W i 1 := fun μ _ => by
  rw [MvPowerSeries.coeff_one]
  split_ifs
  · exact one_mem_len W hM hB hW i (len_one_le hM hB μ)
  · exact zero_mem _

lemma good_mul (i : W.Fam) {L L' : MvPowerSeries B.P (W.Pt i → ℂ)} (h : Good W i L) (h' : Good W i L') :
    Good W i (L * L') := fun μ hμ => by
  rw [MvPowerSeries.coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  replace hq := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  have := len_mul W hM hB hW i
    (h q.1 fun p hp => hμ p (Finsupp.support_mono (hq ▸ le_self_add) hp))
    (h' q.2 fun p hp => hμ p (Finsupp.support_mono (hq ▸ le_add_self) hp))
  rwa [← len_add hM hB, hq] at this

lemma good_pow (i : W.Fam) {L : MvPowerSeries B.P (W.Pt i → ℂ)} (h : Good W i L) : ∀ k : ℕ, Good W i (L ^ k)
  | 0 => by rw [pow_zero]; exact good_one W hM hB hW i
  | k + 1 => by rw [pow_succ]; exact good_mul W hM hB hW i (good_pow i h k) h

lemma good_log (i : W.Fam) {l : B.P → W.Pt i → ℂ} (hl : ∀ p, pl p ∉ W.S → l p ∈ W.Len i (nm p)) :
    Good W i (lin l - (1 / 2 : ℂ) • quad) := fun μ hμ => by
  show lin l μ - (1 / 2 : ℂ) • quad μ ∈ W.Len i (len μ)
  refine sub_mem ?_ (Submodule.smul_mem _ _ ?_)
  · refine Submodule.sum_mem _ fun p hp => ?_
    split_ifs with e
    · have := hl p (hμ p hp)
      rw [e]
      simpa [len] using this
    · exact zero_mem _
  · refine Submodule.sum_mem _ fun p _ => ?_
    split_ifs
    · exact one_mem_len W hM hB hW i (len_one_le hM hB μ)
    · exact zero_mem _

lemma coeff_QuadraticExpSeries (i : W.Fam) {l : B.P → W.Pt i → ℂ} (hl : ∀ p, pl p ∉ W.S → l p ∈ W.Len i (nm p))
    (μ : B.P →₀ ℕ) (hμ : ∀ p ∈ μ.support, pl p ∉ W.S) :
    MvPowerSeries.coeff μ (QuadraticExpSeries l) ∈ W.Len i (len μ) := by
  show ∑ k ∈ Finset.range (μ.sum (fun _ k => k) + 1),
    ((k.factorial : ℂ)⁻¹) • MvPowerSeries.coeff μ ((lin l - (1 / 2 : ℂ) • quad) ^ k) ∈ W.Len i (len μ)
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (good_pow W hM hB hW i (good_log W hM hB hW i hl) k μ hμ)

end ArtinGaloisProofs.A6Poly
