import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LegendreCurvesDensity.ResidueFields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.Main

namespace AbsoluteGrothendieck.LegendreCurvesDensity
open AbsoluteGrothendieck.DegreeOnePrimeRigidity AbsoluteGrothendieck.DegreeOnePrimeRigidity.DirichletDensity₂ Filter Topology NumberField IsDedekindDomain NumberField.Set
noncomputable section
variable {k : Type} [Field k] [NumberField k]

theorem ae_iff (P : Set (HeightOneSpectrum (𝓞 k))) : HasDirichletDensity P 1 ↔
    Tendsto (fun s => primeIdealZetaSum Pᶜ s / th_L s) (𝓝[>] 1) (𝓝 0) := by
  obtain ⟨hs, ht⟩ := Z.z_main k
  refine ⟨th_compl_log hs ht P, fun hB0 => ?_⟩
  have h2 := (ht.sub hB0).div ht one_ne_zero
  rw [sub_zero, div_one] at h2
  refine h2.congr' ?_
  filter_upwards [th_log_pos, self_mem_nhdsWithin] with s h h1
  simp only [Pi.div_apply, th_L] at h ⊢
  rw [← sub_div, div_div_div_cancel_right₀ h.ne', ← th_split (hs s h1) P, add_sub_cancel_right]
theorem ae_le {A B C : Set (HeightOneSpectrum (𝓞 k))} (h : C ⊆ A ∪ B) {s : ℝ} (h1 : 1 < s) :
    primeIdealZetaSum C s ≤ primeIdealZetaSum A s + primeIdealZetaSum B s := by
  have hs := (Z.z_main k).1 s h1
  set f := fun v : HeightOneSpectrum (𝓞 k) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) with hf
  have e : ∀ X : Set (HeightOneSpectrum (𝓞 k)), primeIdealZetaSum X s = ∑' q, X.indicator f q :=
    fun X => by rw [primeIdealZetaSum_def]; exact tsum_subtype X f
  have h0 : ∀ q, 0 ≤ f q := fun q => th_rpow_nonneg _ _
  rw [e, e, e, ← (hs.indicator A).tsum_add (hs.indicator B)]
  refine (hs.indicator C).tsum_le_tsum (fun q => ?_) ((hs.indicator A).add (hs.indicator B))
  have hA : 0 ≤ A.indicator f q := Set.indicator_nonneg (fun _ _ => h0 _) _
  have hB : 0 ≤ B.indicator f q := Set.indicator_nonneg (fun _ _ => h0 _) _
  by_cases hq : q ∈ C
  · rw [Set.indicator_of_mem hq]
    rcases h hq with a | a
    · rw [Set.indicator_of_mem a]; linarith
    · rw [Set.indicator_of_mem a]; linarith
  · rw [Set.indicator_of_notMem hq]; linarith
theorem ae_two {Q Q' R : HeightOneSpectrum (𝓞 k) → Prop} (h : HoldsForDensityOnePrimes Q) (h' : HoldsForDensityOnePrimes Q')
    (H : ∀ v, Q v → Q' v → R v) : HoldsForDensityOnePrimes R := by
  unfold HoldsForDensityOnePrimes at *
  rw [ae_iff] at *
  have h2 := h.add h'
  simp only [← add_div, add_zero] at h2
  refine th_squeeze (Eventually.of_forall fun s => primeIdealZetaSum_nonneg _ s) ?_ h2
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine ae_le (fun v hv => ?_) hs
  by_contra hc
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_setOf_eq, not_or, not_not] at hc hv
  exact hv (H v hc.1 hc.2)
theorem ae_mono {Q R : HeightOneSpectrum (𝓞 k) → Prop} (h : HoldsForDensityOnePrimes Q) (H : ∀ v, Q v → R v) : HoldsForDensityOnePrimes R :=
  ae_two h h fun v a _ => H v a
theorem ae_and {Q Q' : HeightOneSpectrum (𝓞 k) → Prop} (h : HoldsForDensityOnePrimes Q) (h' : HoldsForDensityOnePrimes Q') :
    HoldsForDensityOnePrimes fun v => Q v ∧ Q' v := ae_two h h' fun _ a b => ⟨a, b⟩
theorem ae_cof {Q : HeightOneSpectrum (𝓞 k) → Prop} (h : {v | ¬ Q v}.Finite) : HoldsForDensityOnePrimes Q := by
  have := In.in_den Z.z_main h
  unfold HoldsForDensityOnePrimes
  convert this using 1
  ext v; simp
theorem ae_all {Q : HeightOneSpectrum (𝓞 k) → Prop} (h : ∀ v, Q v) : HoldsForDensityOnePrimes Q :=
  ae_cof (by simp [h])
theorem ae_fin {ι : Type} {T : Set ι} {Q : ι → HeightOneSpectrum (𝓞 k) → Prop} (hT : T.Finite)
    (h : ∀ i ∈ T, HoldsForDensityOnePrimes (Q i)) : HoldsForDensityOnePrimes fun v => ∀ i ∈ T, Q i v := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ae_all (by simp)
  | insert _ _ ih =>
    refine ae_two (h _ (Set.mem_insert _ _)) (ih fun i hi => h i (Set.mem_insert_of_mem _ hi)) ?_
    rintro v a b i (rfl | hi)
    exacts [a, b i hi]
theorem ae_inf {Q : HeightOneSpectrum (𝓞 k) → Prop} (h : HoldsForDensityOnePrimes Q) : {v | Q v}.Infinite :=
  (th_den Z.z_main k _ h).2
theorem ae_main : AE_Cut := fun _ _ _ =>
  ⟨fun _ _ => ae_mono, fun _ _ => ae_and, fun _ => ae_cof, fun _ _ _ => ae_fin, fun _ => ae_inf⟩
end
end AbsoluteGrothendieck.LegendreCurvesDensity
