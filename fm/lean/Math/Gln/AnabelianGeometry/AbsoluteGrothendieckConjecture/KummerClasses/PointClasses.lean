import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity
open NumberField IsDedekindDomain NumberField.Set Filter

def ExistsCompleteCurveInstance : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (x : Fin (m + 2) → k),
  x 0 = 0 → x 1 = 1 → Function.Injective x →
  ∃ (d : Fin (m + 2) → Fin (m + 2) → Hat k) (P : Set (HeightOneSpectrum (𝓞 k))),
    IsImageOfUnit (d 0 1) 1 ∧ (∀ i j, i < j → Val (d i j)) ∧ HasDirichletDensity P 1 ∧
    (∀ v ∈ P, ∃ a : Fin (m + 2) → 𝓞 k, a 0 = 0 ∧ a 1 = 1 ∧
      ∀ i j, i < j → Res (d i j) v (a j - a i)) ∧
    ∀ i j, i < j → ∃ y : kˣ, (y : k) = x j - x i ∧ IsImageOfUnit (d i j) y

namespace In
variable {k : Type} [Field k] [NumberField k]

theorem in_fin (y : kˣ) : {v : HeightOneSpectrum (𝓞 k) | v.valuation k (y : k) ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 k) (y : k)).union
    (HeightOneSpectrum.Support.finite (𝓞 k) (y : k)⁻¹)).subset fun v hv => ?_
  rcases lt_or_gt_of_ne hv with h | h
  · right
    change 1 < v.valuation k (y : k)⁻¹
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 y.ne_zero))).2 h
  · exact Or.inl h

def in_const (y : kˣ) : Hat k := ⟨fun _ => y, fun _ _ _ => ⟨1, by simp⟩⟩

theorem in_val (y : kˣ) : Val (in_const y) := by
  have h : (Function.support fun v => ord v y).Finite := (in_fin y).subset fun v hv h1 => by
    apply hv
    simp only [ord, h1, WithZero.log_one, neg_zero]
  exact ⟨Finsupp.ofSupportFinite _ h, fun v M => Int.ModEq.refl _⟩

theorem in_den (hZ : Z_Cut) {B : Set (HeightOneSpectrum (𝓞 k))} (hB : B.Finite) :
    HasDirichletDensity Bᶜ 1 := by
  obtain ⟨hs, ht⟩ := hZ k
  have hlog : Tendsto (fun s : ℝ => Real.log (1 / (s - 1))) (nhdsWithin 1 (Set.Ioi 1)) atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    have h1 : Tendsto (fun s : ℝ => s - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => s - 1) (nhds 1) (nhds (1 - 1)) :=
          (continuous_id.sub continuous_const).tendsto 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using sub_pos.2 (Set.mem_Ioi.1 hs)
    simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h1
  have hB0 : Tendsto (fun s : ℝ => primeIdealZetaSum B s / Real.log (1 / (s - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hlog.const_div_atTop (B.ncard : ℝ)) ?_ ?_
    · filter_upwards [hlog.eventually_gt_atTop 0] with s h
      exact div_nonneg (primeIdealZetaSum_nonneg _ _) h.le
    · filter_upwards [hlog.eventually_gt_atTop 0, self_mem_nhdsWithin] with s h h1
      exact div_le_div_of_nonneg_right (primeIdealZetaSum_le_card_of_finite hB
        (by linarith [Set.mem_Ioi.1 h1])) h.le
  have h2 := (ht.sub hB0).div ht one_ne_zero
  rw [sub_zero, div_one] at h2
  refine h2.congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0, self_mem_nhdsWithin] with s h h1
  have h3 := (hs s h1).tsum_subtype_add_tsum_subtype_compl B
  have h4 : primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 k))) s =
      primeIdealZetaSum B s + primeIdealZetaSum Bᶜ s := by
    rw [primeIdealZetaSum_def, tsum_univ
      fun v : HeightOneSpectrum (𝓞 k) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s), ← h3]
    rfl
  simp only [Pi.div_apply]
  rw [← sub_div, div_div_div_cancel_right₀ h.ne', h4, add_sub_cancel_left]

theorem in_main (hZ : Z_Cut) : ExistsCompleteCurveInstance := by
  classical
  intro k _ _ m x h0 h1 hx
  let y : Fin (m + 2) → Fin (m + 2) → kˣ := fun i j =>
    if h : i = j then 1 else Units.mk0 (x j - x i) (sub_ne_zero.2 fun h' => h (hx h').symm)
  have hy : ∀ i j, i ≠ j → (y i j : k) = x j - x i := fun i j h => by simp [y, h]
  let B : Set (HeightOneSpectrum (𝓞 k)) := ⋃ i, ⋃ j, {v | v.valuation k (y i j : k) ≠ 1}
  have hB : B.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j => in_fin _
  refine ⟨fun i j => in_const (y i j), Bᶜ, fun M => ⟨1, ?_⟩, fun i j _ => in_val _, in_den hZ hB,
    fun v hv => ?_, fun i j h => ⟨y i j, hy i j h.ne, fun M => ⟨1, by simp [in_const]⟩⟩⟩
  · apply Units.ext
    change (y 0 1 : k) = _
    rw [hy 0 1 Fin.zero_ne_one, h0, h1]
    simp
  have hu : ∀ i j, v.valuation k (y i j : k) = 1 := fun i j => by
    by_contra h
    exact hv (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, h⟩⟩)
  have ha : ∀ j, ∃ a : 𝓞 k, v.valuation k ((a : k) - x j) < 1 ∧ (j = 0 → a = 0) ∧
      (j = 1 → a = 1) := by
    intro j
    by_cases j0 : j = 0
    · exact ⟨0, by simp [j0, h0], fun _ => rfl, fun h => absurd (j0.symm.trans h) Fin.zero_ne_one⟩
    by_cases j1 : j = 1
    · exact ⟨1, by simp [j1, h1], fun h => absurd h j0, fun _ => rfl⟩
    have h2 := hu 0 j
    rw [hy 0 j (Ne.symm j0), h0, sub_zero] at h2
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer h2.le 1
    exact ⟨a, ha, fun h => absurd h j0, fun h => absurd h j1⟩
  choose a ha ha0 ha1 using ha
  refine ⟨a, ha0 0 rfl, ha1 1 rfl, fun i j h => ?_⟩
  have h3 : v.valuation k ((y i j : k) - ((a j - a i : 𝓞 k) : k)) < 1 := by
    have : (y i j : k) - ((a j - a i : 𝓞 k) : k) = ((a i : k) - x i) - ((a j : k) - x j) := by
      rw [hy i j h.ne]
      push_cast
      ring
    rw [this]
    exact Valuation.map_sub_lt _ (ha i) (ha j)
  refine ⟨fun M => ?_, fun hm => ?_, fun M _ => ⟨1, by simpa [in_const] using h3⟩⟩
  · simp [in_const, ord, hu]
  · have h4 := Valuation.map_add_lt _ h3 ((v.valuation_lt_one_iff_mem (K := k) _).2 hm)
    erw [sub_add_cancel] at h4
    exact absurd (hu i j) h4.ne
end In
end AbsoluteGrothendieck.DegreeOnePrimeRigidity
