import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
namespace Sieg
section tau
variable {n : ℕ} {τ : Fin n → ℝ} {c T : ℝ}
theorem gap_step (h1 : ∀ a b : Fin n, a ≤ b → -c ≤ τ a - τ b)
    (h2 : ∀ j, 0 < j → j < n → ¬ Gap j τ T) (i : ℕ) (h : i + 1 < n) :
    τ ⟨i, by omega⟩ - τ ⟨i + 1, h⟩ ≤ |T| + 2 * |c| := by
  have g := h2 (i + 1) (Nat.succ_pos _) h
  simp only [Gap, not_forall, not_le] at g
  obtain ⟨a, b, ha, hb, e⟩ := g
  have e1 := h1 a ⟨i, by omega⟩ (Fin.le_def.2 (by simp; omega))
  have e2 := h1 ⟨i + 1, h⟩ b (Fin.le_def.2 (by simpa using hb))
  linarith [le_abs_self T, le_abs_self c]
theorem gap_up (h1 : ∀ a b : Fin n, a ≤ b → -c ≤ τ a - τ b)
    (h2 : ∀ j, 0 < j → j < n → ¬ Gap j τ T) (d : ℕ) :
    ∀ i (h : i + d < n), τ ⟨i, by omega⟩ - τ ⟨i + d, h⟩ ≤ d * (|T| + 2 * |c|) := by
  induction d with
  | zero => intro i h; simp
  | succ d ih =>
    intro i h
    have a := ih i (by omega)
    have b := gap_step h1 h2 (i + d) (by omega)
    have e : (⟨i + (d + 1), h⟩ : Fin n) = ⟨i + d + 1, by omega⟩ := rfl
    rw [e]; push_cast; linarith
theorem gap_abs (h1 : ∀ a b : Fin n, a ≤ b → -c ≤ τ a - τ b)
    (h2 : ∀ j, 0 < j → j < n → ¬ Gap j τ T) (a b : Fin n) :
    |τ a - τ b| ≤ n * (|T| + 2 * |c|) + |c| := by
  have D0 : 0 ≤ |T| + 2 * |c| := by positivity
  have key : ∀ a b : Fin n, a ≤ b → τ a - τ b ≤ n * (|T| + 2 * |c|) := fun a b h => by
    have hl : a.val ≤ b.val := h
    have := gap_up h1 h2 (b.val - a.val) a.val (by have := b.2; omega)
    have e : (⟨a.val + (b.val - a.val), by have := b.2; omega⟩ : Fin n) = b := Fin.ext (by simp; omega)
    rw [e] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ D0)
    exact_mod_cast (Nat.sub_le _ _).trans b.2.le
  have c0 := abs_nonneg c
  have N0 : 0 ≤ (n : ℝ) * (|T| + 2 * |c|) := by positivity
  rcases le_total a b with h | h
  · have u := key a b h
    have v := h1 a b h
    exact abs_le.2 ⟨by linarith [le_abs_self c], by linarith⟩
  · have u := key b a h
    have v := h1 b a h
    exact abs_le.2 ⟨by linarith, by linarith [le_abs_self c]⟩
theorem mean_abs (hn : 0 < n) {B : ℝ} (h : ∀ a b, |τ a - τ b| ≤ B) (a : Fin n) :
    |τ a - (∑ b, τ b) / n| ≤ B := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : τ a - (∑ b, τ b) / n = (∑ b, (τ a - τ b)) / n := by
    rw [Finset.sum_sub_distrib]; simp; field_simp
  rw [e, abs_div, abs_of_pos n0, div_le_iff₀ n0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun b _ => h a b).trans ?_)
  simp [mul_comm]
end tau
section main
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem continuous_tG₂ : Continuous (tG : GL (Fin n) (AdeleRingProduct K) → G K n) :=
  ((continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_realComponent w)).prodMk
    (continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent w))).prodMk (SymplecticTransfer.glMap_cont continuous_snd)
theorem cover0 : ∃ (ω C : Set (GL (Fin n) (AdeleRingProduct K))) (c : ℝ), IsCompact ω ∧ IsCompact C ∧ (∀ u ∈ ω, LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) ∧
    ∀ g : GL (Fin n) (AdeleRingProduct K), ∃ γ : GL (Fin n) K, ∃ u ∈ ω, ∃ t, ∃ k ∈ C, (∀ a b, a ≤ b → -c ≤ t a - t b) ∧
      GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.φK K) γ * g = u * aT t * k := by
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin n) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  obtain ⟨ω, E, c, h1, h2, h3, h4⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel P
  obtain ⟨c', hc⟩ := LocalHarmonicAnalysis.Red.chain (ι := Fin n) c
  refine ⟨ω, (LocalHarmonicAnalysis.Red.dU '' E) * (P.K : Set _), c', h1, (h2.image LocalHarmonicAnalysis.Red.continuous_dU).mul P.cpt, h3, fun g => ?_⟩
  obtain ⟨γ, u, hu, t, d, hd, k, hk, ht, e⟩ := h4 g
  exact ⟨γ, u, hu, t, LocalHarmonicAnalysis.Red.dU d * k, Set.mul_mem_mul ⟨d, hd, rfl⟩ hk, hc t ht, e⟩
theorem cover : ∃ (Ω Ck : Set (G K n)) (c : ℝ), IsSiegelDatum Ω Ck ∧ ∀ g : G K n, ∃ γ τ, Sie Ω Ck c (rationalToAdelicGL₄ K _ γ * g) τ := by
  obtain ⟨ω, C, c, h1, h2, h3, h4⟩ := cover0 (K := K) (n := n)
  refine ⟨tG '' ω, tG '' C, c, ⟨h1.image continuous_tG₂, h2.image continuous_tG₂, ?_⟩, fun g => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]; exact h3 u hu
  · obtain ⟨γ, u, hu, t, k, hk, ht, e⟩ := h4 (jG g)
    refine ⟨γ, t, tG u, ⟨u, hu, rfl⟩, tG k, ⟨k, hk, rfl⟩, ht, ?_⟩
    apply LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective
    simp only [map_mul, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, splitTorusElement]
    exact e
theorem deep_meas {Ω Ck : Set (G K n)} (hΩ : IsCompact Ω) (hC : IsCompact Ck) (cA : Continuous (splitTorusElement : _ → G K n))
    (c T : ℝ) (j : ℕ) : MeasurableSet (Deep Ω Ck c j T) := by
  let A : Set (Fin n → ℝ) := {τ | (∀ a b : Fin n, a ≤ b → -c ≤ τ a - τ b) ∧ Gap j τ T}
  have Ac : IsClosed A := by
    simp only [A, Gap, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ ?_ <;>
    · refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
      first
        | exact isClosed_le continuous_const (by fun_prop)
        | exact isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  let f : G K n × (Fin n → ℝ) × G K n → G K n := fun p => p.1 * splitTorusElement p.2.1 * p.2.2
  have fc : Continuous f := by
    have := cA
    fun_prop
  let S (N : ℕ) : Set (G K n × (Fin n → ℝ) × G K n) :=
    Ω ×ˢ ((Set.pi Set.univ fun _ => Set.Icc (-(N : ℝ)) N) ∩ A) ×ˢ Ck
  have Sc : ∀ N, IsCompact (S N) := fun N =>
    hΩ.prod (((isCompact_univ_pi fun _ => isCompact_Icc).inter_right Ac).prod hC)
  have e : Deep Ω Ck c j T = ⋃ N, f '' S N := by
    ext y
    simp only [Deep, Sie, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨τ, ⟨u, hu, k, hk, h, rfl⟩, g⟩
      obtain ⟨N, hN⟩ := exists_nat_ge (∑ a, |τ a|)
      refine ⟨N, (u, τ, k), ⟨hu, ⟨fun a _ => ?_, h, g⟩, hk⟩, rfl⟩
      have := (Finset.single_le_sum (f := fun a => |τ a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans hN
      exact abs_le.1 this
    · rintro ⟨N, ⟨u, τ, k⟩, ⟨hu, ⟨-, h, g⟩, hk⟩, rfl⟩
      exact ⟨τ, ⟨u, hu, k, hk, h, rfl⟩, g⟩
  rw [e]
  exact MeasurableSet.iUnion fun N => ((Sc N).image fc).isClosed.measurableSet
theorem rest (hn : 0 < n) {Ω Ck : Set (G K n)} (hΩ : IsCompact Ω) (hC : IsCompact Ck)
    (cL : Continuous (LogAbsDet : G K n → ℝ)) (mL : ∀ a b : G K n, LogAbsDet (a * b) = LogAbsDet a + LogAbsDet b)
    (tL : ∀ τ, LogAbsDet (splitTorusElement τ : G K n) = dK K * ∑ a, τ a) (sc : ∀ τ, (aSc τ : G K n) = splitTorusElement fun _ => τ)
    (ad : ∀ τ τ', (splitTorusElement (τ + τ') : G K n) = splitTorusElement τ * splitTorusElement τ') (cA : Continuous (splitTorusElement : _ → G K n))
    (ce : ∀ τ (g : G K n), aSc τ * g = g * aSc τ) (c T : ℝ) :
    ∃ C, IsCompact C ∧ ∀ y τ, Sie Ω Ck c y τ → (∀ j, 0 < j → j < n → ¬ Gap j τ T) → normOneProjection y ∈ C := by
  obtain ⟨b1, hb1⟩ := (hΩ.image cL).isBounded.exists_norm_le
  obtain ⟨b2, hb2⟩ := (hC.image cL).isBounded.exists_norm_le
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d0 : (0 : ℝ) < dK K := by exact_mod_cast AutomorphicRepresentationsGL.dK_pos
  have d1 : (1 : ℝ) ≤ dK K * n := by
    have a : (1 : ℝ) ≤ dK K := by exact_mod_cast AutomorphicRepresentationsGL.dK_pos
    have b : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  let M : ℝ := n * (|T| + 2 * |c|) + |c| + (|b1| + |b2|)
  let f : G K n × (Fin n → ℝ) × G K n → G K n := fun p => p.1 * splitTorusElement p.2.1 * p.2.2
  have fc : Continuous f := by
    have := cA
    fun_prop
  refine ⟨f '' (Ω ×ˢ (Set.pi Set.univ fun _ => Set.Icc (-M) M) ×ˢ Ck),
    (hΩ.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod hC)).image fc, ?_⟩
  rintro y τ ⟨u, hu, k, hk, h, rfl⟩ hg
  set s : ℝ := -(LogAbsDet (u * splitTorusElement τ * k) / (dK K * n)) with hs
  refine ⟨(u, (fun _ => s) + τ, k), ⟨hu, fun a _ => ?_, hk⟩, ?_⟩
  · have e1 := gap_abs h hg
    have e2 := mean_abs hn e1 a
    have l1 : |LogAbsDet u| ≤ |b1| := (hb1 _ ⟨u, hu, rfl⟩).trans (le_abs_self _)
    have l2 : |LogAbsDet k| ≤ |b2| := (hb2 _ ⟨k, hk, rfl⟩).trans (le_abs_self _)
    have e3 : s + τ a = (τ a - (∑ b, τ b) / n) - (LogAbsDet u + LogAbsDet k) / (dK K * n) := by
      rw [hs, mL, mL, tL]; field_simp; ring
    have e4 : |(LogAbsDet u + LogAbsDet k) / (dK K * n)| ≤ |b1| + |b2| := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < dK K * n)]
      refine (div_le_self (abs_nonneg _) d1).trans ((abs_add_le _ _).trans (add_le_add l1 l2))
    have e5 : |s + τ a| ≤ M := by
      rw [e3]
      exact (abs_sub _ _).trans (add_le_add e2 e4)
    exact abs_le.1 e5
  · show u * splitTorusElement ((fun _ => s) + τ) * k = normOneProjection (u * splitTorusElement τ * k)
    have e0 : normOneProjection (u * splitTorusElement τ * k) = aSc s * (u * splitTorusElement τ * k) := rfl
    have e1 : (splitTorusElement (fun _ => s) : G K n) = aSc s := (sc s).symm
    have e2 : u * aSc s = aSc s * u := (ce s u).symm
    rw [e0, ad, e1, ← mul_assoc u, e2]
    simp only [mul_assoc]
end main
end Sieg
theorem sieg_main : Sieg := by
  intro hB K _ _ n hn
  obtain ⟨cL, mL, -, -, tL, sc, ad, cA, ce, -⟩ := hB K n
  refine ⟨Sieg.cover, fun Ω Ck c hD T => ⟨fun j => Sieg.deep_meas hD.1 hD.2.1 cA c T j, ?_⟩⟩
  exact Sieg.rest hn hD.1 hD.2.1 cL mL tL sc ad cA ce c T
end IsobaricSumTheory
end
