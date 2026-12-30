import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.LogarithmicDerivative.Eigenvalue.Twists
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerSpectralNormMultiplicative

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.ApproxLogDerivative.EigenvalueCharacters

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm
  MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) {ι : Type} [Fintype ι]

theorem mono_zero_C_mem_A₂ (k : ℕ) (c : Cp) : S.mono 0 (C c) ∈ S.A k ⊤ :=
  mono_mem_A_of_mem_lat_of_mem_OP (zero_mem _) (C_mem_restricted_top S c)

theorem mono_one_mem {k : ℕ} {a : padicRationalSpace p S.h} (ha : a ∈ S.lat k) : S.mono a 1 ∈ S.A k ⊤ :=
  mono_mem_A_of_mem_lat_of_mem_OP ha (Subring.one_mem _)

theorem sum_mono_zero_C_mul {κ : Type*} (s : Finset κ) (w : κ → Cp) (z : S.Ainf) :
    ∑ i ∈ s, S.mono 0 (C (w i)) * z = S.mono 0 (C (∑ i ∈ s, w i)) * z := by
  rw [← Finset.sum_mul, sum_mono_eq_mono_sum, map_sum]

theorem monoC_sub (a b : Cp) : S.mono 0 (C (a - b)) = S.mono 0 (C a) - S.mono 0 (C b) := by
  unfold W4Base.mono
  rw [map_sub, AddMonoidAlgebra.single_sub, map_sub]

theorem monoC_mul_assoc (a b : Cp) (X : S.Ainf) :
    S.mono 0 (C a) * (S.mono 0 (C b) * X) = S.mono 0 (C (a * b)) * X := by
  rw [← mul_assoc, mono_C_mul_mono_C]

def weightedTwistMean (ζ : ι → padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ i, ∀ t ∈ S.T, ζ i t = 0)
    (w : ι → Cp) (z : S.Ainf) : S.Ainf :=
  ∑ i, S.mono 0 (C (w i)) * charTwistQuotientHom S (ζ i) (hζ i) z

variable (ζ : ι → padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ i, ∀ t ∈ S.T, ζ i t = 0) (w : ι → Cp)

theorem weightedTwistMean_sub (z z' : S.Ainf) :
    weightedTwistMean S ζ hζ w (z - z') = weightedTwistMean S ζ hζ w z - weightedTwistMean S ζ hζ w z' := by
  simp only [weightedTwistMean, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem weightedTwistMean_mul_fix {F : S.Ainf} (hF : ∀ i, charTwistQuotientHom S (ζ i) (hζ i) F = F) (z : S.Ainf) :
    weightedTwistMean S ζ hζ w (z * F) = weightedTwistMean S ζ hζ w z * F := by
  simp only [weightedTwistMean, map_mul, hF, Finset.sum_mul, mul_assoc]

theorem weightedTwistMean_C_mul (c : Cp) (z : S.Ainf) :
    weightedTwistMean S ζ hζ w (S.mono 0 (C c) * z) = S.mono 0 (C c) * weightedTwistMean S ζ hζ w z := by
  simp only [weightedTwistMean, map_mul, charTwistQuotientHom_mono_zero_C, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem dA_weightedTwistMean {L : LeafData S} (Y : leafFunctionData S L) (n : ℕ) (z : S.Ainf) :
    Y.dA n (weightedTwistMean S ζ hζ w z) = weightedTwistMean S ζ hζ w (Y.dA n z) := by
  simp only [weightedTwistMean, map_sum, dA_mono_zero_C_mul, dA_charTwistQuotientHom]

theorem weightedTwistMean_mem {k : ℕ} {z : S.Ainf} (hz : z ∈ S.A k ⊤) : weightedTwistMean S ζ hζ w z ∈ S.A k ⊤ :=
  Subring.sum_mem _ fun i _ => Subring.mul_mem _ (mono_zero_C_mem_A₂ S k _) (charTwistQuotientHom_mem_A S _ _ hz)

theorem weightedTwistMean_bound (hn : ∀ i v, ‖additiveCharValue (ζ i) v‖ = 1) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ i, ‖w i‖ ≤ B) {k : ℕ} {z : S.Ainf} (hz : z ∈ S.A k ⊤) :
    S.snorm (weightedTwistMean S ζ hζ w z) ≤ B * S.snorm z := by
  have hr := hasRep_of_mem S hz
  refine (hasRestrictedRepresentative_sum_and_snorm_le S Finset.univ _ (fun i _ => hasRep_mul S
    (hasRep_mono S (C_mem_restricted_top S _)) (hasRep_twQ S (ζ i) (hζ i) hr))
    (mul_nonneg hB (snorm_nonneg₂ S _)) fun i _ => ?_).2
  rw [snorm_C_mul S _ (hasRep_twQ S (ζ i) (hζ i) hr),
    snorm_twQ S (ζ i) (hζ i) (hn i) hr]
  exact mul_le_mul_of_nonneg_right (hw i) (snorm_nonneg₂ S _)

theorem charTwistQuotientHom_sum_mono_mul (m M : ℕ) (htriv : ∀ i, ∀ w ∈ S.lat m, ζ i w = 0)
    (c : (Fin S.h → Fin (p ^ M)) → S.Ainf) (hc : ∀ κ, c κ ∈ S.A m ⊤) (i : ι) :
    charTwistQuotientHom S (ζ i) (hζ i) (∑ κ, S.mono (latticeQuotientRep S m M κ) 1 * c κ) =
      ∑ κ, S.mono 0 (C (additiveCharValue (ζ i) (latticeQuotientRep S m M κ))) *
        (S.mono (latticeQuotientRep S m M κ) 1 * c κ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [map_mul, tw_mono_one, charTwistQuotientHom_eq_self_of_trivial S (ζ i) (hζ i) (htriv i) (hc κ), mul_assoc]

open Classical in
theorem mem_A_of_charTwistQuotientHom_fixed (m M : ℕ) (htriv : ∀ i, ∀ w ∈ S.lat m, ζ i w = 0)
    (horth : ∀ c ∈ S.lat (m + M), ∑ i, additiveCharValue (ζ i) c =
      if c ∈ S.lat m then (Fintype.card ι : Cp) else 0)
    (hN : (Fintype.card ι : Cp) ≠ 0) {x : S.Ainf} (hx : x ∈ S.A (m + M) ⊤)
    (hinv : ∀ i, charTwistQuotientHom S (ζ i) (hζ i) x = x) : x ∈ S.A m ⊤ := by
  classical
  obtain ⟨c, hc, hxe⟩ := exists_eq_sum_mono_latticeModPowRep_mul S m M hx
  have hsum : ∑ i, charTwistQuotientHom S (ζ i) (hζ i) x =
      ∑ κ, S.mono 0 (C (if latticeQuotientRep S m M κ ∈ S.lat m then (Fintype.card ι : Cp) else 0)) *
        (S.mono (latticeQuotientRep S m M κ) 1 * c κ) := by
    have e : x = ∑ κ, S.mono (latticeQuotientRep S m M κ) 1 * c κ := hxe
    rw [e]
    simp only [charTwistQuotientHom_sum_mono_mul S ζ hζ m M htriv c hc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [sum_mono_zero_C_mul, horth _ (latticeQuotientRep_mem S m M κ)]
  have hsum' : ∑ i, charTwistQuotientHom S (ζ i) (hζ i) x = S.mono 0 (C (Fintype.card ι : Cp)) * x := by
    simp only [hinv]
    have : ∑ _i : ι, x = ∑ _i : ι, S.mono 0 (C 1) * x := by
      simp only [mono_zero_one₂, one_mul]
    rw [this, sum_mono_zero_C_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hmem : S.mono 0 (C (Fintype.card ι : Cp)) * x ∈ S.A m ⊤ := by
    rw [← hsum', hsum]
    refine Subring.sum_mem _ fun κ _ => ?_
    split_ifs with hκ
    · exact Subring.mul_mem _ (mono_zero_C_mem_A₂ S m _)
        (Subring.mul_mem _ (mono_one_mem S hκ) (hc κ))
    · rw [map_zero, mono_zero_fn, zero_mul]
      exact Subring.zero_mem _
  have : x = S.mono 0 (C ((Fintype.card ι : Cp)⁻¹)) * (S.mono 0 (C (Fintype.card ι : Cp)) * x) := by
    rw [← mul_assoc, mono_C_mul_mono_C, inv_mul_cancel₀ hN, mono_zero_one₂, one_mul]
  rw [this]
  exact Subring.mul_mem _ (mono_zero_C_mem_A₂ S m _) hmem

open Classical in
theorem weightedTwistMean_comp (m M : ℕ) (htriv : ∀ i, ∀ w ∈ S.lat m, ζ i w = 0)
    (horth : ∀ c ∈ S.lat (m + M), ∑ i, additiveCharValue (ζ i) c =
      if c ∈ S.lat m then (Fintype.card ι : Cp) else 0)
    (hN : (Fintype.card ι : Cp) ≠ 0)
    (c : (Fin S.h → Fin (p ^ M)) → S.Ainf) (hc : ∀ κ, c κ ∈ S.A m ⊤) (κ0 : Fin S.h → Fin (p ^ M)) :
    weightedTwistMean S ζ hζ (fun i => (Fintype.card ι : Cp)⁻¹ * (additiveCharValue (ζ i) (latticeQuotientRep S m M κ0))⁻¹)
      (∑ κ, S.mono (latticeQuotientRep S m M κ) 1 * c κ) = S.mono (latticeQuotientRep S m M κ0) 1 * c κ0 := by
  classical
  unfold weightedTwistMean
  simp only [charTwistQuotientHom_sum_mono_mul S ζ hζ m M htriv c hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ κ, ∑ i, S.mono 0 (C ((Fintype.card ι : Cp)⁻¹ *
        (additiveCharValue (ζ i) (latticeQuotientRep S m M κ0))⁻¹)) *
      (S.mono 0 (C (additiveCharValue (ζ i) (latticeQuotientRep S m M κ))) * (S.mono (latticeQuotientRep S m M κ) 1 * c κ)) =
      S.mono 0 (C (if κ = κ0 then 1 else 0)) * (S.mono (latticeQuotientRep S m M κ) 1 * c κ) := by
    intro κ
    simp only [monoC_mul_assoc]
    rw [sum_mono_zero_C_mul]
    congr 3
    have h1 : ∀ i, (Fintype.card ι : Cp)⁻¹ * (additiveCharValue (ζ i) (latticeQuotientRep S m M κ0))⁻¹ *
        additiveCharValue (ζ i) (latticeQuotientRep S m M κ) =
        (Fintype.card ι : Cp)⁻¹ * additiveCharValue (ζ i) (latticeQuotientRep S m M κ - latticeQuotientRep S m M κ0) := by
      intro i
      rw [additiveCharValue_sub, mul_assoc]
    simp only [h1]
    rw [← Finset.mul_sum, horth _ (sub_mem (latticeQuotientRep_mem S m M κ) (latticeQuotientRep_mem S m M κ0))]
    have hiff : latticeQuotientRep S m M κ - latticeQuotientRep S m M κ0 ∈ S.lat m ↔ κ = κ0 := by
      constructor
      · exact fun h => latticeModPowRep_inj S m M κ κ0 h
      · rintro rfl; rw [sub_self]; exact zero_mem _
    by_cases hk : κ = κ0
    · rw [if_pos (hiff.2 hk), if_pos hk, inv_mul_cancel₀ hN]
    · rw [if_neg (fun h => hk (hiff.1 h)), if_neg hk, mul_zero]
  simp only [hterm]
  rw [Finset.sum_eq_single κ0]
  · rw [if_pos rfl, mono_zero_one₂, one_mul]
  · intro κ _ hk
    rw [if_neg hk, map_zero, mono_zero_fn, zero_mul]
  · intro h; exact absurd (Finset.mem_univ κ0) h

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.ApproxLogDerivative.EigenvalueCharacters
