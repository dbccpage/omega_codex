import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.CharacterTwist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.CharacterExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.LatticeRepresentation

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def padicIntOfNormLeOne (z : ℚ_[p]) (hz : ‖z‖ ≤ 1) : ℤ_[p] := ⟨z, hz⟩

theorem padicIntOfNormLeOne_coe (z : ℚ_[p]) (hz : ‖z‖ ≤ 1) : ((padicIntOfNormLeOne z hz : ℤ_[p]) : ℚ_[p]) = z := rfl

def scaledPadicToZMod (M N : ℕ) (x : ℚ_[p]) : ZMod (p ^ (N + M)) :=
  if hx : ‖(p : ℚ_[p]) ^ M * x‖ ≤ 1 then PadicInt.toZModPow (N + M) (padicIntOfNormLeOne _ hx) else 0

theorem ppow_mul_le {M : ℕ} {x : ℚ_[p]} (hx : ‖x‖ ≤ (p : ℝ) ^ M) :
    ‖(p : ℚ_[p]) ^ M * x‖ ≤ 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_mul, Padic.norm_p_pow]
  calc (p : ℝ) ^ (-(M : ℤ)) * ‖x‖ ≤ (p : ℝ) ^ (-(M : ℤ)) * (p : ℝ) ^ M :=
        mul_le_mul_of_nonneg_left hx (zpow_nonneg hp.le _)
    _ = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hp.ne')]

theorem scaledPadicToZMod_eq {M N : ℕ} {x y : ℚ_[p]} (hx : ‖x‖ ≤ (p : ℝ) ^ M) (hy : ‖y‖ ≤ (p : ℝ) ^ M)
    (h : scaledPadicToZMod M N x = scaledPadicToZMod M N y) : ‖x - y‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx' := ppow_mul_le hx
  have hy' := ppow_mul_le hy
  unfold scaledPadicToZMod at h
  rw [dif_pos hx', dif_pos hy', ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at h
  rw [PadicInt.norm_def] at h
  simp only [PadicInt.coe_sub, padicIntOfNormLeOne_coe] at h
  rw [← mul_sub, norm_mul, Padic.norm_p_pow] at h
  have hM : (0 : ℝ) < (p : ℝ) ^ (-(M : ℤ)) := zpow_pos hp _
  have key : (p : ℝ) ^ (-((N + M : ℕ) : ℤ)) = (p : ℝ) ^ (-(N : ℤ)) * (p : ℝ) ^ (-(M : ℤ)) := by
    rw [← zpow_add₀ hp.ne']
    congr 1
    push_cast
    ring
  rw [key, mul_comm ((p : ℝ) ^ (-(N : ℤ)))] at h
  exact le_of_mul_le_mul_left h hM

theorem finite_lat_quotient_of_ball_subset (S : W4Base p Cp G) (W : AddSubgroup (padicRationalSpace p S.h)) (M N : ℕ)
    (hN : ∀ a : padicRationalSpace p S.h, (∀ i, ‖a i‖ ≤ (p : ℝ) ^ (-(N : ℤ))) → a ∈ W) :
    Finite (S.lat M ⧸ W.addSubgroupOf (S.lat M)) := by
  classical
  have : NeZero (p ^ (N + M)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let ρ : S.lat M → (Fin S.h → ZMod (p ^ (N + M))) :=
    fun a i => scaledPadicToZMod M N ((a : padicRationalSpace p S.h) i)
  have hρ : ∀ a b : S.lat M, ρ a = ρ b →
      (QuotientAddGroup.mk a : S.lat M ⧸ W.addSubgroupOf (S.lat M)) = QuotientAddGroup.mk b := by
    intro a b hab
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    apply hN
    intro i
    have ha : ∀ i, ‖(a : padicRationalSpace p S.h) i‖ ≤ (p : ℝ) ^ M := a.2
    have hb : ∀ i, ‖(b : padicRationalSpace p S.h) i‖ ≤ (p : ℝ) ^ M := b.2
    have := scaledPadicToZMod_eq (ha i) (hb i) (congrFun hab i)
    have e : ((-a + b : S.lat M) : padicRationalSpace p S.h) i = -((a : padicRationalSpace p S.h) i - (b : padicRationalSpace p S.h) i) := by
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply]
      abel
    rw [e, norm_neg]
    exact this
  let f : (Fin S.h → ZMod (p ^ (N + M))) → S.lat M ⧸ W.addSubgroupOf (S.lat M) := fun t =>
    if ht : ∃ a, ρ a = t then QuotientAddGroup.mk (Classical.choose ht) else 0
  refine Finite.of_surjective f ?_
  intro q
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine ⟨ρ a, ?_⟩
  have ht : ∃ b, ρ b = ρ a := ⟨a, rfl⟩
  simp only [f, dif_pos ht]
  exact hρ _ _ (Classical.choose_spec ht)

theorem torsion_exists_pos_nsmul_mem_lat (S : W4Base p Cp G) (M : ℕ) (v : padicRationalSpace p S.h) :
    ∃ k : ℕ, 0 < k ∧ k • v ∈ S.lat M := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ‖v‖ hp
  refine ⟨p ^ j, pow_pos (Fact.out : p.Prime).pos _, ?_⟩
  rw [← AbsoluteGrothendieck.PadicPeriodAnalysis.R.ppow_smul]
  intro i
  show ‖((p : ℚ_[p]) ^ j • v) i‖ ≤ (p : ℝ) ^ M
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, Padic.norm_p_pow]
  have hvi : ‖v i‖ ≤ (p : ℝ) ^ j := (norm_le_pi_norm v i).trans hj.le
  calc (p : ℝ) ^ (-(j : ℤ)) * ‖v i‖ ≤ (p : ℝ) ^ (-(j : ℤ)) * (p : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left hvi (zpow_nonneg (by linarith) _)
    _ = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (by linarith))]
    _ ≤ (p : ℝ) ^ M := one_le_pow₀ hp.le

variable (S : W4Base p Cp G)

theorem mono_C_mul_mono (c : Cp) (b : padicRationalSpace p S.h) (f : S.PS) :
    S.mono 0 (C c) * S.mono b f = S.mono b (C c * f) := by
  unfold W4Base.mono
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, zero_add]

theorem sum_mono_eq_mono_sum {ι : Type*} (t : Finset ι) (b : padicRationalSpace p S.h) (g : ι → S.PS) :
    ∑ i ∈ t, S.mono b (g i) = S.mono b (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [W4Base.mono, AddMonoidAlgebra.single_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
    unfold W4Base.mono
    rw [AddMonoidAlgebra.single_add, map_add]

theorem mono_zero_fn (b : padicRationalSpace p S.h) : S.mono b 0 = 0 := by
  unfold W4Base.mono
  rw [AddMonoidAlgebra.single_zero, map_zero]

theorem hasRep_sum {ι : Type*} (t : Finset ι) (x : ι → S.Ainf)
    (hx : ∀ i ∈ t, hasRestrictedRepresentative S (x i)) : hasRestrictedRepresentative S (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hasRep_zero S
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact hasRep_add S (hx a (Finset.mem_insert_self a t))
      (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

theorem fixedLevelComponentBound_holds : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.fixedLevelComponentBound S := by
  classical
  intro hW m'
  obtain ⟨n0, hn0⟩ := hW.T_sub
  obtain ⟨N, hN⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.R.T_nbhd S
  let M := m' + n0
  let W := AddSubgroup.closure S.T
  have hWL : W ≤ S.lat M :=
    (AddSubgroup.closure_le _).2 (hn0.trans (S.lat_mono (Nat.le_add_left n0 m')))
  have hfin := finite_lat_quotient_of_ball_subset S W M N (fun a ha => AddSubgroup.subset_closure (hN a ha))
  obtain ⟨ι, _, ζ, hcard, htriv, hroot, horth⟩ :=
    exists_characters_sum_eq_ite_mem (K := Cp) W (S.lat M) hWL hfin (torsion_exists_pos_nsmul_mem_lat S M)
  refine ⟨‖(Fintype.card ι : Cp)‖⁻¹, ?_⟩
  intro s f a hsa hdist hf b hb
  have hx : hasRestrictedRepresentative S (∑ b' ∈ s, S.mono b' (f b')) :=
    hasRep_sum S s _ fun b' hb' => hasRep_mono S (hf b' hb')
  have hζT : ∀ i, ∀ t ∈ S.T, ζ i t = 0 := fun i t ht => htriv i t (AddSubgroup.subset_closure ht)
  have hn : ∀ i v, ‖additiveCharValue (ζ i) v‖ = 1 := fun i v => additiveCharValue_norm (ζ i) (hroot i v)
  let y : ι → S.Ainf := fun i => S.mono 0 (C ((additiveCharValue (ζ i) b)⁻¹)) *
    charTwistQuotientHom S (ζ i) (hζT i) (∑ b' ∈ s, S.mono b' (f b'))
  have hy : ∀ i, hasRestrictedRepresentative S (y i) := fun i =>
    hasRep_mul S (hasRep_mono S (C_mem_restricted_top S _))
      (hasRep_twQ S (ζ i) (hζT i) hx)
  have hyn : ∀ i, S.snorm (y i) = S.snorm (∑ b' ∈ s, S.mono b' (f b')) := by
    intro i
    simp only [y]
    rw [snorm_C_mul S _ (hasRep_twQ S (ζ i) (hζT i) hx),
      snorm_twQ S (ζ i) (hζT i) (hn i) hx, norm_inv, hn, inv_one, one_mul]
  have hyi : ∀ i, y i = ∑ b' ∈ s, S.mono b' (C (additiveCharValue (ζ i) (b' - b)) * f b') := by
    intro i
    simp only [y]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [charTwistQuotientHom_mono, mono_C_mul_mono, ← mul_assoc, ← map_mul, additiveCharValue_sub]
  have hL : ∀ b' ∈ s, b' - b ∈ S.lat M := by
    intro b' hb'
    have h1 : b' - b = (b' - a) - (b - a) := by abel
    rw [h1]
    exact S.lat_mono (Nat.le_add_right m' n0) (sub_mem (hsa b' hb') (hsa b hb))
  have hsum : ∑ i, y i = S.mono 0 (C (Fintype.card ι : Cp)) * S.mono b (f b) := by
    simp only [hyi]
    rw [Finset.sum_comm]
    have h2 : ∀ b' ∈ s, ∑ i, S.mono b' (C (additiveCharValue (ζ i) (b' - b)) * f b') =
        S.mono b' (C (if b' = b then (Fintype.card ι : Cp) else 0) * f b') := by
      intro b' hb'
      rw [sum_mono_eq_mono_sum, ← Finset.sum_mul, ← map_sum]
      have h3 : ∑ i, additiveCharValue (ζ i) (b' - b) = if b' = b then (Fintype.card ι : Cp) else 0 := by
        have := horth (b' - b) (hL b' hb')
        have hiff : b' - b ∈ W ↔ b' = b := by
          constructor
          · exact fun h => hdist b' hb' b hb h
          · rintro rfl; rw [sub_self]; exact zero_mem _
        simp only [additiveCharValue]
        rw [this]
        exact if_congr hiff rfl rfl
      rw [h3]
    rw [Finset.sum_congr rfl h2, Finset.sum_eq_single b]
    · rw [if_pos rfl, mono_C_mul_mono]
    · intro b' _ hb'
      rw [if_neg hb', map_zero, zero_mul, mono_zero_fn]
    · intro h
      exact absurd hb h
  have key := (hasRestrictedRepresentative_sum_and_snorm_le S Finset.univ y (fun i _ => hy i)
    (snorm_nonneg₂ S _) (fun i _ => (hyn i).le)).2
  rw [hsum, snorm_C_mul S _ (hasRep_mono S (hf b hb)),
    snorm_mono S hW b (hf b hb)] at key
  have hc : 0 < ‖(Fintype.card ι : Cp)‖ := norm_pos_iff.2 hcard
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact key

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel
