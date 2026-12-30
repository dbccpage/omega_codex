import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.QuotientCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.CharacterTwist

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem mono_CC (c d : Cp) (b : padicRationalSpace p S.h) (f : S.PS) :
    S.mono 0 (C c) * (S.mono 0 (C d) * S.mono b f) = S.mono b (C (c * d) * f) := by
  rw [mono_mul_mono_eq_mono_add_mul, mono_mul_mono_eq_mono_add_mul, zero_add, zero_add, ← mul_assoc, ← map_mul]

theorem norm_card_mul_gauss_le_snorm (hW : W4Norm S) (n : ℕ) (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS)
    (hs : ∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra ⊤)
    (hd : ∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) (a : padicRationalSpace p S.h) (ha : a ∈ s) :
    ‖((Nat.card (latticeModSmallSubgroup S n) : ℕ) : Cp)‖ * S.gauss (f a) ≤ S.snorm (∑ b ∈ s, S.mono b (f b)) := by
  classical
  haveI := latticeModSmallSubgroup_finite S n
  haveI := latticeQuotientCharacters_finite S n
  letI : Fintype (latticeQuotientCharacters S n) := Fintype.ofFinite _
  choose ψ hψ using exists_character_extension_latticeModSmall S n
  have hψT : ∀ χ, ∀ t ∈ S.T, ψ χ (Multiplicative.ofAdd t) = 1 := fun χ => character_extension_eq_one_of_mem_small S hT χ (ψ χ) (hψ χ)
  have hψ1 : ∀ χ a, ‖((ψ χ a : Cpˣ) : Cp)‖ = 1 := fun χ => norm_character_extension_eq_one S n χ (ψ χ) (hψ χ)
  set x := ∑ b ∈ s, S.mono b (f b) with hx
  have hmonoRep : ∀ b ∈ s, hasRestrictedRepresentative S (S.mono b (f b)) :=
    fun b hb => hasRep_of_mem S (n := n) (Subring.subset_closure ⟨b, (hs b hb).1, f b, (hs b hb).2, rfl⟩)
  have hxRep : hasRestrictedRepresentative S x := hasRep_of_mem S (n := n)
    (Subring.sum_mem _ fun b hb => Subring.subset_closure ⟨b, (hs b hb).1, f b, (hs b hb).2, rfl⟩)
  set N := Nat.card (latticeModSmallSubgroup S n)
  have key : ∑ χ, S.mono 0 (C ((ψ χ (Multiplicative.ofAdd (-a)) : Cpˣ) : Cp)) * limitAlgebraCharacterTwist S (ψ χ) (hψT χ) x =
      S.mono 0 (C ((N : ℕ) : Cp)) * S.mono a (f a) := by
    have h1 : ∀ χ, S.mono 0 (C ((ψ χ (Multiplicative.ofAdd (-a)) : Cpˣ) : Cp)) * limitAlgebraCharacterTwist S (ψ χ) (hψT χ) x =
        ∑ b ∈ s, S.mono b (C ((ψ χ (Multiplicative.ofAdd (b - a)) : Cpˣ) : Cp) * f b) := by
      intro χ
      rw [hx, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [limitAlgebraCharacterTwist_mono, mono_CC, ← Units.val_mul, ← map_mul, ← ofAdd_add, neg_add_eq_sub]
    simp only [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ b ∈ s, ∑ χ : latticeQuotientCharacters S n, S.mono b (C ((ψ χ (Multiplicative.ofAdd (b - a)) : Cpˣ) : Cp) * f b) =
        S.mono b (C (if b = a then ((N : ℕ) : Cp) else 0) * f b) := by
      intro b hb
      rw [← mono_sum₂, ← Finset.sum_mul, ← map_sum]
      have hba : b - a ∈ S.lat n := sub_mem (hs b hb).1 (hs a ha).1
      have h3 : ∀ χ : latticeQuotientCharacters S n, ((ψ χ (Multiplicative.ofAdd (b - a)) : Cpˣ) : Cp) =
          ((χ (Multiplicative.ofAdd (QuotientAddGroup.mk ⟨b - a, hba⟩)) : Cpˣ) : Cp) :=
        fun χ => by rw [hψ χ _ hba]
      simp only [h3]
      rw [sum_character_latticeModSmallSubgroup]
      congr 2
      have h4 : (QuotientAddGroup.mk ⟨b - a, hba⟩ : latticeModSmallSubgroup S n) = 0 ↔ b = a := by
        rw [mk_latticeModSmallSubgroup_eq_zero_iff]
        constructor
        · intro h; exact hd b hb a ha (AddSubgroup.subset_closure h)
        · intro h; show b - a ∈ S.T; rw [h, sub_self]; exact zero_mem_small S
      by_cases hb' : b = a
      · rw [if_pos (h4.2 hb'), if_pos hb']
      · rw [if_neg (fun h => hb' (h4.1 h)), if_neg hb']
    rw [Finset.sum_congr rfl h2, Finset.sum_eq_single a]
    · rw [if_pos rfl, mono_mul_mono_eq_mono_add_mul, zero_add]
    · intro b _ hb
      rw [if_neg hb, map_zero, zero_mul, mono_zero₂]
    · intro h; exact absurd ha h
  have hle : S.snorm (∑ χ, S.mono 0 (C ((ψ χ (Multiplicative.ofAdd (-a)) : Cpˣ) : Cp)) *
      limitAlgebraCharacterTwist S (ψ χ) (hψT χ) x) ≤ S.snorm x := by
    refine (hasRestrictedRepresentative_sum_and_snorm_le S Finset.univ _ (fun χ _ => ?_) (snorm_nonneg₂ S x)
      (fun χ _ => ?_)).2
    · exact hasRep_mul S (hasRep_of_mem S (n := 0)
        (Subring.subset_closure ⟨0, zero_mem _, _, C_mem_restricted_top S _, rfl⟩)) (limitAlgebraCharacterTwist_hasRep S _ _ hxRep)
    · rw [snorm_C_mul S _ (limitAlgebraCharacterTwist_hasRep S _ _ hxRep), hψ1, one_mul]
      exact limitAlgebraCharacterTwist_snorm S _ _ (hψ1 χ) hxRep
  rw [key, snorm_C_mul S _ (hmonoRep a ha), snorm_mono S hW _ (hs a ha).2] at hle
  exact hle

theorem componentSpectralBound_thm : componentSpectralBound S := by
  classical
  intro hW n hT
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨s, f, hs, hf, rfl⟩ := exists_eq_sum_finset_mono S n ⊤ hx
    set Tg := smallNormSubgroup S
    let rep : padicRationalSpace p S.h → padicRationalSpace p S.h := fun a => Quotient.out (QuotientAddGroup.mk a : padicRationalSpace p S.h ⧸ Tg)
    have hrep : ∀ a, rep a - a ∈ S.T := by
      intro a
      have h := QuotientAddGroup.eq.1 (Quotient.out_eq (QuotientAddGroup.mk a : padicRationalSpace p S.h ⧸ Tg))
      have : rep a - a = -(-rep a + a) := by abel
      rw [this]
      exact Tg.neg_mem h
    have hrepmk : ∀ a, (QuotientAddGroup.mk (rep a) : padicRationalSpace p S.h ⧸ Tg) = QuotientAddGroup.mk a :=
      fun a => Quotient.out_eq _
    refine ⟨s.image rep, fun b => ∑ a ∈ s with rep a = b, f a * S.expLin (S.lin (a - b)), ?_, ?_, ?_⟩
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      refine ⟨?_, Subring.sum_mem _ fun a' ha' => Subring.mul_mem _ (hf a') (expLin_mem S ?_)⟩
      · have : rep a = a + (rep a - a) := by abel
        rw [this]; exact add_mem (hs a ha) (hT (hrep a))
      · have h1 := (Finset.mem_filter.1 ha').2
        have : a' - rep a = -(rep a' - a') := by rw [h1]; abel
        rw [this]; exact Tg.neg_mem (hrep a')
    · intro b hb b' hb' hbb
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨a', -, rfl⟩ := Finset.mem_image.1 hb'
      have h1 : (QuotientAddGroup.mk (rep a) : padicRationalSpace p S.h ⧸ Tg) = QuotientAddGroup.mk (rep a') := by
        rw [QuotientAddGroup.eq]
        have : -rep a + rep a' = -(rep a - rep a') := by abel
        rw [this]; exact Tg.neg_mem ((mem_closure_T S).1 hbb)
      rw [hrepmk, hrepmk] at h1
      show rep a = rep a'
      simp only [rep, h1]
    · rw [← Finset.sum_fiberwise_of_maps_to (g := rep) (t := s.image rep)
        (fun a ha => Finset.mem_image_of_mem rep ha)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mono_sum₂]
      refine Finset.sum_congr rfl fun a ha => ?_
      have h1 := (Finset.mem_filter.1 ha).2
      have ht : a - b ∈ S.T := by
        have : a - b = -(rep a - a) := by rw [h1]; abel
        rw [this]; exact Tg.neg_mem (hrep a)
      rw [← mono_add_T S ht]
      congr 1; abel
  · have hN : (0 : ℝ) < ‖((Nat.card (latticeModSmallSubgroup S n) : ℕ) : Cp)‖ :=
      norm_pos_iff.2 (Nat.cast_ne_zero.2 (card_Q_pos S n).ne')
    refine ⟨‖((Nat.card (latticeModSmallSubgroup S n) : ℕ) : Cp)‖⁻¹, fun s f hs hd a ha => ?_⟩
    rw [le_inv_mul_iff₀ hN]
    exact norm_card_mul_gauss_le_snorm S hW n hT s f hs hd a ha

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
