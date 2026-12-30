import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.SenOperatorTrace.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.WeightIdentity.IsotypicTraceKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PowerCompatibility.GroupEigenspaces

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem gt_dist_coset (Q : Dist p F) (N : Subgroup F) (hNo : IsOpen (N : Set F))
    [Fintype (F ⧸ N)] (r : F ⧸ N → F) (hmk : ∀ g, ((r g : F) : F ⧸ N) = g)
    (f : LocallyConstant F ℂ_[p]) (hf : ∀ a b, a⁻¹ * b ∈ N → f b = f a)
    (val : F → ℂ_[p]) (hval : ∀ (d : F) (g : LocallyConstant F ℂ_[p]),
      IsInd p g {x | d⁻¹ * x ∈ N} → Q g = val d) :
    Q f = ∑ g, f (r g) * val (r g) := by
  classical
  have hNc : IsClopen (N : Set F) := ⟨Subgroup.isClosed_of_isOpen N hNo, hNo⟩
  have hS' : ∀ a : F, IsClopen {x | a⁻¹ * x ∈ N} := fun a =>
    hNc.preimage (continuous_const.mul continuous_id)
  let e : F → LocallyConstant F ℂ_[p] := fun a => LocallyConstant.charFn ℂ_[p] (hS' a)
  have hex : ∀ a x, e a x = if a⁻¹ * x ∈ N then 1 else 0 := by
    intro a x
    simp only [e, LocallyConstant.coe_charFn, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have hInd : ∀ a, IsInd p (e a) {x | a⁻¹ * x ∈ N} := by
    intro a x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [hex]; exact if_pos hx
    · rw [hex]; exact if_neg hx
  have hdec : f = ∑ g, f (r g) • e (r g) := by
    ext x
    have hev : (∑ g, f (r g) • e (r g)) x = ∑ g, f (r g) * e (r g) x := by
      have := map_sum (LocallyConstant.evalₗ ℂ_[p] x) (fun g => f (r g) • e (r g)) Finset.univ
      simp only [LocallyConstant.evalₗ_apply, LocallyConstant.smul_apply, smul_eq_mul] at this
      exact this
    rw [hev, Finset.sum_eq_single ((x : F ⧸ N))]
    · have hmem : (r (x : F ⧸ N))⁻¹ * x ∈ N := QuotientGroup.eq.mp (hmk _)
      rw [hex, if_pos hmem, mul_one]
      exact hf _ _ hmem
    · intro g _ hg
      rw [hex, if_neg, mul_zero]
      intro hmem
      exact hg ((hmk g).symm.trans (QuotientGroup.eq.mpr hmem))
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hdec]
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, smul_eq_mul, hval (r g) (e (r g)) (hInd _)]

variable [CompactSpace F]

open scoped Classical in
theorem gt_haar_chr (Ha : Dist p F) (hHa : gt_IsHaar p Ha) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) (ψ : LocallyConstant F ℂ_[p]) (hψ : IsChr p V ψ) :
    (V.index : ℂ_[p]) * Ha ψ = if ∀ x ∈ V, ψ x = 1 then 1 else 0 := by
  classical
  have hKo : IsOpen ((characterKernel₂ p V ψ hψ : Subgroup F) : Set F) :=
    hV.inter (ψ.isLocallyConstant.isOpen_fiber 1)
  obtain ⟨hNo, hNn, hNK⟩ := AbsoluteGrothendieck.SecondMomentModules.normalCore_isOpen_normal_le (characterKernel₂ p V ψ hψ) hKo
  set N := (characterKernel₂ p V ψ hψ).normalCore with hNdef
  have hNV : N ≤ V := fun x hx => (hNK hx).1
  have hN1 : ∀ n ∈ N, ψ n = 1 := fun x hx => (hNK hx).2
  haveI := hNn
  haveI : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  letI : Fintype (F ⧸ N) := Fintype.ofFinite _
  obtain ⟨r, hmk⟩ : ∃ r : F ⧸ N → F, ∀ g, ((r g : F) : F ⧸ N) = g :=
    ⟨fun g => Quotient.out g, fun g => QuotientGroup.out_eq' g⟩
  have hQ := gt_dist_coset p Ha N hNo r hmk ψ (fun a b h => isChr_apply_eq_of_inv_mul_mem p hψ hNV hN1 h)
    (fun _ => (N.index : ℂ_[p])⁻¹) (fun d g hg => hHa N hNn hNo d g hg)
  rw [hQ, ← Finset.sum_mul]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (Finset.univ.filter fun g : F ⧸ N => r g ∈ V).card := ⟨_, rfl⟩
  have hcard : n * V.index = N.index := by
    have hmem : ∀ g, g ∈ V.map (QuotientGroup.mk' N) ↔ r g ∈ V := by
      intro g
      constructor
      · rintro ⟨v, hv, hvg⟩
        have h1 : v⁻¹ * r g ∈ N := QuotientGroup.eq.mp (by rw [hmk]; exact hvg)
        have := V.mul_mem hv (hNV h1)
        simpa using this
      · intro h
        exact ⟨r g, h, hmk g⟩
    have h1 := Subgroup.card_mul_index (V.map (QuotientGroup.mk' N))
    rw [Subgroup.index_map_eq V (QuotientGroup.mk'_surjective N)
      (by rw [QuotientGroup.ker_mk']; exact hNV)] at h1
    have h3 : Nat.card (V.map (QuotientGroup.mk' N)) = n := by
      rw [hn]
      calc Nat.card (V.map (QuotientGroup.mk' N)) = Nat.card {g // r g ∈ V} :=
            Nat.card_congr (Equiv.subtypeEquivRight hmem)
        _ = Fintype.card {g // r g ∈ V} := Nat.card_eq_fintype_card
        _ = _ := Fintype.card_subtype _
    rw [← h3, h1]
    rfl
  have hNi : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hNi' : (N.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hNi
  split_ifs with htriv
  · have hsum : ∑ g, ψ (r g) = (n : ℂ_[p]) := by
      rw [hn, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : r g ∈ V
      · rw [htriv _ hg, if_pos hg, Nat.cast_one]
      · rw [hψ.1 _ hg, if_neg hg, Nat.cast_zero]
    rw [hsum]
    have hc : (n : ℂ_[p]) * (V.index : ℂ_[p]) = N.index := by exact_mod_cast hcard
    field_simp
    rw [mul_comm]
    exact hc
  · push_neg at htriv
    obtain ⟨v, hv, hv1⟩ := htriv
    have hshift := AbsoluteGrothendieck.SenOperatorFreeProP.WeightIdentity.id_sum_shift p r hmk ψ
      (fun a m hm => isChr_apply_eq_of_inv_mul_mem p hψ hNV hN1 (by simpa using hm)) v
    have hmul : ∀ g, ψ (r g * v) = ψ (r g) * ψ v := by
      intro g
      by_cases hg : r g ∈ V
      · exact hψ.2.2 _ hg _ hv
      · have hgv : r g * v ∉ V := fun h => hg (by
          have := V.mul_mem h (V.inv_mem hv)
          simpa using this)
        rw [hψ.1 _ hg, hψ.1 _ hgv, zero_mul]
    simp_rw [hmul] at hshift
    rw [← Finset.sum_mul] at hshift
    have hS : ∑ g, ψ (r g) = 0 := by
      have h2 : (∑ g, ψ (r g)) * (ψ v - 1) = 0 := by rw [mul_sub, mul_one, hshift, sub_self]
      exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hv1)
    rw [hS, zero_mul, mul_zero]

end
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
