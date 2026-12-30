import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.Defs
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.EchelonForm
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace GapCountLemmas

theorem sum_ne_zero_of_norm_lt {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] (x : ι → ℂ_[l]) (i0 : ι) (M : ℝ)
    (hM : 0 < M) (h0 : ‖x i0‖ = M) (h : ∀ i, i ≠ i0 → ‖x i‖ < M) : ∑ i, x i ≠ 0 := by
  have hU := (ul_padicComplex l).1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hr : ‖∑ i ∈ Finset.univ.erase i0, x i‖ < M := by
    rcases (Finset.univ.erase i0).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sum_empty, norm_zero]; exact hM
    · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne x
      exact lt_of_le_of_lt hle (h i (Finset.ne_of_mem_erase hi))
  intro hz
  have hne : ‖x i0‖ ≠ ‖∑ i ∈ Finset.univ.erase i0, x i‖ := by rw [h0]; exact ne_of_gt hr
  have h3 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
  rw [hz, norm_zero, h0] at h3
  have : M ≤ max M ‖∑ i ∈ Finset.univ.erase i0, x i‖ := le_max_left _ _
  linarith

theorem mem_one {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
    (M : GaussModel b F) (m : ℕ) : MemPoleMultipleSpace M m 1 := by
  refine ⟨fun Q _ => one_mem _, fun Q hQ => ?_⟩
  have hi : M.t⁻¹ ∈ Q.1 := (Q.1.mem_or_inv_mem M.t).resolve_left hQ
  rw [one_div, ← inv_pow]
  exact pow_mem hi m

end GapCountLemmas

open GapCountLemmas in
theorem genusLeNumberOfGaps_isAwayFromConstantTerms (h0 : L0) (hCe : DiscOrdersSumDegree) (hCd : PoleSpaceDimensionBound) (hCl : PivotIsLeadingPivot) : GenusLeNumberOfGaps := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X hfin g hRR
  obtain ⟨hord, hsum⟩ := hCe l Ω κ F b M k τ hG r X
  obtain ⟨md, hmd⟩ := hCd l Ω κ F b M g hRR
  obtain ⟨ml, hml⟩ := hCl l Ω κ F b M k τ hG r X hfin
  let Γs := hfin.toFinset
  let m : ℕ := max (max md ml) (Γs.sup fun q => q.2 + 1)
  have hm1 : md ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm2 : ml ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm3 : (Γs.sup fun q => q.2 + 1) ≤ m := le_max_right _ _
  obtain ⟨hfd, hdim⟩ := hmd m hm1
  let T : Finset (PolarIndex r) := Finset.univ.biUnion fun j => (Finset.range (m * DiscOrderInverseParameter X j)).image fun s => (j, s)
  have hmemT : ∀ q : PolarIndex r, q ∈ T ↔ q.2 < m * DiscOrderInverseParameter X q.1 := by
    intro q
    simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, s, hs, rfl⟩; exact hs
    · intro h; exact ⟨q.1, q.2, h, rfl⟩
  have hTcard : T.card = m * ∑ j, DiscOrderInverseParameter X j := by
    rw [Finset.card_biUnion]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_image_of_injective _ (fun s s' h => (Prod.mk.inj h).2), Finset.card_range]
    · intro j _ j' _ hjj'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq hq'
      simp only [Finset.mem_image] at hq hq'
      obtain ⟨s, -, rfl⟩ := hq
      obtain ⟨s', -, h⟩ := hq'
      exact hjj' (Prod.mk.inj h).1.symm
  have hΓT : T.filter (· ∉ PivotSet X) = Γs := by
    ext q
    simp only [Finset.mem_filter, hmemT, Γs, Set.Finite.mem_toFinset, Set.mem_compl_iff]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have hq : q ∈ Γs := hfin.mem_toFinset.2 h
    have h1 := Finset.le_sup (f := fun q : PolarIndex r => q.2 + 1) hq
    have h2 := (hord q.1).1
    calc q.2 < q.2 + 1 := Nat.lt_succ_self _
      _ ≤ m := h1.trans hm3
      _ = m * 1 := (mul_one m).symm
      _ ≤ m * DiscOrderInverseParameter X q.1 := Nat.mul_le_mul_left _ h2
  let P := T.filter (· ∈ PivotSet X)
  have hcard : P.card + Γs.card = m * Module.finrank Ω⟮M.t⟯ F := by
    rw [← hΓT, ← hsum, ← hTcard]; exact Finset.card_filter_add_card_filter_not _
  have hf : ∀ p : P, ∃ f, MemPoleMultipleSpace M m f ∧ (∀ j i, ‖X.e f j i‖ ≤ 1) ∧ ‖po (X.e f) p.1‖ = 1 ∧
      ∀ p', PolarIndexOrder p.1 < PolarIndexOrder p' → ‖po (X.e f) p'‖ < 1 := fun p => by
    have hp := Finset.mem_filter.1 p.2
    exact hml m hm2 p.1 hp.2 ((hmemT p.1).1 hp.1)
  choose fp hfp using hf
  let v : Option P → F := fun o => o.elim 1 fp
  have hv1 : ∀ j n, X.e 1 j n = if n = 0 then 1 else 0 := fun j n => by
    have h1 := X.xp.1 1
    rw [map_one] at h1
    rw [h1]; simp
  have hli : LinearIndependent Ω v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    obtain ⟨o1, ho1⟩ := hne
    obtain ⟨o0, -, ho0⟩ := Finset.exists_max_image Finset.univ (fun o => ‖b.j (c o)‖) ⟨o1, Finset.mem_univ _⟩
    have hMpos : 0 < ‖b.j (c o0)‖ :=
      lt_of_lt_of_le (norm_pos_iff.2 ((map_ne_zero b.j).2 ho1)) (ho0 o1 (Finset.mem_univ _))
    have hE : ∀ j n, ∑ o, b.j (c o) * X.e (v o) j n = 0 := by
      intro j n
      have h1 : X.e (∑ o, c o • v o) j n = 0 := by rw [hc, discExpansion_zero h0 X]; rfl
      rw [echelonSpanning_sum h0, Finset.sum_apply, Finset.sum_apply] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Algebra.smul_def, echelonSpanning_smul h0]
    by_cases hS : ∃ p : P, ‖b.j (c (some p))‖ = ‖b.j (c o0)‖
    · obtain ⟨p1, hp1⟩ := hS
      obtain ⟨ps, hps, hmax⟩ := Finset.exists_max_image
        ((Finset.univ : Finset P).filter fun p => ‖b.j (c (some p))‖ = ‖b.j (c o0)‖) (fun p => PolarIndexOrder p.1)
        ⟨p1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp1⟩⟩
      have hpsM := (Finset.mem_filter.1 hps).2
      refine sum_ne_zero_of_norm_lt (fun o => b.j (c o) * X.e (v o) ps.1.1 (-((ps.1.2 : ℤ) + 1))) (some ps) _ hMpos
        ?_ ?_ (hE ps.1.1 (-((ps.1.2 : ℤ) + 1)))
      · show ‖b.j (c (some ps)) * X.e (fp ps) ps.1.1 (-((ps.1.2 : ℤ) + 1))‖ = _
        have h1 := (hfp ps).2.2.1
        unfold po at h1
        rw [norm_mul, hpsM, h1, mul_one]
      · intro o ho
        cases o with
        | none =>
          show ‖b.j (c none) * X.e 1 ps.1.1 (-((ps.1.2 : ℤ) + 1))‖ < _
          rw [hv1, if_neg (by omega), mul_zero, norm_zero]; exact hMpos
        | some q =>
          show ‖b.j (c (some q)) * X.e (fp q) ps.1.1 (-((ps.1.2 : ℤ) + 1))‖ < _
          have hqps : q ≠ ps := fun h => ho (by rw [h])
          have hky : PolarIndexOrder q.1 ≠ PolarIndexOrder ps.1 := fun h => hqps (Subtype.ext (polarIndexOrder_injective h))
          rw [norm_mul]
          rcases lt_or_gt_of_ne hky with hlt | hgt
          · have h2 := (hfp q).2.2.2 ps.1 hlt
            unfold po at h2
            calc ‖b.j (c (some q))‖ * ‖X.e (fp q) ps.1.1 (-((ps.1.2 : ℤ) + 1))‖
                ≤ ‖b.j (c o0)‖ * ‖X.e (fp q) ps.1.1 (-((ps.1.2 : ℤ) + 1))‖ :=
                  mul_le_mul_of_nonneg_right (ho0 _ (Finset.mem_univ _)) (norm_nonneg _)
              _ < ‖b.j (c o0)‖ := mul_lt_of_lt_one_right hMpos h2
          · have hqn : ‖b.j (c (some q))‖ < ‖b.j (c o0)‖ := by
              refine lt_of_le_of_ne (ho0 _ (Finset.mem_univ _)) (fun h => ?_)
              have := hmax q (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
              omega
            calc ‖b.j (c (some q))‖ * ‖X.e (fp q) ps.1.1 (-((ps.1.2 : ℤ) + 1))‖
                ≤ ‖b.j (c (some q))‖ * 1 := mul_le_mul_of_nonneg_left ((hfp q).2.1 _ _) (norm_nonneg _)
              _ < ‖b.j (c o0)‖ := by rw [mul_one]; exact hqn
    · have hno : ∀ p : P, ‖b.j (c (some p))‖ < ‖b.j (c o0)‖ := fun p =>
        lt_of_le_of_ne (ho0 _ (Finset.mem_univ _)) (fun h => hS ⟨p, h⟩)
      have hnone : ‖b.j (c none)‖ = ‖b.j (c o0)‖ := by
        cases o0 with
        | none => rfl
        | some p => exact absurd (hno p) (lt_irrefl _)
      refine sum_ne_zero_of_norm_lt (fun o => b.j (c o) * X.e (v o) 0 0) none _ hMpos ?_ ?_ (hE 0 0)
      · show ‖b.j (c none) * X.e 1 0 0‖ = _
        rw [hv1, if_pos rfl, mul_one, hnone]
      · intro o ho
        cases o with
        | none => exact absurd rfl ho
        | some q =>
          show ‖b.j (c (some q)) * X.e (fp q) 0 0‖ < _
          rw [norm_mul]
          calc ‖b.j (c (some q))‖ * ‖X.e (fp q) 0 0‖ ≤ ‖b.j (c (some q))‖ * 1 :=
                mul_le_mul_of_nonneg_left ((hfp q).2.1 _ _) (norm_nonneg _)
            _ < ‖b.j (c o0)‖ := by rw [mul_one]; exact hno q
  let W := Submodule.span Ω {f : F | MemPoleMultipleSpace M m f}
  have hvW : ∀ o, v o ∈ W := fun o => by
    cases o with
    | none => exact Submodule.subset_span (mem_one M m)
    | some p => exact Submodule.subset_span (hfp p).1
  let v' : Option P → W := fun o => ⟨v o, hvW o⟩
  have hli' : LinearIndependent Ω v' := LinearIndependent.of_comp W.subtype hli
  have hle := hli'.fintype_card_le_finrank
  rw [Fintype.card_option, Fintype.card_coe] at hle
  have hc' : ((P.card : ℤ) + Γs.card = (m : ℤ) * Module.finrank Ω⟮M.t⟯ F) := by exact_mod_cast hcard
  have hΓn : (PivotSet X)ᶜ.ncard = Γs.card := Set.ncard_eq_toFinset_card _ hfin
  have hle' : ((P.card : ℤ) + 1 ≤ Module.finrank Ω W) := by exact_mod_cast hle
  have : (g : ℤ) ≤ Γs.card := by linarith
  rw [hΓn]; exact_mod_cast this

end PadicSections.G.LocalCurveModels
