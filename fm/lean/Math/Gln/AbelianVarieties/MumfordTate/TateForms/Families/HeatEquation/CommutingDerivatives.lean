import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.LevelInvertible

open Complex
open scoped ContDiff

noncomputable section
namespace MumfordTateTateForms.LG

section
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem hasDerivAt_coord_line_partialDeriv {F : (σ → ℂ) → ℂ} (k : σ) (hF : DifferentiableAt ℂ F 0) :
    HasDerivAt (fun t : ℂ => F (t • Pi.single k 1)) (partialDerivAt k F 0) 0 := by
  have h1 : HasDerivAt (fun t : ℂ => t • (Pi.single k 1 : σ → ℂ)) (Pi.single k 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single k (1 : ℂ) : σ → ℂ)
  have h2 : HasFDerivAt F (fderiv ℂ F 0) ((fun t : ℂ => t • (Pi.single k 1 : σ → ℂ)) 0) := by
    simpa using hF.hasFDerivAt
  exact h2.comp_hasDerivAt 0 h1

theorem partialDeriv_coord_mul_add_const_mul {A B : (σ → ℂ) → ℂ} (k j : σ) (c : ℂ) {z : σ → ℂ} (hA : DifferentiableAt ℂ A z)
    (hB : DifferentiableAt ℂ B z) : partialDerivAt j (fun w => w k * A w + c * B w) z =
      (Pi.single j (1 : ℂ) : σ → ℂ) k * A z + z k * partialDerivAt j A z + c * partialDerivAt j B z := by
  have hk : HasFDerivAt (fun w : σ → ℂ => w k) (ContinuousLinearMap.proj k : (σ → ℂ) →L[ℂ] ℂ) z :=
    (ContinuousLinearMap.proj k : (σ → ℂ) →L[ℂ] ℂ).hasFDerivAt
  have h : HasFDerivAt (fun w => w k * A w + c * B w) _ z := (hk.mul hA.hasFDerivAt).add (hB.hasFDerivAt.const_mul c)
  rw [partialDerivAt, h.fderiv]
  simp only [partialDerivAt, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply]
  ring

theorem foldr_partialDeriv_coord_mul_leibniz {F : (σ → ℂ) → ℂ} (hF : ∀ z, AnalyticAt ℂ F z) (k : σ) (L : List σ) :
    L.foldr partialDerivAt (fun z => z k * F z) =
      fun z => z k * L.foldr partialDerivAt F z + (L.count k : ℂ) * (L.erase k).foldr partialDerivAt F z := by
  induction L with
  | nil => funext z; simp
  | cons j L ih =>
    have hA : ∀ z, AnalyticAt ℂ (L.foldr partialDerivAt F) z := fun z => analyticAt_foldr_partialDeriv (hF z) L
    have hB : ∀ z, AnalyticAt ℂ ((L.erase k).foldr partialDerivAt F) z := fun z => analyticAt_foldr_partialDeriv (hF z) _
    funext z
    rw [List.foldr_cons, ih, partialDeriv_coord_mul_add_const_mul k j _ (hA z).differentiableAt (hB z).differentiableAt]
    by_cases hjk : j = k
    · subst hjk
      rw [List.erase_cons_head, List.count_cons_self]
      by_cases hm : j ∈ L
      · have hp := foldr_partialDeriv_eqOn_of_perm (List.perm_cons_erase hm).symm F (hF z)
        simp only [List.foldr_cons] at hp
        rw [hp, Pi.single_eq_same]
        simp only [List.foldr_cons]
        push_cast
        ring
      · rw [List.count_eq_zero.mpr hm, Pi.single_eq_same]
        simp only [List.foldr_cons]
        push_cast
        ring
    · rw [List.erase_cons_tail (by simpa using hjk), List.count_cons_of_ne hjk, Pi.single_eq_of_ne' hjk]
      simp only [List.foldr_cons]
      ring

theorem multiDeriv_coord_mul_at_zero {F : (σ → ℂ) → ℂ} (hF : ∀ z, AnalyticAt ℂ F z) (k : σ) (β : σ →₀ ℕ) :
    β.toMultiset.toList.foldr partialDerivAt (fun z => z k * F z) 0 =
      (β k : ℂ) * (β - Finsupp.single k 1).toMultiset.toList.foldr partialDerivAt F 0 := by
  rw [foldr_partialDeriv_coord_mul_leibniz hF k]
  simp only [Pi.zero_apply, zero_mul, zero_add]
  have hc : β.toMultiset.toList.count k = β k := by
    rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
  rw [hc]
  rcases Nat.eq_zero_or_pos (β k) with h0 | hpos
  · simp [h0]
  · congr 1
    symm
    apply foldr_partialDeriv_toList_eq _ (hF 0)
    have hle : Finsupp.single k 1 ≤ β := by
      rw [Finsupp.single_le_iff]; exact hpos
    rw [← Multiset.coe_erase, Multiset.coe_toList]
    conv_lhs => rw [← tsub_add_cancel_of_le hle]
    rw [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_smul, add_comm, Multiset.singleton_add,
      Multiset.erase_cons_head]

theorem multiDeriv_partialDeriv_partialDeriv_at_zero {F : (σ → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) (k j : σ) (β : σ →₀ ℕ) :
    β.toMultiset.toList.foldr partialDerivAt (partialDerivAt k (partialDerivAt j F)) 0 =
      (β + Finsupp.single k 1 + Finsupp.single j 1).toMultiset.toList.foldr partialDerivAt F 0 := by
  have e : β.toMultiset.toList.foldr partialDerivAt (partialDerivAt k (partialDerivAt j F)) = (β.toMultiset.toList ++ [k, j]).foldr partialDerivAt F := by
    rw [List.foldr_append]; rfl
  rw [e, foldr_partialDeriv_toList_eq _ hF]
  rw [← Multiset.coe_add, Multiset.coe_toList, Finsupp.toMultiset_add, Finsupp.toMultiset_add,
    Finsupp.toMultiset_single, Finsupp.toMultiset_single, one_smul, one_smul, add_assoc]
  rfl

theorem multiDeriv_partialDeriv_at_zero {F : (σ → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) (k : σ) (β : σ →₀ ℕ) :
    β.toMultiset.toList.foldr partialDerivAt (partialDerivAt k F) 0 = (β + Finsupp.single k 1).toMultiset.toList.foldr partialDerivAt F 0 := by
  have e : β.toMultiset.toList.foldr partialDerivAt (partialDerivAt k F) = (β.toMultiset.toList ++ [k]).foldr partialDerivAt F := by
    rw [List.foldr_append]; rfl
  rw [e, foldr_partialDeriv_toList_eq _ hF]
  rw [← Multiset.coe_add, Multiset.coe_toList, Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_smul]
  rfl

end

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem analyticAt_fderiv_apply_prod {H : (ι → ℂ) × (κ → ℂ) → ℂ} {p} (hH : AnalyticAt ℂ H p) (v : (ι → ℂ) × (κ → ℂ)) :
    AnalyticAt ℂ (fun q => fderiv ℂ H q v) p :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hH.fderiv

theorem fderiv_fderiv_apply_symm_prod {H : (ι → ℂ) × (κ → ℂ) → ℂ} {p} (hH : AnalyticAt ℂ H p) (v w : (ι → ℂ) × (κ → ℂ)) :
    fderiv ℂ (fun q => fderiv ℂ H q w) p v = fderiv ℂ (fun q => fderiv ℂ H q v) p w := by
  have hs := (hH.contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega
  have hd : DifferentiableAt ℂ (fderiv ℂ H) p := hH.fderiv.differentiableAt
  rw [fderiv_clm_apply hd (differentiableAt_const w), fderiv_clm_apply hd (differentiableAt_const v)]
  simpa using hs v w

def secondBlockDerivatives (L : List κ) (H : (ι → ℂ) × (κ → ℂ) → ℂ) : (ι → ℂ) × (κ → ℂ) → ℂ :=
  L.foldr (fun k H => fun p => fderiv ℂ H p ((0 : ι → ℂ), (Pi.single k 1 : κ → ℂ))) H

theorem analyticAt_secondBlockDerivatives {H : (ι → ℂ) × (κ → ℂ) → ℂ} {p} (hH : AnalyticAt ℂ H p) (L : List κ) :
    AnalyticAt ℂ (secondBlockDerivatives L H) p := by
  induction L with
  | nil => exact hH
  | cons k L ih => exact analyticAt_fderiv_apply_prod ih _

theorem partialDeriv_snd_slice_eq_fderiv {H : (ι → ℂ) × (κ → ℂ) → ℂ} (ξ : ι → ℂ) {w : κ → ℂ} (hH : DifferentiableAt ℂ H (ξ, w))
    (k : κ) : partialDerivAt k (fun w => H (ξ, w)) w = fderiv ℂ H (ξ, w) ((0 : ι → ℂ), (Pi.single k 1 : κ → ℂ)) := by
  have h : HasFDerivAt (fun w => H (ξ, w)) _ w := hH.hasFDerivAt.comp w (hasFDerivAt_prodMk_right ξ w)
  rw [partialDerivAt, h.fderiv]
  simp

theorem partialDeriv_fst_slice_eq_fderiv {H : (ι → ℂ) × (κ → ℂ) → ℂ} {ξ : ι → ℂ} (w : κ → ℂ) (hH : DifferentiableAt ℂ H (ξ, w))
    (ν : ι) : partialDerivAt ν (fun ξ => H (ξ, w)) ξ = fderiv ℂ H (ξ, w) ((Pi.single ν 1 : ι → ℂ), (0 : κ → ℂ)) := by
  have h : HasFDerivAt (fun ξ => H (ξ, w)) _ ξ := hH.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_left ξ w)
  rw [partialDerivAt, h.fderiv]
  simp

theorem foldr_partialDeriv_slice_eqOn_secondBlockDerivatives {H : (ι → ℂ) × (κ → ℂ) → ℂ} (ξ : ι → ℂ) (L : List κ) :
    Set.EqOn (L.foldr partialDerivAt (fun w => H (ξ, w))) (fun w => secondBlockDerivatives L H (ξ, w)) {w | AnalyticAt ℂ H (ξ, w)} := by
  have hV : IsOpen {w : κ → ℂ | AnalyticAt ℂ H (ξ, w)} :=
    (isOpen_analyticAt ℂ H).preimage (continuous_const.prodMk continuous_id)
  induction L with
  | nil => intro w _; rfl
  | cons k L ih =>
    intro w hw
    simp only [List.foldr_cons]
    rw [eqOn_partialDeriv_of_eqOn hV ih k hw, partialDeriv_snd_slice_eq_fderiv ξ (analyticAt_secondBlockDerivatives hw L).differentiableAt k]
    rfl

theorem fderiv_secondBlockDerivatives_comm {H : (ι → ℂ) × (κ → ℂ) → ℂ} (v : (ι → ℂ) × (κ → ℂ)) (L : List κ) :
    ∀ p ∈ {p | AnalyticAt ℂ H p}, fderiv ℂ (secondBlockDerivatives L H) p v = secondBlockDerivatives L (fun q => fderiv ℂ H q v) p := by
  induction L with
  | nil => intro p _; rfl
  | cons k L ih =>
    intro p hp
    have hU : IsOpen {p | AnalyticAt ℂ H p} := isOpen_analyticAt ℂ H
    have hev : (fun q => fderiv ℂ (secondBlockDerivatives L H) q v) =ᶠ[nhds p] secondBlockDerivatives L (fun q => fderiv ℂ H q v) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hp) ih
    show fderiv ℂ (fun q => fderiv ℂ (secondBlockDerivatives L H) q ((0 : ι → ℂ), (Pi.single k 1 : κ → ℂ))) p v =
      fderiv ℂ (secondBlockDerivatives L (fun q => fderiv ℂ H q v)) p ((0 : ι → ℂ), (Pi.single k 1 : κ → ℂ))
    rw [fderiv_fderiv_apply_symm_prod (analyticAt_secondBlockDerivatives hp L), hev.fderiv_eq]

theorem partialDeriv_foldr_partialDeriv_slice_comm {G : (ι → ℂ) × (κ → ℂ) → ℂ} (hG : ∀ w, AnalyticAt ℂ G (0, w)) (ν : ι) (L : List κ) :
    partialDerivAt ν (fun ξ => L.foldr partialDerivAt (fun w => G (ξ, w)) 0) 0 = L.foldr partialDerivAt (fun w => partialDerivAt ν (fun ξ => G (ξ, w)) 0) 0 := by
  set v : (ι → ℂ) × (κ → ℂ) := ((Pi.single ν 1 : ι → ℂ), (0 : κ → ℂ))
  have hR : (fun w => partialDerivAt ν (fun ξ => G (ξ, w)) 0) = fun w => (fun q => fderiv ℂ G q v) ((0 : ι → ℂ), w) := by
    funext w; exact partialDeriv_fst_slice_eq_fderiv w (hG w).differentiableAt ν
  have hR2 := foldr_partialDeriv_slice_eqOn_secondBlockDerivatives (H := fun q => fderiv ℂ G q v) 0 L (show (0 : κ → ℂ) ∈ _ from analyticAt_fderiv_apply_prod (hG 0) v)
  rw [hR, hR2]
  have hW : IsOpen {ξ : ι → ℂ | AnalyticAt ℂ G (ξ, 0)} :=
    (isOpen_analyticAt ℂ G).preimage (continuous_id.prodMk continuous_const)
  have hev : (fun ξ => L.foldr partialDerivAt (fun w => G (ξ, w)) 0) =ᶠ[nhds 0] fun ξ => secondBlockDerivatives L G (ξ, 0) :=
    Filter.eventuallyEq_of_mem (hW.mem_nhds (hG 0)) fun ξ hξ => foldr_partialDeriv_slice_eqOn_secondBlockDerivatives ξ L hξ
  rw [partialDerivAt, hev.fderiv_eq, ← partialDerivAt, partialDeriv_fst_slice_eq_fderiv 0 (analyticAt_secondBlockDerivatives (hG 0) L).differentiableAt ν]
  exact fderiv_secondBlockDerivatives_comm v L _ (hG 0)

end

end MumfordTateTateForms.LG
