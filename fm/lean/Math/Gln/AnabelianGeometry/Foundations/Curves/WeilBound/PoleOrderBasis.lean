import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.RiemannRochSpaceGrowth
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums
import Gln.AnabelianGeometry.Foundations.Curves.SeriesEvaluation.ValuesAtPlace

noncomputable section

namespace PadicSections
namespace G
namespace RiemannRochSpaceDimensionCount

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem mem_riemannRochSpace_iff_inL₉ {D : HDiv k F} {f : F} : f ∈ LSp D ↔ InL D f := mem_riemannRochSpace_iff_inL₃

theorem one_in_riemannRochSpace_zero : InL (0 : HDiv k F) (1 : F) := by
  intro V t _; simp

theorem inL_pow {D : HDiv k F} {f : F} (hf : InL D f) (a : ℕ) : InL (a • D) (f ^ a) := by
  induction a with
  | zero => simpa using (one_in_riemannRochSpace_zero (k := k) (F := F))
  | succ a ih =>
    rw [pow_succ, succ_nsmul]
    exact RiemannRochSpaceMul.inL_mul ih hf

theorem one_in_riemannRochSpace_single_natCast (P : HPlace k F) (c : ℕ) : InL (Finsupp.single P (c : ℤ)) (1 : F) := by
  intro V t ht
  rw [map_one]
  by_cases h : P = V
  · subst h
    rw [Finsupp.single_eq_same, zpow_neg, zpow_natCast]
    exact one_le_inv_iff₀.2 ⟨zero_lt_iff.2 (pow_ne_zero _ (Voc_unif_ne_zero P ht)),
      pow_le_one₀ zero_le ht.1.le⟩
  · simp [h]

theorem mono {P : HPlace k F} {a b : ℤ} (hab : a ≤ b) {f : F}
    (hf : f ∈ LSp (Finsupp.single P a)) : f ∈ LSp (Finsupp.single P b) := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, b = a + c := ⟨(b - a).toNat, by omega⟩
  rw [mem_riemannRochSpace_iff_inL₉] at hf ⊢
  have := RiemannRochSpaceMul.inL_mul hf (one_in_riemannRochSpace_single_natCast P c)
  rw [mul_one, ← Finsupp.single_add, ← hc] at this
  exact this

theorem resFin (hdeg : ∀ V : HPlace k F, V.deg = 1) (R : HPlace k F) :
    FiniteDimensional k (R.ring ⧸ (R.max).comap R.ring.subtype) := by
  have h := hdeg R
  unfold HPlace.deg at h
  exact Module.finite_of_finrank_pos (by omega)

section Base

variable {g : ℕ} (hg : IsGenus k F (g : ℤ)) (h0 : Module.finrank k (LSp (0 : HDiv k F)) = 1)
  (hdeg : ∀ V : HPlace k F, V.deg = 1) (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
include hg


include hdeg hunif in
theorem step (R : HPlace k F) (D : HDiv k F) :
    Module.finrank k (LSp (D + Finsupp.single R 1)) ≤ Module.finrank k (LSp D) + 1 := by
  obtain ⟨t, ht⟩ := hunif R
  have := V.finrank_riemannRochSpace_add_single_le_add_deg hg ht (resFin hdeg R) D
  rw [hdeg R] at this
  exact this

include h0 hdeg hunif in
theorem upper (P : HPlace k F) (n : ℕ) :
    Module.finrank k (LSp (Finsupp.single P (n : ℤ))) ≤ n + 1 := by
  obtain ⟨t, ht⟩ := hunif P
  have := V.finrank_riemannRochSpace_add_single_le₃ hg ht (resFin hdeg P) 0 n
  rw [zero_add, h0, hdeg P] at this
  push_cast at this
  omega

include hdeg in
theorem lower (P : HPlace k F) (n : ℤ) :
    n + 1 - g ≤ (Module.finrank k (LSp (Finsupp.single P n)) : ℤ) := by
  have := (hg.1 (Finsupp.single P n)).2
  rw [RiemannRochSpaceMul.deg_single, hdeg P] at this
  simpa using this

end Base

theorem deg_sum (hdeg : ∀ V : HPlace k F, V.deg = 1) (S : Finset (HPlace k F)) :
    HDiv.deg (∑ x ∈ S, Finsupp.single x (1 : ℤ)) = S.card := by
  have e : ∀ D : HDiv k F, HDiv.deg D = degHom k F D := fun _ => rfl
  rw [e, map_sum]
  simp only [← e, RiemannRochSpaceMul.deg_single, hdeg]
  simp

theorem deg_nsmul (a : ℕ) (D : HDiv k F) : HDiv.deg (a • D) = a * HDiv.deg D := by
  have e : ∀ D : HDiv k F, HDiv.deg D = degHom k F D := fun _ => rfl
  rw [e, map_nsmul, ← e, nsmul_eq_mul]

open Classical in
theorem sum_single_apply (S : Finset (HPlace k F)) (V : HPlace k F) :
    (∑ x ∈ S, Finsupp.single x (1 : ℤ)) V = if V ∈ S then 1 else 0 := by
  classical
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem zeros_le {g : ℕ} (hg : IsGenus k F (g : ℤ)) (h0 : Module.finrank k (LSp (0 : HDiv k F)) = 1)
    (hdeg : ∀ V : HPlace k F, V.deg = 1) (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (P : HPlace k F) (n : ℕ) {f : F} (hf : f ∈ LSp (Finsupp.single P (n : ℤ))) (hf0 : f ≠ 0)
    (S : Finset (HPlace k F)) (hPS : P ∉ S) (hz : ∀ x ∈ S, x.1.valuation f < 1) : S.card ≤ n := by
  classical
  have h1 : InL (Finsupp.single P (n : ℤ) - ∑ x ∈ S, Finsupp.single x (1 : ℤ)) f := by
    intro V t ht
    have hfV := (mem_riemannRochSpace_iff_inL₉.1 hf) V t ht
    rw [Finsupp.sub_apply, sum_single_apply]
    by_cases hV : V ∈ S
    · have hPV : P ≠ V := fun h => hPS (h ▸ hV)
      rw [if_pos hV, Finsupp.single_apply, if_neg hPV]
      simpa using ht.2 f (hz V hV)
    · rw [if_neg hV, sub_zero]; exact hfV
  have h2 := inL_pow h1 (g + 1)
  have hmap : ∀ h ∈ LSp ((g + 1) • ∑ x ∈ S, Finsupp.single x (1 : ℤ)),
      f ^ (g + 1) * h ∈ LSp (Finsupp.single P (((g + 1) * n : ℕ) : ℤ)) := by
    intro h hh
    have := RiemannRochSpaceMul.inL_mul h2 (mem_riemannRochSpace_iff_inL₉.1 hh)
    rw [mem_riemannRochSpace_iff_inL₉]
    have e : (g + 1) • (Finsupp.single P (n : ℤ) - ∑ x ∈ S, Finsupp.single x (1 : ℤ)) +
        (g + 1) • ∑ x ∈ S, Finsupp.single x (1 : ℤ) = Finsupp.single P (((g + 1) * n : ℕ) : ℤ) := by
      rw [← smul_add, sub_add_cancel, Finsupp.smul_single]; push_cast; simp [nsmul_eq_mul]
    rwa [e] at this
  haveI := (hg.1 ((g + 1) • ∑ x ∈ S, Finsupp.single x (1 : ℤ))).1
  haveI := (hg.1 (Finsupp.single P (((g + 1) * n : ℕ) : ℤ))).1
  let ψ : LSp ((g + 1) • ∑ x ∈ S, Finsupp.single x (1 : ℤ)) →ₗ[k]
      LSp (Finsupp.single P (((g + 1) * n : ℕ) : ℤ)) :=
    LinearMap.codRestrict _ ((LinearMap.mulLeft k (f ^ (g + 1))).comp (LSp _).subtype)
      (fun h => hmap h.1 h.2)
  have hinj : Function.Injective ψ := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    simp only [ψ, LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, LinearMap.mulLeft_apply] at h
    exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ hf0) h)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hup := upper hg h0 hdeg hunif P ((g + 1) * n)
  have hlo := (hg.1 ((g + 1) • ∑ x ∈ S, Finsupp.single x (1 : ℤ))).2
  rw [deg_nsmul, deg_sum hdeg] at hlo
  have h3 : (Module.finrank k (LSp ((g + 1) • ∑ x ∈ S, Finsupp.single x (1 : ℤ))) : ℤ) ≤
      ((g + 1) * n : ℕ) + 1 := by exact_mod_cast hle.trans hup
  by_contra hc
  push_neg at hc
  have h4 : (n : ℤ) + 1 ≤ S.card := by exact_mod_cast hc
  push_cast at h3 hlo
  nlinarith

theorem exact_val {P : HPlace k F} {t : F} (ht : IsUnif P t) (j : ℤ) {f : F}
    (hf : f ∈ LSp (Finsupp.single P j)) (hf' : f ∉ LSp (Finsupp.single P (j - 1))) :
    P.1.valuation f = P.1.valuation t ^ (-j) := by
  have hw := Voc_unif_ne_zero P ht
  have hle : P.1.valuation f ≤ P.1.valuation t ^ (-j) := by
    simpa using (mem_riemannRochSpace_iff_inL₉.1 hf) P t ht
  have hnot : ¬ P.1.valuation f ≤ P.1.valuation t ^ (-(j - 1)) := by
    intro h
    apply hf'
    rw [mem_riemannRochSpace_iff_inL₉]
    intro V t' ht'
    by_cases hV : P = V
    · subst hV
      rw [Finsupp.single_eq_same, valuation_eq_of_isUnif₉ ht' ht]; exact h
    · have := (mem_riemannRochSpace_iff_inL₉.1 hf) V t' ht'
      simpa [hV] using this
  have hu : P.1.valuation (f * t ^ j) = P.1.valuation f * P.1.valuation t ^ j := by
    rw [map_mul, map_zpow₀]
  have hf_eq : P.1.valuation f = P.1.valuation (f * t ^ j) * P.1.valuation t ^ (-j) := by
    rw [hu, mul_assoc, ← zpow_add₀ hw]; simp
  have hu1 : P.1.valuation (f * t ^ j) ≤ 1 := by
    rw [hu]
    calc _ ≤ P.1.valuation t ^ (-j) * P.1.valuation t ^ j := mul_le_mul_left hle _
      _ = 1 := by rw [← zpow_add₀ hw]; simp
  have hu2 : ¬ P.1.valuation (f * t ^ j) < 1 := by
    intro hlt
    apply hnot
    have h3 := ht.2 _ hlt
    rw [hf_eq]
    calc _ ≤ P.1.valuation t * P.1.valuation t ^ (-j) := mul_le_mul_left h3 _
      _ = P.1.valuation t ^ (-(j - 1)) := by
        rw [← zpow_one_add₀ hw]; congr 1; ring
  have hu3 : P.1.valuation (f * t ^ j) = 1 := le_antisymm hu1 (not_lt.1 hu2)
  rw [hf_eq, hu3, one_mul]

theorem neg_zero' (h0 : Module.finrank k (LSp (0 : HDiv k F)) = 1)
    (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {P : HPlace k F} {f : F}
    (hf : f ∈ LSp (Finsupp.single P (-1 : ℤ))) : f = 0 := by
  have hf0 : f ∈ LSp (0 : HDiv k F) := by
    have := mono (show (-1 : ℤ) ≤ 0 by norm_num) hf
    rwa [Finsupp.single_zero] at this
  have h1 : (1 : F) ∈ LSp (0 : HDiv k F) := mem_riemannRochSpace_iff_inL₉.2 one_in_riemannRochSpace_zero
  have hne : (⟨1, h1⟩ : LSp (0 : HDiv k F)) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 h0 ⟨f, hf0⟩
  have hfc : f = algebraMap k F c := by
    have := congrArg Subtype.val hc
    simp only [SetLike.val_smul] at this
    rw [← this, Algebra.smul_def, mul_one]
  by_contra hfne
  have hc0 : c ≠ 0 := by rintro rfl; exact hfne (by simp [hfc])
  obtain ⟨t, ht⟩ := hunif P
  have h2 := (mem_riemannRochSpace_iff_inL₉.1 hf) P t ht
  rw [Finsupp.single_eq_same, hfc, degreeOnePlace_const P.1 P.2.1 hc0] at h2
  simp at h2
  exact absurd h2 (not_le.2 ht.1)

theorem exists_exact (h0 : Module.finrank k (LSp (0 : HDiv k F)) = 1)
    (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {P : HPlace k F} (n : ℕ) {f : F}
    (hf : f ∈ LSp (Finsupp.single P (n : ℤ))) (hf0 : f ≠ 0) :
    ∃ j : ℕ, j ≤ n ∧ f ∈ LSp (Finsupp.single P (j : ℤ)) ∧
      f ∉ LSp (Finsupp.single P ((j : ℤ) - 1)) := by
  classical
  have hex : ∃ j : ℕ, f ∈ LSp (Finsupp.single P (j : ℤ)) := ⟨n, hf⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hf, Nat.find_spec hex, ?_⟩
  intro hm
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h] at hm
    exact hf0 (neg_zero' h0 hunif (by simpa using hm))
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    apply this
    have e : (((Nat.find hex - 1 : ℕ)) : ℤ) = (Nat.find hex : ℤ) - 1 := by omega
    rw [e]; exact hm

theorem bot_neg (h0 : Module.finrank k (LSp (0 : HDiv k F)) = 1)
    (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (P : HPlace k F) :
    Module.finrank k (LSp (Finsupp.single P (-1 : ℤ) : HDiv k F)) = 0 := by
  have : LSp (Finsupp.single P (-1 : ℤ) : HDiv k F) = ⊥ := by
    rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]; exact neg_zero' h0 hunif hf
  rw [this, finrank_bot]

open Classical in
theorem dim_jump {g : ℕ} (hg : IsGenus k F (g : ℤ)) (hdeg : ∀ V : HPlace k F, V.deg = 1)
    (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (P : HPlace k F) (j : ℤ) :
    Module.finrank k (LSp (Finsupp.single P j)) ≤ Module.finrank k (LSp (Finsupp.single P (j - 1))) +
      (if ∃ f ∈ LSp (Finsupp.single P j), f ∉ LSp (Finsupp.single P (j - 1)) then 1 else 0) := by
  split_ifs with h
  · have := step hg hdeg hunif P (Finsupp.single P (j - 1))
    rwa [← Finsupp.single_add, sub_add_cancel] at this
  · push_neg at h
    haveI := (hg.1 (Finsupp.single P (j - 1))).1
    have : LSp (Finsupp.single P j) ≤ LSp (Finsupp.single P (j - 1)) := fun f hf => h f hf
    have := Submodule.finrank_mono this
    omega

open Classical in
theorem dim_count {g : ℕ} (hg : IsGenus k F (g : ℤ)) (h0 : Module.finrank k (LSp (0 : HDiv k F)) = 1)
    (hdeg : ∀ V : HPlace k F, V.deg = 1)
    (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (P : HPlace k F) (n : ℕ) :
    Module.finrank k (LSp (Finsupp.single P (n : ℤ))) ≤
      ((Finset.range (n + 1)).filter (fun j : ℕ => ∃ f ∈ LSp (Finsupp.single P (j : ℤ)),
        f ∉ LSp (Finsupp.single P ((j : ℤ) - 1)))).card := by
  induction n with
  | zero =>
    have := dim_jump hg hdeg hunif P ((0 : ℕ) : ℤ)
    have e : Module.finrank k (LSp (Finsupp.single P (((0 : ℕ) : ℤ) - 1) : HDiv k F)) = 0 := by
      rw [Nat.cast_zero, zero_sub]; exact bot_neg h0 hunif P
    rw [Finset.card_filter, Finset.sum_range_one]
    split_ifs at this ⊢ <;> omega
  | succ n ih =>
    have := dim_jump hg hdeg hunif P ((n + 1 : ℕ) : ℤ)
    have e : Module.finrank k (LSp (Finsupp.single P (((n + 1 : ℕ) : ℤ) - 1))) =
        Module.finrank k (LSp (Finsupp.single P (n : ℤ))) := by
      rw [show (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) by push_cast; ring]
    rw [Finset.card_filter] at ih ⊢
    rw [Finset.sum_range_succ]
    split_ifs at this ⊢ <;> omega

theorem family {g : ℕ} (hg : IsGenus k F (g : ℤ)) (h0 : Module.finrank k (LSp (0 : HDiv k F)) = 1)
    (hdeg : ∀ V : HPlace k F, V.deg = 1)
    (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (P : HPlace k F) (m : ℕ) :
    ∃ (M : ℕ) (s : Fin M → F) (e : Fin M → ℕ), Function.Injective e ∧ (∀ i, e i ≤ m) ∧
      (∀ i, s i ∈ LSp (Finsupp.single P (e i : ℤ)) ∧ s i ∉ LSp (Finsupp.single P ((e i : ℤ) - 1))) ∧
      Module.finrank k (LSp (Finsupp.single P (m : ℤ))) ≤ M := by
  classical
  set J := (Finset.range (m + 1)).filter (fun j : ℕ => ∃ f ∈ LSp (Finsupp.single P (j : ℤ)),
        f ∉ LSp (Finsupp.single P ((j : ℤ) - 1))) with hJ
  have hmem : ∀ i : Fin J.card, ∃ f ∈ LSp (Finsupp.single P ((J.equivFin.symm i).1 : ℤ)),
      f ∉ LSp (Finsupp.single P (((J.equivFin.symm i).1 : ℤ) - 1)) := fun i =>
    (Finset.mem_filter.1 (J.equivFin.symm i).2).2
  refine ⟨J.card, fun i => (hmem i).choose, fun i => (J.equivFin.symm i).1, ?_, ?_, ?_, ?_⟩
  · intro i i' h
    exact J.equivFin.symm.injective (Subtype.ext h)
  · intro i
    have := (Finset.mem_filter.1 (J.equivFin.symm i).2).1
    rw [Finset.mem_range] at this; dsimp only; omega
  · intro i
    exact (hmem i).choose_spec
  · exact dim_count hg h0 hdeg hunif P m

end RiemannRochSpaceDimensionCount
end G
end PadicSections
