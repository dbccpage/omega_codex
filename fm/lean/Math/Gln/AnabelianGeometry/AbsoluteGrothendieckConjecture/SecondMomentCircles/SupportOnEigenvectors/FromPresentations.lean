import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg

namespace AbsoluteGrothendieck.SecondMomentDistributions.MM
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem gt_add {a b : ℤ_[p]} {r : ℝ} (ha : ¬ ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ¬ ‖a + b‖ ≤ r := by
  intro h
  apply ha
  have := PadicInt.nonarchimedean (a + b) (-b)
  rw [add_neg_cancel_right, norm_neg] at this
  exact this.trans (max_le h hb)

theorem padicInt_norm_eq_one_of_mul_eq_one {u w : ℤ_[p]} (hw : w * u = 1) : ‖u‖ = 1 := by
  have h := congrArg norm hw
  rw [norm_mul, norm_one] at h
  refine le_antisymm (PadicInt.norm_le_one _) ?_
  nlinarith [PadicInt.norm_le_one w, PadicInt.norm_le_one u, norm_nonneg w, norm_nonneg u]

theorem free_alg {ι : Type} [Fintype ι] [DecidableEq ι] (z γ : ι → ℤ_[p]) (r : ℝ) (i0 : ι)
    (w : ℤ_[p]) (hw : w * z i0 = 1) (j : ι) (hj : ¬ ‖γ j - γ i0 * w * z j‖ ≤ r) :
    ∃ α β : ι → ℤ_[p], ∑ i, α i * z i = 0 ∧ ∑ i, β i * z i = 1 ∧ ¬ ‖∑ i, α i * γ i‖ ≤ r := by
  refine ⟨fun i => (if i = j then 1 else 0) - (if i = i0 then z j * w else 0),
    fun i => if i = i0 then w else 0, ?_, ?_, ?_⟩
  · simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    linear_combination (-z j) * hw
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact hw
  · have : ∑ i, ((if i = j then (1 : ℤ_[p]) else 0) - (if i = i0 then z j * w else 0)) * γ i =
        γ j - γ i0 * w * z j := by
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      ring
    rw [this]; exact hj

theorem symp_inl (G : ℕ) (hG2 : 2 ≤ G) (z γ : Fin G ⊕ Fin G → ℤ_[p]) (r : ℝ) (r0 : Fin G)
    (w : ℤ_[p]) (hw : w * z (.inl r0) = 1) (j : Fin G ⊕ Fin G)
    (hj : ¬ ‖γ j - γ (.inl r0) * w * z j‖ ≤ r) :
    ∃ α β : Fin G ⊕ Fin G → ℤ_[p], ∑ i, α i * z i = 0 ∧ ∑ i, β i * z i = 1 ∧
      ¬ ‖∑ i, α i * γ i‖ ≤ r ∧ ∑ i, (α (.inl i) * β (.inr i) - α (.inr i) * β (.inl i)) = 0 := by
  classical
  by_cases hA : ∃ j', j' ≠ .inr r0 ∧ ¬ ‖γ j' - γ (.inl r0) * w * z j'‖ ≤ r
  · obtain ⟨j', hj'1, hj'2⟩ := hA
    refine ⟨fun i => (if i = j' then 1 else 0) - (if i = .inl r0 then z j' * w else 0),
      fun i => if i = .inl r0 then w else 0, ?_, ?_, ?_, ?_⟩
    · simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      linear_combination (-z j') * hw
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact hw
    · have : ∑ i, ((if i = j' then (1 : ℤ_[p]) else 0) -
          (if i = .inl r0 then z j' * w else 0)) * γ i = γ j' - γ (.inl r0) * w * z j' := by
        simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
      rw [this]; exact hj'2
    · apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i = r0
      · subst hi; simp [Ne.symm hj'1]
      · simp [hi]
  push Not at hA
  have hjr : ¬ ‖γ (.inr r0) - γ (.inl r0) * w * z (.inr r0)‖ ≤ r := by
    by_cases hjj : j = .inr r0
    · subst hjj; exact hj
    · exact absurd (hA j hjj) hj
  have : Nontrivial (Fin G) := Fin.nontrivial_iff_two_le.mpr hG2
  obtain ⟨s, hs⟩ := exists_ne r0
  have hu1 : ‖z (.inl r0)‖ = 1 := padicInt_norm_eq_one_of_mul_eq_one p hw
  by_cases hU : ‖z (.inl r0) + z (.inr s)‖ = 1
  · obtain ⟨v, hv⟩ := (PadicInt.isUnit_iff.mpr hU).exists_left_inv
    set c := -(z (.inr r0) + z (.inl s)) * w with hc
    refine ⟨fun i => (if i = .inr r0 then 1 else 0) + (if i = .inl s then 1 else 0) +
        (if i = .inl r0 then c else 0),
      fun i => (if i = .inl r0 then v else 0) + (if i = .inr s then v else 0), ?_, ?_, ?_, ?_⟩
    · simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hc]
      linear_combination (-(z (.inr r0) + z (.inl s))) * hw
    · simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      linear_combination hv
    · have : ∑ i, ((if i = .inr r0 then (1 : ℤ_[p]) else 0) + (if i = .inl s then 1 else 0) +
          (if i = .inl r0 then c else 0)) * γ i =
          (γ (.inr r0) - γ (.inl r0) * w * z (.inr r0)) +
            (γ (.inl s) - γ (.inl r0) * w * z (.inl s)) := by
        simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [hc]; ring
      rw [this]
      exact gt_add p hjr (hA _ Sum.inl_ne_inr)
    · rw [Finset.sum_eq_add r0 s (Ne.symm hs)]
      · simp [hs, Ne.symm hs]
      · intro i _ hi
        simp [hi.1, hi.2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
  · have hz : ‖z (.inr s)‖ = 1 := by
      by_contra hz
      have hz' : ‖z (.inr s)‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hz
      have hU' : ‖z (.inl r0) + z (.inr s)‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hU
      have := PadicInt.nonarchimedean (z (.inl r0) + z (.inr s)) (-z (.inr s))
      rw [add_neg_cancel_right, norm_neg, hu1] at this
      linarith [max_lt hU' hz']
    obtain ⟨v, hv⟩ := (PadicInt.isUnit_iff.mpr hz).exists_left_inv
    set c := -z (.inr r0) * w with hc
    refine ⟨fun i => (if i = .inr r0 then 1 else 0) + (if i = .inl r0 then c else 0),
      fun i => if i = .inr s then v else 0, ?_, ?_, ?_, ?_⟩
    · simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hc]
      linear_combination (-z (.inr r0)) * hw
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact hv
    · have : ∑ i, ((if i = .inr r0 then (1 : ℤ_[p]) else 0) + (if i = .inl r0 then c else 0)) *
          γ i = γ (.inr r0) - γ (.inl r0) * w * z (.inr r0) := by
        simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [hc]; ring
      rw [this]; exact hjr
    · apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i = r0
      · subst hi; simp [Ne.symm hs]
      · simp [hi]

theorem exists_symplectic_orthogonal_forms (G : ℕ) (hG2 : 2 ≤ G) (z γ : Fin G ⊕ Fin G → ℤ_[p]) (r : ℝ)
    (i0 : Fin G ⊕ Fin G) (w : ℤ_[p]) (hw : w * z i0 = 1) (j : Fin G ⊕ Fin G)
    (hj : ¬ ‖γ j - γ i0 * w * z j‖ ≤ r) :
    ∃ α β : Fin G ⊕ Fin G → ℤ_[p], ∑ i, α i * z i = 0 ∧ ∑ i, β i * z i = 1 ∧
      ¬ ‖∑ i, α i * γ i‖ ≤ r ∧ ∑ i, (α (.inl i) * β (.inr i) - α (.inr i) * β (.inl i)) = 0 := by
  rcases i0 with r0 | r0
  · exact symp_inl p G hG2 z γ r r0 w hw j hj
  · obtain ⟨α, β, h1, h2, h3, h4⟩ := symp_inl p G hG2 (z ∘ Sum.swap) (γ ∘ Sum.swap) r r0 w
      (by simpa using hw) (Sum.swap j) (by simpa using hj)
    have hsw : ∀ f g : Fin G ⊕ Fin G → ℤ_[p],
        ∑ i, (f ∘ Sum.swap) i * g i = ∑ i, f i * (g ∘ Sum.swap) i := fun f g =>
      Fintype.sum_equiv (Equiv.sumComm _ _) _ _ (fun i => by simp)
    refine ⟨α ∘ Sum.swap, β ∘ Sum.swap, (hsw α z).trans h1, (hsw β z).trans h2,
      by rw [hsw α γ]; exact h3, ?_⟩
    have : ∑ i, ((α ∘ Sum.swap) (.inl i) * (β ∘ Sum.swap) (.inr i) -
        (α ∘ Sum.swap) (.inr i) * (β ∘ Sum.swap) (.inl i)) =
        -∑ i, (α (.inl i) * β (.inr i) - α (.inr i) * β (.inl i)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Function.comp_apply, Sum.swap_inl, Sum.swap_inr]
      ring
    rw [this, h4, neg_zero]

variable {F : Type} [Group F] [TopologicalSpace F]

theorem mem_levelSubgroup_of_norm_coord_le {ι : Type} [Fintype ι] {V : Subgroup F} {e : ι → V} (π : ι → F → ℤ_[p])
    (hrep : ∀ lam, IsHom p V lam → ∀ x ∈ V, lam x = ∑ i, lam (e i) * π i x) (k : ℕ)
    (y : F) (hy : y ∈ V) (hyi : ∀ i, ‖π i y‖ ≤ (p : ℝ) ^ (-(k : ℤ))) : y ∈ NN p k V := by
  refine ⟨hy, fun lam hlam => ?_⟩
  rw [hrep lam hlam y hy]
  refine padicInt_norm_sum_le p _ _ (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).le
    fun i _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hyi i)

theorem exists_unit_coord_and_separating_coord {ι : Type} [Fintype ι] {V : Subgroup F} {e : ι → V}
    (π : ι → F → ℤ_[p]) (hπ : ∀ i, IsHom p V (π i))
    (hrep : ∀ lam, IsHom p V lam → ∀ x ∈ V, lam x = ∑ i, lam (e i) * π i x)
    (k : ℕ) (x : F) (hx : x ∈ V) (hxN : x ∉ NN p 1 V) (g : F) (hg : g ∈ V)
    (hgW : g ∉ Subgroup.closure ({x} ∪ NN p k V)) :
    ∃ i0 w, w * π i0 x = 1 ∧ ∃ j, ¬ ‖π j g - π i0 g * w * π j x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  have hunit : ∃ i0, ‖π i0 x‖ = 1 := by
    by_contra hno
    push Not at hno
    apply hxN
    refine mem_levelSubgroup_of_norm_coord_le p π hrep 1 x hx fun i => ?_
    have h1 : ‖π i x‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) (hno i)
    rw [PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
    simpa using h1
  obtain ⟨i0, hi0⟩ := hunit
  obtain ⟨w, hw⟩ := (PadicInt.isUnit_iff.mpr hi0).exists_left_inv
  refine ⟨i0, w, hw, ?_⟩
  by_contra hall
  push Not at hall
  apply hgW
  set c0 := π i0 g * w with hc0
  set m := PadicInt.appr c0 k with hm
  have hcm : ‖c0 - (m : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow]; exact PadicInt.appr_spec k c0
  have hxm : x ^ m ∈ V := V.pow_mem hx m
  have hyV : g * (x ^ m)⁻¹ ∈ V := V.mul_mem hg (V.inv_mem hxm)
  have hyN : g * (x ^ m)⁻¹ ∈ NN p k V := by
    refine mem_levelSubgroup_of_norm_coord_le p π hrep k _ hyV fun i => ?_
    rw [(hπ i).2 _ hg _ (V.inv_mem hxm), isHom_map_inv₃ p (hπ i) hxm, isHom_map_pow₂ p (hπ i) hx]
    have : π i g + -(↑m * π i x) = (π i g - π i0 g * w * π i x) + (c0 - m) * π i x := by
      rw [hc0]; ring
    rw [this]
    refine (PadicInt.nonarchimedean _ _).trans (max_le (hall i) ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans hcm
  have : g = g * (x ^ m)⁻¹ * x ^ m := by group
  rw [this]
  exact (Subgroup.closure ({x} ∪ NN p k V)).mul_mem (Subgroup.subset_closure (Or.inr hyN))
    ((Subgroup.closure ({x} ∪ NN p k V)).pow_mem
      (Subgroup.subset_closure (Or.inl (Set.mem_singleton x))) m)

theorem hasAbelianisationCoordinates_of_surface [IsTopologicalGroup F] [CompactSpace F] {V : Subgroup F}
    (hV : IsOpen (V : Set F)) (hS : Surf p V) : HasAbelianisationCoordinates p V := by
  classical
  obtain ⟨G, a, b, hS⟩ := hS
  exact hasAbelianisationCoordinates_of_isAbelianPPowerBasis p hV (gen_of_surf p hS)

theorem hasAbelianisationCoordinates_of_isFreeProP [IsTopologicalGroup F] [CompactSpace F] {V : Subgroup F}
    (hV : IsOpen (V : Set F)) (hF : IsFreeProP p V) : HasAbelianisationCoordinates p V := by
  classical
  obtain ⟨h, a, hF⟩ := hF
  exact hasAbelianisationCoordinates_of_isAbelianPPowerBasis p hV (gen_of_free p hF)

theorem conjugationFixingRigidity_of_presentation [IsTopologicalGroup F] {V : Subgroup F} (hV : IsOpen (V : Set F))
    (hP : Surf p V ∨ IsFreeProP p V) (hAbW : ∀ W : Subgroup F, IsOpen (W : Set F) → HasAbelianisationCoordinates p W) :
    Fr p V := by
  classical
  intro k x hx hxN g hg hyp
  by_contra hgW
  rcases hP with ⟨G, a, b, hS⟩ | ⟨h, a, hF⟩
  · have hG := gen_of_surf p hS
    obtain ⟨π, hπ, he, hrep⟩ := exists_dual_homs p hG
    obtain ⟨i0, w, hw, j, hj⟩ := exists_unit_coord_and_separating_coord p π hπ hrep k x hx hxN g hg hgW
    obtain ⟨α, β, h1, h2, h3, h4⟩ :=
      exists_symplectic_orthogonal_forms p G hS.1 (fun i => π i x) (fun i => π i g) _ i0 w hw j hj
    obtain ⟨Θ, ⟨hΘl, hΘa, hΘb⟩, -⟩ := hS.2.2 (heisenbergZModPow₂ p k) (Hs_pgroup p k)
      (fun i => ⟨PadicInt.toZModPow k (α (.inl i)), PadicInt.toZModPow k (β (.inl i)), 0⟩)
      (fun i => ⟨PadicInt.toZModPow k (α (.inr i)), PadicInt.toZModPow k (β (.inr i)), 0⟩)
      (by
        simp only [heisenbergZModPow_commutator]
        rw [heisenbergZModPow_prod_central]
        have h5 : PadicInt.toZModPow k
            (∑ i, (α (.inl i) * β (.inr i) - α (.inr i) * β (.inl i))) = 0 := by
          rw [h4, map_zero]
        simp only [map_sum, map_sub, map_mul] at h5
        ext <;> simp [h5])
    exact false_of_heisenberg_hom p hV hG π hπ he hrep hAbW k x hx g hg hyp α β h1 h2 h3 Θ hΘl
      (fun i => by
        cases i with
        | inl i => exact hΘa i
        | inr i => exact hΘb i)
  · have hG := gen_of_free p hF
    obtain ⟨π, hπ, he, hrep⟩ := exists_dual_homs p hG
    obtain ⟨i0, w, hw, j, hj⟩ := exists_unit_coord_and_separating_coord p π hπ hrep k x hx hxN g hg hgW
    obtain ⟨α, β, h1, h2, h3⟩ := free_alg p (fun i => π i x) (fun i => π i g) _ i0 w hw j hj
    obtain ⟨Θ, ⟨hΘl, hΘe⟩, -⟩ := hF (heisenbergZModPow₂ p k) (Hs_pgroup p k)
      (fun i => ⟨PadicInt.toZModPow k (α i), PadicInt.toZModPow k (β i), 0⟩)
    exact false_of_heisenberg_hom p hV hG π hπ he hrep hAbW k x hx g hg hyp α β h1 h2 h3 Θ hΘl hΘe

theorem Pres_thm : PresentationImpHypotheses p := by
  intro F _ _ _ _ _ _ hP V hV
  have hAb : ∀ W : Subgroup F, IsOpen (W : Set F) → HasAbelianisationCoordinates p W := fun W hW =>
    (hP W hW).elim (hasAbelianisationCoordinates_of_surface p hW) (hasAbelianisationCoordinates_of_isFreeProP p hW)
  exact ⟨hAb V hV, conjugationFixingRigidity_of_presentation p hV (hP V hV) hAb⟩

theorem Surf_thm : SurfaceGroupSecondMoment p := by
  intro F _ _ _ _ _ _ hS V hV
  exact Pres_thm p F (fun W hW => Or.inl (hS W hW)) V hV

theorem Free_thm : FreenessStatement p := by
  intro F _ _ _ _ _ _ hF V hV
  exact Pres_thm p F (fun W hW => Or.inr (hF W hW)) V hV

theorem Top'_of (h : SecondMomentOnCircles p) (hs : SurfaceGroupSecondMoment p) : SecondMomentProPSurfaceGroup p := by
  intro F _ _ _ _ _ _ φ Q hφ hP hV hRat hPow hInv hconj f hf
  refine h F φ Q hφ hP (fun V hVo => ?_) hRat hPow hInv hconj f hf
  have h1 := hs F (fun W hW => (hV W hW).1) V hVo
  exact ⟨h1.1, h1.2, (hV V hVo).2.1, (hV V hVo).2.2.1, (hV V hVo).2.2.2⟩

end
end AbsoluteGrothendieck.SecondMomentDistributions.MM
