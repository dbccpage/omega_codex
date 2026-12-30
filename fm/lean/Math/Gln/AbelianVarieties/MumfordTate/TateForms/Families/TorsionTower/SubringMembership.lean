import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Defs

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] {n g N : ℕ} {c : TowerCoefficients ι g A} {Z Z' : Tab n ι g A} {ζ : A}

theorem hurwitzMul_apply_zero (f h : (Fin g →₀ ℕ) → A) : hm f h 0 = f 0 * h 0 := by
  simp [hm, Finsupp.antidiagonal_zero]


theorem isIntegral_of_pow_four_mem_span {R' A' : Type} [CommRing R'] [CommRing A'] [Algebra R' A'] (W : Finset A')
    (hW : ∀ w ∈ W, w ^ 4 ∈ Submodule.span R' (W : Set A')) (x : A') (hx : x ∈ W) : IsIntegral R' x := by
  classical
  obtain ⟨mo, hmo⟩ : ∃ mo : (W → ℕ) → A', ∀ e, mo e = ∏ w : W, (w : A') ^ e w := ⟨_, fun _ => rfl⟩
  let M : Submodule R' A' := Submodule.span R' (Set.range fun e : W → Fin 4 => mo fun w => e w)
  have hadd : ∀ e e', mo (e + e') = mo e * mo e' := fun e e' => by
    simp only [hmo, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  have hsing : ∀ w k, mo (Pi.single w k) = w ^ k := fun w k => by
    rw [hmo, Finset.prod_eq_single w (fun b _ hb => by rw [Pi.single_eq_of_ne hb, pow_zero]) (by simp), Pi.single_eq_same]
  have hall : ∀ t (e : W → ℕ), ∑ w, e w = t → mo e ∈ M := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro e he
      by_cases hs : ∀ w, e w < 4
      · exact Submodule.subset_span ⟨fun w => ⟨e w, hs w⟩, rfl⟩
      push_neg at hs
      obtain ⟨w, hw⟩ := hs
      have he' : e = (e - Pi.single w 4) + Pi.single w 4 := by
        funext v
        by_cases hv : v = w
        · subst hv; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
        · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hv]; omega
      obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 (hW w w.2)
      have hs1 : ∀ v : W, ∑ w', (e - Pi.single w 4 + Pi.single v 1 : W → ℕ) w' + 3 = ∑ w', e w' := by
        intro v
        conv_rhs => rw [he']
        simp [Finset.sum_add_distrib]
        try omega
      rw [he', hadd, hsing, ← hf, Finset.mul_sum]
      refine Submodule.sum_mem _ fun v hv => ?_
      rw [mul_smul_comm]
      refine Submodule.smul_mem _ _ ?_
      have hv' : v = mo (Pi.single ⟨v, hv⟩ 1) := by rw [hsing, pow_one]
      rw [hv', ← hadd]
      refine ih _ ?_ _ rfl
      have := hs1 ⟨v, hv⟩
      omega
  have hM : ∀ w ∈ W, ∀ y ∈ M, w * y ∈ M := by
    intro w hw y hy
    have : M ≤ M.comap (LinearMap.mulLeft R' w) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨e, rfl⟩
      show w * mo _ ∈ M
      rw [show w = mo (Pi.single ⟨w, hw⟩ 1) by rw [hsing, pow_one], ← hadd]
      exact hall _ _ rfl
    exact this hy
  have hsub : Subalgebra.toSubmodule (Algebra.adjoin R' (W : Set A')) = M := by
    apply le_antisymm
    · rw [Algebra.adjoin_eq_span]
      refine Submodule.span_le.2 ?_
      let T : Submonoid A' :=
        { carrier := {z | ∀ y ∈ M, z * y ∈ M}
          one_mem' := by intro y hy; simpa using hy
          mul_mem' := by intro a b ha hb y hy; rw [mul_assoc]; exact ha _ (hb _ hy) }
      have hT : Submonoid.closure (W : Set A') ≤ T := Submonoid.closure_le.2 fun w hw => hM w hw
      intro z hz
      have h1 : (1 : A') ∈ M := by simpa [hmo] using hall 0 0 (by simp)
      simpa using (hT hz : ∀ y ∈ M, z * y ∈ M) 1 h1
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨e, rfl⟩
      show mo _ ∈ Algebra.adjoin R' (W : Set A')
      rw [hmo]
      exact Subalgebra.prod_mem _ fun w _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin w.2) _
  exact IsIntegral.of_mem_of_fg _ (by rw [hsub]; exact Submodule.fg_span (Set.finite_range _)) x (Algebra.subset_adjoin hx)


theorem finsupp_sum_apply_add (a b : Fin g →₀ ℕ) : ∑ k, (a + b) k = ∑ k, a k + ∑ k, b k := by
  simp [Finset.sum_add_distrib]

theorem finsupp_sum_apply_add_single_one (a : Fin g →₀ ℕ) (k : Fin g) : ∑ j, (a + Finsupp.single k 1 : Fin g →₀ ℕ) j = ∑ j, a j + 1 := by
  rw [finsupp_sum_apply_add]; simp [Finsupp.single_apply]

theorem finsupp_eq_zero_of_sum_apply_eq_zero {a : Fin g →₀ ℕ} (h : ∑ k, a k = 0) : a = 0 := by
  ext k; exact (Finset.sum_eq_zero_iff.1 h) k (Finset.mem_univ k)

theorem finsupp_sum_apply_pos_of_ne_zero {a : Fin g →₀ ℕ} (h : a ≠ 0) : 0 < ∑ k, a k := Nat.pos_of_ne_zero fun h' => h (finsupp_eq_zero_of_sum_apply_eq_zero h')

theorem finsupp_sum_apply_add_of_mem_antidiagonal {α : Fin g →₀ ℕ} {x} (hx : x ∈ Finset.HasAntidiagonal.antidiagonal α) : ∑ k, x.1 k + ∑ k, x.2 k = ∑ k, α k := by
  rw [← finsupp_sum_apply_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]

theorem exists_eq_add_single_of_sum_apply_pos (β : Fin g →₀ ℕ) (h : 0 < ∑ k, β k) :
    ∃ k β', β = β' + Finsupp.single k 1 ∧ ∑ k, β' k + 1 = ∑ k, β k := by
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  have hle : Finsupp.single k 1 ≤ β := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk)
  refine ⟨k, β - Finsupp.single k 1, (tsub_add_cancel_of_le hle).symm, ?_⟩
  conv_rhs => rw [← tsub_add_cancel_of_le hle]
  rw [finsupp_sum_apply_add_single_one]

theorem hurwitzMul_mem_subring (S : Subring A) (f h : (Fin g →₀ ℕ) → A) (α)
    (hf : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal α, f x.1 ∈ S ∧ h x.2 ∈ S) : hm f h α ∈ S :=
  S.sum_mem fun x hx => S.mul_mem (natCast_mem S _) (S.mul_mem (hf x hx).1 (hf x hx).2)

theorem sum_antidiagonal_sub_mem_subring (S : Subring A) (F : (Fin g →₀ ℕ) × (Fin g →₀ ℕ) → A) (α x₀) (h0 : x₀ ∈ Finset.HasAntidiagonal.antidiagonal α)
    (hF : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal α, x ≠ x₀ → F x ∈ S) : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α, F x - F x₀ ∈ S := by
  classical
  rw [← Finset.add_sum_erase _ _ h0, add_sub_cancel_left]
  exact S.sum_mem fun x hx => hF x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)

theorem hurwitzMul_sub_left_term_mem_subring (S : Subring A) (f h : (Fin g →₀ ℕ) → A) (α)
    (hf : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal α, x.1 ≠ 0 → f x.1 ∈ S ∧ h x.2 ∈ S) : hm f h α - f 0 * h α ∈ S := by
  have := sum_antidiagonal_sub_mem_subring S (fun x => ((∏ k, (α k).choose (x.1 k) : ℕ) : A) * (f x.1 * h x.2)) α (0, α) (by simp)
    fun x hx hne =>
      have h1 : x.1 ≠ 0 := fun h1 => hne (Prod.ext h1 (by simpa [h1] using Finset.HasAntidiagonal.mem_antidiagonal.1 hx))
      S.mul_mem (natCast_mem S _) (S.mul_mem (hf x hx h1).1 (hf x hx h1).2)
  simpa [hm] using this

theorem hurwitzMul_sub_right_term_mem_subring (S : Subring A) (f h : (Fin g →₀ ℕ) → A) (α)
    (hf : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal α, x.2 ≠ 0 → f x.1 ∈ S ∧ h x.2 ∈ S) : hm f h α - f α * h 0 ∈ S := by
  have := sum_antidiagonal_sub_mem_subring S (fun x => ((∏ k, (α k).choose (x.1 k) : ℕ) : A) * (f x.1 * h x.2)) α (α, 0) (by simp)
    fun x hx hne =>
      have h2 : x.2 ≠ 0 := fun h2 => hne (Prod.ext (by simpa [h2] using Finset.HasAntidiagonal.mem_antidiagonal.1 hx) h2)
      S.mul_mem (natCast_mem S _) (S.mul_mem (hf x hx h2).1 (hf x hx h2).2)
  simpa [hm] using this

theorem mem_subring_of_mul_sq_mem_of_unimodular (S : Subring A) (v r : ι → A) (hv : ∀ j, v j ∈ S) (hr : ∀ j, r j ∈ S) (h1 : ∑ j, r j * v j = 1)
    (x : A) (hx : ∀ j, x * v j ^ 2 ∈ S) : x ∈ S := by
  let I : Ideal S :=
    { carrier := {s | (s : A) * x ∈ S}
      add_mem' := by
        intro a b ha hb
        have := S.add_mem (show (a : A) * x ∈ S from ha) (show (b : A) * x ∈ S from hb)
        show ((a + b : S) : A) * x ∈ S
        simpa [add_mul] using this
      zero_mem' := by show ((0 : S) : A) * x ∈ S; simp
      smul_mem' := by
        intro a b hb
        have := S.mul_mem a.2 (show (b : A) * x ∈ S from hb)
        show ((a • b : S) : A) * x ∈ S
        simpa [mul_assoc] using this }
  have hspan : Ideal.span (Set.range fun j => (⟨v j, hv j⟩ : S)) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have : (1 : S) = ∑ j, (⟨r j, hr j⟩ : S) * ⟨v j, hv j⟩ := Subtype.ext (by simp [h1])
    rw [this]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hle : Ideal.span ((fun y => y ^ 2) '' Set.range fun j => (⟨v j, hv j⟩ : S)) ≤ I := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    show ((⟨v j, hv j⟩ ^ 2 : S) : A) * x ∈ S
    simpa [mul_comm] using hx j
  have h1I : (1 : S) ∈ I := hle (by rw [Ideal.span_pow_eq_top _ hspan 2]; exact Submodule.mem_top)
  have h1A : ((1 : S) : A) * x ∈ S := h1I
  simpa using h1A

end MumfordTateTateForms.LG
