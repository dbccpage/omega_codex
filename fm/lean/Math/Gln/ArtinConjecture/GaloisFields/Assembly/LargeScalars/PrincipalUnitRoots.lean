import Mathlib
set_option autoImplicit false
noncomputable section
open Polynomial

namespace ArtinGaloisProofs.LocalCharacterNearOne

variable {p : ℕ} [Fact p.Prime]

lemma norm_eq_of_sub_lt {S : Type*} [NormedField S] [IsUltrametricDist S] {a b : S} (h : ‖a - b‖ < ‖b‖) :
    ‖a‖ = ‖b‖ := by
  have h1 : ‖a‖ ≤ max ‖a - b‖ ‖b‖ := by simpa using IsUltrametricDist.norm_add_le_max (a - b) b
  have h2 : ‖b‖ ≤ max ‖b - a‖ ‖a‖ := by simpa using IsUltrametricDist.norm_add_le_max (b - a) a
  rw [norm_sub_rev] at h2
  refine le_antisymm (h1.trans (max_le h.le le_rfl)) ?_
  rcases le_max_iff.1 h2 with h3 | h3
  · exact absurd h3 (not_le.2 h)
  · exact h3

lemma norm_one_of_sub_lt {S : Type*} [NormedField S] [IsUltrametricDist S] {a : S} (h : ‖a - 1‖ < 1) : ‖a‖ = 1 := by
  have := norm_eq_of_sub_lt (a := a) (b := 1) (by rwa [norm_one])
  rwa [norm_one] at this

section inst
variable (E : IntermediateField ℚ_[p] (PadicAlgCl p))

instance normedAlgebra_padicAlgCl : NormedAlgebra E (PadicAlgCl p) :=
  { (inferInstance : Algebra E (PadicAlgCl p)) with
    norm_smul_le := fun e x => le_of_eq (by rw [Algebra.smul_def, norm_mul]; rfl) }

instance instNS : NormedSpace ℚ_[p] E where
  norm_smul_le a e := by
    show ‖((a • e : E) : PadicAlgCl p)‖ ≤ ‖a‖ * ‖((e : E) : PadicAlgCl p)‖
    rw [IntermediateField.coe_smul, norm_smul]

instance instUltrametric : IsUltrametricDist E :=
  ⟨fun x y z => IsUltrametricDist.dist_triangle_max (x : PadicAlgCl p) (y : PadicAlgCl p) (z : PadicAlgCl p)⟩

instance instAlg : Algebra.IsAlgebraic E (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) E

end inst

lemma pow_le_prod {s : Multiset ℝ} {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ x ∈ s, δ ≤ x) : δ ^ Multiset.card s ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, pow_succ, Multiset.prod_cons, mul_comm]
    have ha := h a (Multiset.mem_cons_self a s)
    have ih' := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    exact mul_le_mul ha ih' (pow_nonneg h0 _) (h0.trans ha)

end ArtinGaloisProofs.LocalCharacterNearOne

namespace ArtinGaloisProofs.LocalCharacterNearOne
variable {p : ℕ} [Fact p.Prime]

lemma exists_delta (m : ℕ) (hm' : 0 < m) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ ζ : PadicAlgCl p, ζ ^ m = 1 → ζ ≠ 1 → δ ≤ ‖ζ - 1‖ := by
  classical
  set Z := ((nthRoots m (1 : PadicAlgCl p)).toFinset.erase 1) with hZ
  by_cases hn : Z.Nonempty
  · refine ⟨min (Z.inf' hn fun ζ => ‖ζ - 1‖) 1, lt_min ((Finset.lt_inf'_iff hn).2 fun ζ h => norm_pos_iff.2
      (sub_ne_zero.2 (Finset.ne_of_mem_erase h))) one_pos, min_le_right _ _, fun ζ h1 hne => ?_⟩
    refine (min_le_left _ _).trans (Finset.inf'_le _ ?_)
    exact Finset.mem_erase.2 ⟨hne, Multiset.mem_toFinset.2 ((mem_nthRoots hm').2 h1)⟩
  · refine ⟨1, one_pos, le_rfl, fun ζ h1 hne => (hn ⟨ζ, ?_⟩).elim⟩
    exact Finset.mem_erase.2 ⟨hne, Multiset.mem_toFinset.2 ((mem_nthRoots hm').2 h1)⟩

lemma exists_root_near (m : ℕ) (hm : 0 < m) {δ : ℝ} (hδ : 0 ≤ δ) (v : PadicAlgCl p) (hv : ‖v - 1‖ < δ ^ m) :
    ∃ α : PadicAlgCl p, α ^ m = v ∧ ‖α - 1‖ < δ := by
  have hsp : (X ^ m - C v : (PadicAlgCl p)[X]).Splits := IsAlgClosed.splits _
  have hmon : (X ^ m - C v : (PadicAlgCl p)[X]).Monic := monic_X_pow_sub_C v hm.ne'
  have hdeg : (X ^ m - C v : (PadicAlgCl p)[X]).natDegree = m := natDegree_X_pow_sub_C
  set R := (X ^ m - C v : (PadicAlgCl p)[X]).roots with hR
  have hcard : Multiset.card R = m := by
    rw [hR]; exact hsp.natDegree_eq_card_roots.symm.trans hdeg
  have hev : 1 - v = (R.map fun a => 1 - a).prod := by
    have := hsp.eval_eq_prod_roots_of_monic hmon 1
    simpa using this
  by_contra hno
  push Not at hno
  have hall : ∀ a ∈ R, δ ≤ ‖1 - a‖ := fun a ha => by
    rw [norm_sub_rev]
    exact hno a (by
      have := (mem_roots hmon.ne_zero).1 ha
      simpa [sub_eq_zero] using this)
  have h1 : ‖1 - v‖ = (R.map fun a => ‖1 - a‖).prod := by
    rw [hev]
    have := map_multiset_prod (normHom (α := PadicAlgCl p)) (R.map fun a => 1 - a)
    simpa [Multiset.map_map, Function.comp_def] using this
  have h2 : δ ^ m ≤ (R.map fun a => ‖1 - a‖).prod := by
    have := pow_le_prod (s := R.map fun a => ‖1 - a‖) hδ (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
      exact hall a ha)
    rwa [Multiset.card_map, hcard] at this
  rw [norm_sub_rev] at hv
  linarith

end ArtinGaloisProofs.LocalCharacterNearOne

namespace ArtinGaloisProofs.LocalCharacterNearOne
variable {p : ℕ} [Fact p.Prime]
open scoped IntermediateField

lemma root_near_one (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] {m : ℕ} (hm : 0 < m) :
    ∃ r > 0, ∀ v ∈ E, ‖v - 1‖ < r → ∃ w ∈ E, w ^ m = v := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_delta (p := p) m hm
  refine ⟨δ ^ m, pow_pos hδ0 m, fun v hvE hv => ?_⟩
  obtain ⟨α, hαm, hα1⟩ := exists_root_near m hm hδ0.le v hv
  have hv1 : ‖v - 1‖ < 1 := hv.trans_le (pow_le_one₀ hδ0.le hδ1)
  have hvn : ‖v‖ = 1 := norm_one_of_sub_lt hv1
  have hαn : ‖α‖ = 1 := by
    have : ‖α‖ ^ m = 1 := by rw [← norm_pow, hαm, hvn]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 this
  have hα0 : α ≠ 0 := fun h => by rw [h, norm_zero] at hαn; exact zero_ne_one hαn
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] E
  have : IsKrasner E (PadicAlgCl p) := IsKrasner.of_completeSpace E (PadicAlgCl p)
  have hi : IsIntegral E α := Algebra.IsIntegral.isIntegral α
  set P : E[X] := X ^ m - C ⟨v, hvE⟩ with hPdef
  have hP0 : aeval α P = 0 := by simp [P, hαm]
  have hmem : α ∈ E⟮(1 : PadicAlgCl p)⟯ := by
    refine IsKrasner.krasner (minpoly.irreducible hi).separable (IsAlgClosed.splits _) isIntegral_one ?_
    intro α' hc hne
    have h1 : aeval α' (minpoly E α) = 0 := by rw [hc]; exact minpoly.aeval E α'
    obtain ⟨q, hq⟩ := minpoly.dvd E α hP0
    have h2 : aeval α' P = 0 := by rw [hq, map_mul, h1, zero_mul]
    have h3 : α' ^ m = v := by
      have : α' ^ m - v = 0 := by simpa [P] using h2
      exact sub_eq_zero.1 this
    set ζ := α' / α
    have hζm : ζ ^ m = 1 := by rw [div_pow, h3, hαm, div_self (by rintro rfl; simp at hvn)]
    have hζ1 : ζ ≠ 1 := fun h => hne ((div_eq_one_iff_eq hα0).1 h).symm
    have hd := hδ ζ hζm hζ1
    have he : α - α' = α * (1 - ζ) := by
      simp only [ζ, mul_sub, mul_one, mul_div_cancel₀ _ hα0]
    have : ‖α - α'‖ = ‖ζ - 1‖ := by rw [he, norm_mul, hαn, one_mul, norm_sub_rev]
    rw [this]
    exact hα1.trans_le hd
  have hbot : E⟮(1 : PadicAlgCl p)⟯ = ⊥ := IntermediateField.adjoin_simple_eq_bot_iff.2 (one_mem _)
  rw [hbot] at hmem
  obtain ⟨e, he⟩ := IntermediateField.mem_bot.1 hmem
  refine ⟨(e : PadicAlgCl p), e.2, ?_⟩
  rw [show (e : PadicAlgCl p) = α from he, hαm]

end ArtinGaloisProofs.LocalCharacterNearOne

namespace ArtinGaloisProofs.LocalCharacterNearOne
variable {p : ℕ} [Fact p.Prime]

lemma roots_fin (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] {m : ℕ} (hm : 0 < m) :
    ∃ E' : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E' ∧
      ∀ y : PadicAlgCl p, y ^ m ∈ E → ‖y ^ m - 1‖ < 1 → y ∈ E' := by
  classical
  obtain ⟨r, hr0, hr⟩ := root_near_one E hm
  have : ProperSpace E := FiniteDimensional.proper ℚ_[p] E
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (1 : E) 1) (lt_min hr0 one_pos)
  choose β hβ using fun u : E => IsAlgClosed.exists_pow_nat_eq (u : PadicAlgCl p) hm
  set S : Set (PadicAlgCl p) := (fun u => β u) '' t ∪ ↑((nthRoots m (1 : PadicAlgCl p)).toFinset) with hS
  have hSf : S.Finite := (ht.image _).union (Finset.finite_toSet _)
  have : Finite S := hSf.to_subtype
  have hfa : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨E ⊔ IntermediateField.adjoin ℚ_[p] S, inferInstance, fun y hyE hy1 => ?_⟩
  have hun : ‖y ^ m‖ = 1 := norm_one_of_sub_lt hy1
  have hu0 : y ^ m ≠ 0 := by intro h; rw [h, norm_zero] at hun; exact zero_ne_one hun
  have hub : (⟨y ^ m, hyE⟩ : E) ∈ Metric.closedBall (1 : E) 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hy1.le
  obtain ⟨j, hjt, hj⟩ := Set.mem_iUnion₂.1 (hcov hub)
  have hj' : ‖y ^ m - (j : PadicAlgCl p)‖ < min r 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hj; exact hj
  have hjn : ‖(j : PadicAlgCl p)‖ = 1 := by
    rw [← hun]
    refine norm_eq_of_sub_lt ?_
    rw [norm_sub_rev, hun]; exact hj'.trans_le (min_le_right _ _)
  have hj0 : (j : PadicAlgCl p) ≠ 0 := by intro h; rw [h, norm_zero] at hjn; exact zero_ne_one hjn
  have hvE : y ^ m / (j : PadicAlgCl p) ∈ E := E.div_mem hyE j.2
  have hv : ‖y ^ m / (j : PadicAlgCl p) - 1‖ < r := by
    have : y ^ m / (j : PadicAlgCl p) - 1 = (y ^ m - j) / j := by field_simp
    rw [this, norm_div, hjn, div_one]; exact hj'.trans_le (min_le_left _ _)
  obtain ⟨w, hwE, hwm⟩ := hr _ hvE hv
  have hw0 : w ≠ 0 := by
    rintro rfl; rw [zero_pow hm.ne'] at hwm; exact div_ne_zero hu0 hj0 hwm.symm
  have hb0 : β j ≠ 0 := by
    intro h; have := hβ j; rw [h, zero_pow hm.ne'] at this; exact hj0 this.symm
  have hζ : (y / (β j * w)) ^ m = 1 := by
    rw [div_pow, mul_pow, hβ j, hwm]; field_simp
  have hy : y = y / (β j * w) * (β j * w) := (div_mul_cancel₀ y (mul_ne_zero hb0 hw0)).symm
  have hle : IntermediateField.adjoin ℚ_[p] S ≤ E ⊔ IntermediateField.adjoin ℚ_[p] S := le_sup_right
  have h1 : y / (β j * w) ∈ E ⊔ IntermediateField.adjoin ℚ_[p] S :=
    hle (IntermediateField.subset_adjoin _ _ (Or.inr (by simpa [mem_nthRoots hm] using hζ)))
  have h2 : β j ∈ E ⊔ IntermediateField.adjoin ℚ_[p] S :=
    hle (IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, hjt, rfl⟩))
  have h3 : w ∈ E ⊔ IntermediateField.adjoin ℚ_[p] S := (le_sup_left : E ≤ _) hwE
  rw [hy]
  exact mul_mem h1 (mul_mem h2 h3)

end ArtinGaloisProofs.LocalCharacterNearOne
