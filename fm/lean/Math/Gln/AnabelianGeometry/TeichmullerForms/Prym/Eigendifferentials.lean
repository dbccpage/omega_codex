import Gln.AnabelianGeometry.TeichmullerForms.Prym.Kummer

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Rigidity Module MulAction
open Finsupp (single)
open IsScalarTower (toAlgHom)
open RiemannSurface (eval_add eval_smul)
open scoped Pointwise

variable {k F H : Type*} [Field k] [Field F] [Algebra k F] [Group H] [MulSemiringAction H F]

variable (F) in
structure IsAmplyRamified (χ : H →* kˣ) (M : ℕ) : Prop where
  pow_eq : χ ^ M = 1
  faithful : ∀ w : Place k F, ∀ γ ∈ stabilizer H w.ring, χ γ = 1 → γ = 1
  card : ∀ w : Place k F, stabilizer H w.ring ≠ ⊥ → Nat.card (stabilizer H w.ring) = M
  many : 3 * Nat.card H ≤ {w : Place k F | stabilizer H w.ring ≠ ⊥}.ncard

variable {x f : F} {χ : H →* kˣ} {M : ℕ}

theorem IsAmplyRamified.inv (h : IsAmplyRamified F χ M) : IsAmplyRamified F χ⁻¹ M :=
  ⟨by rw [inv_pow, h.pow_eq, inv_one], by simpa using h.faithful, h.card, h.many⟩

variable [Finite H]

theorem IsAmplyRamified.finite (h : IsAmplyRamified F χ M) :
    {w : Place k F | stabilizer H w.ring ≠ ⊥}.Finite :=
  Set.finite_of_ncard_pos ((Nat.mul_pos three_pos Nat.card_pos).trans_le h.many)

variable [IsFunctionField k F]

theorem IsAmplyRamified.faithfulSMul (h : IsAmplyRamified F χ M) : FaithfulSMul H F := by
  obtain ⟨w, hw⟩ := h.finite.exists_notMem
  refine faithfulSMul_iff.2 fun γ hγ => (not_not.1 hw).le (SetLike.ext fun f => ?_)
  simp [ValuationSubring.mem_smul_pointwise_iff_exists, hγ]

variable [IsAlgClosed k] [SMulCommClass H k F]

section quotient
variable (B : Type*) [Field B] [Algebra k B] [Algebra B F] [IsScalarTower k B F] [IsFunctionField k B]
  [IsGaloisGroup H B F] (h : IsAmplyRamified F χ M) (hf : f ∈ eigenspace F χ) (h₀ : f ≠ 0) {w : Place k F}
include h hf h₀

omit [Finite H] in
theorem IsAmplyRamified.ord_lt (hw : stabilizer H w.ring ≠ ⊥) :
    w.ord f < w.ramificationIndex (toAlgHom k B F) * kummerDivisor k B f (w.comap (toAlgHom k B F)) :=
  (kummerDivisor_mem_Ico B hf w).1.lt_of_ne fun he => hw <| bot_unique fun γ hγ =>
    h.faithful w γ hγ (character_eq_one_of_dvd_ord hf h₀ hγ ⟨_, he⟩)

theorem IsAmplyRamified.ord_eq (hw : stabilizer H w.ring ≠ ⊥) {t : F} (ht : w.ord t = 1)
    (hχ : ∀ γ ∈ stabilizer H w.ring, w.eval (γ • t / t) = χ γ) :
    w.ord f = M * (kummerDivisor k B f (w.comap (toAlgHom k B F)) - 1) + 1 := by
  have hi : Function.Injective (χ.comp (stabilizer H w.ring).subtype) :=
    (injective_iff_map_eq_one _).2 fun γ hγ => Subtype.ext (h.faithful w γ γ.2 hγ)
  have := isCyclic_of_injective_ringHom ((Units.coeHom k).comp _) (Units.val_injective.comp hi)
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := stabilizer H w.ring)
  obtain ⟨n, hn⟩ : (M : ℤ) ∣ w.ord f - 1 := by
    rw [← h.card w hw, ← hγ, orderOf_dvd_sub_iff_zpow_eq_zpow, ← hi.eq_iff]
    simpa [Units.ext_iff, hχ γ γ.2] using (character_eq_zpow_ord hf h₀ γ.2 ht).symm
  obtain ⟨h₁, h₂⟩ := kummerDivisor_mem_Ico B hf w
  rw [ramificationIndex_eq_card_stabilizer H, h.card w hw] at h₁ h₂
  rw [show kummerDivisor k B f (w.comap (toAlgHom k B F)) = n + 1 by apply le_antisymm <;> nlinarith]
  linarith

theorem IsAmplyRamified.card_add_le_degree (s : Finset (Place k B))
    (hs : ∀ w : Place k F, w.comap (toAlgHom k B F) ∈ s → 4 ≤ M ∧ w.ramificationIndex (toAlgHom k B F) = M ∧
      w.ord f = M * (kummerDivisor k B f (w.comap (toAlgHom k B F)) - 1) + 1) :
    s.card + 6 ≤ 2 * (kummerDivisor k B f).degree := by
  classical
  have key : 0 ≤ Divisor.pullback (toAlgHom k B F) (2 • kummerDivisor k B f - ∑ v ∈ s, single v 1) -
      2 • (principalDivisor k f + ∑ w ∈ h.finite.toFinset, single w 1) := fun w => by
    have h₁ := (kummerDivisor_mem_Ico B hf w).1
    have h₂ := h.ord_lt B hf h₀ (w := w)
    simp only [Finsupp.zero_apply, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
      Divisor.pullback_apply, principalDivisor_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq', Set.Finite.mem_toFinset, nsmul_eq_mul, Nat.cast_ofNat]
    by_cases hw : w.comap (toAlgHom k B F) ∈ s
    · obtain ⟨hM, he, ho⟩ := hs w hw
      rw [he, ho]
      split_ifs <;> linarith
    · split_ifs with hr
      exacts [by linarith [h₂ hr], by linarith]
  have hdeg := Divisor.degree_nonneg key
  rw [map_sub, Divisor.degree_pullback, ← IsGaloisGroup.card_eq_finrank H] at hdeg
  simp only [map_sub, map_add, map_nsmul, map_sum, Finsupp.degree_single, degree_principalDivisor,
    Finset.sum_const, nsmul_eq_mul, Nat.cast_ofNat, ← Set.ncard_eq_toFinset_card _ h.finite] at hdeg
  nlinarith [h.many, Nat.card_pos (α := H)]

end quotient

variable [CharZero k]

theorem IsAmplyRamified.mul_eq (h : IsAmplyRamified F χ M) (hx : Transcendental k x)
    (hH : ∀ γ : H, γ • x = x) : eigendifferentials x χ * eigendifferentials x χ⁻¹ =
      sections (2 • canonicalDivisor k x) ⊓ eigenspace F (1 : H →* kˣ) := by
  have := h.faithfulSMul
  obtain ⟨B, _, _⟩ := exists_quotientCurve k F H
  obtain ⟨x, rfl⟩ := Algebra.IsInvariant.isInvariant (A := B) x hH
  rw [transcendental_algebraMap_iff (algebraMap B F).injective] at hx
  obtain ⟨f, hf, h₀⟩ := exists_mem_eigenspace F χ
  have hf' := inv_mem_eigenspace hf
  have hd := h.card_add_le_degree B hf h₀ ∅ (by simp)
  have hd' := h.inv.card_add_le_degree B hf' (inv_ne_zero h₀) ∅ (by simp)
  have hK := degree_canonicalDivisor hx
  rw [eigendifferentials_mul_inv hf h₀ hx,
    sections_mul_sections (by rw [map_add]; omega) (by rw [map_add]; omega), add_add_add_comm]
  refine (sections_inf_eigenspace_one fun w => ?_).symm
  have hw : canonicalDivisor k (algebraMap B F x) w + 1 = _ := canonicalDivisor_map (toAlgHom k B F) hx w
  simp only [two_nsmul, Finsupp.add_apply, Divisor.pullback_apply]
  by_cases hr : stabilizer H w.ring = ⊥
  · rw [kummerDivisor_apply_of_stabilizer hf hr, kummerDivisor_apply_of_stabilizer hf' hr, w.ord_inv]
    rw [ramificationIndex_eq_one_of_stabilizer B hr] at hw ⊢
    constructor <;> omega
  have h₁ := h.ord_lt B hf h₀ hr
  have h₂ := (kummerDivisor_mem_Ico B hf w).2
  obtain ⟨h₃, h₄⟩ := kummerDivisor_mem_Ico B hf' w
  rw [w.ord_inv] at h₃ h₄
  rw [show kummerDivisor k B f (w.comap (toAlgHom k B F)) +
    kummerDivisor k B f⁻¹ (w.comap (toAlgHom k B F)) = 1 by apply le_antisymm <;> nlinarith]
  constructor <;> linarith

theorem IsAmplyRamified.exists_separating (h : IsAmplyRamified F χ M) (hM : 4 ≤ M)
    (hx : Transcendental k x) (hH : ∀ γ : H, γ • x = x) {ι : Type*} [Fintype ι] (w : ι → Place k F)
    (t : ι → F) (ht : ∀ i, (w i).ord (t i) = 1) (hw : ∀ i, stabilizer H (w i).ring ≠ ⊥)
    (hne : ∀ i j (γ : H), γ • (w i).ring = (w j).ring → i = j)
    (hχ : ∀ i, ∀ γ ∈ stabilizer H (w i).ring, (w i).eval (γ • t i / t i) = χ γ)
    {s : Finset ι} (hs : 2 * s.card ≤ Fintype.card ι) {i : ι} (hi : i ∉ s) :
    ∃ u ∈ eigendifferentials x χ, u ≠ 0 ∧ (w i).ord u + canonicalDivisor k x (w i) = 0 ∧
      ∀ j ∈ s, 0 < (w j).ord u + canonicalDivisor k x (w j) := by
  classical
  have := h.faithfulSMul
  obtain ⟨B, _, _⟩ := exists_quotientCurve k F H
  obtain ⟨x, rfl⟩ := Algebra.IsInvariant.isInvariant (A := B) x hH
  rw [transcendental_algebraMap_iff (algebraMap B F).injective] at hx
  obtain ⟨f, hf, h₀⟩ := exists_mem_eigenspace F χ
  let v (j : ι) := (w j).comap (toAlgHom k B F)
  have hv : Function.Injective v := fun i j hij => (exists_smul_eq_of_comap_eq H hij).elim (hne i j)
  have he (j) := (ramificationIndex_eq_card_stabilizer (F := B) H (w j)).trans (h.card _ (hw j))
  have ho (j) := h.ord_eq B hf h₀ (hw j) (ht j) (hχ j)
  have hd := h.card_add_le_degree B hf h₀ (.image v .univ) fun w' hw' => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hw'
    obtain ⟨γ, hγ⟩ := exists_smul_eq_of_comap_eq H hj
    rw [← Place.ext (((w j).ring_smul γ).trans hγ), smul_ord_of_mem_eigenspace hf, Place.comap_smul,
      ramificationIndex_smul]
    exact ⟨hM, he j, ho j⟩
  rw [Finset.card_image_of_injective _ hv, Finset.card_univ] at hd
  obtain ⟨a, ha, hai⟩ := exists_mem_sections_valuation_eq
    (D := canonicalDivisor k x + kummerDivisor k B f - ∑ j ∈ s, single (v j) 1) (by
      simp only [map_sub, map_add, map_sum, Finsupp.degree_single, degree_canonicalDivisor hx,
        Finset.sum_const, nsmul_one]
      omega) (v i)
  have ha₀ : a ≠ 0 := (v i).valuation.ne_zero_iff.1 (hai ▸ WithZero.exp_ne_zero)
  have hord (j) : (w j).ord (f * algebraMap B F a) + canonicalDivisor k (algebraMap B F x) (w j) =
      M * ((v j).ord a + (canonicalDivisor k x + kummerDivisor k B f) (v j)) := by
    have hK : canonicalDivisor k (algebraMap B F x) (w j) + 1 = _ :=
      canonicalDivisor_map (toAlgHom k B F) hx (w j)
    rw [he] at hK
    rw [Place.ord_mul _ h₀ (by simpa), Place.ord_algebraMap_eq_mul, he, ho, Finsupp.add_apply]
    linear_combination hK
  refine ⟨f * algebraMap B F a, ?_, by simp [h₀, ha₀], ?_, fun j hj => ?_⟩
  · rw [eigendifferentials_eq hf h₀ hx]
    exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self f)
      ⟨a, sections_mono (sub_le_self _ (Finset.sum_nonneg (by simp))) ha, rfl⟩
  · rw [hord, Place.ord, hai, WithZero.log_exp]
    simp [Finsupp.single_apply, hv.eq_iff, hi]
  · rw [hord]
    refine mul_pos (by omega) (Int.lt_iff_add_one_le.2 ?_)
    simpa [Finsupp.single_apply, hv.eq_iff, hj, add_sub] using (mem_sections.1 ha).resolve_left ha₀ (v j)

theorem IsAmplyRamified.exists_values (h : IsAmplyRamified F χ M) (hM : 4 ≤ M) (hx : Transcendental k x)
    (hH : ∀ γ : H, γ • x = x) {ι : Type*} [Fintype ι] (w : ι → Place k F) (t : ι → F)
    (ht : ∀ i, (w i).ord (t i) = 1) (hw : ∀ i, stabilizer H (w i).ring ≠ ⊥)
    (hne : ∀ i j (γ : H), γ • (w i).ring = (w j).ring → i = j)
    (hχ : ∀ i, ∀ γ ∈ stabilizer H (w i).ring, (w i).eval (γ • t i / t i) = χ γ)
    (s : Finset ι) (hs : 2 * s.card ≤ Fintype.card ι + 2) (c : ι → k) :
    ∃ u ∈ eigendifferentials x χ, ∀ i ∈ s, (w i).eval (u * derivative k (t i) x) = c i := by
  classical
  have hreg {u} (hu : u ∈ eigendifferentials x χ) (j) : u * derivative k (t j) x ∈ (w j).ring := by
    simpa using (mem_sections_smul_canonicalDivisor (m := 1) (u := u) hx).1 (by simpa using hu.1) _ _ (ht j)
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hs
    obtain ⟨u, hu, hc⟩ := ih (by omega)
    obtain ⟨f, hf, h₀, hfi, hfs⟩ := h.exists_separating hM hx hH w t ht hw hne hχ (by omega) hi
    have hzero (j) : (w j).eval (f * derivative k (t j) x) = 0 ↔
        0 < (w j).ord f + canonicalDivisor k x (w j) := by
      have := (derivative_ne_zero_iff ((w j).transcendental_of_ord_ne_zero (ne_zero_of_eq_one (ht j)))).2 hx
      rw [Place.eval_eq_iff _ (hreg hf j), map_zero, sub_zero, Place.valuation_eq_exp _ (mul_ne_zero h₀ this),
        ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero, Place.ord_mul _ h₀ this,
        canonicalDivisor_apply x (ht j)]
    obtain ⟨a, ha⟩ := mul_right_surjective₀ (mt (hzero i).1 hfi.not_gt)
      (c i - (w i).eval (u * derivative k (t i) x))
    refine ⟨u + a • f, add_mem hu (Submodule.smul_mem _ a hf), fun j hj => ?_⟩
    rw [add_mul, eval_add (hreg hu j) (hreg (Submodule.smul_mem _ a hf) j), smul_mul_assoc, eval_smul]
    obtain rfl | hj := Finset.mem_insert.1 hj
    · exact add_eq_of_eq_sub' ha
    · simp [(hzero j).2 (hfs j hj), hc j hj]

end MainClauses.AnabelianReciprocity.Forms.Prym
