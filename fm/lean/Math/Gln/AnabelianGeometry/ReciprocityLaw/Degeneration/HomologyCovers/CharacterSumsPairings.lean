import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.SubgroupCusps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.CharacterSums
open Finset

variable {G Q C : Type} [Group G] [Group Q] [Fintype Q] [Field C]

theorem sum_eq_zero_of_trace [CharZero C] {M : Type} [AddCommGroup M] [Module C M]
    [FiniteDimensional C M] (τ : Q →* Module.End C M) {n : ℕ}
    (h : LinearMap.trace C M (∑ g, τ g) = -n) : ∑ g, τ g = 0 := by
  have hQ : (Fintype.card Q : C) ≠ 0 := by simp
  have absorb (a : Q) : τ a * ∑ g, τ g = ∑ g, τ g := by
    simp only [mul_sum, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft a) τ
  set P := (Fintype.card Q : C)⁻¹ • ∑ g, τ g with hP
  have idem : IsIdempotentElem P := by
    rw [IsIdempotentElem, hP, smul_mul_smul_comm, sum_mul]
    simp only [absorb, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul C, smul_smul,
      inv_mul_cancel_right₀ hQ]
  have rank := (LinearMap.IsIdempotentElem.isProj_range _ idem).trace
  have : ((Fintype.card Q * Module.finrank C P.range + n : ℕ) : C) = 0 := by
    push_cast
    rw [← rank, hP, map_smul, h, smul_eq_mul, mul_inv_cancel_left₀ hQ, neg_add_cancel]
  have : Module.finrank C P.range = 0 :=
    (mul_eq_zero.1 (Nat.eq_zero_of_add_eq_zero_right (Nat.cast_eq_zero.1 this))).resolve_left
      Fintype.card_ne_zero
  have : P = 0 := LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 this)
  exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero hQ)

theorem sum_coefficient_eq_zero [CharZero C] {k M : Type} [Field k] [Algebra k C] [AddCommGroup M]
    [Module k M] [FiniteDimensional k M] (τ : Q →* Module.End k M) (χ : Q →* C) {n : ℕ}
    (h : ∑ g, χ g * algebraMap k C (LinearMap.trace k M (τ g)) = -n) (l : M →ₗ[k] C) (x : M) :
    ∑ g, χ g * l (τ g x) = 0 := by
  let σ : Q →* Module.End C (TensorProduct k C M) :=
    { toFun g := χ g • (τ g).baseChange C
      map_one' := by simp
      map_mul' a b := by rw [map_mul, map_mul, LinearMap.baseChange_mul, smul_mul_smul_comm] }
  have := sum_eq_zero_of_trace σ (n := n) (by simpa [σ] using h)
  simpa [σ] using congr(l.liftBaseChange C ($this (1 ⊗ₜ x)))

variable {U P H O : Subgroup G} [hU : U.Normal]

theorem mem_doubleCoset_iff {x y : G} :
    y ∈ DoubleCoset.doubleCoset x U H ↔ (x : G ⧸ (U ⊔ H)) = y := by
  rw [DoubleCoset.mem_doubleCoset, QuotientGroup.eq, Subgroup.mem_sup_of_normal_left]
  constructor
  · rintro ⟨u, hu, h, hh, rfl⟩
    exact ⟨_, hU.conj_mem' u hu x, h, hh, by group⟩
  · rintro ⟨u, hu, h, hh, e⟩
    exact ⟨_, hU.conj_mem u hu x, h, hh, by simp [mul_assoc, e]⟩

theorem fixedCosets_eq (g : G) : fixedCosets U P H g =
    {s : G ⧸ (U ⊔ H) | s ∈ QuotientGroup.mk '' (P : Set G) ∧ g • s = s}.ncard := by
  have inj : Function.Injective fun s : G ⧸ (U ⊔ H) => {y : G | s = y} := by
    rintro s ⟨t⟩ h
    exact (Set.ext_iff.1 h t).2 rfl
  have eq (x : G) : DoubleCoset.doubleCoset x U H = {y : G | (x : G ⧸ (U ⊔ H)) = y} :=
    Set.ext fun _ => mem_doubleCoset_iff
  rw [← Set.ncard_image_of_injective _ inj, fixedCosets]
  congr 1
  ext s
  constructor
  · rintro ⟨x, hx, rfl, h⟩
    exact ⟨x, ⟨⟨x, hx, rfl⟩, (mem_doubleCoset_iff.1 h).symm⟩, (eq x).symm⟩
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, h⟩, rfl⟩
    exact ⟨x, hx, (eq x).symm, h.symm⟩

variable [Fintype (O ⧸ U.subgroupOf O)] (χ : O ⧸ U.subgroupOf O →* C)

theorem sum_subgroup {T : Subgroup G} [DecidablePred (· ∈ T)] (hT : U ≤ T) : ∃ n : ℕ,
    ∑ g : O ⧸ U.subgroupOf O, (if (g.out : G) ∈ T then χ g else 0) = n ∧
      ((∃ y : O, (y : G) ∈ T ∧ χ y ≠ 1) → n = 0) := by
  classical
  let T' := (T.subgroupOf O).map (QuotientGroup.mk' (U.subgroupOf O))
  have mem (y : O) : (y : O ⧸ U.subgroupOf O) ∈ T' ↔ (y : G) ∈ T :=
    SetLike.ext_iff.1 (Subgroup.comap_map_eq_self (f := QuotientGroup.mk' (U.subgroupOf O))
      (H := T.subgroupOf O) (by rw [QuotientGroup.ker_mk']; exact fun _ h => hT h)) y
  refine ⟨if χ.comp T'.subtype = 1 then Fintype.card T' else 0, ?_, fun ⟨y, hy, h⟩ => ?_⟩
  · rw [← sum_hom_units, ← sum_filter]
    exact sum_subtype _ (by simp [← mem]) χ
  · have : χ.comp T'.subtype ≠ 1 := fun e => h congr($e ⟨y, (mem y).2 hy⟩)
    simp [this]

theorem sum_fixedCosets (hP : U.relIndex P ≠ 0) (H : Subgroup G) : ∃ n : ℕ,
    ∑ g : O ⧸ U.subgroupOf O, χ g * fixedCosets U P H (g.out : G)⁻¹ = n ∧
      ((∀ x ∈ P, ∃ y : O, (y : G) ∈ conjugate x H ∧ χ y ≠ 1) → n = 0) := by
  classical
  have : (U.subgroupOf P).FiniteIndex := ⟨hP⟩
  have finite : (QuotientGroup.mk '' (P : Set G) : Set (G ⧸ (U ⊔ H))).Finite := by
    refine (Set.finite_range fun y : P ⧸ U.subgroupOf P => ((y.out : G) : G ⧸ (U ⊔ H))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((⟨x, hx⟩ : P) : P ⧸ U.subgroupOf P))
    exact ⟨(⟨x, hx⟩ : P), QuotientGroup.eq.2 (Subgroup.mem_sup_left this)⟩
  have fixes {x y : G} (h : x⁻¹ * y * x ∈ U ⊔ H) :
      y ∈ MulAction.stabilizer G (x : G ⧸ (U ⊔ H)) :=
    (QuotientGroup.eq.2 (by simpa [mul_assoc] using h)).symm
  have le (s : G ⧸ (U ⊔ H)) : U ≤ MulAction.stabilizer G s :=
    QuotientGroup.induction_on s fun x u hu => fixes (Subgroup.mem_sup_left (hU.conj_mem' u hu x))
  choose n hn h0 using fun s => sum_subgroup χ (le s)
  refine ⟨∑ s ∈ finite.toFinset, n s, ?_, fun h => sum_eq_zero fun s hs => h0 s ?_⟩
  · simp only [Nat.cast_sum, ← hn]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, fixedCosets_eq, ← Set.ncard_coe_finset]
    congr 3
    ext s
    simp [inv_smul_eq_iff, @eq_comm _ s]
  · obtain ⟨x, hx, rfl⟩ := finite.mem_toFinset.1 hs
    obtain ⟨y, hy, h⟩ := h x hx
    exact ⟨y, fixes (Subgroup.mem_sup_right (mem_conjugate.1 hy)), h⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.CharacterSums
