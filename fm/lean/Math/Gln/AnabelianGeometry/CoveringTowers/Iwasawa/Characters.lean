import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Regular

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Iwasawa

variable {p : ℕ} [Fact p.Prime]

variable (p) in
theorem algebraMap_padicAlgCl_injective : Function.Injective (algebraMap ℤ_[p] (PadicAlgCl p)) :=
  (algebraMap ℚ_[p] (PadicAlgCl p)).injective.comp Subtype.val_injective

variable (p) in
theorem continuousSMul_padicAlgCl : ContinuousSMul ℤ_[p] (PadicAlgCl p) :=
  continuousSMul_of_algebraMap _ _
    ((continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val)

section Finite

variable (p) (A : Type*) [CommGroup A] [Finite A]

theorem card_characters : Nat.card (A →* PadicAlgCl p) = Nat.card A :=
  (Nat.card_congr MonoidHom.toHomUnitsMulEquiv.toEquiv).trans
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A (PadicAlgCl p))

theorem finite_characters : Finite (A →* PadicAlgCl p) :=
  Nat.finite_of_card_ne_zero (card_characters p A ▸ Nat.card_pos.ne')

variable {A}

theorem finsum_characters [DecidableEq A] (x : A) :
    ∑ᶠ χ : A →* PadicAlgCl p, χ x = if x = 1 then (Nat.card A : PadicAlgCl p) else 0 := by
  classical
  have := Fintype.ofFinite (A →* (PadicAlgCl p)ˣ)
  rw [← finsum_comp_equiv MonoidHom.toHomUnitsMulEquiv.symm.toEquiv, finsum_eq_sum_of_fintype]
  refine (sum_hom_units ((Units.coeHom (PadicAlgCl p)).comp (MonoidHom.eval x))).trans ?_
  have h := CommGroup.forall_apply_eq_apply_iff A (M := PadicAlgCl p) (g := x) (g' := 1)
  simp only [map_one] at h
  simp [MonoidHom.ext_iff, h, ← Nat.card_eq_fintype_card,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]

end Finite

section Profinite

variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]

theorem isOpen_ker_comp_mk (N : OpenNormalSubgroup T) (χ : T ⧸ N.toSubgroup →* PadicAlgCl p) :
    IsOpen ((χ.comp (QuotientGroup.mk' N.toSubgroup)).ker : Set T) :=
  Subgroup.isOpen_mono (H₁ := N.toSubgroup)
    (fun x hx => by simp [(QuotientGroup.eq_one_iff x).2 hx]) N.isOpen

variable [CompactSpace T]

theorem continuous_eval_character {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T)) :
    Continuous (eval p χ hχ) :=
  have := continuousSMul_padicAlgCl p
  continuous_eval χ hχ

theorem eval_comp_mk_eq_finsum (N : OpenNormalSubgroup T) (χ : T ⧸ N.toSubgroup →* PadicAlgCl p)
    (a : Iwasawa p T) :
    eval p _ (isOpen_ker_comp_mk N χ) a = ∑ᶠ x, (proj p N a).coeff x • χ x := by
  have := Fintype.ofFinite (T ⧸ N.toSubgroup)
  rw [eval_eq_sum _ _ N fun x hx => by simp [(QuotientGroup.eq_one_iff x).2 hx]]
  simp [finsum_eq_sum_of_fintype]

theorem finsum_mul_eval (N : OpenNormalSubgroup T) (a : Iwasawa p T) (x : T ⧸ N.toSubgroup) :
    ∑ᶠ χ : T ⧸ N.toSubgroup →* PadicAlgCl p, χ x⁻¹ * eval p _ (isOpen_ker_comp_mk N χ) a =
      N.toSubgroup.index * algebraMap ℤ_[p] _ ((proj p N a).coeff x) := by
  classical
  have := Fintype.ofFinite (T ⧸ N.toSubgroup)
  have := @Fintype.ofFinite _ (finite_characters p (T ⧸ N.toSubgroup))
  have h := finsum_characters p (A := T ⧸ N.toSubgroup)
  simp only [eval_comp_mk_eq_finsum, finsum_eq_sum_of_fintype, Finset.mul_sum, mul_smul_comm,
    ← map_mul] at h ⊢
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, h, inv_mul_eq_one]
  simp [Algebra.smul_def, mul_comm, Subgroup.index]

theorem proj_eq_proj_iff_eval {N : OpenNormalSubgroup T} {a b : Iwasawa p T} :
    proj p N a = proj p N b ↔ ∀ (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)),
      N.toSubgroup ≤ χ.ker → eval p χ hχ a = eval p χ hχ b := by
  refine ⟨fun h χ hχ hN => by simp only [eval_eq_lift_proj χ hχ N hN, h], fun h => ?_⟩
  ext x
  refine algebraMap_padicAlgCl_injective p <| mul_left_cancel₀
    (Nat.cast_ne_zero.2 N.toSubgroup.index_ne_zero_of_finite) ?_
  rw [← finsum_mul_eval, ← finsum_mul_eval]
  exact finsum_congr fun χ => congrArg _ <| h _ _ fun x hx => by
    simp [(QuotientGroup.eq_one_iff x).2 hx]

theorem ext_eval {a b : Iwasawa p T}
    (h : ∀ (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)), eval p χ hχ a = eval p χ hχ b) :
    a = b :=
  ext fun _ => proj_eq_proj_iff_eval.2 fun χ hχ _ => h χ hχ

theorem exists_eval_eq_of_forall (P : (T →* PadicAlgCl p) → Prop)
    (F : (T →* PadicAlgCl p) → PadicAlgCl p)
    (h : ∀ N : OpenNormalSubgroup T, ∃ a : Iwasawa p T,
      ∀ (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)), N.toSubgroup ≤ χ.ker → P χ →
        eval p χ hχ a = F χ) :
    ∃ a : Iwasawa p T, ∀ (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)), P χ →
      eval p χ hχ a = F χ := by
  have : Nonempty (OpenNormalSubgroup T) := ⟨⟨⊤, Subgroup.normal_top⟩⟩
  let Z (N : OpenNormalSubgroup T) := {a : Iwasawa p T | ∀ (χ : T →* PadicAlgCl p)
    (hχ : IsOpen (χ.ker : Set T)), N.toSubgroup ≤ χ.ker → P χ → eval p χ hχ a = F χ}
  have hZ (N) : IsClosed (Z N) := by
    simp only [Z, Set.ofPred_forall]
    repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_eq (continuous_eval_character _) continuous_const
  have hmono : Monotone Z := fun N N' hN a ha χ hχ hle => ha χ hχ fun x hx => hle (hN hx)
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z
    hmono.directed_ge h (fun N => (hZ N).isCompact) hZ
  exact ⟨a, fun χ hχ => Set.mem_iInter.1 ha ⟨⟨χ.ker, hχ⟩, χ.normal_ker⟩ χ hχ le_rfl⟩

theorem norm_character {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T)) (x : T) : ‖χ x‖ = 1 := by
  have := χ.ker.quotient_finite_of_isOpen hχ
  exact ((QuotientGroup.lift χ.ker χ le_rfl).isOfFinOrder
    (isOfFinOrder_of_finite (x : T ⧸ χ.ker))).norm_eq_one

theorem norm_eval_le_one {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T)) (a : Iwasawa p T) :
    ‖eval p χ hχ a‖ ≤ 1 := by
  induction a using induction_on with
  | closed => exact isClosed_le (continuous_eval_character hχ).norm continuous_const
  | of x => rw [eval_of, norm_character hχ]
  | add a b ha hb => grw [map_add, IsUltrametricDist.norm_add_le_max, max_le ha hb]

variable (p) in
theorem exists_character_of_notMem [TotallyDisconnectedSpace T] {C : Subgroup T}
    (hC : IsClosed (C : Set T)) {x : T} (hx : x ∉ C) :
    ∃ χ : T →* PadicAlgCl p, IsOpen (χ.ker : Set T) ∧ C ≤ χ.ker ∧ χ x ≠ 1 := by
  obtain ⟨N, hN, hCN, hx⟩ : ∃ N : Subgroup T, IsOpen (N : Set T) ∧ C ≤ N ∧ x ∉ N := by
    have h : C = _ := ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨C, hC⟩
    rw [h] at hx
    simpa using hx
  have := N.quotient_finite_of_isOpen hN
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (T ⧸ N) (PadicAlgCl p)
    (mt (QuotientGroup.eq_one_iff x).1 hx)
  have h : N ≤ (((Units.coeHom _).comp ψ).comp (QuotientGroup.mk' N)).ker := fun y hy => by
    simp [(QuotientGroup.eq_one_iff y).2 hy]
  exact ⟨_, Subgroup.isOpen_mono h hN, hCN.trans h, by simpa using hψ⟩

end Profinite

section Free

variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsFree p T]

theorem exists_character_pow_eq_one {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T)) :
    ∃ n, ∀ x, χ x ^ p ^ n = 1 := by
  have := IsFree.isTopologicalGroup p T
  have := IsFree.compactSpace p T
  have := χ.ker.quotient_finite_of_isOpen hχ
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 fun y : T ⧸ χ.ker =>
    ((IsFree.isProP p T).tendsto_pow y.out).eventually_mem (hχ.mem_nhds χ.ker.one_mem)).exists
  refine ⟨n, fun x => ?_⟩
  obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul χ.ker x
  simpa [hy, MonoidHom.mem_ker.1 y.2] using hn x

theorem norm_eval_le_of_dvd {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T))
    {a b : Iwasawa p T} (h : a ∣ b) : ‖eval p χ hχ b‖ ≤ ‖eval p χ hχ a‖ := by
  have := IsFree.isTopologicalGroup p T
  have := IsFree.compactSpace p T
  obtain ⟨c, rfl⟩ := h
  rw [map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_eval_le_one hχ c)

theorem norm_eval_lt_one_iff {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T))
    {a : Iwasawa p T} : ‖eval p χ hχ a‖ < 1 ↔ ¬IsUnit a := by
  have := IsFree.isTopologicalGroup p T
  have := IsFree.compactSpace p T
  refine ⟨fun h ha => ?_, fun ha => tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 ?_⟩
  · exact h.not_ge (by simpa using norm_eval_le_of_dvd hχ (isUnit_iff_dvd_one.1 ha))
  · have h : Filter.Tendsto (a ^ ·) .atTop (nhds 0) :=
      (hasBasis_nhds_zero_maximalIdeal_pow p T).tendsto_right_iff.2 fun n _ =>
        (Filter.eventually_ge_atTop n).mono fun m hm =>
          Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow ha m)
    simpa [Function.comp_def] using ((continuous_eval_character hχ).tendsto 0).comp h

theorem ext_eval_generic (S : Finset T) (hS : 1 ∉ S) {a b : Iwasawa p T}
    (h : ∀ (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)), (∀ x ∈ S, χ x ≠ 1) →
      eval p χ hχ a = eval p χ hχ b) : a = b := by
  have := IsFree.isTopologicalGroup p T
  have := IsFree.compactSpace p T
  have := IsFree.totallyDisconnectedSpace p T
  have h₀ : ∏ x ∈ S, (of p x - 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx =>
    sub_ne_zero.2 ((map_ne_one_iff _ of_injective).2 (ne_of_mem_of_not_mem hx hS))
  refine mul_left_cancel₀ h₀ (ext_eval fun χ hχ => ?_)
  rw [map_mul, map_mul, mul_eq_mul_left_iff, or_iff_not_imp_right]
  exact fun hx => h χ hχ (by simpa [Finset.prod_eq_zero_iff, sub_eq_zero] using hx)

theorem ext_eval_ne_one [Nontrivial T] {a b : Iwasawa p T}
    (h : ∀ (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)), χ ≠ 1 →
      eval p χ hχ a = eval p χ hχ b) : a = b := by
  obtain ⟨x, hx⟩ := exists_ne (1 : T)
  exact ext_eval_generic {x} (by simpa using hx.symm) fun χ hχ hx => h χ hχ fun h => by simp [h] at hx

theorem exists_eval_ne_zero (S : Finset T) (hS : 1 ∉ S) {a : Iwasawa p T} (ha : a ≠ 0) :
    ∃ (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)), (∀ x ∈ S, χ x ≠ 1) ∧
      eval p χ hχ a ≠ 0 := by
  contrapose! ha
  exact ext_eval_generic S hS (by simpa using ha)

variable (p) in
theorem exists_generic_character (S : Finset T) (hS : 1 ∉ S) :
    ∃ χ : T →* PadicAlgCl p, IsOpen (χ.ker : Set T) ∧ ∀ x ∈ S, χ x ≠ 1 :=
  let ⟨χ, hχ, h, _⟩ := exists_eval_ne_zero (p := p) S hS one_ne_zero
  ⟨χ, hχ, h⟩

end Free

end MainClauses.AnabelianReciprocity.Tower.Iwasawa
