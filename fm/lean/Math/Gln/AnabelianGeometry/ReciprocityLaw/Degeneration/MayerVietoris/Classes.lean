import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Exact
open Module CurveGroupOperations DoubleCoset

variable {G B : Type} [Group G] [TopologicalSpace G] {U D : Subgroup G} {X : Set G}

section Ring
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {f : G → A}

theorem mem_homs_of_vanishing (hf : f ∈ homs A U X) {Y : Set G} (h : ∀ y ∈ Y, f y = 0) :
    f ∈ homs A U Y := ⟨hf.1, hf.2.1, hf.2.2.1, h⟩

theorem mem_homs_empty (hf : f ∈ homs A U X) : f ∈ homs A U ∅ :=
  mem_homs_of_vanishing hf fun _ => False.elim

theorem apply_inv (hf : f ∈ homs A U X) {x : G} (hx : x ∈ U) : f x⁻¹ = -f x :=
  eq_neg_of_add_eq_zero_left <| by
    rw [← hf.2.1 _ (inv_mem hx) _ hx, inv_mul_cancel, apply_one_of_mem_homs hf]

theorem apply_conj (hf : f ∈ homs A U X) {u : G} (hu : u ∈ U) (z : G) : f (u * z * u⁻¹) = f z := by
  by_cases hz : z ∈ U
  · rw [hf.2.1 _ (mul_mem hu hz) _ (inv_mem hu), hf.2.1 _ hu _ hz, apply_inv hf hu]; ring
  · rw [hf.2.2.1 z hz, hf.2.2.1]
    rwa [U.mul_mem_cancel_right (inv_mem hu), U.mul_mem_cancel_left hu]

def kernel (hf : f ∈ homs A U X) : Subgroup G where
  carrier := {x | x ∈ U ∧ f x = 0}
  one_mem' := ⟨U.one_mem, apply_one_of_mem_homs hf⟩
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, by rw [hf.2.1 _ hx.1 _ hy.1, hx.2, hy.2, add_zero]⟩
  inv_mem' hx := ⟨inv_mem hx.1, by rw [apply_inv hf hx.1, hx.2, neg_zero]⟩

theorem exists_generator [IsTopologicalGroup G] [T1Space A] (hU : IsOpenIn U D) {J : Subgroup G}
    (hJ : J ≤ D) (hy : ∃ y, J = (Subgroup.zpowers y).topologicalClosure) :
    ∃ y ∈ J, ∀ f ∈ homs A U ∅, f y = 0 → ∀ z ∈ J, f z = 0 := by
  obtain ⟨y, rfl⟩ := hy
  obtain ⟨n, hn⟩ := (Subgroup.le_zpowers_iff y (U ⊓ .zpowers y)).1 inf_le_right
  have hmem := hn.ge (Subgroup.mem_zpowers _)
  refine ⟨y ^ n, subset_closure hmem.2, fun f hf h0 z hz => ?_⟩
  by_cases hzU : z ∈ U
  swap
  · exact hf.2.2.1 z hzU
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU.isOpen
  have hiff x (hx : x ∈ D) : x ∈ O ↔ x ∈ U := Set.ext_iff.1 hOU ⟨x, hx⟩
  have hk : O ∩ Subgroup.zpowers y ⊆ kernel hf := fun x hx =>
    hn.trans_le (Subgroup.zpowers_le (H := kernel hf) |>.2 ⟨hmem.1, h0⟩)
      ⟨(hiff x (hJ (subset_closure hx.2))).1 hx.1, hx.2⟩
  simpa using ((hf.1 z hzU).mono fun x hx => (hk hx).1).mem_closure (t := {0})
    (hO.inter_closure ⟨(hiff z (hJ hz)).2 hzU, hz⟩) fun x hx => (hk hx).2

end Ring

section Reduction
variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem reduction_mem_homs {n : ℕ} [NeZero n] (φ : ℤ_[ℓ] →+* ZMod n) {f : G → ℤ_[ℓ]}
    (hf : f ∈ homs ℤ_[ℓ] U X) : φ ∘ f ∈ homs (ZMod n) U X := by
  have hφ : Continuous φ := continuous_of_continuousAt_zero φ <| by
    obtain ⟨k, hk⟩ := PadicInt.ideal_eq_span_pow_p (s := RingHom.ker φ)
      ((Submodule.ne_bot_iff _).2 ⟨n, by simp, NeZero.ne _⟩)
    rw [ContinuousAt, nhds_discrete (ZMod n), Filter.tendsto_pure, map_zero]
    filter_upwards [Metric.closedBall_mem_nhds 0
      (zpow_pos (Nat.cast_pos.2 (Fact.out : ℓ.Prime).pos) (-k))] with x hx
    exact hk.ge ((PadicInt.norm_le_pow_iff_mem_span_pow x k).1 (mem_closedBall_zero_iff.1 hx))
  exact ⟨hφ.comp_continuousOn hf.1, fun x hx y hy => by simp [hf.2.1 x hx y hy],
    fun x hx => by simp [hf.2.2.1 x hx], fun x hx => by simp [hf.2.2.2 x hx]⟩

theorem exists_primitive (hU : IsCompact (U : Set G)) {f : G → ℚ_[ℓ]} (hf : f ∈ homs ℚ_[ℓ] U X)
    (h0 : f ≠ 0) : ∃ g ∈ homs ℤ_[ℓ] U X, (∃ x, g x = 1) ∧ ∀ y, g y = 0 ↔ f y = 0 := by
  obtain ⟨x, -, hx⟩ := hU.exists_isMaxOn ⟨1, U.one_mem⟩ hf.1.norm
  have hle y : ‖f y‖ ≤ ‖f x‖ := by
    by_cases hy : y ∈ U
    exacts [hx hy, by simp [hf.2.2.1 y hy]]
  have hne : f x ≠ 0 := fun h => h0 (funext fun y => by simpa [h] using hle y)
  obtain ⟨g, hg⟩ : ∃ g : G → ℤ_[ℓ], ∀ y, (g y : ℚ_[ℓ]) = f y / f x :=
    ⟨fun y => ⟨f y / f x, by rw [norm_div]; exact div_le_one_of_le₀ (hle y) (norm_nonneg _)⟩,
      fun _ => rfl⟩
  have hz y : g y = 0 ↔ f y = 0 := by rw [← PadicInt.coe_eq_zero, hg]; simp [hne]
  exact ⟨g, ⟨PadicInt.isOpenEmbedding_coe.continuousOn_iff.2
    ((hf.1.div_const (f x)).congr fun y _ => hg y),
    fun a ha b hb => PadicInt.ext (by simp [hg, hf.2.1 a ha b hb, add_div]),
    fun y hy => (hz y).2 (hf.2.2.1 y hy), fun y hy => (hz y).2 (hf.2.2.2 y hy)⟩,
    ⟨x, PadicInt.ext (by simp [hg, hne])⟩, hz⟩

theorem rank_le_of_reduction (hU : IsCompact (U : Set G)) (K : Submodule (ZMod ℓ) (G → ZMod ℓ))
    [FiniteDimensional (ZMod ℓ) K] (hK : ∀ g ∈ homs ℤ_[ℓ] U X, PadicInt.toZMod ∘ g ∈ K) :
    Module.rank ℚ_[ℓ] (homs ℚ_[ℓ] U X) ≤ finrank (ZMod ℓ) K := by
  induction hn : finrank (ZMod ℓ) K using Nat.strong_induction_on generalizing K X with | _ n ih
  obtain h | h := eq_or_ne (homs ℚ_[ℓ] U X) ⊥
  · rw [h]; simp
  obtain ⟨f, hf, h0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨g, hg, ⟨x, hx⟩, hz⟩ := exists_primitive hU hf h0
  have hfx : f x ≠ 0 := by simp [← hz, hx]
  have hlt := hn ▸ Submodule.finrank_lt_finrank_of_lt
    (s := K ⊓ LinearMap.ker (LinearMap.proj x)) (inf_lt_left.2 fun h => by simpa [hx] using h (hK g hg))
  have hrank := ih _ hlt (X := insert x X) (K ⊓ LinearMap.ker (LinearMap.proj x))
    (fun g hg => ⟨hK g (mem_homs_of_vanishing hg fun y hy => hg.2.2.2 y (.inr hy)),
      by simp [hg.2.2.2 x (.inl rfl)]⟩) rfl
  have hle : homs ℚ_[ℓ] U X ≤ homs ℚ_[ℓ] U (insert x X) ⊔ ℚ_[ℓ] ∙ f := fun f' hf' => by
    have := Submodule.sub_mem _ hf' (Submodule.smul_mem _ (f' x / f x) hf)
    exact Submodule.mem_sup.2 ⟨_, mem_homs_of_vanishing this
      (Set.forall_mem_insert.2 ⟨by simp [hfx], this.2.2.2⟩), _,
      Submodule.mem_span_singleton.2 ⟨_, rfl⟩, sub_add_cancel _ _⟩
  refine (Submodule.rank_mono hle).trans <| (Submodule.rank_add_le_rank_add_rank _ _).trans <|
    (add_le_add hrank ((rank_span_le _).trans (Cardinal.mk_singleton f).le)).trans ?_
  exact_mod_cast hlt

end Reduction

theorem finite_of_rank_le {A M : Type} [Field A] [AddCommGroup M] [Module A M] {n : ℕ}
    (h : Module.rank A M ≤ n) : FiniteDimensional A M :=
  Module.rank_lt_aleph0_iff.1 (h.trans_lt Cardinal.natCast_lt_aleph0)

structure IsCurveCover (A : Type) [Field A] [TopologicalSpace A] [IsTopologicalRing A]
    (U D : Subgroup G) (I : B → Subgroup G) (m : ℤ) : Prop where
  hurwitz : ∃ γ : ℕ, (2 * γ + (cusps U D I).ncard : ℤ) = 2 + U.relIndex D * m ∧
    Module.rank A (homs A U (conjugates D I)) ≤ (2 * γ : ℕ)
  residue : ∀ f ∈ homs A U ∅, ∀ b, (∀ b', ∀ d ∈ D, ¬ (b' = b ∧ d ∈ doubleCoset (1 : G) U (I b)) →
    ∀ y ∈ conjugate d (I b'), f y = 0) → ∀ y ∈ I b, f y = 0

variable [IsTopologicalGroup G] {I : B → Subgroup G} {m : ℤ}

theorem isCompact_of_isOpenIn (hD : IsCompact (D : Set G)) (hU : IsOpenIn U D) :
    IsCompact (U : Set G) := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD
  rw [← Subgroup.map_subgroupOf_eq_of_le hU.le]
  exact (Subgroup.isClosed_of_isOpen _ hU.isOpen).isCompact.image continuous_subtype_val

theorem isCurveCover_zmod (ℓ : ℕ) [Fact ℓ.Prime] (h : IsCurveGroup D I m) (hU : IsOpenIn U D) :
    IsCurveCover (ZMod ℓ) U D I m :=
  ⟨(h.hurwitz U hU).imp fun _ h => ⟨h.1, h.2 ℓ⟩,
    fun f hf b hv y hy => h.residue U hU ℓ f hf b 1 D.one_mem hv y (by simpa)⟩

theorem isCurveCover_padic (ℓ : ℕ) [Fact ℓ.Prime] (h : IsCurveGroup D I m)
    (hD : IsCompact (D : Set G)) (hU : IsOpenIn U D) : IsCurveCover ℚ_[ℓ] U D I m := by
  have hc := isCompact_of_isOpenIn hD hU
  refine ⟨(h.hurwitz U hU).imp fun γ hγ => ⟨hγ.1, ?_⟩, fun f hf b hv y hy => ?_⟩
  · have := finite_of_rank_le (hγ.2 ℓ)
    exact (rank_le_of_reduction hc _ fun _ => reduction_mem_homs _).trans
      (Nat.cast_le.2 (finrank_le_of_rank_le (hγ.2 ℓ)))
  obtain rfl | h0 := eq_or_ne f 0
  · rfl
  obtain ⟨g, hg, -, hz⟩ := exists_primitive hc hf h0
  refine (hz y).1 (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  rw [map_zero]
  exact h.residue U hU _ _ (reduction_mem_homs (PadicInt.toZModPow n) hg) b 1 D.one_mem
    (fun b' d hd hne z hz' => by simp [(hz z).2 (hv b' d hd hne z hz')]) y (by simpa)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Exact
