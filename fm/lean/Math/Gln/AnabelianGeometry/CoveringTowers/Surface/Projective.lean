import Gln.AnabelianGeometry.CoveringTowers.Surface.Covers

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Function

namespace Surface

variable {p : ℕ} [Fact p.Prime] {H : Type} [Group H] [TopologicalSpace H]

variable (p H) in
def IsProjective : Prop :=
  ∀ ⦃A B : Type⦄ [Group A] [TopologicalSpace A] [DiscreteTopology A] [Group B] [TopologicalSpace B]
    [DiscreteTopology B] [Finite B] (α : B →* A), IsPGroup p B → Surjective α →
      ∀ f : H →ₜ* A, ∃ β : H →ₜ* B, ∀ x, α (β x) = f x

theorem exists_mem_center_orderOf_eq {B : Type*} [Group B] [Finite B] (hB : IsPGroup p B)
    {K : Subgroup B} [K.Normal] (hK : K ≠ ⊥) : ∃ z ∈ K, z ∈ Subgroup.center B ∧ orderOf z = p := by
  have hp : p ∣ Nat.card K := (hB.to_subgroup K).card_eq_or_dvd.resolve_left (by simpa using hK)
  obtain ⟨z, hz, hne⟩ := (hB.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point
    K hp (a := 1) fun _ => smul_one _
  have hc : (z : B) ∈ Subgroup.center B := Subgroup.mem_center_iff.2 fun b =>
    mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val (hz (ConjAct.toConjAct b)))
  obtain ⟨n, hn⟩ := IsPGroup.iff_orderOf.1 hB z
  refine ⟨z ^ (orderOf (z : B) / p), pow_mem z.2 _, pow_mem hc _,
    orderOf_pow_orderOf_div (orderOf_pos _).ne' (hn ▸ dvd_pow_self p ?_)⟩
  rintro rfl
  exact hne (Subtype.ext (orderOf_eq_one_iff.1 hn).symm)

theorem IsProjective.of_central
    (h : ∀ ⦃A B : Type⦄ [Group A] [TopologicalSpace A] [DiscreteTopology A] [Group B]
      [TopologicalSpace B] [DiscreteTopology B] [Finite B] (α : B →* A), IsPGroup p B → Surjective α →
      (∀ z, α z = 1 → z ∈ Subgroup.center B ∧ z ^ p = 1) →
      ∀ f : H →ₜ* A, ∃ β : H →ₜ* B, ∀ x, α (β x) = f x) : IsProjective p H := by
  intro A B _ _ _ _ _ _ _ α hB hα f
  induction hn : Nat.card B using Nat.strong_induction_on generalizing B with | _ n ih
  by_cases hK : α.ker = ⊥
  · exact h α hB hα (fun z hz => by simp [show z = 1 from hK.le hz]) f
  obtain ⟨z, hz, hc, ho⟩ := exists_mem_center_orderOf_eq hB hK
  have hle := Subgroup.zpowers_le.2 hc
  have : (Subgroup.zpowers z).Normal :=
    ⟨fun x hx b => by rwa [Subgroup.mem_center_iff.1 (hle hx) b, mul_inv_cancel_right]⟩
  have := QuotientGroup.discreteTopology (N := .zpowers z) (isOpen_discrete _)
  have hlt : Nat.card (B ⧸ Subgroup.zpowers z) < n := by
    rw [← hn, (Subgroup.zpowers z).card_eq_card_quotient_mul_card_subgroup, Nat.card_zpowers, ho]
    exact lt_mul_of_one_lt_right Nat.card_pos (Fact.out : p.Prime).one_lt
  obtain ⟨f', hf'⟩ := ih _ hlt (QuotientGroup.lift _ α (Subgroup.zpowers_le.2 hz)) (hB.to_quotient _)
    (QuotientGroup.lift_surjective_of_surjective _ _ hα _) rfl
  obtain ⟨β, hβ⟩ := h (QuotientGroup.mk' (.zpowers z)) hB (QuotientGroup.mk'_surjective _) (fun x hx =>
    have hx := (QuotientGroup.eq_one_iff x).1 hx
    ⟨hle hx, orderOf_dvd_iff_pow_eq_one.1 (ho ▸ orderOf_dvd_of_mem_zpowers hx)⟩) f'
  exact ⟨β, fun x => by rw [← hf', ← hβ]; rfl⟩

variable {E E' A B : Type} [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'] [Group A]
  [TopologicalSpace A] [DiscreteTopology A] [Group B] [TopologicalSpace B] [DiscreteTopology B]

theorem exists_factor_of_injective [CompactSpace E'] [T2Space E] {θ : E' →ₜ* E} (hθ : Injective θ)
    (f : H →ₜ* E) (h : ∀ x, ∃ y, θ y = f x) : ∃ f' : H →ₜ* E', ∀ x, θ (f' x) = f x := by
  choose f' hf' using h
  exact ⟨⟨.mk' f' fun x y => hθ (by simp [hf']), ((map_continuous θ).isClosedEmbedding hθ).continuous_iff.2
    ((map_continuous f).congr fun x => (hf' x).symm)⟩, hf'⟩

theorem exists_isOpen_extension [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E]
    {W : Subgroup E} (f : W →ₜ* A) : ∃ U : Subgroup E, IsOpen (U : Set E) ∧
      ∃ (h : W ≤ U) (F : U →ₜ* A), ∀ x : W, F ⟨x, h x.2⟩ = f x := by
  obtain ⟨N, hN⟩ := (IsOpenIn.map_subtype (W := f.toMonoidHom.ker)
    ((isOpen_discrete {1}).preimage f.continuous)).exists_openNormal
  let π := QuotientGroup.mk' N.toSubgroup
  have hker : (π.subgroupMap W).ker ≤ f.toMonoidHom.ker := fun x hx =>
    (Subgroup.mem_map_iff_mem W.subtype_injective).1
      (hN ⟨(QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val hx), x.2⟩)
  let F : W.map π →ₜ* A := ⟨(π.subgroupMap W).liftOfSurjective (π.subgroupMap_surjective W) ⟨_, hker⟩,
    continuous_of_discreteTopology⟩
  exact ⟨(W.map π).comap π, (isOpen_discrete (W.map π).carrier).preimage QuotientGroup.continuous_mk,
    W.le_comap_map π,
    F.comp (Profinite.restrict (Profinite.quotientMap N.toSubgroup) fun _ h => h),
    (π.subgroupMap W).liftOfRightInverse_comp_apply _ (rightInverse_surjInv _) ⟨_, hker⟩⟩

open SurfaceGroup in
theorem exists_lift_of_not_surjective [CompactSpace H] [Finite B] {n : ℕ}
    {ι : H →ₜ* SurfaceGroup p (n + 1)} (hι : ¬Surjective ι) (α : B →* A) (hB : IsPGroup p B)
    (hα : Surjective α) (hker : ∀ z, α z = 1 → z ∈ Subgroup.center B ∧ z ^ p = 1)
    (F : SurfaceGroup p (n + 1) →ₜ* A) : ∃ β : H →ₜ* B, ∀ x, α (β x) = F (ι x) := by
  obtain ⟨N, hN⟩ : ∃ N : OpenNormalSubgroup _, ι.toMonoidHom.range ⊔ N.toSubgroup ≠ ⊤ := by
    by_contra! h
    exact hι fun x => Profinite.mem_of_forall_mem_sup (U := ι.toMonoidHom.range)
      (isCompact_range ι.continuous).isClosed fun N => (h N).ge trivial
  have hopen := Subgroup.isOpen_mono (le_sup_right (a := ι.toMonoidHom.range)) N.isOpen
  obtain ⟨V, hV, -, hp⟩ := (isOpenIn_top_iff.2 hopen).exists_le_relIndex_eq_prime p isClosed_univ hN
  obtain ⟨φ, hφ, rfl⟩ := exists_range_cyclicCover (Subgroup.isOpen_mono hV hopen) (by simpa using hp)
  obtain ⟨ι', hι'⟩ := exists_factor_of_injective (θ := φ.comp (cyclicCover p n))
    (hφ.1.comp (cyclicCover_injective p n)) ι fun x => hV (Subgroup.mem_sup_left ⟨x, rfl⟩)
  choose b hb using fun i => hα (F.comp φ (gen p _ i))
  obtain ⟨hc, hpow⟩ := hker (surfaceRelator b) <| by
    rw [map_surfaceRelator, funext hb, ← map_surfaceRelator, surfaceRelator_gen, map_one]
  have := IsProP.of_isPGroup hB
  let L := lift p (schreierGen p b) ((surfaceRelator_schreierGen p hc).trans hpow)
  have hL : .comp ⟨α, continuous_of_discreteTopology⟩ L = (F.comp φ).comp (cyclicCover p n) :=
    hom_ext fun i => by
      change α (L _) = F.comp φ (cyclicCover p n _)
      rw [lift_gen, cyclicCover_gen, map_schreierGen, map_schreierGen, funext hb]
  exact ⟨L.comp ι', fun x => hι' x ▸ congr($hL (ι' x))⟩

end Surface

theorem SurfaceGroup.isProjective {p g : ℕ} [Fact p.Prime] (hg : 1 ≤ g)
    {H : Subgroup (SurfaceGroup p g)} (hH : IsClosed (H : Set (SurfaceGroup p g)))
    (hindex : H.index = 0) : Surface.IsProjective p H := by
  refine .of_central fun A B _ _ _ _ _ _ _ α hB hα hker f => ?_
  have := Profinite.compactSpace_of_isClosed hH
  obtain ⟨U, hU, hHU, F, hF⟩ := Surface.exists_isOpen_extension f
  obtain ⟨θ, hθ, hrange⟩ := exists_embedding hg hU
  obtain ⟨ι, hι⟩ := Surface.exists_factor_of_injective hθ (Profinite.subtypeMap H) fun x =>
    hrange.ge (hHU x.2)
  have hproper : ¬Surjective ι := fun h => by
    obtain rfl : H = U := hHU.antisymm fun x hx => by
      obtain ⟨y, rfl⟩ := h.exists.1 (hrange.ge hx)
      exact (hι y).symm ▸ y.2
    exact (Profinite.finiteIndex_of_isOpen hU).index_ne_zero hindex
  obtain ⟨β, hβ⟩ := Surface.exists_lift_of_not_surjective hproper α hB hα hker <| F.comp
    ⟨θ.toMonoidHom.codRestrict U fun x => hrange.le ⟨x, rfl⟩, θ.continuous.subtype_mk _⟩
  exact ⟨β, fun x => (hβ x).trans ((congrArg F (Subtype.ext (hι x))).trans (hF x))⟩

end MainClauses.AnabelianReciprocity.Tower
