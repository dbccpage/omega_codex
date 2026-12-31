import Gln.AnabelianGeometry.CoveringTowers.Surface.Projective

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

namespace Surface

section Wreath

variable {M C : Type} [CommGroup M] [Group C] [Fintype C]

variable (M C) in
def wreathProd : M ≀ᵣ C →* M :=
  .mk' (fun a => ∏ c, a.left c) fun a b => by
    simpa [Finset.prod_mul_distrib] using Equiv.prod_comp (Equiv.mulLeft a.right⁻¹) b.left

theorem prod_eq_one_of_periodic {f : C → M} {y : C} (hf : ∀ c, f (y * c) = f c)
    (hy : ∀ m : M, m ^ orderOf y = 1) : ∏ c, f c = 1 := by
  classical
  have key (s : Subgroup.zpowers y) (c : C) : f (s * c) = f c := by
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.2 s.2
    rw [← hn]
    exact Nat.rec (by simp) (fun n ih => by simpa [pow_succ', mul_assoc, hf] using ih) n
  obtain ⟨T, hT, -⟩ := (Subgroup.zpowers y).exists_isComplement_right 1
  rw [← Function.Bijective.prod_comp hT, Fintype.prod_prod_type_right]
  refine Finset.prod_eq_one fun t _ => (Finset.prod_congr rfl fun s _ => key s t).trans ?_
  rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_zpowers, hy]

end Wreath

variable {p : ℕ} [Fact p.Prime] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [TotallyDisconnectedSpace H] [IsProP p H] {W : Subgroup H} [W.Normal] {x y : H}

theorem IsProjective.apply_eq_one (hH : IsProjective p H) (hW : IsClosed (W : Set H))
    (horder : ∀ n : ℕ, y ^ n ∈ W → n = 0) (hx : x ∈ W) (h : y * x * y⁻¹ * x⁻¹ ∈ derived W 1)
    {M : Type} [CommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M] (hM : IsPGroup p M)
    (φ : H →ₜ* M) : φ x = 1 := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : OpenNormalSubgroup H, y ^ Nat.card M ∉ W ⊔ N.toSubgroup := by
    by_contra! h
    exact Nat.card_pos.ne' (horder _ (Profinite.mem_of_forall_mem_sup hW h))
  have hopen := Subgroup.isOpen_mono (le_sup_right (a := W)) N.isOpen
  let C := H ⧸ W ⊔ N.toSubgroup
  have : DiscreteTopology C := QuotientGroup.discreteTopology hopen
  have : Fintype C := @Fintype.ofFinite _ finite_of_compact_of_discrete
  obtain ⟨a, ha⟩ := hM.exists_card_eq
  obtain ⟨b, hb⟩ := IsPGroup.iff_orderOf.1 (IsProP.isPGroup C p) y
  obtain ⟨c, hc⟩ := (IsProP.isPGroup C p).exists_card_eq
  have hdvd : Nat.card M ∣ orderOf (y : C) := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← orderOf_dvd_iff_pow_eq_one] at hN
    rw [ha, hb] at hN ⊢
    exact pow_dvd_pow p (le_of_not_ge fun h => hN (pow_dvd_pow p h))
  let _ : TopologicalSpace (M ≀ᵣ C) := ⊥
  have : DiscreteTopology (M ≀ᵣ C) := ⟨rfl⟩
  obtain ⟨β, hβ⟩ := hH ((wreathProd M C).prod RegularWreathProduct.rightHom)
    (.of_card (n := a * p ^ c + c) (by rw [RegularWreathProduct.card, ha, hc]; ring))
    (fun z => ⟨⟨Pi.mulSingle 1 z.1, z.2⟩, by simp [wreathProd]⟩) (φ.prod (Profinite.quotientMap _))
  have hright (u : H) : (β u).right = u := congrArg Prod.snd (hβ u)
  have hbase {u : H} (hu : u ∈ W) : (β u).right = 1 :=
    (hright u).trans ((QuotientGroup.eq_one_iff u).2 (Subgroup.mem_sup_left hu))
  have hcomm : β (y * x * y⁻¹ * x⁻¹) = 1 := by
    refine (derived_one_le_iff (Profinite.isClosed_ker β)).2 (fun u hu v hv => ?_) h
    change β _ = 1
    ext <;> simp [hbase hu, hbase hv]
  refine (congrArg Prod.fst (hβ x)).symm.trans (prod_eq_one_of_periodic (y := (y : C)) (fun c => ?_)
    fun m => orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_natCard m).trans hdvd))
  symm
  simpa [hbase hx, hright y, mul_inv_eq_one] using congr(($hcomm).left (y * c))

theorem IsProjective.mem_derived (hH : IsProjective p H) (hW : IsClosed (W : Set H))
    (horder : ∀ n : ℕ, y ^ n ∈ W → n = 0) (hx : x ∈ W) (h : y * x * y⁻¹ * x⁻¹ ∈ derived W 1) :
    x ∈ derived ⊤ 1 := by
  have : TotallyDisconnectedSpace (TopologicalAbelianization H) :=
    Profinite.totallyDisconnectedSpace_quotient _ (Subgroup.isClosed_topologicalClosure _)
  refine (QuotientGroup.eq_one_iff x).1
    (Profinite.eq_one_of_forall_mem (H := TopologicalAbelianization H) fun N => ?_)
  exact (QuotientGroup.eq_one_iff _).1 (hH.apply_eq_one hW horder hx h
    (M := TopologicalAbelianization H ⧸ N.toSubgroup) (IsProP.isPGroup _ p)
    ((Profinite.quotientMap N.toSubgroup).comp (Profinite.quotientMap _)))

end Surface

end MainClauses.AnabelianReciprocity.Tower
