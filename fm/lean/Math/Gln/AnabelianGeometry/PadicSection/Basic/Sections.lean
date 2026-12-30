import Gln.AnabelianGeometry.PadicSection.Basic.Order

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Curve
open SectionsAndComplements.FunctionField₂
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {S Y Z K : X.Cover} {f : X.Ω}
  {z : ValuationSubring X.Ω} {n : ℕ}

theorem inf_geometric_eq_bot_iff_exists_eqOn : S ⊓ X.geometric = ⊥ ↔
    ∀ σ : X.Galois, ∃ τ ∈ S.fixingSubgroup, ∀ a : X.Ω, IsAlgebraic X.k a → τ a = σ a := by
  refine ⟨fun h σ => exists_fixing_eqOn_constants (mem_fixingSubgroup_inf_geometric.1 ?_),
    fun h => eq_bot_iff.2 fun f hf => mem_iff_forall_fixed.2 fun σ _ => ?_⟩
  · rw [h, IntermediateField.fixingSubgroup_bot]
    trivial
  · obtain ⟨τ, hτ, e⟩ := h σ
    exact (eqOn_geometric e hf.2).symm.trans (hτ ⟨f, hf.1⟩)

theorem IsSection.le (hS : X.IsSection S) : S ≤ X.universalCover := hS.sup ▸ le_sup_left

theorem IsSection.isEtale (hS : X.IsSection S) (hY : Y ≤ S) [FiniteDimensional X.F Y] :
    X.IsEtale Y := ⟨inferInstance, hY.trans hS.le⟩

theorem IsSection.inf_eq_bot (hS : X.IsSection S) (hY : Y ≤ S) : Y ⊓ X.geometric = ⊥ :=
  eq_bot_iff.2 ((inf_le_inf_right _ hY).trans hS.inf.le)

theorem IsSection.exists_eqOn (hS : X.IsSection S) (σ : X.Galois) :
    ∃ τ ∈ S.fixingSubgroup, ∀ a : X.Ω, IsAlgebraic X.k a → τ a = σ a :=
  inf_geometric_eq_bot_iff_exists_eqOn.1 hS.inf σ

theorem IsSection.eqOn (hS : X.IsSection S) {σ τ : X.Galois} (hσ : σ ∈ S.fixingSubgroup)
    (hτ : τ ∈ S.fixingSubgroup) (h : ∀ a : X.Ω, IsAlgebraic X.k a → σ a = τ a)
    (hf : f ∈ X.universalCover) : σ f = τ f := by
  have : τ⁻¹ * σ ∈ (S ⊔ X.geometric).fixingSubgroup := mem_fixingSubgroup_sup.2
    ⟨mul_mem (inv_mem hτ) hσ, mem_fixingSubgroup_geometric.2 fun a ha => τ.symm_apply_eq.2 (h a ha)⟩
  exact τ.symm_apply_eq.1 (this ⟨f, hS.sup.ge hf⟩)

theorem IsSection.of_fixingSubgroup (hle : S ≤ X.universalCover)
    (hsurj : ∀ σ : X.Galois, ∃ τ ∈ S.fixingSubgroup, ∀ a : X.Ω, IsAlgebraic X.k a → τ a = σ a)
    (hinj : ∀ σ ∈ S.fixingSubgroup, σ ∈ X.geometric.fixingSubgroup →
      ∀ f ∈ X.universalCover, σ f = f) : X.IsSection S where
  inf := inf_geometric_eq_bot_iff_exists_eqOn.2 hsurj
  sup := le_antisymm (sup_le hle X.geometric_le_universalCover) fun f hf =>
    mem_iff_forall_fixed.2 fun σ hσ =>
      hinj σ (mem_fixingSubgroup_sup.1 hσ).1 (mem_fixingSubgroup_sup.1 hσ).2 f hf

variable (X) in
def decompositionField (z : ValuationSubring X.Ω) : X.Cover :=
  X.universalCover ⊓ .fixedField (MulAction.stabilizer X.Galois z)

theorem le_decompositionField : Z ≤ X.decompositionField z ↔
    Z ≤ X.universalCover ∧ ∀ δ : X.Galois, δ • z = z → δ ∈ Z.fixingSubgroup :=
  le_inf_iff.trans (and_congr_right' (IntermediateField.le_iff_le _ _))

theorem IsRational.isSection (hz : X.IsRational ⊥ z) : X.IsSection (X.decompositionField z) := by
  refine .of_fixingSubgroup inf_le_left (fun σ => ?_) fun σ hσ hσ' f hf => ?_
  · obtain ⟨δ, -, hδ, e⟩ := hz.exists_smul_eq (σ := σ) (by simp)
    exact ⟨δ, (le_decompositionField.1 le_rfl).2 δ hδ, e⟩
  · rw [decompositionField, inf_comm] at hσ
    obtain ⟨τ, hτ, e⟩ := exists_fixing_eqOn hσ
    rw [← e f hf]
    exact mem_universalCover_iff.1 hf z τ hz.isPlace ((inertial_iff hz.isPlace).2
      ⟨(InfiniteGalois.fixingSubgroup_fixedField
          ⟨MulAction.stabilizer X.Galois z, isClosed_stabilizer z⟩).le hτ,
        fun a => (e a (X.geometric_le_universalCover a.2)).trans (hσ' a)⟩)

theorem IsRational.le_decompositionField_iff (hz : X.IsRational ⊥ z) : Z ≤ X.decompositionField z ↔
    Z ≤ X.universalCover ∧ Z ⊓ X.geometric = ⊥ ∧ X.IsRational Z z := by
  refine ⟨fun h => ?_, fun ⟨hZ, hc, h⟩ => le_decompositionField.2
    ⟨hZ, fun δ => ((isRational_iff_stabilizer hZ).1 h).2 δ (by simp [hc])⟩⟩
  obtain ⟨hZ, hδ⟩ := le_decompositionField.1 h
  have hc := hz.isSection.inf_eq_bot h
  exact ⟨hZ, hc, (isRational_iff_stabilizer hZ).2 ⟨hc.symm ▸ hz, fun δ _ => hδ δ⟩⟩

theorem exists_norm (hS : S ⊓ X.geometric = ⊥) (hK : K ≤ X.geometric) [FiniteDimensional X.F K] :
    ∃ T : Finset X.Galois, T.card = Module.finrank X.F K ∧ (∀ τ ∈ T, τ ∈ S.fixingSubgroup) ∧
      (∀ σ : X.Galois, ∃! τ, τ ∈ T ∧ τ⁻¹ * σ ∈ K.fixingSubgroup) ∧
      ∀ f ∈ S ⊔ K, ∏ τ ∈ T, τ f ∈ S := by
  have hcard : Module.finrank X.F K = Nat.card (X.Galois ⧸ K.fixingSubgroup) :=
    IntermediateField.finrank_eq_fixingSubgroup_index ..
  have := Nat.finite_of_card_ne_zero (hcard ▸ Module.finrank_pos.ne')
  have := Fintype.ofFinite (X.Galois ⧸ K.fixingSubgroup)
  have (q : X.Galois ⧸ K.fixingSubgroup) : ∃ τ ∈ S.fixingSubgroup, QuotientGroup.mk τ = q := by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨τ, hτ, e⟩ := inf_geometric_eq_bot_iff_exists_eqOn.1 hS σ
    exact ⟨τ, hτ, QuotientGroup.eq.2 fun f => τ.symm_apply_eq.2 (eqOn_geometric e (hK f.2)).symm⟩
  choose t ht hq using this
  refine ⟨Finset.univ.map ⟨t, Function.LeftInverse.injective hq⟩, by simp [hcard],
    Finset.forall_mem_map.2 fun q _ => ht q,
    fun σ => ⟨t σ, ⟨by simp, QuotientGroup.eq.1 (hq _)⟩, fun τ ⟨hτ, h⟩ => ?_⟩,
    fun f hf => mem_iff_forall_fixed.2 fun σ hσ => ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hτ
    exact congrArg t ((hq q).symm.trans (QuotientGroup.eq.2 h))
  · rw [Finset.prod_map, map_prod]
    refine Fintype.prod_equiv (MulAction.toPerm σ) _ _ fun q => ?_
    have : (t (σ • q))⁻¹ * (σ * t q) ∈ (S ⊔ K).fixingSubgroup := mem_fixingSubgroup_sup.2
      ⟨mul_mem (inv_mem (ht _)) (mul_mem hσ (ht q)),
        QuotientGroup.eq.1 ((hq _).trans (congrArg (σ • ·) (hq q).symm))⟩
    exact (t (σ • q)).symm_apply_eq.1 (this ⟨f, hf⟩)

theorem IsSection.killsChernClass_of_coprime (hS : X.IsSection S) (hK : K ≤ X.geometric)
    [FiniteDimensional X.F K] (hn : (Module.finrank X.F K).Coprime n) (hf : f ∈ S ⊔ K)
    (h : X.HasDivisorMod n f (X.fibre ⊥ z)) : X.KillsChernClass n S z := by
  obtain ⟨T, hT, -, -, hnorm⟩ := exists_norm hS.inf hK
  obtain ⟨e, c, he⟩ := Nat.isCoprime_iff_coprime.2 hn
  refine ⟨(∏ τ ∈ T, τ f) ^ e, zpow_mem (hnorm f hf) e, fun w hw => ?_⟩
  choose m hm hone hzero using fun τ => h.smul τ w hw
  have hfibre (τ : X.Galois) : τ⁻¹ • w ∈ X.fibre ⊥ z ↔ w ∈ X.fibre ⊥ z := by
    rw [mem_fibre_comm, fibre_eq_of_mem (smul_mem_fibre (by simp) w), mem_fibre_comm]
  refine ⟨_, (hasOrder_prod hw fun τ _ => hm τ).zpow e, fun hwz => ?_,
    fun hwz => (Finset.dvd_sum fun τ _ => hzero τ (mt (hfibre τ).1 hwz)).mul_left e⟩
  obtain ⟨d, hd⟩ := Finset.dvd_sum (s := T) fun τ _ => hone τ ((hfibre τ).2 hwz)
  rw [Finset.sum_sub_distrib, Finset.sum_const, hT, nsmul_eq_mul] at hd
  exact ⟨e * d - c, by linear_combination e * hd + he⟩

end MainClauses.AnabelianReciprocity.PadicSection.Curve
