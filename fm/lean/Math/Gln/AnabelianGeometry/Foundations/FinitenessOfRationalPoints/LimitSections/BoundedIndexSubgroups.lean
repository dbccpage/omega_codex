import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.RebasedAction

namespace PadicSections
namespace B

section Top
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]

def BoundedIndexOpenNormal (m : ℕ) : Set (Subgroup F) :=
  {U | U.Normal ∧ IsOpen (U : Set F) ∧ U.index ≤ m}

theorem boundedIndexOpenNormal_code (m : ℕ) (U : Subgroup F) (hU : U ∈ BoundedIndexOpenNormal (F := F) m) :
    ∃ ρ : F →* Equiv.Perm (Fin m), ∃ pt : Fin m,
      (∀ u ∈ U, ρ u = 1) ∧ ∀ f, f ∈ U ↔ ρ f pt = pt := by
  classical
  obtain ⟨hn, ho, hi⟩ := hU
  have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U ho
  let e : (F ⧸ U) ↪ Fin m := (Finite.equivFin (F ⧸ U)).toEmbedding.trans (Fin.castLEEmb hi)
  refine ⟨(Equiv.Perm.viaEmbeddingHom e).comp (MulAction.toPermHom F (F ⧸ U)),
    e ((1 : F) : F ⧸ U), ?_, ?_⟩
  · intro u hu
    have h1 : MulAction.toPermHom F (F ⧸ U) u = 1 := by
      ext q
      induction q using QuotientGroup.induction_on with
      | H y =>
        show u • (y : F ⧸ U) = y
        rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
        have := hn.conj_mem u⁻¹ (U.inv_mem hu) y⁻¹
        simpa [mul_assoc] using this
    rw [MonoidHom.comp_apply, h1, map_one]
  · intro f
    rw [MonoidHom.comp_apply, Equiv.Perm.viaEmbeddingHom_apply, MulAction.toPermHom_apply,
      Equiv.Perm.viaEmbedding_apply, MulAction.toPerm_apply, MulAction.Quotient.smul_mk,
      e.injective.eq_iff, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]

theorem boundedIndexOpenNormal_finite {ι : Type} [Finite ι] (x : ι → F)
    (hd : Dense ((Subgroup.closure (Set.range x) : Subgroup F) : Set F)) (m : ℕ) :
    (BoundedIndexOpenNormal (F := F) m).Finite := by
  classical
  let cd : BoundedIndexOpenNormal (F := F) m → (ι → Equiv.Perm (Fin m)) × Fin m := fun U =>
    ((fun i => (boundedIndexOpenNormal_code m U.1 U.2).choose (x i)),
      (boundedIndexOpenNormal_code m U.1 U.2).choose_spec.choose)
  have inj : Function.Injective cd := by
    rintro ⟨U₁, h₁⟩ ⟨U₂, h₂⟩ hcd
    obtain ⟨hk₁, hm₁⟩ := (boundedIndexOpenNormal_code m U₁ h₁).choose_spec.choose_spec
    obtain ⟨hk₂, hm₂⟩ := (boundedIndexOpenNormal_code m U₂ h₂).choose_spec.choose_spec
    set ρ₁ := (boundedIndexOpenNormal_code m U₁ h₁).choose
    set ρ₂ := (boundedIndexOpenNormal_code m U₂ h₂).choose
    simp only [cd, Prod.mk.injEq] at hcd
    obtain ⟨hx, hpt⟩ := hcd
    have heq : Set.EqOn ρ₁ ρ₂ (Subgroup.closure (Set.range x)) := by
      apply MonoidHom.eqOn_closure
      rintro _ ⟨i, rfl⟩
      exact congrFun hx i
    have hall : ∀ f, ρ₁ f = ρ₂ f := by
      intro f
      have ho : IsOpen {y : F | f⁻¹ * y ∈ (U₁ ⊓ U₂ : Subgroup F)} :=
        (h₁.2.1.inter h₂.2.1).preimage (continuous_const.mul continuous_id)
      obtain ⟨y, hy1, hy2⟩ := hd.inter_open_nonempty _ ho ⟨f, by simp⟩
      have hy1' : f⁻¹ * y ∈ U₁ ∧ f⁻¹ * y ∈ U₂ := Subgroup.mem_inf.mp hy1
      have e1 : ρ₁ y = ρ₁ f := by
        rw [show y = f * (f⁻¹ * y) by group, map_mul, hk₁ _ hy1'.1, mul_one]
      have e2 : ρ₂ y = ρ₂ f := by
        rw [show y = f * (f⁻¹ * y) by group, map_mul, hk₂ _ hy1'.2, mul_one]
      rw [← e1, ← e2]; exact heq hy2
    have : U₁ = U₂ := by
      ext f
      rw [hm₁, hm₂, hall f, hpt]
    subst this; rfl
  exact Set.finite_coe_iff.mp (Finite.of_injective cd inj)

def BoundedIndexOpenNormalInf (m : ℕ) : Subgroup F := ⨅ (U : Subgroup F) (_ : U ∈ BoundedIndexOpenNormal (F := F) m), U

theorem mem_boundedIndexOpenNormalInf (m : ℕ) (f : F) :
    f ∈ BoundedIndexOpenNormalInf (F := F) m ↔ ∀ U ∈ BoundedIndexOpenNormal (F := F) m, f ∈ U := by
  simp only [BoundedIndexOpenNormalInf, Subgroup.mem_iInf]

theorem boundedIndexOpenNormalInf_normal (m : ℕ) : (BoundedIndexOpenNormalInf (F := F) m).Normal :=
  ⟨fun n hn g => (mem_boundedIndexOpenNormalInf m _).mpr fun U hU => hU.1.conj_mem n ((mem_boundedIndexOpenNormalInf m n).mp hn U hU) g⟩

theorem boundedIndexOpenNormalInf_anti : Antitone (BoundedIndexOpenNormalInf (F := F)) := by
  intro m m' hmm f hf
  rw [mem_boundedIndexOpenNormalInf] at hf ⊢
  exact fun U hU => hf U ⟨hU.1, hU.2.1, hU.2.2.trans hmm⟩

theorem boundedIndexOpenNormalInf_open {ι : Type} [Finite ι] (x : ι → F)
    (hd : Dense ((Subgroup.closure (Set.range x) : Subgroup F) : Set F)) (m : ℕ) :
    IsOpen (BoundedIndexOpenNormalInf (F := F) m : Set F) := by
  have e : (BoundedIndexOpenNormalInf (F := F) m : Set F) = ⋂ U ∈ BoundedIndexOpenNormal (F := F) m, (U : Set F) := by
    ext f; simp only [SetLike.mem_coe, mem_boundedIndexOpenNormalInf, Set.mem_iInter]
  rw [e]
  exact (boundedIndexOpenNormal_finite x hd m).isOpen_biInter fun U hU => hU.2.1

theorem boundedIndexOpenNormalInf_stable (m : ℕ) (φ : MulAut F) (hφ : Continuous φ) :
    ∀ f ∈ BoundedIndexOpenNormalInf (F := F) m, φ f ∈ BoundedIndexOpenNormalInf (F := F) m := by
  intro f hf
  rw [mem_boundedIndexOpenNormalInf] at hf ⊢
  intro U hU
  have hc : U.comap φ.toMonoidHom ∈ BoundedIndexOpenNormal (F := F) m := by
    refine ⟨hU.1.comap _, hU.2.1.preimage hφ, ?_⟩
    rw [Subgroup.index_comap_of_surjective _ φ.surjective]
    exact hU.2.2
  exact hf _ hc

theorem boundedIndexOpenNormalInf_basis [TotallyDisconnectedSpace F] :
    ∀ N ∈ nhds (1 : F), ∃ m, (BoundedIndexOpenNormalInf (F := F) m : Set F) ⊆ N := by
  intro N hN
  obtain ⟨t, htN, hto, ht1⟩ := mem_nhds_iff.mp hN
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hto ht1
  refine ⟨(H : Subgroup F).index, fun f hf => htN (hH ?_)⟩
  exact (mem_boundedIndexOpenNormalInf _ f).mp hf _ ⟨H.isNormal', H.isOpen', le_rfl⟩

theorem boundedIndexOpenNormalInf_bot [TotallyDisconnectedSpace F] [T2Space F] :
    (⨅ m, BoundedIndexOpenNormalInf (F := F) m) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Subgroup.mem_bot]
  by_contra hne
  obtain ⟨m, hm⟩ := boundedIndexOpenNormalInf_basis (F := F) {f}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm hne))
  exact hm (Subgroup.mem_iInf.mp hf m) rfl

end Top
end B
end PadicSections
