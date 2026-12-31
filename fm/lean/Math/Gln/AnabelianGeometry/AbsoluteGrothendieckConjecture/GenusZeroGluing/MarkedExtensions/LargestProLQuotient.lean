import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.OuterAction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
variable (l : ℕ) [Fact l.Prime]

def isOpenNormalPowIndex {A : Type} [Group A] [TopologicalSpace A] (V : Subgroup A) : Prop :=
  V.Normal ∧ IsOpen (V : Set A) ∧ ∃ a : ℕ, V.index = l ^ a

section
variable {A : Type} [Group A] [TopologicalSpace A]

theorem isOpenNormalPowIndex_inf {N N' : Subgroup A} (h : isOpenNormalPowIndex l N) (h' : isOpenNormalPowIndex l N') : isOpenNormalPowIndex l (N ⊓ N') := by
  obtain ⟨a, b, e, c⟩ := h
  obtain ⟨a', b', e', c'⟩ := h'
  refine ⟨inferInstance, b.inter b', ?_⟩
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (Fact.out : l.Prime)).1 (c ▸ Subgroup.relIndex_dvd_index_of_normal N N')
  exact ⟨i + e', by rw [← Subgroup.relIndex_mul_index (inf_le_right : N ⊓ N' ≤ N'), Subgroup.inf_relIndex_right,
    hi, c', pow_add]⟩

variable [IsTopologicalGroup A] [CompactSpace A] {B : Type} [Group B] [TopologicalSpace B] {q : A →* B}

theorem proP_of_surjective_of_kills (hc : Continuous q) (hs : Function.Surjective q)
    (hk : ∀ a : A, (∀ V : Subgroup A, isOpenNormalPowIndex l V → a ∈ V) → q a = 1) : ProP l B := by
  intro N hN _
  have : Nonempty {V : Subgroup A // isOpenNormalPowIndex l V} := ⟨⊤, inferInstance, isOpen_univ, 0, by simp⟩
  obtain ⟨V, hV⟩ := (hN.preimage hc).isClosed_compl.isCompact.elim_directed_family_closed
    (fun V : {V : Subgroup A // isOpenNormalPowIndex l V} => (V.1 : Set A))
    (fun V => Subgroup.isClosed_of_isOpen _ V.2.2.1)
    (by
      rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
      intro a ha
      apply ha.1
      show q a ∈ N
      rw [hk a fun V hV => Set.mem_iInter.1 ha.2 ⟨V, hV⟩]
      exact N.one_mem)
    (fun V V' => ⟨⟨V.1 ⊓ V'.1, isOpenNormalPowIndex_inf l V.2 V'.2⟩, fun _ h => h.1, fun _ h => h.2⟩)
  rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem] at hV
  obtain ⟨e, he⟩ := V.2.2.2
  have h1 : (N.comap q).index ∣ V.1.index := Subgroup.index_dvd_of_le fun a ha => by_contra fun h1 => hV a ⟨h1, ha⟩
  rw [Subgroup.index_comap_of_surjective _ hs, he] at h1
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (Fact.out : l.Prime)).1 h1
  exact ⟨i, hi⟩

omit [IsTopologicalGroup A] in
theorem co_fac [T2Space B] (hc : Continuous q) (hs : Function.Surjective q)
    (hk : ∀ a : A, q a = 1 → ∀ V : Subgroup A, isOpenNormalPowIndex l V → a ∈ V) {P : Type} [Group P] [Finite P] (hP : IsPGroup l P)
    (χ : A →* P) (hχ : IsLocallyConstant χ) : ∃ t : B →* P, IsLocallyConstant t ∧ ∀ a : A, t (q a) = χ a := by
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hP
  have hker : q.ker ≤ χ.ker := fun γ hγ => by
    refine hk γ hγ χ.ker ⟨inferInstance, hχ.isOpen_fiber 1, ?_⟩
    have h1 : χ.ker.index ∣ l ^ e := by
      rw [Subgroup.index_ker, ← he]
      exact Subgroup.card_subgroup_dvd_card _
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (Fact.out : l.Prime)).1 h1
    exact ⟨i, hi⟩
  let t : B →* P := q.liftOfSurjective hs ⟨χ, hker⟩
  have hq : ∀ γ, t (q γ) = χ γ := fun γ => q.liftOfRightInverse_comp_apply _ _ _ γ
  refine ⟨t, fun s => ?_, hq⟩
  rw [← (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage, ← Set.preimage_comp, (funext hq : t ∘ q = χ)]
  exact hχ s
end

variable {E : Type} [Group E] [TopologicalSpace E]

omit [Fact l.Prime] in
theorem co_mem {F : Subgroup E} {e : E} :
    e ∈ ProLResidual l F ↔ ∃ h : e ∈ F, ∀ V : Subgroup F, isOpenNormalPowIndex l V → (⟨e, h⟩ : F) ∈ V := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f.2, fun V hV => Subgroup.mem_iInf.1 hf ⟨V, hV⟩⟩
  · rintro ⟨h, hV⟩
    exact ⟨⟨e, h⟩, Subgroup.mem_iInf.2 fun V => hV V.1 V.2, rfl⟩

omit [Fact l.Prime] in
theorem co_nrm [IsTopologicalGroup E] (F : Subgroup E) [hF : F.Normal] : (ProLResidual l F).Normal := by
  refine ⟨fun e he g => ?_⟩
  obtain ⟨h, hV⟩ := (co_mem l).1 he
  refine (co_mem l).2 ⟨hF.conj_mem e h g, fun V ⟨v1, v2, a, v3⟩ => ?_⟩
  have c : Continuous (MulAut.conjNormal g : MulAut F) :=
    continuous_conjNormal_uncurry.comp (f := fun f : F => (g, f)) (continuous_const.prodMk continuous_id)
  exact hV (V.comap (MulAut.conjNormal g : MulAut F).toMonoidHom) ⟨v1.comap _, v2.preimage c, a,
    (Subgroup.index_comap_of_surjective (f := (MulAut.conjNormal g : MulAut F).toMonoidHom) V
      (MulAut.conjNormal g : MulAut F).surjective).trans v3⟩

omit [Fact l.Prime] in
theorem co_cls [IsTopologicalGroup E] {F : Subgroup E} (hF : IsClosed (F : Set E)) : IsClosed (ProLResidual l F : Set E) := by
  rw [ProLResidual, Subgroup.coe_map]
  apply hF.isClosedEmbedding_subtypeVal.isClosedMap
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun V => Subgroup.isClosed_of_isOpen (G := F) _ V.2.2.1

end AbsoluteGrothendieck.GenusZeroProLGluing
