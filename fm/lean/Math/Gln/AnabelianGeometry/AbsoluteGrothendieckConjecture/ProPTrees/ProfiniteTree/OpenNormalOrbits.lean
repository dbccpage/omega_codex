import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.WeightedFixedPoints

namespace AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] (X : Type) [MulAction F X]

def tr_rel (W : Subgroup F) : Setoid X where
  r x y := ∃ w ∈ W, w • y = x
  iseqv := ⟨fun x => ⟨1, W.one_mem, one_smul _ _⟩,
    fun ⟨w, hw, h⟩ => ⟨w⁻¹, W.inv_mem hw, by rw [← h, inv_smul_smul]⟩,
    fun ⟨w, hw, h⟩ ⟨w', hw', h'⟩ => ⟨w * w', W.mul_mem hw hw', by rw [mul_smul, h', h]⟩⟩

abbrev tr_Q (W : Subgroup F) : Type := Quotient (tr_rel X W)

variable {X}

def tr_q (W : Subgroup F) (x : X) : tr_Q X W := Quotient.mk _ x

theorem tr_q_eq (W : Subgroup F) (x y : X) : tr_q W x = tr_q W y ↔ ∃ w ∈ W, w • y = x :=
  Quotient.eq

theorem tr_q_surj (W : Subgroup F) : Function.Surjective (tr_q (X := X) W) :=
  Quotient.mk_surjective

instance tr_Q_act (W : Subgroup F) [hW : W.Normal] : MulAction F (tr_Q X W) where
  smul g := Quotient.map (fun x => g • x) (fun x y ⟨w, hw, h⟩ =>
    ⟨g * w * g⁻¹, hW.conj_mem w hw g, by rw [← h, mul_smul, mul_smul, inv_smul_smul]⟩)
  one_smul q := by
    induction q using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (one_smul F _)
  mul_smul g h q := by
    induction q using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (mul_smul g h _)

theorem tr_q_smul (W : Subgroup F) [W.Normal] (g : F) (x : X) : g • tr_q W x = tr_q W (g • x) := rfl
end

section top
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  {X : Type} [TopologicalSpace X] [T2Space X] [MulAction F X] [ContinuousSMul F X]

theorem tr_Q_finite [Finite (orbitRel.Quotient F X)] (W : Subgroup F) [hW : W.Normal]
    (hWo : IsOpen (W : Set F)) : Finite (tr_Q X W) := by
  have : Finite (F ⧸ W) := Subgroup.quotient_finite_of_isOpen W hWo
  refine Finite.of_surjective
    (fun z : orbitRel.Quotient F X × (F ⧸ W) => tr_q W (z.2.out • z.1.out)) ?_
  intro q
  obtain ⟨x, rfl⟩ := tr_q_surj W q
  obtain ⟨g, hg⟩ := exists_smul_eq_orbitClass_out F x
  obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul W g⁻¹
  refine ⟨(vertexOrbitClass F x, (QuotientGroup.mk g⁻¹ : F ⧸ W)), ?_⟩
  show tr_q W ((QuotientGroup.mk g⁻¹ : F ⧸ W).out • (vertexOrbitClass F x).out) = tr_q W x
  rw [hw, tr_q_eq]
  refine ⟨g⁻¹ * (w : F) * g, ?_, ?_⟩
  · have := hW.conj_mem _ w.2 g⁻¹
    simpa using this
  · rw [← hg]
    simp only [mul_smul]

theorem tr_q_lc [CompactSpace X] [Finite (orbitRel.Quotient F X)] (W : Subgroup F) [W.Normal]
    (hWo : IsOpen (W : Set F)) : IsLocallyConstant (tr_q (X := X) W) := by
  have := tr_Q_finite (X := X) W hWo
  have hcl : ∀ q : tr_Q X W, IsClosed (tr_q W ⁻¹' {q}) := by
    intro q
    obtain ⟨x, rfl⟩ := tr_q_surj W q
    have e : tr_q W ⁻¹' {tr_q W x} = (fun w : F => w • x) '' (W : Set F) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, tr_q_eq, Set.mem_image, SetLike.mem_coe]
    rw [e]
    exact ((Subgroup.isClosed_of_isOpen W hWo).isCompact.image
      (continuous_id.smul continuous_const)).isClosed
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro q
  have e : tr_q W ⁻¹' {q} = (⋃ q' : {q' : tr_Q X W // q' ≠ q}, tr_q W ⁻¹' {q'.1})ᶜ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · rintro h ⟨q', hq'⟩
      exact q'.2 (hq'.symm.trans h)
    · intro h
      by_contra hne
      exact h ⟨⟨_, hne⟩, rfl⟩
  rw [e]
  exact (isClosed_iUnion_of_finite fun q' : {q' : tr_Q X W // q' ≠ q} => hcl q'.1).isOpen_compl
end top
end
end AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
