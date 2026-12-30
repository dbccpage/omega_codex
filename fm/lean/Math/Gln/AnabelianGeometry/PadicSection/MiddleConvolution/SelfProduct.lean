import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Embeddings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime]

structure Square (X : Curve p) where
  F : Type
  Ω : Type
  [fieldF : Field F]
  [fieldΩ : Field Ω]
  [algebra : Algebra F Ω]
  [isAlgClosure : IsAlgClosure F Ω]
  left : X.Ω →+* Ω
  right : X.Ω →+* Ω
  agree : ∀ a, IsAlgebraic X.k a → left a = right a
  independent : ∀ a b, left a = right b → IsAlgebraic X.k a
  range : (algebraMap F Ω).fieldRange =
    Subfield.closure (left '' (⊥ : X.Cover) ∪ right '' (⊥ : X.Cover))

namespace Square
attribute [instance] fieldF fieldΩ algebra isAlgClosure
variable {X : Curve p} (S : Square X)

instance charZeroΩ : CharZero S.Ω := (S.left.charZero_iff S.left.injective).1 inferInstance
instance charZeroF : CharZero S.F := (algebraMap S.F S.Ω).charZero
instance isAlgClosedΩ : IsAlgClosed S.Ω := IsAlgClosure.isAlgClosed S.F

abbrev Galois := S.Ω ≃ₐ[S.F] S.Ω

@[reducible] def swap : Square X where
  F := S.F
  Ω := S.Ω
  left := S.right
  right := S.left
  agree a h := (S.agree a h).symm
  independent a b h := by
    have hb := S.independent b a h.symm
    rwa [S.right.injective (h.trans (S.agree b hb))]
  range := by rw [S.range, Set.union_comm]

theorem exists_fst : ∃ f : S.Galois →* X.Galois, Continuous f ∧
    ∀ g a, S.left (f g a) = g (S.left a) := by
  obtain ⟨φ, hφ⟩ := Embeddings.exists_factor (algebraMap S.F S.Ω) (S.left.comp (algebraMap X.F X.Ω))
    fun c => S.range ▸ Subfield.subset_closure (.inl ⟨_, IntermediateField.algebraMap_mem _ c, rfl⟩)
  algebraize [φ, S.left, S.left.comp (algebraMap X.F X.Ω)]
  have : IsScalarTower X.F S.F S.Ω := .of_algebraMap_eq' hφ.symm
  let f := IntermediateField.restrictRestrictAlgEquivMapHom X.F X.Ω S.F S.Ω
  have hf (g : S.Galois) (a : X.Ω) : S.left (f g a) = g (S.left a) :=
    AlgEquiv.restrictNormal_commutes (g.restrictScalars X.F) X.Ω a
  refine ⟨f, continuous_of_isOpen_stabilizer f fun a => ?_, hf⟩
  convert stabilizer_isOpen_of_isIntegral (K := S.F) (S.left a) using 1
  ext g
  exact S.left.injective.eq_iff.symm.trans (hf g a).congr_left

def fst : S.Galois →* X.Galois := S.exists_fst.choose

def snd : S.Galois →* X.Galois := S.swap.fst

theorem continuous_fst : Continuous S.fst := S.exists_fst.choose_spec.1
theorem continuous_snd : Continuous S.snd := S.swap.continuous_fst

theorem left_fst (g : S.Galois) (a : X.Ω) : S.left (S.fst g a) = g (S.left a) :=
  S.exists_fst.choose_spec.2 g a

theorem right_snd (g : S.Galois) (a : X.Ω) : S.right (S.snd g a) = g (S.right a) := S.swap.left_fst g a

theorem snd_apply_eq (g : S.Galois) {a : X.Ω} (ha : IsAlgebraic X.k a) : S.snd g a = S.fst g a := by
  apply S.right.injective
  rw [right_snd, ← S.agree a ha, ← left_fst, S.agree _ ((isAlgebraic_apply_iff _).2 ha)]

theorem snd_mem_geometric {g : S.Galois} (h : S.fst g = 1) :
    S.snd g ∈ X.geometric.fixingSubgroup :=
  mem_fixingSubgroup_geometric.2 fun a ha => by rw [S.snd_apply_eq g ha, h]; rfl

theorem exists_ringEquiv (δ γ : X.Ω ≃ₐ[X.k] X.Ω) (h : ∀ a, IsAlgebraic X.k a → γ a = δ a) :
    ∃ g : S.Ω ≃+* S.Ω, (∀ a, g (S.left a) = S.left (δ a)) ∧ ∀ a, g (S.right a) = S.right (γ a) := by
  obtain ⟨μ, hμ, hμ'⟩ := Embeddings.exists_injective X S.left S.right S.agree S.independent
  obtain ⟨ν, hν, hν'⟩ := Embeddings.exists_injective X (S.left.comp δ) (S.right.comp γ)
    (fun a ha => (S.agree _ (ha.algHom δ.toAlgHom)).trans (congrArg S.right (h a ha).symm))
    fun a b e => (isAlgebraic_algHom_iff δ.toAlgHom δ.injective).1 (S.independent _ _ e)
  have hle {T : Set S.Ω} (hl : ∀ a, S.left a ∈ T) (hr : ∀ a, S.right a ∈ T) :
      (algebraMap S.F S.Ω).fieldRange ≤ Subfield.closure T :=
    S.range ▸ Subfield.closure_mono (Set.union_subset (Set.image_subset_iff.2 fun a _ => hl a)
      (Set.image_subset_iff.2 fun a _ => hr a))
  obtain ⟨g, hg⟩ := Embeddings.exists_conj hμ hν
    (hle (fun a => ⟨a ⊗ₜ 1, by simp [hμ']⟩) fun a => ⟨1 ⊗ₜ a, by simp [hμ']⟩)
    (hle (fun a => ⟨δ.symm a ⊗ₜ 1, by simp [hν']⟩) fun a => ⟨1 ⊗ₜ γ.symm a, by simp [hν']⟩)
  exact ⟨g, fun a => by simpa [hμ', hν'] using hg (a ⊗ₜ 1), fun a => by simpa [hμ', hν'] using hg (1 ⊗ₜ a)⟩

theorem exists_fst_snd (δ γ : X.Galois) (h : ∀ a, IsAlgebraic X.k a → γ a = δ a) :
    ∃ g, S.fst g = δ ∧ S.snd g = γ := by
  obtain ⟨g, hl, hr⟩ := S.exists_ringEquiv (δ.restrictScalars X.k) (γ.restrictScalars X.k) h
  have hg : (algebraMap S.F S.Ω).fieldRange ≤ g.toRingHom.eqLocusField (.id _) := by
    rw [S.range, Subfield.closure_le]
    rintro _ (⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨_, ⟨a, rfl⟩, rfl⟩)
    · exact (hl _).trans (congrArg S.left (δ.commutes a))
    · exact (hr _).trans (congrArg S.right (γ.commutes a))
  exact ⟨.ofRingEquiv (f := g) fun c => hg ⟨c, rfl⟩,
    AlgEquiv.ext fun a => S.left.injective ((S.left_fst _ a).trans (hl a)),
    AlgEquiv.ext fun a => S.right.injective ((S.right_snd _ a).trans (hr a))⟩

variable (X) in
theorem nonempty : Nonempty (Square X) := by
  obtain ⟨E, _, _, i, comm, ⟨t, ht⟩, top⟩ := ConstantExtensionPlaces.ex X.k X.F X.Ω X.isCurve
  let T := AlgebraicClosure E
  let l := algebraMap X.Ω T
  obtain ⟨r, hr, agree⟩ := Embeddings.exists_extension X l ((algebraMap E T).comp i)
    fun c => congrArg (algebraMap E T) (comm c).symm
  let F := Subfield.closure (l '' (⊥ : X.Cover) ∪ r '' (⊥ : X.Cover))
  have hF : (algebraMap F T).fieldRange = F := F.fieldRange_subtype
  have hE : (IntermediateField.adjoin X.Ω (Set.range i)).toSubfield ≤
      (algebraicClosure F T).toSubfield.comap (algebraMap E T) := by
    refine Subfield.closure_le.2 ?_
    rintro _ (⟨a, rfl⟩ | ⟨f, rfl⟩)
    · exact mem_algebraicClosure_iff.2 (Embeddings.isAlgebraic_map (K := X.F) l (fun c => hF.ge
        (Subfield.subset_closure (.inl ⟨_, IntermediateField.algebraMap_mem _ c, rfl⟩))) a)
    · exact (algebraicClosure F T).algebraMap_mem
        ⟨_, Subfield.subset_closure (.inr ⟨_, IntermediateField.algebraMap_mem _ f, hr f⟩)⟩
  have : Algebra.IsAlgebraic (algebraicClosure F T) T :=
    ⟨Embeddings.isAlgebraic_map (K := E) (.id T) fun c => ⟨⟨_, hE (top.ge (trivial : c ∈ ⊤))⟩, rfl⟩⟩
  have : IsAlgClosure F T := ⟨inferInstance, .trans F (algebraicClosure F T) T⟩
  refine ⟨{ F, Ω := T, left := l, right := r, agree, range := hF, independent a b h := ?_ }⟩
  suffices hb : IsAlgebraic X.k b by rwa [l.injective (h.trans (agree b hb).symm)]
  by_contra hb
  have := X.isCurve.isAlgebraic_adjoin hb
  have hle : X.k⟮b⟯.toSubfield ≤ l.fieldRange.comap r := by
    refine Subfield.closure_le.2 ?_
    rintro _ (⟨c, rfl⟩ | rfl)
    exacts [⟨_, agree _ (isAlgebraic_algebraMap c)⟩, ⟨a, h⟩]
  have := Embeddings.isAlgebraic_map (K := X.k⟮b⟯) (L := X.Ω) r (fun c => hle c.2) (algebraMap X.F X.Ω t)
  exact ht ((isAlgebraic_algebraMap_iff (algebraMap E T).injective).1 (by rwa [hr] at this))

end Square

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
