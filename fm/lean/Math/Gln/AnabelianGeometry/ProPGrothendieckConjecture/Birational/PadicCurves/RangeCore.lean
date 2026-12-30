import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RankOneValuationStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.AlgebraicCurves.ConjugateEmbedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part05

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField Polynomial
theorem exists_algebraMap_eq_of_isAlgebraic {k T : Type} [Field k] [IsAlgClosed k] [Field T] [Algebra k T] {x : T} (h : IsAlgebraic k x) : ∃ c, algebraMap k T c = x :=
  minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))
theorem isAlgebraic_adjoin_of_not_algebraicIndependent {k A : Type} [Field k] [Field A] [Algebra k A] (h : ∀ u v : A, ¬ AlgebraicIndependent ℤ ![u, v]) {x : A} (t : Transcendental ℤ x) : Algebra.IsAlgebraic k⟮x⟯ A := ⟨fun v => by
  have a : AlgebraicIndependent ℤ fun _ : Unit => x := algebraicIndependent_unique_type_iff.2 t
  have b : IsAlgebraic (Algebra.adjoin ℤ (Set.range fun _ : Unit => x)) v := not_not.1 fun n => h v x (by
    convert ((a.option_iff_transcendental v).2 n).comp ![none, some ()] (by decide) using 1
    ext j; fin_cases j <;> rfl)
  exact b.tower_top_of_subalgebra_le (B := k⟮x⟯.toSubalgebra.restrictScalars ℤ) (Algebra.adjoin_le (by rintro _ ⟨_, rfl⟩; exact mem_adjoin_simple_self k x))⟩
theorem exists_ringEquiv_glue_compositum {k T T' A : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field T] [Algebra k T] [Field T'] [Algebra k T'] [Field A] (i : A →+* T) (j : A →+* T')
    (h1 : ∀ z, IsAlgebraic ℤ z → z ∈ i.range) (h2 : ∀ u v : A, ¬ AlgebraicIndependent ℤ ![u, v]) (h3 : ∀ z c, algebraMap k T' c = j z → IsAlgebraic ℤ z)
    (g : Subfield.closure (Set.range (algebraMap k T) ∪ Set.range i) = ⊤) (g' : Subfield.closure (Set.range (algebraMap k T') ∪ Set.range j) = ⊤)
    (h : ∀ z c, algebraMap k T c = i z → algebraMap k T' c = j z) : ∃ τ : T ≃+* T', (∀ z, τ (i z) = j z) ∧ ∀ c, τ (algebraMap k T c) = algebraMap k T' c := by
  suffices s : ∃ τ : T →+* T', (∀ z, τ (i z) = j z) ∧ ∀ c, τ (algebraMap k T c) = algebraMap k T' c by
    obtain ⟨τ, a, b⟩ := s
    refine ⟨.ofBijective τ ⟨τ.injective, fun y => (Subfield.closure_le (t := τ.fieldRange)).2 ?_ (g'.ge (Subfield.mem_top y))⟩, a, b⟩
    rintro _ (⟨c, rfl⟩ | ⟨z, rfl⟩)
    exacts [⟨_, b c⟩, ⟨_, a z⟩]
  by_cases n : ∀ x : A, IsAlgebraic ℤ x
  · let e := RingEquiv.ofBijective (algebraMap k T) ⟨(algebraMap k T).injective, fun y => (Subfield.closure_le (t := (algebraMap k T).fieldRange)).2 (by
      rintro _ (⟨c, rfl⟩ | ⟨z, rfl⟩)
      exacts [⟨c, rfl⟩, exists_algebraMap_eq_of_isAlgebraic (((isAlgebraic_int_map_iff i z).2 (n z)).extendScalars (algebraMap ℤ k).injective_int)]) (g.ge (Subfield.mem_top y))⟩
    exact ⟨(algebraMap k T').comp e.symm.toRingHom, fun z => h z _ (e.apply_symm_apply _), fun c => congrArg _ (e.symm_apply_apply c)⟩
  obtain ⟨x, t⟩ := not_forall.1 n
  let k0 := i.fieldRange.comap (algebraMap k T)
  let r := RingEquiv.ofBijective _ i.rangeRestrictField_bijective
  let : Algebra k0 A := (r.symm.toRingHom.comp ((algebraMap k T).restrict k0 i.fieldRange fun _ m => m)).toAlgebra
  have e : ∀ c : k0, i (algebraMap k0 A c) = algebraMap k T c := fun c => congrArg Subtype.val (r.apply_symm_apply _)
  have : Algebra.IsAlgebraic ℤ k0 := ⟨fun c => (isAlgebraic_int_map_iff (algebraMap k0 A) c).1 (h3 _ _ (h _ _ (e c).symm))⟩
  have : IsAlgClosed k0 := .of_exists_root _ fun q m r => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero k q (degree_pos_of_irreducible r).ne'
    refine ⟨⟨y, h1 _ ((isAlgebraic_int_map_iff (algebraMap k T) y).2 (IsAlgebraic.restrictScalars ℤ (S := k0) ⟨q, m.ne_zero, hy⟩))⟩, (algebraMap k0 k).injective ?_⟩
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, map_zero]
    exact hy
  have a := isAlgebraic_adjoin_of_not_algebraicIndependent (k := k0) h2 t
  obtain ⟨τ, s, -⟩ := constantExtension_map k0 k k0.subtype A T' j (constantExtensionLinearDisjoint_holds₂ k0 k _ A T' j x (fun c => (h _ _ (e c).symm).symm) (toSubfield_injective g') a fun o => (exists_algebraMap_eq_of_isAlgebraic o).elim fun c q => t (h3 x c q))
    k0.subtype A T i (constantExtensionLinearDisjoint_holds₂ k0 k _ A T i x e (toSubfield_injective g) a fun o => (exists_algebraMap_eq_of_isAlgebraic o).elim fun c q => t (h3 x c (h x c q))) rfl (.id A) (.refl _) (.refl _) (fun _ => rfl) fun _ => rfl
  exact ⟨τ, s⟩
theorem gluingOnCompositum_holds : GluingOnCompositum := by
  intro T T' A A' _ _ _ _ _ k k' _ i i' θ σ h1 _ h2 _ h3 g g' h
  let : Algebra k T' := (k'.subtype.comp σ.toRingHom).toAlgebra
  refine exists_ringEquiv_glue_compositum (k := k) i (i'.comp θ.toRingHom) h1 h2 (fun z c q => (isAlgebraic_int_map_iff θ.toRingHom z).1 (h3 _ (by
    rw [show i' (θ.toRingHom z) = σ c from q.symm]; exact Subtype.mem _))) (top_unique (g.ge.trans (Subfield.closure_mono ?_))) (top_unique (g'.ge.trans (Subfield.closure_mono ?_))) fun z c q => (h z c q.symm).symm
  · rintro y (m | m)
    exacts [.inr m, .inl ⟨⟨y, m⟩, rfl⟩]
  · rintro y (⟨z, rfl⟩ | m)
    exacts [.inr ⟨θ.symm z, congrArg i' (θ.apply_symm_apply z)⟩, .inl ⟨σ.symm ⟨y, m⟩, congrArg Subtype.val (σ.apply_symm_apply _)⟩]
end ProPGrothendieck.Birational₂
