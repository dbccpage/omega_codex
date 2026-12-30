import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.HodgeTateExistence
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Relations
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Specialization

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open Submodule

namespace Cover
variable {p : ℕ} [Fact p.Prime] {k C F E F' E' : Type} {P : ProfiniteGrp.{0}} [NormedField k] [IsAlgClosed k] [CharZero k]
  [NontriviallyNormedField C] [NormedAlgebra k C] [NormedAlgebra ℚ_[p] C] [Field F] [Algebra k F] [IsFunctionField k F]
  [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [MulSemiringAction P E] [Field F'] [Algebra k F']
  [IsFunctionField k F'] [Field E'] [Algebra k E'] [Algebra F' E'] [IsScalarTower k F' E'] [MulSemiringAction P E']
  {X : Cover p k F E P} {Y : Cover p k F' E' P}
  (lifts : ∀ (s : Finset E) (s' : Finset E'), ∃ t : Finset k, ∀ σ : k ≃+* k, (∀ c ∈ t, σ c = c) →
    ∃ α : P ≃ₜ* P, Lifts σ α s ∧ Lifts σ α s')
include lifts

theorem Theory.hasRatio_zero {B B' : Type} [NormedCommRing B] [NormedAlgebra C B] [Algebra k B] [MulSemiringAction P B]
    [NormedCommRing B'] [NormedAlgebra C B'] [Algebra k B'] [MulSemiringAction P B'] [SMulCommClass P C B']
    (T : X.Theory C B) (T' : Y.Theory C B') (M : OpenNormalSubgroup P) (β : P → C)
    (h : HasRatio T.α₀ M.toSubgroup β (0 : B)) : HasRatio T'.α₀ M.toSubgroup β (0 : B') := by
  obtain ⟨b, hb, e⟩ := T.kernel_le h
  refine .congr ?_ e
  clear e
  induction hb using span_induction with
  | mem b hb =>
    obtain ⟨hb, s, hs⟩ := hb
    exact T'.le_kernel hb fun s' => (lifts s s').imp fun _ h σ hσ => (h σ hσ).imp fun α h => ⟨h.2, hs σ α h.1⟩
  | zero => exact .zero
  | add _ _ _ _ a b => simpa using a.add b
  | smul c _ _ a => simpa using a.smul c

variable (X Y) in
include Y in
theorem exists_algHom [CompleteSpace C] [IsUltrametricDist C] [IsGalois F E] [IsGalois F' E'] [SMulCommClass P k E']
    (field : IsTateField p (algebraMap k C)) {N : OpenNormalSubgroup P}
    (hN : IntermediateField.adjoin k (polar k (algebraMap F (X.level N) X.t) : Set (X.level N)) = ⊤) :
    ∃ θ : X.level N →ₐ[k] E', ∀ (γ : P) (x y : X.level N), γ • x.1 = y.1 → γ • θ x = θ y := by
  have := IsUltrametricDist.of_normedAlgebra' (K := k) C
  obtain ⟨B, _, _, _, _, _, _, _, _, _, _, ⟨T⟩⟩ := X.exists_theory field
  obtain ⟨B', _, _, _, _, _, _, _, _, _, _, ⟨T'⟩⟩ := Y.exists_theory field
  obtain ⟨s, hs⟩ : (polar k (algebraMap F (X.level N) X.t)).FG := by
    rw [polar_eq_sections]
    exact Module.Finite.iff_fg.1 inferInstance
  let φ := (X.level N).val.restrictScalars k
  refine exists_algHom_of_relations T'.j_smul T'.linearIndependent T.j_smul (Γ := T.graph T'.toTower N)
    (t := algebraMap F E X.t) (s := insert 1 (insert (algebraMap F E X.t) (φ '' s)))
    (fun γ x ⟨β, h, h'⟩ => ⟨_, h.conj T.isCharacter γ, h'.conj T'.isCharacter γ⟩) (fun m y hy => ?_)
    (fun x ⟨β, h, h'⟩ => h.unique (T.tate N) (T'.hasRatio_zero (fun s' s => ?_) T N β h')) ?_ (Set.toFinite _) (.inl rfl)
    (.inr (.inl rfl)) (fun x hx => ?_) φ fun x => ?_
  · exact eq_zero_of_pow_eq_zero <| Tower.sq_eq_zero_of_mem_pow
      (fun M => let ⟨_, _, h⟩ := X.dualBasis M; ⟨_, _, _, h.padic C⟩) (T.hasRatio_zero lifts T') hy
  · simpa only [and_comm] using lifts s s'
  · convert T.linearIndependent ((LinearIndependent.pair_iff' (y := algebraMap F E X.t) one_ne_zero).2 fun c hc =>
      transcendental_iff_notMem_range.1 IsParameter.transcendental ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc⟩) using 1
    ext i
    fin_cases i <;> simp
  · obtain ⟨β, h⟩ := T.surjective N x <| by
      obtain rfl | rfl | ⟨y, hy, rfl⟩ := hx
      exacts [X.one_mem_forms N, X.t_mem_forms N, ⟨y, hs.le (subset_span hy), rfl⟩]
    obtain ⟨w, -, -, h'⟩ := T'.exists_ratio N β h.1
    exact ⟨w, T'.mem_span h', β, h, h'⟩
  · have le : (polar k (algebraMap F (X.level N) X.t) : Set (X.level N)) ⊆ IntermediateField.adjoin k (s : Set (X.level N)) :=
      fun y hy => IntermediateField.algebra_adjoin_le_adjoin k (s : Set (X.level N))
        (Algebra.span_le_adjoin k (s : Set (X.level N)) (hs.ge hy))
    refine SetLike.le_def.1 (IntermediateField.adjoin.mono k (φ '' s) _ ((Set.subset_insert ..).trans (Set.subset_insert ..))) ?_
    rw [← IntermediateField.adjoin_map, top_unique (hN.ge.trans (IntermediateField.adjoin_le_iff.2 le))]
    exact ⟨x, trivial, rfl⟩

end Cover

theorem holds [RiemannExistence] (p : ℕ) [Fact p.Prime] : MochizukiProPIsomorphism p := by
  intro g P hg hP X Y h
  have := nonempty_openNormalSubgroup P
  obtain ⟨t, r, pencil⟩ := exists_isCanonicalPencil (X.genus_eq.symm ▸ hg)
  obtain ⟨t', r', pencil'⟩ := exists_isCanonicalPencil (Y.genus_eq.symm ▸ hg)
  obtain ⟨N, hN, iso⟩ := ((eventually_adjoin_polar hg hP X pencil).and (eventually_isomorphic hg hP X Y)).exists
  obtain ⟨ι, field⟩ := exists_isTateField p
  let : NormedField Qbar := .induced _ _ ι ι.injective
  let : NormedAlgebra Qbar ℂ_[p] := { ι.toAlgebra with norm_smul_le := fun c x => norm_mul_le (ι c) x }
  obtain ⟨θ, hθ⟩ := (Cover.of X hP pencil).exists_algHom (C := ℂ_[p]) (.of Y hP pencil') (h.exists_lifts hg hP · · |>.imp
    fun _ h σ hσ => let ⟨α, ε, ε', a, b⟩ := h σ hσ; ⟨α, ⟨ε, a⟩, ε', b⟩) field hN
  exact iso θ hθ

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
