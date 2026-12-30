import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.HodgeTateExistence
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Relations
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Specialization

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Descent
open Submodule Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism

variable {p : ℕ} [Fact p.Prime] {k C F E F' E' B B' : Type} {P : ProfiniteGrp.{0}} [NormedField k] [IsAlgClosed k] [CharZero k]
  [NontriviallyNormedField C] [NormedAlgebra k C] [NormedAlgebra ℚ_[p] C] [Field F] [Algebra k F] [IsFunctionField k F]
  [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [MulSemiringAction P E] [IsGalois F E] [Field F'] [Algebra k F']
  [IsFunctionField k F'] [Field E'] [Algebra k E'] [Algebra F' E'] [IsScalarTower k F' E'] [MulSemiringAction P E']
  [SMulCommClass P k E'] [NormedCommRing B] [NormedAlgebra C B] [Algebra k B] [MulSemiringAction P B] [IsUltrametricDist B]
  [NormOneClass B] [IsScalarTower k C B] [IsIsometricSMul P B] [SMulCommClass P C B] [NormedCommRing B'] [NormedAlgebra C B']
  [Algebra k B'] [MulSemiringAction P B'] [IsReduced B'] [IsUltrametricDist B'] [IsScalarTower k C B'] [IsIsometricSMul P B']
  [SMulCommClass P C B'] {X : Cover p k F E P} {Y : Cover p k F' E' P}

theorem exists_algHom_of_kernels (T : X.Theory C B) (T' : Y.Theory C B')
    (kernels : ∀ (M : OpenNormalSubgroup P) β, HasRatio T.α₀ M.toSubgroup β (0 : B) ↔ HasRatio T'.α₀ M.toSubgroup β (0 : B'))
    {N : OpenNormalSubgroup P}
    (hN : IntermediateField.adjoin k (polar k (algebraMap F (X.level N) X.t) : Set (X.level N)) = ⊤) :
    ∃ θ : X.level N →ₐ[k] E', ∀ (γ : P) (x y : X.level N), γ • x.1 = y.1 → γ • θ x = θ y := by
  obtain ⟨s, hs⟩ : (polar k (algebraMap F (X.level N) X.t)).FG := by
    rw [polar_eq_sections]
    exact Module.Finite.iff_fg.1 inferInstance
  let φ := (X.level N).val.restrictScalars k
  refine exists_algHom_of_relations T'.j_smul T'.linearIndependent T.j_smul (Γ := T.graph T'.toTower N)
    (t := algebraMap F E X.t) (s := insert 1 (insert (algebraMap F E X.t) (φ '' s)))
    (fun γ x ⟨β, h, h'⟩ => ⟨_, h.conj T.isCharacter γ, h'.conj T'.isCharacter γ⟩) (fun m y hy => ?_)
    (fun x ⟨β, h, h'⟩ => h.unique (T.tate N) ((kernels N β).2 h')) ?_ (Set.toFinite _) (.inl rfl)
    (.inr (.inl rfl)) (fun x hx => ?_) φ fun x => ?_
  · exact eq_zero_of_pow_eq_zero <| Tower.sq_eq_zero_of_mem_pow
      (fun M => let ⟨_, _, h⟩ := X.dualBasis M; ⟨_, _, _, h.padic C⟩) (fun M β => (kernels M β).1) hy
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

end MainClauses.AnabelianReciprocity.ProP.Descent
