import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Transcendence

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem algebraicIndependent_generic_vars (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ)
    (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [Algebra K HH]
    (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k) :
    AlgebraicIndependent k (fun j : Fin (d + 1) => algebraMap HH Ω (extensionVar K d HH j)) := by
  have hK : AlgebraicIndependent K (fun j : Fin (d + 1) => algebraMap HH Ω (extensionVar K d HH j)) := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply t1c_θ_indep (K := K) (d := d) (HH := HH) Ω P
    have hmap : algebraMap K Ω = (algebraMap HH Ω).comp (extensionConstHom K d HH) := by
      ext c
      rw [RingHom.comp_apply, hKΩ, hKH]
    rw [MvPolynomial.aeval_def, hmap] at hP
    exact hP
  exact hK.extendScalars k

theorem var_mem_omitVarAlgClosure (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ)
    (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] (Ω : Type) [Field Ω] [Algebra HH Ω]
    (k : Type) [Field k] [Algebra k Ω] (a l : Fin (d + 1)) (hl : l ≠ a) :
    algebraMap HH Ω (extensionVar K d HH l) ∈ omitVarAlgClosure K d HH Ω k a := by
  have h0 : algebraMap HH Ω (extensionVar K d HH l) ∈ omitVarAdjoinField K d HH Ω k a :=
    IntermediateField.subset_adjoin k _ ⟨⟨l, hl⟩, rfl⟩
  rw [omitVarAlgClosure, IntermediateField.mem_restrictScalars]
  exact IntermediateField.algebraMap_mem (algebraicClosure (omitVarAdjoinField K d HH Ω k a) Ω)
    (⟨_, h0⟩ : omitVarAdjoinField K d HH Ω k a)

theorem isAlgClosed_omitVarAlgClosure (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ)
    (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra HH Ω] (k : Type) [Field k] [Algebra k Ω] (a : Fin (d + 1)) :
    IsAlgClosed (omitVarAlgClosure K d HH Ω k a) := by
  have : IsAlgClosed (algebraicClosure (omitVarAdjoinField K d HH Ω k a) Ω) :=
    IsAlgClosure.isAlgClosed (omitVarAdjoinField K d HH Ω k a)
  exact this

theorem transcendental_var_omitVarAlgClosure (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ)
    (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [Algebra K HH]
    (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k) (a : Fin (d + 1)) :
    Transcendental (omitVarAlgClosure K d HH Ω k a) (algebraMap HH Ω (extensionVar K d HH a)) := by
  set z : Fin (d + 1) → Ω := fun j => algebraMap HH Ω (extensionVar K d HH j) with hz
  have hind := algebraicIndependent_generic_vars K d HH hKH Ω hKΩ k hk
  have h1 : Transcendental (Algebra.adjoin k (z '' {l | l ≠ a})) (z a) :=
    hind.transcendental_adjoin (s := {l | l ≠ a}) (i := a) (by simp)
  have hset : z '' {l | l ≠ a} = Set.range fun l : {l : Fin (d + 1) // l ≠ a} => z l.1 := by
    ext v
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨l, hl⟩, rfl⟩
    · rintro ⟨l, rfl⟩
      exact ⟨l.1, l.2, rfl⟩
  have h2 : Transcendental (omitVarAdjoinField K d HH Ω k a) (z a) := by
    have h3 : Transcendental (IntermediateField.adjoin k (z '' {l | l ≠ a})) (z a) :=
      IntermediateField.transcendental_adjoin_iff.mpr h1
    rw [hset] at h3
    exact h3
  intro halg
  apply h2
  have h4 : IsAlgebraic (algebraicClosure (omitVarAdjoinField K d HH Ω k a) Ω) (z a) := halg
  exact h4.restrictScalars (omitVarAdjoinField K d HH Ω k a)

theorem omitVarAlgClosure_mem_isAlgClosed_transcendental (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ)
    (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [Algebra K HH]
    (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k) (a : Fin (d + 1)) :
    (∀ l, l ≠ a → algebraMap HH Ω (extensionVar K d HH l) ∈ (omitVarAlgClosure K d HH Ω k a)) ∧
      IsAlgClosed (omitVarAlgClosure K d HH Ω k a) ∧
        Transcendental (omitVarAlgClosure K d HH Ω k a) (algebraMap HH Ω (extensionVar K d HH a)) :=
  ⟨fun l hl => var_mem_omitVarAlgClosure K d HH Ω k a l hl, isAlgClosed_omitVarAlgClosure K d HH Ω k a,
    transcendental_var_omitVarAlgClosure K d HH hKH Ω hKΩ k hk a⟩

theorem omitVarAlgClosureProperties_holds : omitVarAlgClosureProperties := by
  intro K _ _ _ _ _ d HH _ _ _ _ _ _ _ _ _ _ _ _ _ _ hKH Ω _ _ _ _ hKΩ k _ _ _ _ _ hk a
  exact omitVarAlgClosure_mem_isAlgClosed_transcendental K d HH hKH Ω hKΩ k hk a

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
