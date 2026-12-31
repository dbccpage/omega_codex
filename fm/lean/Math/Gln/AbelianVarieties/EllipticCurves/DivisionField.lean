import Gln.AbelianVarieties.EllipticCurves.TorsionPoints
import Gln.AbelianVarieties.EllipticCurves.TateBadReductionPoints

namespace Map
open WeierstrassCurve IntermediateField
open scoped Classical
variable {K : Type*} [Field K] (W : WeierstrassCurve K) {ℓ : ℕ}

variable {W} in
lemma divisionField_le_iff {F : IntermediateField K (AlgebraicClosure K)} :
    divisionField W ℓ ≤ F ↔ ∀ P : Pt W _, ℓ • P = 0 → xc P ∈ F ∧ yc P ∈ F := by
  simp +contextual [divisionField, Set.subset_def, or_imp, forall_and,
    forall_comm (α := AlgebraicClosure K)]

variable {W} in
lemma mem_divisionField {P : Pt W (AlgebraicClosure K)} (hP : ℓ • P = 0) :
    xc P ∈ divisionField W ℓ ∧ yc P ∈ divisionField W ℓ :=
  divisionField_le_iff.1 le_rfl P hP

variable {W} in
lemma nsmul_ptMap_eq_zero {L L' : Type*} [Field L] [Field L'] [Algebra K L] [Algebra K L']
    [d : DecidableEq L] [d' : DecidableEq L'] (f : L →ₐ[K] L') (P : Pt W L) :
    ℓ • ptMap W f P = 0 ↔ ℓ • P = 0 := by
  obtain rfl := Subsingleton.elim d (Classical.decEq L)
  obtain rfl := Subsingleton.elim d' (Classical.decEq L')
  exact (map_nsmul (ptMap W f) ℓ P) ▸ map_eq_zero_iff _ (ptMap_injective f)

lemma divisionField_smul (γ : VariableChange K) : divisionField (γ • W) ℓ = divisionField W ℓ := by
  suffices h : ∀ (W : WeierstrassCurve K) (γ : VariableChange K),
      divisionField W ℓ ≤ divisionField (γ • W) ℓ from
    le_antisymm (by simpa using h (γ • W) γ⁻¹) (h W γ)
  intro W γ
  have := exists_pointEquiv (W.baseChange (AlgebraicClosure K)) (γ.map (algebraMap K _))
  rw [baseChange, map_variableChange] at this
  obtain ⟨e, he⟩ := this
  refine divisionField_le_iff.2 (e.surjective.forall.2 fun Q hP => ?_)
  obtain rfl | h0 := eq_or_ne Q 0
  · exact e.map_zero ▸ ⟨zero_mem _, zero_mem _⟩
  obtain ⟨hx, hy⟩ := mem_divisionField (W := γ • W) (P := Q)
    (e.injective ((map_nsmul e ℓ Q).trans (hP.trans e.map_zero.symm)))
  have hu := (divisionField (γ • W) ℓ).algebraMap_mem
  erw [(he Q h0).1, (he Q h0).2]
  constructor <;> apply_rules [add_mem, mul_mem, pow_mem, hu γ.u]

variable [W.IsElliptic] (hℓ : (ℓ : K) ≠ 0)
include hℓ

lemma card_torsion_closure : Nat.card {P : Pt W (AlgebraicClosure K) // ℓ • P = 0} = ℓ ^ 2 :=
  card_torsion _ (by rwa [← map_natCast (algebraMap K _), _root_.map_ne_zero])

lemma finiteDimensional_divisionField : FiniteDimensional K (divisionField W ℓ) := by
  have h : Finite {P : Pt W (AlgebraicClosure K) // ℓ • P = 0} := Nat.finite_of_card_ne_zero
    (card_torsion_closure W hℓ ▸ pow_ne_zero 2 fun e => hℓ (by simp [e]))
  have : Finite {z | ∃ P : Pt W (AlgebraicClosure K), ℓ • P = 0 ∧ (z = xc P ∨ z = yc P)} :=
    ((Set.Finite.image xc h).union (Set.Finite.image yc h)).subset
      fun z ⟨P, hP, hz⟩ => hz.imp (⟨P, hP, ·.symm⟩) (⟨P, hP, ·.symm⟩)
  exact finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z

omit [W.IsElliptic] in
lemma isGalois_divisionField : IsGalois K (divisionField W ℓ) := by
  have : Algebra.IsSeparable K (divisionField W ℓ) :=
    (le_separableClosure_iff ..).1 (divisionField_le_iff.2 fun _ => isSeparable_of_torsion hℓ)
  have : Normal K (divisionField W ℓ) := normal_iff_forall_map_le.2 fun σ =>
    map_le_iff_le_comap.2 (divisionField_le_iff.2 fun P hP => by
      simpa using! mem_divisionField ((nsmul_ptMap_eq_zero σ P).2 hP))
  exact ⟨⟩

lemma card_torsion_divisionField :
    Nat.card {P : Pt W (divisionField W ℓ) // ℓ • P = 0} = ℓ ^ 2 := by
  have h := nsmul_ptMap_eq_zero (W := W) (ℓ := ℓ) (divisionField W ℓ).val
  rw [← card_torsion_closure W hℓ]
  refine Nat.card_eq_of_bijective (Subtype.map _ fun P => (h P).2)
    ⟨Subtype.map_injective _ (ptMap_injective _), fun ⟨P, hP⟩ => ?_⟩
  obtain ⟨Q, rfl⟩ := mem_range_ptMap (divisionField W ℓ).val ⟨⟨_, (mem_divisionField hP).1⟩, rfl⟩
    ⟨⟨_, (mem_divisionField hP).2⟩, rfl⟩
  exact ⟨⟨Q, (h Q).1 hP⟩, rfl⟩

end Map
