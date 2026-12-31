import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part02
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.AlgebraicallyIndependent

noncomputable section

open TensorProduct

namespace PadicSections.G.InjectiveOfFree

variable {k F Ω : Type} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω]

theorem alg_e (x : F) (halg : Algebra.IsAlgebraic (Algebra.adjoin k ({x} : Set F)) F)
    (e : F →ₐ[k] Ω) (S : Subalgebra k Ω) (hS : e x ∈ S) (f : F) : IsAlgebraic S (e f) := by
  let R := Algebra.adjoin k ({x} : Set F)
  have hR : R.map e ≤ S := by
    rw [AlgHom.map_adjoin, Set.image_singleton]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hS)
  have hinj : Function.Injective e := e.toRingHom.injective
  have h1 : IsAlgebraic (R.map e) (e f) :=
    (halg.isAlgebraic f).ringHom_of_comp_eq
      (f := ((Subalgebra.equivMapOfInjective R e hinj : R ≃ₐ[k] R.map e) : R →+* R.map e))
      (g := (e : F →+* Ω)) (EquivLike.injective _) (by ext; rfl)
  exact h1.tower_top_of_subalgebra_le hR

variable [IsAlgClosed k]

theorem inj_of_free (hF : PadicSections.B.IsFunField k F) (e0 e1 : F →ₐ[k] Ω)
    (htr : Algebra.trdeg k ↥(e0.range ⊔ e1.range) = 2) :
    Function.Injective (Algebra.TensorProduct.productMap e0 e1) := by
  obtain ⟨-, ⟨x, -, halgI⟩, -⟩ := hF
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k ({x} : Set F)) F :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 halgI
  let A := e0.range ⊔ e1.range
  have m0 : e0 x ∈ A := (le_sup_left : e0.range ≤ A) (AlgHom.mem_range_self e0 x)
  have m1 : e1 x ∈ A := (le_sup_right : e1.range ≤ A) (AlgHom.mem_range_self e1 x)
  let y : Fin 2 → A := ![⟨e0 x, m0⟩, ⟨e1 x, m1⟩]
  let S := Algebra.adjoin k (Set.range y)
  let SΩ := S.map A.val
  have y0 : e0 x ∈ SΩ := ⟨y 0, Algebra.subset_adjoin ⟨0, rfl⟩, rfl⟩
  have y1 : e1 x ∈ SΩ := ⟨y 1, Algebra.subset_adjoin ⟨1, rfl⟩, rfl⟩
  let C := (Subalgebra.algebraicClosure SΩ Ω).restrictScalars k
  have hAC : A ≤ C := by
    apply sup_le
    · rintro _ ⟨f, rfl⟩
      exact alg_e x halg e0 SΩ y0 f
    · rintro _ ⟨f, rfl⟩
      exact alg_e x halg e1 SΩ y1 f
  have : Algebra.IsAlgebraic S A := by
    refine ⟨fun a => ?_⟩
    have ha : IsAlgebraic SΩ ((A.val : A →+* Ω) a) := hAC a.2
    exact ha.of_ringHom_of_comp_eq
      (f := ((Subalgebra.equivMapOfInjective S A.val Subtype.val_injective : S ≃ₐ[k] SΩ) : S →+* SΩ))
      (g := (A.val : A →+* Ω)) (EquivLike.surjective _) Subtype.val_injective (by ext; rfl)
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  have tb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k y
    (by rw [htr]; simp)
  have hΩ : AlgebraicIndependent k (A.val ∘ y) := tb.1.map' Subtype.val_injective
  let j : Unit ⊕ Unit → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  have hj : Function.Injective j := by
    rintro (a | a) (b | b) h <;> simp_all [j]
  let E1 := e0.fieldRange
  let E2 := e1.fieldRange
  let t : Unit → E1 := fun _ => ⟨e0 x, AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩⟩
  let s : Unit → E2 := fun _ => ⟨e1 x, AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩⟩
  have hts : AlgebraicIndependent k (Sum.elim (fun j => (t j : Ω)) (fun j => (s j : Ω))) := by
    have := hΩ.comp j hj
    convert this using 1
    funext i
    rcases i with a | a <;> rfl
  have h1 : ∀ z ∈ E1, IsAlgebraic (Algebra.adjoin k (Set.range fun j => (t j : Ω))) z := by
    intro z hz
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.mp hz
    refine alg_e x halg e0 _ ?_ f
    exact Algebra.subset_adjoin ⟨(), rfl⟩
  have h2 : ∀ z ∈ E2, IsAlgebraic (Algebra.adjoin k (Set.range fun j => (s j : Ω))) z := by
    intro z hz
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.mp hz
    refine alg_e x halg e1 _ ?_ f
    exact Algebra.subset_adjoin ⟨(), rfl⟩
  have hE := PadicSections.G.AlgebraicPolynomialInjective.inj E1 E2 t s hts h1 h2
  let lf : ∀ (e : F →ₐ[k] Ω), F ≃ₗ[k] e.fieldRange := fun e => LinearEquiv.ofBijective
    { toFun := fun f => ⟨e f, AlgHom.mem_fieldRange.mpr ⟨f, rfl⟩⟩
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
    ⟨fun a b h => e.toRingHom.injective (congrArg Subtype.val h), by
      rintro ⟨z, hz⟩
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.mp hz
      exact ⟨f, rfl⟩⟩
  let c : F ⊗[k] F ≃ₗ[k] E1 ⊗[k] E2 := TensorProduct.congr (lf e0) (lf e1)
  have hcomp : ∀ z, Algebra.TensorProduct.productMap E1.val E2.val (c z) =
      Algebra.TensorProduct.productMap e0 e1 z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul a b =>
      rw [TensorProduct.congr_tmul, Algebra.TensorProduct.productMap_apply_tmul,
        Algebra.TensorProduct.productMap_apply_tmul]
      rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  intro z w hzw
  apply c.injective
  apply hE
  rw [hcomp, hcomp, hzw]

end PadicSections.G.InjectiveOfFree
