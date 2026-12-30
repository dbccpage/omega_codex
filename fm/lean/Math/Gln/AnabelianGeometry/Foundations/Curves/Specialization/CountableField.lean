import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Specialization.Statement

noncomputable section
namespace PadicSections
namespace G
namespace ClosedFieldSpecialisationHom

theorem exists_hom (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Nontrivial A]
    [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A]
    (k0 : Type) [Field k0] [IsAlgClosed k0] [CharP k0 p] : Nonempty (A →+* k0) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have : Module.Finite (ZMod p) (A ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing (ZMod p) (A ⧸ m)
  let : Algebra (ZMod p) k0 := ZMod.algebra k0 p
  have : Algebra.IsAlgebraic (ZMod p) (A ⧸ m) := inferInstance
  exact ⟨(IsAlgClosed.lift (R := ZMod p) (S := A ⧸ m) (M := k0)).toRingHom.comp
    (Ideal.Quotient.mk m)⟩

theorem approximateSpecialisationsExist_holds : SpecialisationStatements.ApproximateSpecialisationsExist := by
  classical
  intro ka k0 _ _ p hcount hp hka hk0 hk0p
  have := Fact.mk hp
  let : Algebra (ZMod p) ka := ZMod.algebra ka p
  have : Nonempty ka := ⟨0⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ → ka, Function.Surjective e := exists_surjective_nat ka
  let T : ℕ → Finset ka := fun n => (Finset.range n).image e
  have hfg : ∀ n, Algebra.FiniteType (ZMod p) (Algebra.adjoin (ZMod p) (T n : Set ka)) :=
    fun n => Subalgebra.fg_iff_finiteType _ |>.mp (Subalgebra.fg_adjoin_finset _)
  have hψ : ∀ n, Nonempty (Algebra.adjoin (ZMod p) (T n : Set ka) →+* k0) :=
    fun n => by haveI := hfg n; exact exists_hom p _ k0
  let ψ : ∀ n, Algebra.adjoin (ZMod p) (T n : Set ka) →+* k0 := fun n => Classical.choice (hψ n)
  refine ⟨fun a i => if h : a ∈ Algebra.adjoin (ZMod p) (T i : Set ka) then ψ i ⟨a, h⟩ else 0,
    fun s => ?_⟩
  choose j hj using he
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  refine ⟨s.sup (fun a => j a + 1), fun i hi => ?_⟩
  have hsub : ∀ a ∈ Subring.closure (s : Set ka), a ∈ Algebra.adjoin (ZMod p) (T i : Set ka) := by
    intro a ha
    have hle : Subring.closure (s : Set ka) ≤ (Algebra.adjoin (ZMod p) (T i : Set ka)).toSubring := by
      rw [Subring.closure_le]
      intro b hb
      apply Algebra.subset_adjoin
      simp only [T, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
      exact ⟨j b, Nat.lt_of_succ_le (le_trans (Finset.le_sup (f := fun a => j a + 1) hb) hi), hj b⟩
    exact hle ha
  let φ : Subring.closure (s : Set ka) →+* k0 :=
    { toFun := fun x => ψ i ⟨x.1, hsub x.1 x.2⟩
      map_one' := (congrArg (ψ i) (Subtype.ext rfl)).trans (ψ i).map_one
      map_mul' := fun x y => (congrArg (ψ i) (Subtype.ext rfl)).trans ((ψ i).map_mul ⟨x.1, hsub x.1 x.2⟩ ⟨y.1, hsub y.1 y.2⟩)
      map_zero' := (congrArg (ψ i) (Subtype.ext rfl)).trans (ψ i).map_zero
      map_add' := fun x y => (congrArg (ψ i) (Subtype.ext rfl)).trans ((ψ i).map_add ⟨x.1, hsub x.1 x.2⟩ ⟨y.1, hsub y.1 y.2⟩) }
  refine ⟨φ, fun a ha => ?_⟩
  simp only [φ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, dif_pos (hsub a ha)]

end ClosedFieldSpecialisationHom
end G
end PadicSections
