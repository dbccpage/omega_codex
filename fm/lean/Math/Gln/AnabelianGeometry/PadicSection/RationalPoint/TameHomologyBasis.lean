import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.Tame
open AbsoluteGrothendieck.FreeProPHodgeTateWeights (isContinuousHomToCp)

variable (p : ℕ) [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]

structure HomologyBasis (V : Subgroup P) (n : Type) [Fintype n] [DecidableEq n] where
  elem : n → V
  coord : V → n → ℚ_[p]
  continuous : ∀ i, Continuous fun u => coord u i
  coord_mul : ∀ u v i, coord (u * v) i = coord u i + coord v i
  coord_elem : ∀ i j, coord (elem i) j = if i = j then 1 else 0
  sum_eq : ∀ φ, isContinuousHomToCp p V φ → ∀ u, ∑ i, coord u i • φ (elem i) = φ u

namespace HomologyBasis
variable {p} {V : Subgroup P} {n : Type} [Fintype n] [DecidableEq n] (b : HomologyBasis p V n)

def constr : (n → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p] :=
  .pi fun u => ∑ i, b.coord u i • LinearMap.proj i

theorem constr_apply (v : n → ℂ_[p]) (u : V) : b.constr v u = ∑ i, b.coord u i • v i := by
  simp [constr]

theorem isHom_constr (v : n → ℂ_[p]) : isContinuousHomToCp p V (b.constr v) := by
  rw [funext (b.constr_apply v)]
  exact ⟨continuous_finsetSum _ fun i _ => (b.continuous i).smul continuous_const,
    fun _ _ => by simp only [b.coord_mul, add_smul, Finset.sum_add_distrib]⟩

theorem constr_comp_elem (v : n → ℂ_[p]) : b.constr v ∘ b.elem = v :=
  funext fun i => by simp [constr_apply, b.coord_elem]

theorem constr_eq {φ : V → ℂ_[p]} (h : isContinuousHomToCp p V φ) : b.constr (φ ∘ b.elem) = φ :=
  funext fun u => (b.constr_apply _ u).trans (b.sum_eq φ h u)

theorem span_iff {Q : (V → ℂ_[p]) → Prop} {S : Set (n → ℂ_[p])}
    (h : ∀ ψ, isContinuousHomToCp p V ψ → (Q ψ ↔ ψ ∘ b.elem ∈ S)) :
    (∀ φ, isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p] {ψ | isContinuousHomToCp p V ψ ∧ Q ψ}) ↔
      Submodule.span ℂ_[p] S = ⊤ := by
  rw [Submodule.eq_top_iff']
  refine ⟨fun a v => ?_, fun a φ hφ => ?_⟩
  · rw [← b.constr_comp_elem v]
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span
      (LinearMap.funLeft ℂ_[p] ℂ_[p] b.elem) (a _ (b.isHom_constr v)))
    rintro _ ⟨ψ, hψ, rfl⟩
    exact (h ψ hψ.1).1 hψ.2
  · rw [← b.constr_eq hφ]
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span b.constr (a _))
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨b.isHom_constr v, (h _ (b.isHom_constr v)).2 (by rwa [b.constr_comp_elem])⟩

def matrix (f : V → V) : Matrix n n ℚ_[p] := .of fun i => b.coord (f (b.elem i))

theorem matrix_comp (f : V → V) (g : V →* V) (hg : Continuous g) :
    b.matrix (g ∘ f) = b.matrix f * b.matrix g := by
  ext i j
  have h := b.sum_eq (fun u => algebraMap ℚ_[p] ℂ_[p] (b.coord (g u) j))
    ⟨(continuous_algebraMap _ _).comp ((b.continuous j).comp hg),
      fun _ _ => by simp only [map_mul, b.coord_mul, map_add]⟩ (f (b.elem i))
  simp only [Algebra.smul_def, ← map_mul, ← map_sum] at h
  exact (algebraMap ℚ_[p] ℂ_[p]).injective h.symm

theorem matrix_eq_one {f : V → V} (v : V) (h : ∀ u, v * f u = u * v) : b.matrix f = 1 := by
  ext i j
  have e := congrArg (b.coord · j) (h (b.elem i))
  simp only [b.coord_mul, add_comm (b.coord v j), add_left_inj] at e
  exact e.trans (b.coord_elem i j)

end HomologyBasis

variable [IsTopologicalGroup P] [CompactSpace P] {S : Set P} {V : Subgroup P}

theorem exists_finite_dense (hS : S.Finite) (hd : Dense (Subgroup.closure S : Set P))
    (hV : IsOpen (V : Set P)) : ∃ T : Set V, T.Finite ∧ Dense (Subgroup.closure T : Set V) := by
  have := hS.to_subtype
  have := Subgroup.quotient_finite_of_isOpen V hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨T, hT, hf⟩ := Group.fg_iff.1 (inferInstance : Group.FG (V.subgroupOf (.closure S)))
  let f : V.subgroupOf (.closure S) →* V := (Subgroup.closure S).subtype.subgroupComap V
  refine ⟨f '' T, hf.image f, (hd.preimage hV.isOpenMap_subtype_val).mono fun v hv => ?_⟩
  rw [← MonoidHom.map_closure, hT]
  exact ⟨⟨⟨v, hv⟩, v.2⟩, trivial, rfl⟩

theorem exists_homologyBasis (hS : S.Finite) (hd : Dense (Subgroup.closure S : Set P))
    (hV : IsOpen (V : Set P)) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n), Nonempty (HomologyBasis p V n) := by
  classical
  obtain ⟨T, hT, hd⟩ := exists_finite_dense hS hd hV
  have := hT.to_subtype
  let ev (u : V) (φ : {φ // isContinuousHomToCp p V φ}) : ℂ_[p] := φ.1 u
  have hc : Continuous ev := continuous_pi fun φ => φ.2.1
  have hm (u v) : ev (u * v) = ev u + ev v := funext fun φ => φ.2.2 u v
  obtain ⟨n, a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ_[p] fun t : T => ev t
  have := Finite.of_injective a ha
  have := Fintype.ofFinite n
  let W := Submodule.span ℚ_[p] (Set.range ((fun t : T => ev t) ∘ a))
  let b : Module.Basis n ℚ_[p] W := .span hli
  have hb (i) : (b i).1 = ev (a i) := congrArg Subtype.val (Module.Basis.span_apply hli i)
  have : FiniteDimensional ℚ_[p] W := .of_basis b
  have hle : Subgroup.closure T ≤ W.toAddSubgroup.toSubgroup.comap
      (MonoidHom.mk' (fun u => Multiplicative.ofAdd (ev u)) hm) :=
    (Subgroup.closure_le _).2 fun t ht => hspan.ge (Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩)
  have hW (u) : ev u ∈ W :=
    closure_minimal (fun _ h => hle h) (W.closed_of_finiteDimensional.preimage hc) (hd u)
  refine ⟨n, inferInstance, inferInstance, ⟨fun i => a i, fun u i => b.coord i ⟨ev u, hW u⟩,
    fun i => (b.coord i).continuous_of_finiteDimensional.comp (hc.subtype_mk _), fun u v i => ?_,
    fun i j => ?_, fun φ hφ u => ?_⟩⟩
  · rw [← map_add]
    exact congrArg _ (Subtype.ext (hm u v))
  · rw [← (Subtype.ext (hb i) : b i = ⟨_, hW _⟩), b.coord_apply, b.repr_self_apply]
  · have h := congrArg (fun w : W => w.1 ⟨φ, hφ⟩) (b.sum_repr ⟨ev u, hW u⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, hb] at h
    exact h

end MainClauses.AnabelianReciprocity.PadicSection.Point.Tame
