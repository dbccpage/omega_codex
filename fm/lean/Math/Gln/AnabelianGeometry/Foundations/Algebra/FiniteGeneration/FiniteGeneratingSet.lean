import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.ExistenceStatement

noncomputable section

namespace PadicSections
namespace G
namespace TeichmullerFiniteGenerators

open KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

def teichmullerFixedPointSet (om : TeichmullerMapData k p) (q : ℕ) : Set (PadicAlgCl p) :=
  om.om '' {x | x ^ q = x} ∪ {1}

theorem teichmullerFixedPointSet_finite (om : TeichmullerMapData k p) (q : ℕ) (hq : 2 ≤ q) : (teichmullerFixedPointSet om q).Finite := by
  have h0 : (Polynomial.X ^ q - Polynomial.X : Polynomial (AlgebraicClosure k)) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero _ (by omega)
  have hS : ({x | x ^ q = x} : Set (AlgebraicClosure k)).Finite := by
    refine (Polynomial.finite_setOfPred_isRoot h0).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simp [Polynomial.IsRoot, hx]
  exact (hS.image _).union (Set.finite_singleton _)

def teichmullerFixedPointSubmonoid (om : TeichmullerMapData k p) (q : ℕ) : Submonoid (PadicAlgCl p) where
  carrier := teichmullerFixedPointSet om q
  one_mem' := Or.inr rfl
  mul_mem' := by
    rintro a b (⟨x, hx, rfl⟩ | ha) (⟨y, hy, rfl⟩ | hb)
    · left
      refine ⟨x * y, ?_, (om.mul x y)⟩
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [mul_pow, hx, hy]
    · rw [Set.mem_singleton_iff] at hb; subst hb; rw [mul_one]; exact Or.inl ⟨x, hx, rfl⟩
    · rw [Set.mem_singleton_iff] at ha; subst ha; rw [one_mul]; exact Or.inl ⟨y, hy, rfl⟩
    · rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; rw [one_mul]; exact Or.inr rfl

theorem mem_ring_of_mem_teichmullerFixedPointSet (om : TeichmullerMapData k p) (q : ℕ) (a : PadicAlgCl p) (ha : a ∈ teichmullerFixedPointSet om q) :
    a ∈ TeichmullerWittSubring k om q := by
  rcases ha with ha | ha
  · exact Subring.subset_closure (Or.inr ha)
  · rw [Set.mem_singleton_iff] at ha; subst ha; exact (TeichmullerWittSubring k om q).one_mem


def padicIntToAlgCl₂ : ℤ_[p] →+* PadicAlgCl p := (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom

theorem padicIntToAlgCl_apply (x : ℤ_[p]) : padicIntToAlgCl₂ x = ((x : ℚ_[p]) : PadicAlgCl p) := rfl

theorem mem_span_teichmullerFixedPointSet (om : TeichmullerMapData k p) (q : ℕ) (x : PadicAlgCl p) (hx : x ∈ TeichmullerWittSubring k om q) :
    letI : Algebra ℤ_[p] (PadicAlgCl p) := (padicIntToAlgCl₂ (p := p)).toAlgebra
    x ∈ Submodule.span ℤ_[p] (teichmullerFixedPointSet om q) := by
  let _ : Algebra ℤ_[p] (PadicAlgCl p) := (padicIntToAlgCl₂ (p := p)).toAlgebra
  have h1 : TeichmullerWittSubring k om q ≤ (Algebra.adjoin ℤ_[p] (om.om '' {x | x ^ q = x})).toSubring := by
    unfold TeichmullerWittSubring
    rw [Subring.closure_le]
    rintro y (⟨z, -, rfl⟩ | hy)
    · exact Subalgebra.algebraMap_mem _ z
    · exact Algebra.subset_adjoin hy
  have h2 : x ∈ Subalgebra.toSubmodule (Algebra.adjoin ℤ_[p] (om.om '' {x | x ^ q = x})) := h1 hx
  rw [Algebra.adjoin_eq_span] at h2
  refine Submodule.span_mono ?_ h2
  exact Submonoid.closure_le (S := teichmullerFixedPointSubmonoid om q) |>.mpr (fun y hy => Or.inl hy)


theorem exists_sum_teichmullerFixedPointSet_eq (om : TeichmullerMapData k p) (q : ℕ) (hq : 2 ≤ q) (x : PadicAlgCl p) (hx : x ∈ TeichmullerWittSubring k om q) :
    ∃ f : PadicAlgCl p → ℤ_[p], ∑ a ∈ (teichmullerFixedPointSet_finite om q hq).toFinset, padicIntToAlgCl₂ (f a) * a = x := by
  let _ : Algebra ℤ_[p] (PadicAlgCl p) := (padicIntToAlgCl₂ (p := p)).toAlgebra
  have h := mem_span_teichmullerFixedPointSet om q x hx
  rw [← (teichmullerFixedPointSet_finite om q hq).coe_toFinset, Submodule.mem_span_finset] at h
  obtain ⟨f, -, hf⟩ := h
  exact ⟨f, by rw [← hf]; rfl⟩

theorem finite_teichmullerRing_truncation (om : TeichmullerMapData k p) (q : ℕ) (hq : 2 ≤ q) (κ : ℕ) :
    Finite (TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om q) (p : TeichmullerWittSubring k om q) κ) := by
  set Uf := (teichmullerFixedPointSet_finite om q hq).toFinset with hUf
  have hmem : ∀ a ∈ Uf, a ∈ TeichmullerWittSubring k om q := fun a ha =>
    mem_ring_of_mem_teichmullerFixedPointSet om q a ((teichmullerFixedPointSet_finite om q hq).mem_toFinset.mp ha)
  let e : (Uf → Fin (p ^ κ)) → TeichmullerWittSubring k om q := fun g =>
    ⟨∑ a : Uf, ((g a : ℕ) : PadicAlgCl p) * (a : PadicAlgCl p),
      Subring.sum_mem _ fun a _ => Subring.mul_mem _ (natCast_mem _ _) (hmem a a.2)⟩
  refine Finite.of_surjective (fun g => Ideal.Quotient.mk _ (e g)) ?_
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨f, hf⟩ := exists_sum_teichmullerFixedPointSet_eq om q hq x x.2
  have hy : ∀ a, ∃ y : ℤ_[p], f a - (PadicInt.appr (f a) κ : ℤ_[p]) = (p : ℤ_[p]) ^ κ * y := by
    intro a
    exact Ideal.mem_span_singleton'.mp (PadicInt.appr_spec κ (f a)) |>.imp fun y hy => by
      rw [← hy, mul_comm]
  choose y hy using hy
  refine ⟨fun a => ⟨PadicInt.appr (f a) κ, PadicInt.appr_lt _ _⟩, ?_⟩
  rw [eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨⟨∑ a ∈ Uf, padicIntToAlgCl₂ (y a) * a, Subring.sum_mem _ fun a ha =>
    Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨y a, Set.mem_univ _, rfl⟩)) (hmem a ha)⟩, ?_⟩
  apply Subtype.ext
  simp only [e, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, SubmonoidClass.coe_pow, Subring.coe_natCast]
  rw [← hf, Finset.sum_coe_sort Uf (fun a => ((PadicInt.appr (f a) κ : ℕ) : PadicAlgCl p) * a),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h3 := congrArg padicIntToAlgCl₂ (hy a)
  rw [map_sub, map_mul, map_pow, map_natCast, map_natCast] at h3
  rw [← sub_mul, h3, mul_assoc]

theorem wkart_holds : PadicSections.G.ModelConstruction.WittQuotientArtinian := by
  intro p _ k _ _ _ om q hq
  have h2 : 2 ≤ q := by
    rw [hq]; exact Finite.one_lt_card
  exact ⟨h2, fun κ => haveI := finite_teichmullerRing_truncation om q h2 κ; isArtinian_of_finite⟩

end TeichmullerFiniteGenerators
end G
end PadicSections
