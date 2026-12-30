import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.Basic
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.CharacteristicClass.RealisationPoints
noncomputable section
namespace ArtinAllFields.ComplexKTheory.Eval
open CategoryTheory TensorProduct

variable {p : ℕ} [Fact p.Prime] {Z Z' : SSet.{0}} {Y Y' Y'' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Y'']

theorem padicPullback_tmul (f : C(Y', Y)) (c : ℤ_[p]) (x : K Y) : padicPullback p f (c ⊗ₜ x) = c ⊗ₜ pull f x := rfl

theorem padicPullback_padicPullback (f : C(Y'', Y')) (g : C(Y', Y)) (x : PadicKTheory p Y) : padicPullback p f (padicPullback p g x) = padicPullback p (g.comp f) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c x => simp only [padicPullback_tmul, pull_pull]
  | add x y hx hy => simp only [map_add, hx, hy]

instance instCompactSpaceCarrierObjSSetTopCatToTopToSSetValSubcomplexFinite (A : FinSub Z) : CompactSpace (SSet.toTop.obj A.1.toSSet) := @RealisationPoints.compact _ A.2

def inc (A : FinSub Z) : C(SSet.toTop.obj A.1.toSSet, SSet.toTop.obj Z) := (SSet.toTop.map A.1.ι).hom

theorem inc_comp {A A' : FinSub Z} (h : A.1 ≤ A'.1) : (inc A').comp (SSet.toTop.map (SSet.Subcomplex.homOfLE h)).hom = inc A := by
  rw [inc, ← TopCat.hom_comp, ← Functor.map_comp]; rfl

theorem mem_iff (x : ∀ A : FinSub Z, PadicKTheory p (SSet.toTop.obj A.1.toSSet)) : x ∈ PadicCompletedKTheory p Z ↔
    ∀ (A A' : FinSub Z) (h : A.1 ≤ A'.1), padicPullback p (SSet.toTop.map (SSet.Subcomplex.homOfLE h)).hom (x A') = x A := by
  simp only [PadicCompletedKTheory, Submodule.mem_iInf]; rfl

theorem indep (ξ : PadicCompletedKTheory p Z) {A A' : FinSub Z} {u : C(Y, _)} {u' : C(Y, _)} (h : (inc A).comp u = (inc A').comp u') :
    padicPullback p u (ξ.1 A) = padicPullback p u' (ξ.1 A') := by
  obtain ⟨C, h1, h2⟩ : ∃ C : FinSub Z, A.1 ≤ C.1 ∧ A'.1 ≤ C.1 :=
    ⟨⟨⨆ i, (![A, A'] i).1, (SSet.finite_iSup_iff _).2 fun i => (![A, A'] i).2⟩, le_iSup (fun i => (![A, A'] i).1) 0,
      le_iSup (fun i => (![A, A'] i).1) 1⟩
  rw [← inc_comp h1, ← inc_comp h2, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
    ContinuousMap.cancel_left (f := inc C) (RealisationPoints.injective _)] at h
  rw [← (mem_iff _).1 ξ.2 _ _ h1, ← (mem_iff _).1 ξ.2 _ _ h2, padicPullback_padicPullback, padicPullback_padicPullback, h]

variable [CompactSpace Y] [CompactSpace Y']

theorem exists_inc (g : C(Y, SSet.toTop.obj Z)) : ∃ A u, (inc A).comp u = g :=
  let ⟨A, hA, h⟩ := RealisationPoints.exists_lift g; ⟨⟨A, hA⟩, h⟩

def ev (g : C(Y, SSet.toTop.obj Z)) : PadicCompletedKTheory p Z →ₗ[ℤ_[p]] PadicKTheory p Y :=
  padicPullback p (exists_inc g).choose_spec.choose ∘ₗ LinearMap.proj (exists_inc g).choose ∘ₗ (PadicCompletedKTheory p Z).subtype

theorem ev_eq (ξ : PadicCompletedKTheory p Z) (A : FinSub Z) (u : C(Y, _)) : ev ((inc A).comp u) ξ = padicPullback p u (ξ.1 A) :=
  indep ξ (exists_inc _).choose_spec.choose_spec

theorem pull_ev (ξ : PadicCompletedKTheory p Z) (g : C(Y, SSet.toTop.obj Z)) (f : C(Y', Y)) : padicPullback p f (ev g ξ) = ev (g.comp f) ξ := by
  obtain ⟨A, u, rfl⟩ := exists_inc g
  rw [ContinuousMap.comp_assoc, ev_eq, ev_eq, padicPullback_padicPullback]

theorem ev_inc (ξ : PadicCompletedKTheory p Z) (A : FinSub Z) : ev (inc A) ξ = ξ.1 A := by
  rw [← (inc A).comp_id, ev_eq]
  induction ξ.1 A using TensorProduct.induction_on with
  | zero => simp
  | tmul c x => simp only [padicPullback_tmul, pull_id]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem ev_homotopic (ξ : PadicCompletedKTheory p Z) {g g' : C(Y, SSet.toTop.obj Z)} (h : g.Homotopic g') : ev g ξ = ev g' ξ := by
  obtain ⟨H⟩ := h
  let i (s : unitInterval) : C(Y, unitInterval × Y) := ⟨fun y => (s, y), by fun_prop⟩
  obtain ⟨F, rfl, rfl⟩ : ∃ F : C(_, _), F.comp (i 0) = g ∧ F.comp (i 1) = g' :=
    ⟨H.1, ContinuousMap.ext H.2, ContinuousMap.ext H.3⟩
  rw [← pull_ev, ← pull_ev, padicPullback, padicPullback, pull_homotopic (f := i 0) (g := i 1) ⟨⟨.id _, fun _ => rfl, fun _ => rfl⟩⟩]

theorem ev_isPull {f : Z' ⟶ Z} {ξ' ξ} (h : PadicCompletedKTheory.IsPull p f ξ' ξ) (g : C(Y, SSet.toTop.obj Z')) :
    ev g ξ' = ev ((SSet.toTop.map f).hom.comp g) ξ := by
  obtain ⟨A', u, rfl⟩ := exists_inc g
  have := A'.2
  obtain ⟨A, v, hv⟩ : ∃ (A : FinSub Z) (v : A'.1.toSSet ⟶ A.1.toSSet), v ≫ A.1.ι = A'.1.ι ≫ f :=
    ⟨⟨SSet.Subcomplex.range (A'.1.ι ≫ f), inferInstance⟩, SSet.Subcomplex.toRange _, rfl⟩
  rw [ev_eq, ← h A' A v hv, padicPullback_padicPullback, ← ev_eq]
  simp only [inc, ← ContinuousMap.comp_assoc, ← TopCat.hom_comp, ← Functor.map_comp, hv]

end ArtinAllFields.ComplexKTheory.Eval
