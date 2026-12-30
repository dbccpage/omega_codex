import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.AdicIntegral
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.ValuesOnCycles
open Ch ArtinAllFields.Cx
open Kron (IsTest IsDist)
open Lc (IsSch)
variable {X Y Z A V ι : Type} [CommRing A] [AddCommGroup V] [Fintype ι]

variable (A) in
def ind (U : Set X) : X → A := U.indicator fun _ => 1

theorem ind_eq (U : Set X) (x) : ind A U x = if x ∈ U then 1 else 0 := rfl

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {O : Set X} {O' : Set Y}

theorem steps {f : X → V} (h : IsSch .univ f) : ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set X) (c : ι → X),
    (∀ i, IsTest .univ (U i)) ∧ ∀ x, f x = ∑ i, if x ∈ U i then f (c i) else 0 := by
  choose c e using fun v : h.finite.toFinset.erase 0 => h.finite.mem_toFinset.1 (Finset.mem_of_mem_erase v.2)
  refine ⟨_, inferInstance, fun a => f ⁻¹' {a.1}, c, fun a => h.fibre (Finset.ne_of_mem_erase a.2), fun x => ?_⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, e]
  rw [Finset.sum_coe_sort _ fun a => if f x = a then a else 0]
  simp

theorem steps₃ [T2Space X] [T2Space Y] [T2Space Z] {f : (Z × X) × Y → A} (h : IsSch .univ f) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → A) (W : ι → Set Z) (U : ι → Set X) (U' : ι → Set Y), (∀ i, IsTest .univ (W i)) ∧ (∀ i, IsTest .univ (U i)) ∧
      (∀ i, IsTest .univ (U' i)) ∧ ∀ z x y, f ((z, x), y) = ∑ i, r i * ind A (W i) z * ind A (U i) x * ind A (U' i) y := by
  have h' := LocalMeasure.isSchwartz_curry h
  obtain ⟨I, _, W, c, w, e⟩ := steps (LocalMeasure.isSchwartz_curry h')
  choose J _ U d u e' using fun i => steps (LocalMeasure.isSchwartz_prodMk_right h' (c i))
  choose J' _ U' d' u' e'' using fun i j => steps (LocalMeasure.isSchwartz_prodMk_right h (c i, d i j))
  refine ⟨Σ i j, J' i j, inferInstance, fun i => f ((c i.1, d i.1 i.2.1), d' i.1 i.2.1 i.2.2), _, _, _, (w ·.1), fun i => u i.1 i.2.1,
    fun i => u' i.1 i.2.1 i.2.2, fun z x y => (congrFun₂ (e z) x y).trans ?_⟩
  simp only [Finset.sum_apply, Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun i => ?_
  by_cases m : z ∈ W i
  swap; · simp [ind_eq, m]
  rw [if_pos m]
  refine (congrFun (e' i x) y).trans ?_
  rw [Finset.sum_apply]
  refine Fintype.sum_congr _ _ fun j => ?_
  by_cases m' : x ∈ U i j
  swap; · simp [ind_eq, m']
  rw [if_pos m']
  exact (e'' i j y).trans (by simp [ind_eq, m, m'])

def Lin (O : Set X) (I : (X → A) → A) (m : Set X → A) : Prop := ∀ ⦃ι : Type⦄ [Fintype ι] {U : ι → Set X}, (∀ i, IsTest O (U i)) → ∀ r : ι → A,
  (I fun x => ∑ i, r i * ind A (U i) x) = ∑ i, m (U i) * r i

theorem lin_integ [T2Space X] {m : Set X → A} (d : IsDist O m) : Lin O (integ m) m := fun _ _ _ t r => by
  simp only [ind_eq, mul_ite, mul_one, mul_zero]
  rw [Lc.integ_sum d fun i _ => .ite (t i) _]
  exact Fintype.sum_congr _ _ fun i => Lc.integ_ite d.empty _ _

variable (O O') in
def HasInt (κ : Set Z → A) (μ : Set X → A) (ν : Set Y → A) (G : Z → X → Y → A) (s : A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (r : ι → A) (W : ι → Set Z) (U : ι → Set X) (U' : ι → Set Y), (∀ i, IsTest .univ (W i)) ∧ (∀ i, IsTest O (U i)) ∧
    (∀ i, IsTest O' (U' i)) ∧ (∀ z x y, G z x y = ∑ i, r i * ind A (W i) z * ind A (U i) x * ind A (U' i) y) ∧ s = ∑ i, r i * κ (W i) * (μ (U i) * ν (U' i))

variable {κ : Set Z → A} {μ μ' : Set X → A} {ν ν' : Set Y → A} {G : Z → X → Y → A} {s : A}

theorem HasInt.sum {G : ι → Z → X → Y → A} {s : ι → A} (h : ∀ i, HasInt O O' κ μ ν (G i) (s i)) :
    HasInt O O' κ μ ν (fun z x y => ∑ i, G i z x y) (∑ i, s i) := by
  choose J _ r W U U' w u u' e e' using h
  exact ⟨Σ i, J i, inferInstance, fun i => r i.1 i.2, _, _, _, fun i => w i.1 i.2, fun i => u i.1 i.2, fun i => u' i.1 i.2,
    by simp [Fintype.sum_sigma, e], by simp [Fintype.sum_sigma, e']⟩

theorem HasInt.congr (h : HasInt O O' κ μ ν G s) (a : ∀ U, IsTest O U → μ' U = μ U) (b : ∀ U, IsTest O' U → ν' U = ν U) : HasInt O O' κ μ' ν' G s := by
  obtain ⟨J, _, r, W, U, U', w, u, u', e, e'⟩ := h
  exact ⟨J, _, r, W, U, U', w, u, u', e, by simp only [e', a _ (u _), b _ (u' _)]⟩

theorem HasInt.eq (h : HasInt O O' κ μ ν G s) {I I₁ I₂} (a : Lin .univ I κ) (b : Lin O I₁ μ) (c : Lin O' I₂ ν) :
    (I fun z => I₁ fun x => I₂ fun y => G z x y) = s := by
  obtain ⟨J, _, r, W, U, U', w, u, u', e, rfl⟩ := h
  simp only [e, c u', b u, a w, ← mul_assoc]
  exact Fintype.sum_congr _ _ fun i => by ring

end ArtinAllFields.EF.Op.ValuesOnCycles
