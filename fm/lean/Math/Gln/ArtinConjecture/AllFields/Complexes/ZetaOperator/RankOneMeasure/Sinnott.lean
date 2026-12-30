import Mathlib
noncomputable section
open scoped Classical
open Finset
namespace ArtinAllFields.Zeta.RankOneMeasure

section
variable {V Λ X Y : Type} [Fintype V] [CommRing Λ] [AddCommGroup X] [Module Λ X] [AddCommGroup Y] {U : V → Type} (a : ∀ v, U v → Λ) (N π : V → Λ)

def annIdeal (T : Finset V) (v : V) : Ideal Λ := .span (if v ∈ T then Set.range (a v) else {N v})

theorem sinnott_vanishing (aN : ∀ v u, a v u * N v = 0)
    (flat : ∀ (T : Finset V) (x : X), (∀ u : ∀ v, U v, (∏ v, if v ∈ T then N v else a v (u v)) • x = 0) →
      x ∈ ((⨆ v, annIdeal a N T v) • ⊤ : Submodule Λ X))
    (j : Finset V → X →+ Y) (j1 : ∀ T, ∀ v ∈ T, ∀ u x, j T (a v u • x) = 0) (j2 : ∀ T, ∀ v ∉ T, ∀ x, j T (N v • x) = j (insert v T) (π v • x))
    {x : X} (hx : ∀ (T : Finset V) (u : ∀ v, U v), (∏ v, if v ∈ T then π v else a v (u v)) • x = 0) : j ∅ x = 0 := by
  let θ (T T₀ : Finset V) (u : ∀ v, U v) (v : V) : Λ := if v ∈ T₀ then (if v ∈ T then N v else π v) else if v ∈ T then 0 else a v (u v)
  let k (T : Finset V) : X →+ Y × (Finset V → (∀ v, U v) → X) :=
    .mk' (fun x => (j T x, fun T₀ u => (∏ v, θ T T₀ u v) • x)) fun _ _ => by ext <;> simp
  have k1 (T v) (m : v ∈ T) (u x) : k T (a v u • x) = 0 := Prod.ext (j1 T v m u x) <| funext₂ fun T₀ w => by
    change (∏ v, θ T T₀ w v) • a v u • x = 0
    rw [smul_smul, ← prod_erase_mul _ _ (mem_univ v), mul_assoc]
    simp [θ, m, mul_comm (N v), aN]
  have k2 (T v) (m : v ∉ T) (x) : k T (N v • x) = k (insert v T) (π v • x) := Prod.ext (j2 T v m x) <| funext₂ fun T₀ w => by
    change (∏ v, θ T T₀ w v) • N v • x = (∏ i, θ (insert v T) T₀ w i) • π v • x
    simp only [smul_smul, ← prod_erase_mul _ _ (mem_univ v), mul_assoc]
    congr 2
    · exact prod_congr rfl fun i hi => by simp [θ, ne_of_mem_erase hi]
    · simp [θ, m, aN, mul_comm (π v)]
  suffices ∀ 𝓣 : Finset (Finset V), (∀ T ∈ 𝓣, ∀ v, insert v T ∈ 𝓣) → ∀ y ∈ 𝓣.sup fun T => (k T).range, y.2 = 0 → y = 0 from
    congrArg Prod.fst <| this univ (by simp) (k ∅ x) (le_sup (f := fun T => (k T).range) (mem_univ ∅) ⟨x, rfl⟩)
      (funext₂ fun T u => by simpa [k, θ] using hx T u)
  intro 𝓣
  induction 𝓣 using Finset.induction_on_min_value (Finset.card (α := V)) with
  | empty => simp +contextual
  | insert T 𝓣 nm min ih =>
    intro up y hy y2
    have ns (T') (m : T' ∈ 𝓣) : ¬ T' ⊆ T := fun s => nm (eq_of_subset_of_card_le s (min _ m) ▸ m)
    refine ih (fun T' m v => (mem_insert.1 (up T' (mem_insert_of_mem m) v)).resolve_left fun e => ns T' m (e ▸ subset_insert _ _)) y ?_ y2
    rw [sup_insert, AddSubgroup.mem_sup] at hy
    obtain ⟨_, ⟨x, rfl⟩, z, hz, rfl⟩ := hy
    refine add_mem ?_ hz
    have z2 (u) : z.2 T u = 0 := by
      refine Finset.sup_le (a := (AddMonoidHom.mk' (fun z : Y × (Finset V → (∀ v, U v) → X) => z.2 T u) fun _ _ => rfl).ker) ?_ hz
      rintro T' m _ ⟨x, rfl⟩
      obtain ⟨v, h1, h2⟩ := not_subset.1 (ns T' m)
      exact smul_eq_zero_of_left (prod_eq_zero (mem_univ v) (by simp [θ, h1, h2])) _
    refine Submodule.smul_induction_on (flat T x fun u => by simpa +contextual [z2, k, θ] using congrFun₂ y2 T u) ?_
      fun x y hx hy => by rw [map_add]; exact add_mem hx hy
    rintro r hr x -
    simp only [annIdeal, ← Ideal.span_iUnion] at hr
    induction hr using Submodule.span_induction generalizing x with
    | zero => rw [zero_smul, map_zero]; exact zero_mem _
    | add _ _ _ _ h h' => rw [add_smul, map_add]; exact add_mem (h x) (h' x)
    | smul b r _ h => rw [smul_eq_mul, mul_comm, mul_smul]; exact h _
    | mem r h =>
      obtain ⟨v, h⟩ := Set.mem_iUnion.1 h
      split_ifs at h with m
      · obtain ⟨u, rfl⟩ := h; rw [k1 T v m]; exact zero_mem _
      · rw [Set.mem_singleton_iff.1 h, k2 T v m]
        exact le_sup (f := fun T => (k T).range) ((mem_insert.1 (up T (mem_insert_self _ _) v)).resolve_left (by simpa)) ⟨_, rfl⟩
end

open MonoidAlgebra
variable {V R G M : Type} [CommRing R] [CommGroup G] [AddCommGroup M] [Module R M]

variable (R) in
def linearExtension₂ (F : G → M) : MonoidAlgebra R G →+ M := .mk' (fun a => Finsupp.linearCombination R F a.coeff) (by simp)

@[simp] theorem lext_single_eq_smul (F : G → M) (g) (r : R) : linearExtension₂ R F (single g r) = r • F g := by simp [linearExtension₂]

variable (R) in
def cutTo (Z : Set G) : MonoidAlgebra R G →+ MonoidAlgebra R G := linearExtension₂ R fun g => if g ∈ Z then single g 1 else 0

@[simp] theorem cutTo_single (Z : Set G) (g) (r : R) : cutTo R Z (single g r) = if g ∈ Z then single g r else 0 := by simp [cutTo]

theorem cutTo_mul {Z Z' : Set G} {g : G} (h : ∀ x, g * x ∈ Z ↔ x ∈ Z') (a) : cutTo R Z (single g 1 * a) = single g 1 * cutTo R Z' a := by
  induction a using MonoidAlgebra.induction_linear <;> simp [mul_add, *]

variable (R) in
def cutCommutant (Z : Set G) : Subring (MonoidAlgebra R G) where
  carrier := {r | ∀ a, cutTo R Z (r * a) = r * cutTo R Z a}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by simp +contextual [add_mul]
  mul_mem' := by simp +contextual [mul_assoc]
  neg_mem' := by simp

variable (R) (H : Subgroup G) [Fintype H]

def nrm : MonoidAlgebra R G := ∑ u : H, single u.1 1

theorem mul_nrm (u : H) : (1 - single u.1 1) * nrm R H = 0 := by
  rw [sub_mul, one_mul, sub_eq_zero, nrm, mul_sum]
  exact (Fintype.sum_equiv (Equiv.mulLeft u) _ _ (by simp)).symm

variable [Fintype V] (I : V → Subgroup G) [∀ v, Fintype (I v)]

theorem mem_annIdeal (ind : ∀ v, ∃ q : G →* G, ∀ w, ∀ u ∈ I w, q u = if w = v then u else 1) (T : Finset V) (x : MonoidAlgebra R G)
    (h : ∀ u : ∀ v, I v, (∏ v, if v ∈ T then nrm R (I v) else 1 - single (u v).1 1) * x = 0) :
    x ∈ ⨆ v, annIdeal (fun v (u : I v) => 1 - single u.1 1) (fun v => nrm R (I v)) T v := by
  rw [← sup_univ_eq_iSup]
  generalize (univ : Finset V) = A at h
  induction A using Finset.induction_on generalizing x with
  | empty => simpa using h 1
  | insert v A nm ih =>
    replace ih (u : I v) := ih ((if v ∈ T then nrm R (I v) else 1 - single u.1 1) * x) fun w => by
      rw [← h (Function.update w v u), prod_insert nm, ← mul_assoc, mul_comm (A.prod _), Function.update_self]
      congr 2
      exact prod_congr rfl fun i m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m nm)]
    obtain ⟨q, hq⟩ := ind v
    obtain ⟨Z, Z1, Z2⟩ : ∃ Z : Set G, (∀ w ≠ v, ∀ (u : I w) (g : G), u * g ∈ Z ↔ g ∈ Z) ∧ ∀ g : G, ∃ u₀ : I v, ∀ u : I v, u * g ∈ Z ↔ u = u₀ := by
      refine ⟨{g | q g = (q g : G ⧸ I v).out}, fun w n u g => by simp [hq w u u.2, n], fun g => ?_⟩
      obtain ⟨u₀, e⟩ := QuotientGroup.mk_out_eq_mul (I v) (q g)
      refine ⟨u₀, fun u => ?_⟩
      rw [Set.mem_setOf, map_mul, hq v u u.2, if_pos rfl, mul_comm, QuotientGroup.mk_mul_of_mem _ u.2, e]
      simp
    have tr : ∑ u : I v, single u.1⁻¹ 1 * cutTo R Z (single u.1 1 * x) = x := by
      clear h ih
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y a b => simp only [mul_add, map_add, sum_add_distrib, a, b]
      | single g r => obtain ⟨u, e⟩ := Z2 g; simp [e]
    rw [sup_insert]
    generalize e : A.sup (annIdeal (fun v (u : I v) => 1 - single u.1 1) (fun v => nrm R (I v)) T) = 𝔠 at ih
    have st (y) (hy : y ∈ 𝔠) : cutTo R Z y ∈ 𝔠 := by
      simp only [← e, Finset.sup_eq_iSup, annIdeal, ← Ideal.span_iUnion] at hy ⊢
      induction hy using Submodule.closure_induction with
      | zero => simp
      | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
      | smul_mem b r hr =>
        suffices r ∈ cutCommutant R Z by rw [smul_eq_mul, mul_comm, this]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span hr)
        obtain ⟨w, m, hr⟩ := Set.mem_iUnion₂.1 hr
        have c (u : I w) : single u.1 1 ∈ cutCommutant R Z := cutTo_mul (Z1 w (ne_of_mem_of_not_mem m nm) u)
        split_ifs at hr
        · obtain ⟨u, rfl⟩ := hr; exact sub_mem (one_mem _) (c u)
        · rw [Set.mem_singleton_iff.1 hr]; exact sum_mem fun u _ => c u
    by_cases m : v ∈ T <;> simp only [m, if_true, if_false, annIdeal] at ih ⊢
    · have : x = cutTo R Z (nrm R (I v) * x) - ∑ u : I v, (1 - single u.1⁻¹ 1) * cutTo R Z (single u.1 1 * x) := by
        simp only [sub_mul, sum_sub_distrib, tr, nrm, sum_mul, map_sum, one_mul, sub_sub_cancel]
      rw [this]
      exact sub_mem (Ideal.mem_sup_right (st _ (ih 1))) (Ideal.mem_sup_left (sum_mem fun u _ =>
        Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨u⁻¹, rfl⟩)))
    · have n : nrm R (I v) = ∑ u : I v, single u.1⁻¹ 1 := Fintype.sum_equiv (Equiv.inv _) _ _ (by simp)
      have : x = nrm R (I v) * cutTo R Z x - ∑ u : I v, single u.1⁻¹ 1 * cutTo R Z ((1 - single u.1 1) * x) := by
        simp only [sub_mul, map_sub, mul_sub, sum_sub_distrib, tr, n, sum_mul, one_mul, sub_sub_cancel]
      rw [this]
      exact sub_mem (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_right (sum_mem fun u _ => Ideal.mul_mem_left _ _ (st _ (ih u))))

end ArtinAllFields.Zeta.RankOneMeasure
