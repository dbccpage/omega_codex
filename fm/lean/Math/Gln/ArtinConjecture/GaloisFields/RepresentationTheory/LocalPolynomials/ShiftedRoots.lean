import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.CrossTerms
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc

def pairs {ι : Type} [Fintype ι] (M : ι → Multiset ℂ) : Multiset (ι × ℂ) :=
  (Finset.univ : Finset ι).val.bind fun j => (M j).map fun β => (j, β)

def paddedShiftedRoots {ι : Type} [Fintype ι] (n : ℕ) (M : ι → Multiset ℂ) (q : ℂ) (w : ι → ℂ) (i : Fin n) : ℂ :=
  if h : i.val < (pairs M).toList.length then
    ((pairs M).toList.get ⟨i.val, h⟩).2 * q ^ (w ((pairs M).toList.get ⟨i.val, h⟩).1) else 0

theorem pairs_card {ι : Type} [Fintype ι] (M : ι → Multiset ℂ) : (pairs M).card = ∑ j, (M j).card := by
  unfold pairs
  rw [Multiset.card_bind]
  simp only [Function.comp_def, Multiset.card_map]
  rfl

theorem pairs_sum {ι : Type} [Fintype ι] (M : ι → Multiset ℂ) (G : ι × ℂ → ℂ) :
    ((pairs M).map G).sum = ∑ j, ((M j).map fun β => G (j, β)).sum := by
  unfold pairs
  rw [Multiset.map_bind, Multiset.sum_bind, Finset.sum_eq_multiset_sum]
  simp [Multiset.map_map, Function.comp_def]

theorem list_pad_sum (L : List (ℂ)) (n : ℕ) (hn : L.length ≤ n) :
    ∑ i : Fin n, (if h : i.val < L.length then L.get ⟨i.val, h⟩ else 0) = L.sum := by
  set F : ℕ → ℂ := fun i => if h : i < L.length then L.get ⟨i, h⟩ else 0 with hF
  have e1 : ∑ i : Fin n, (if h : i.val < L.length then L.get ⟨i.val, h⟩ else 0) = ∑ i ∈ Finset.range n, F i :=
    Fin.sum_univ_eq_sum_range F n
  have e2 : ∑ i ∈ Finset.range n, F i = ∑ i ∈ Finset.range L.length, F i := by
    refine (Finset.sum_subset (Finset.range_mono hn) fun i _ hi => ?_).symm
    simp only [hF, Finset.mem_range] at hi ⊢; rw [dif_neg hi]
  have e3 : ∑ i ∈ Finset.range L.length, F i = ∑ i : Fin L.length, L.get i := by
    rw [← Fin.sum_univ_eq_sum_range F]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hF, dif_pos i.isLt]
  rw [e1, e2, e3, ← List.sum_ofFn, List.ofFn_get]

theorem sum_paddedShiftedRoots_pow {ι : Type} [Fintype ι] (n : ℕ) (M : ι → Multiset ℂ) (q : ℂ) (w : ι → ℂ)
    (hc : ∑ j, (M j).card ≤ n) (k : ℕ) (hk : 1 ≤ k) :
    ∑ i, paddedShiftedRoots n M q w i ^ k = ∑ j, ((M j).map fun β => (β * q ^ (w j)) ^ k).sum := by
  set L := (pairs M).toList with hL
  have hlen : L.length ≤ n := by rw [hL, Multiset.length_toList, pairs_card]; exact hc
  have e : ∀ i : Fin n, paddedShiftedRoots n M q w i ^ k =
      if h : i.val < (L.map fun p => (p.2 * q ^ (w p.1)) ^ k).length then
        (L.map fun p => (p.2 * q ^ (w p.1)) ^ k).get ⟨i.val, h⟩ else 0 := by
    intro i
    unfold paddedShiftedRoots
    rw [← hL]
    by_cases h : i.val < L.length
    · rw [dif_pos h, dif_pos (by simpa using h)]; simp
    · rw [dif_neg h, dif_neg (by simpa using h), zero_pow (by omega)]
  simp only [e]
  rw [list_pad_sum _ n (by simpa using hlen), ← pairs_sum M (fun p => (p.2 * q ^ (w p.1)) ^ k)]
  rw [hL, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]

theorem paddedShiftedRoots_eq_zero_or_exists {ι : Type} [Fintype ι] (n : ℕ) (M : ι → Multiset ℂ) (q : ℂ) (w : ι → ℂ) (i : Fin n) :
    paddedShiftedRoots n M q w i = 0 ∨ ∃ j, ∃ β ∈ M j, paddedShiftedRoots n M q w i = β * q ^ (w j) := by
  unfold paddedShiftedRoots
  by_cases h : i.val < (pairs M).toList.length
  · right
    rw [dif_pos h]
    set p := (pairs M).toList.get ⟨i.val, h⟩ with hp
    have hm : p ∈ pairs M := by
      rw [← Multiset.mem_toList, hp]; exact List.get_mem _ _
    unfold pairs at hm
    rw [Multiset.mem_bind] at hm
    obtain ⟨j, -, hj⟩ := hm
    rw [Multiset.mem_map] at hj
    obtain ⟨β, hβ, hpj⟩ := hj
    refine ⟨p.1, p.2, ?_, rfl⟩
    rw [← hpj]; exact hβ
  · left; rw [dif_neg h]

theorem differentiable_paddedShiftedRoots {ι : Type} [Fintype ι] (n : ℕ) (M : ι → Multiset ℂ) (q : ℂ) (hq : q ≠ 0) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E → ι → ℂ) (hw : ∀ j, Differentiable ℂ fun x => w x j) :
    Differentiable ℂ fun x => paddedShiftedRoots n M q (w x) := by
  rw [differentiable_pi]
  intro i
  unfold paddedShiftedRoots
  by_cases h : i.val < (pairs M).toList.length
  · simp only [dif_pos h]
    exact (hw _).const_cpow (Or.inl hq) |>.const_mul _
  · simp only [dif_neg h]; exact differentiable_const _

def entryMultiset₂ {n : ℕ} (y : Fin n → ℂ) : Multiset ℂ := (Finset.univ : Finset (Fin n)).val.map y

theorem sum_map_pow_entryMultiset {n : ℕ} (y : Fin n → ℂ) (k : ℕ) : ((entryMultiset₂ y).map (· ^ k)).sum = ∑ i, y i ^ k := by
  unfold entryMultiset₂; rw [Multiset.map_map]; rfl

theorem card_entryMultiset {n : ℕ} (y : Fin n → ℂ) : (entryMultiset₂ y).card = n := by unfold entryMultiset₂; simp

theorem exists_eq_of_mem_entryMultiset {n : ℕ} (y : Fin n → ℂ) (β : ℂ) (h : β ∈ entryMultiset₂ y) : ∃ i, y i = β := by
  unfold entryMultiset₂ at h; rw [Multiset.mem_map] at h; obtain ⟨i, -, hi⟩ := h; exact ⟨i, hi⟩

def yB (n q : ℕ) {sp : Prop} {m m' : ℕ} (B : Fin m' → PlaceSide sp → Multiset ℂ) (z : (Fin m → ℂ) × (Fin m' → ℂ))
    (s : PlaceSide sp) : Fin n → ℂ := paddedShiftedRoots n (fun j => B j s) (q : ℂ) (fun j => -z.2 j)
def xA (n q : ℕ) {sp : Prop} {m m' : ℕ} (A : Fin m → PlaceSide sp → Multiset ℂ) (z : (Fin m → ℂ) × (Fin m' → ℂ))
    (s : PlaceSide sp) : Fin n → ℂ := paddedShiftedRoots n (fun a => A a s) (q : ℂ) (fun a => -z.1 a)

theorem localCoeff_eq_sub_entryMultiset (n q : ℕ) {sp : Prop} {m m' : ℕ} (A : Fin m → PlaceSide sp → Multiset ℂ) (B : Fin m' → PlaceSide sp → Multiset ℂ)
    (hA : ∀ s, ∑ a, (A a s).card ≤ n) (hB : ∀ s, ∑ j, (B j s).card ≤ n) (z : (Fin m → ℂ) × (Fin m' → ℂ)) :
    PLc q A B z = fun s k => cR (fun s => entryMultiset₂ (yB n q B z s)) s k - cR (fun s => entryMultiset₂ (xA n q A z s)) s k := by
  funext s k
  unfold PLc cR
  rw [sum_map_pow_entryMultiset, sum_map_pow_entryMultiset, sub_div]
  congr 2
  · rw [yB, sum_paddedShiftedRoots_pow n _ _ _ (hB s) k k.pos]
  · rw [xA, sum_paddedShiftedRoots_pow n _ _ _ (hA s) k k.pos]

end ArtinGaloisProofs.a12_l7n_triv7
