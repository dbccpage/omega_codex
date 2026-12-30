import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeDefs
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

namespace NormalWordMaps

variable {g : ℕ} (hg : 1 ≤ g)

theorem normal_cons_t0 {l : List (SL g)} (h : SNormal hg l) :
    SNormal hg ((⟨0, hg⟩, true) :: l) := by
  cases l with
  | nil => simp [SNormal]
  | cons b e =>
    simp only [SNormal]
    exact ⟨fun h' => by simp at h', h⟩

theorem normal_of_not_mem : ∀ l : List (SL g), (⟨0, hg⟩, true) ∉ l → SNormal hg l
  | [], _ => by simp [SNormal]
  | [_], _ => by simp [SNormal]
  | a :: b :: e, h => by
    simp only [SNormal]
    refine ⟨fun h' => h (by rw [← h'.2]; simp), normal_of_not_mem (b :: e)
      (fun hm => h (List.mem_cons_of_mem _ hm))⟩

theorem normal_rep (k : ℕ) (L : List (SL g)) (hL : (⟨0, hg⟩, true) ∉ L) :
    SNormal hg (List.replicate k (⟨0, hg⟩, true) ++ L) := by
  induction k with
  | zero => simpa using normal_of_not_mem hg L hL
  | succ k ih => rw [List.replicate_succ, List.cons_append]; exact normal_cons_t0 hg ih

noncomputable def nu (μ : Multiset (SL g)) : List (SL g) :=
  List.replicate (μ.count (⟨0, hg⟩, true)) (⟨0, hg⟩, true) ++
    (μ.filter (· ≠ (⟨0, hg⟩, true))).toList

theorem nu_normal (μ : Multiset (SL g)) : SNormal hg (nu hg μ) :=
  normal_rep hg _ _ (by
    intro h
    rw [Multiset.mem_toList, Multiset.mem_filter] at h
    exact h.2 rfl)

theorem coe_nu (μ : Multiset (SL g)) : ((nu hg μ : List (SL g)) : Multiset (SL g)) = μ := by
  unfold nu
  rw [← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_toList, ← Multiset.filter_eq']
  exact Multiset.filter_add_not _ μ

theorem nu_inj : Function.Injective (nu hg) := fun a b h => by
  rw [← coe_nu hg a, ← coe_nu hg b, h]

theorem wt_const (w : ℕ) (l : List (SL g)) : listWeight (fun _ : SL g => w) l = w * l.length := by
  simp [listWeight, List.map_const', List.sum_replicate, mul_comm]

theorem fib_filter (v : IntWordComb (SL g)) (d : ℕ) (μ : Multiset (SL g)) :
    Finsupp.mapDomain (fun l : List (SL g) => (l : Multiset (SL g)))
        (v.filter (fun l => l.length = d)) μ =
      if Multiset.card μ = d then
        Finsupp.mapDomain (fun l : List (SL g) => (l : Multiset (SL g))) v μ else 0 := by
  refine Finsupp.induction_linear v ?_ ?_ ?_
  · rw [Finsupp.filter_zero]; simp
  · intro a b ha hb
    rw [Finsupp.filter_add, Finsupp.mapDomain_add, Finsupp.add_apply, ha, hb,
      Finsupp.mapDomain_add, Finsupp.add_apply]
    split_ifs <;> simp
  · intro l c
    rw [Finsupp.mapDomain_single]
    by_cases hl : l.length = d
    · rw [Finsupp.filter_single_of_pos (p := fun l : List (SL g) => l.length = d) hl, Finsupp.mapDomain_single]
      split_ifs with hμ
      · rfl
      · rw [Finsupp.single_apply, if_neg]
        intro h; apply hμ; rw [← h, Multiset.coe_card, hl]
    · rw [Finsupp.filter_single_of_neg (p := fun l : List (SL g) => l.length = d) hl, Finsupp.mapDomain_zero, Finsupp.zero_apply]
      split_ifs with hμ
      · rw [Finsupp.single_apply, if_neg]
        intro h; apply hl; rw [← Multiset.coe_card, h, hμ]
      · rfl

theorem fib_zero (v : IntWordComb (SL g)) :
    Finsupp.mapDomain (fun l : List (SL g) => (l : Multiset (SL g))) v 0 = v [] := by
  refine Finsupp.induction_linear v ?_ ?_ ?_
  · simp
  · intro a b ha hb
    rw [Finsupp.mapDomain_add, Finsupp.add_apply, ha, hb, Finsupp.add_apply]
  · intro l c
    rw [Finsupp.mapDomain_single, Finsupp.single_apply, Finsupp.single_apply]
    simp only [Multiset.coe_eq_zero]

theorem nu_apply (h : Multiset (SL g) →₀ ℤ) (l : List (SL g)) :
    Finsupp.mapDomain (nu hg) h l = if nu hg (l : Multiset (SL g)) = l then h l else 0 := by
  split_ifs with hl
  · conv_lhs => rw [← hl]
    rw [Finsupp.mapDomain_apply_of_injective (nu_inj hg)]
  · rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨μ, rfl⟩
    exact hl (by rw [coe_nu])

theorem coe_nu_map (h : Multiset (SL g) →₀ ℤ) :
    Finsupp.mapDomain (fun l : List (SL g) => (l : Multiset (SL g))) (Finsupp.mapDomain (nu hg) h) = h := by
  rw [← Finsupp.mapDomain_comp]
  have : ((fun l : List (SL g) => (l : Multiset (SL g))) ∘ nu hg) = id := funext fun μ => coe_nu hg μ
  rw [this, Finsupp.mapDomain_id]

end NormalWordMaps
end MagnusRankThree
end PadicSections
