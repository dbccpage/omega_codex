import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Laurent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
open Finset Polynomial

variable {k : Type} [Field k] (T : Trait k)

structure Discs (B : Finset T.K) (m : ℕ) where
  centres : Finset T.K
  radius : T.K → T.K
  radius_ne : ∀ θ ∈ centres, radius θ ≠ 0
  radius_le : ∀ θ, ∀ a ∈ B, T.abs (radius θ) ≤ T.abs (θ - a)
  sub_radius : ∀ θ, θ - radius θ ∈ B
  apart : ∀ θ ∈ centres, ∀ θ' ∈ centres, θ ≠ θ' → T.abs (radius θ) ≤ T.abs (θ - θ')
  roots : ∀ z ∈ (∏ a ∈ B, (X - C a)).derivative.roots, ∃ θ ∈ centres, T.abs (z - θ) < T.abs (radius θ)
  many : ∀ θ ∈ centres, ∃ s ⊆ centres, #s = m ∧
    ∀ θ' ∈ s, T.abs (θ - θ') ≤ T.abs (radius θ) ∧ T.abs (radius θ') = T.abs (radius θ)

theorem exists_far (z r : T.K) (S : Finset T.K) :
    ∃ w, T.abs (w - z) ≤ T.abs r ∧ ∀ a ∈ S, T.abs r ≤ T.abs (w - a) := by
  by_contra! H
  choose a ha h using fun i : ℕ => H (z + (i + 1 : ℕ) * r) (by simp [-Nat.cast_add, T.abs_natCast])
  obtain ⟨i, j, lt, e⟩ := S.finite_toSet.exists_lt_map_eq_of_forall_mem ha
  refine (T.abs.map_sub_lt (h j) (h i)).ne ?_
  rw [← one_mul (T.abs r), ← T.abs_natCast (Nat.sub_ne_zero_of_lt lt), ← map_mul, e]
  congr 1
  push_cast [lt.le]
  ring

theorem nonempty_discs {B : Finset T.K} (hB : B.Nonempty) (m : ℕ) : Nonempty (Discs T B m) := by
  classical
  have tri (a b c : T.K) : T.abs (a - c) ≤ max (T.abs (a - b)) (T.abs (b - c)) := by
    simpa using T.abs.map_add (a - b) (b - c)
  have swap := T.abs.map_sub_swap
  choose b hb le using fun θ => B.exists_min_image (fun a => T.abs (θ - a)) hB
  let r (θ) := T.abs (θ - b θ)
  have lip (z w) : r z ≤ max (T.abs (z - w)) (r w) := (le z _ (hb w)).trans (tri ..)
  have near {z w} (h : T.abs (z - w) < r z) : r w = r z :=
    ((lip w z).trans (max_le (swap z w ▸ h.le) le_rfl)).antisymm ((le_max_iff.1 (lip z w)).resolve_left h.not_ge)
  obtain ⟨c, c₁, c₂⟩ : ∃ c : T.K → T.K, (∀ z, 0 < r z → T.abs (z - c z) < r z) ∧
      ∀ z w, T.abs (z - w) < r z → c w = c z := by
    refine ⟨fun z => Classical.epsilon fun w => T.abs (z - w) < r z, fun z h =>
      Classical.epsilon_spec (p := fun w => T.abs (z - w) < r z) ⟨z, by simpa⟩, fun z w h => congrArg _ ?_⟩
    ext u
    rw [near h]
    exact ⟨fun a => (tri ..).trans_lt (max_lt h a), fun a => (tri ..).trans_lt (max_lt (swap z w ▸ h) a)⟩
  let R := (∏ a ∈ B, (X - C a)).derivative.roots.toFinset
  have pos (z) (hz : z ∈ R) : 0 < r z := T.abs.pos_iff.2 fun e =>
    (separable_prod_X_sub_C_iff' (f := fun a => a) (s := B) |>.2 fun _ _ _ _ => id).aeval_derivative_ne_zero (x := z)
      (by rw [map_prod]; exact prod_eq_zero (hb z) (by simpa)) (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hz))
  have inf (z) (hz : z ∈ R) : {θ | c θ = θ ∧ T.abs (z - θ) ≤ r z ∧ r θ = r z}.Infinite := fun H => by
    obtain ⟨w, h₁, h₂⟩ := exists_far T z (z - b z) (B ∪ H.toFinset)
    have e : r w = r z := ((lip w z).trans (max_le h₁ le_rfl)).antisymm (h₂ _ (mem_union_left _ (hb w)))
    have h := c₁ w (e ▸ pos z hz)
    exact (h.trans_eq e).not_ge (h₂ _ (mem_union_right _ (H.mem_toFinset.2
      ⟨c₂ _ _ h, (tri ..).trans (max_le (swap w z ▸ h₁) (e ▸ h.le)), (near h).trans e⟩)))
  choose! s hs card using fun z hz => (inf z hz).exists_subset_card_eq m
  have mem (θ) (h : θ ∈ R.biUnion fun z => insert (c z) (s z)) : ∃ z ∈ R, c θ = θ ∧ T.abs (z - θ) ≤ r z ∧ r θ = r z := by
    obtain ⟨z, hz, h⟩ := mem_biUnion.1 h
    have a := c₁ z (pos z hz)
    rcases mem_insert.1 h with rfl | h
    exacts [⟨z, hz, c₂ _ _ a, a.le, near a⟩, ⟨z, hz, hs z hz h⟩]
  refine ⟨R.biUnion fun z => insert (c z) (s z), fun θ => θ - b θ, fun θ h => ?_, le, by simpa, fun θ h θ' h' ne => ?_,
    fun z hz => ?_, fun θ h => ?_⟩
  · obtain ⟨z, hz, -, -, e⟩ := mem θ h
    exact T.abs.pos_iff.1 ((pos z hz).trans_eq e.symm)
  · obtain ⟨-, -, e, -⟩ := mem θ h
    obtain ⟨-, -, e', -⟩ := mem θ' h'
    exact not_lt.1 fun lt => ne (by rw [← e, ← c₂ _ _ lt, e'])
  · have hz := Multiset.mem_toFinset.2 hz
    have a := c₁ z (pos z hz)
    exact ⟨c z, mem_biUnion.2 ⟨z, hz, mem_insert_self ..⟩, a.trans_eq (near a).symm⟩
  · obtain ⟨z, hz, -, a, e⟩ := mem θ h
    exact ⟨s z, fun _ h => mem_biUnion.2 ⟨z, hz, mem_insert_of_mem h⟩, card z hz, fun θ' h =>
      ⟨((tri ..).trans (max_le (swap z θ ▸ a) (hs z hz h).2.1)).trans e.ge, (hs z hz h).2.2.trans e.symm⟩⟩

variable {T}

theorem exists_eq_div {a b : T.K} (h : T.abs a ≤ T.abs b) : ∃ c : T.O, algebraMap T.O T.K c = a / b :=
  T.abs_le_one_iff.1 (by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)

namespace Discs
variable {B : Finset T.K} {m : ℕ} (D : Discs T B m) {θ : T.K}

theorem notMem (h : θ ∈ D.centres) : θ ∉ B := fun hB => D.radius_ne θ h (by simpa using D.radius_le θ θ hB)

theorem valuation_le_one {F : Type} [Field F] [Algebra T.K F] {ν : Valuation F T.Value}
    (hν : ∀ a, ν (algebraMap T.K F a) = T.abs a) {y : F}
    (h : ν (∑ θ ∈ D.centres, algebraMap T.K F (D.radius θ) / (y - algebraMap T.K F θ)) ≤ 1) (hθ : θ ∈ D.centres) :
    ν (algebraMap T.K F (D.radius θ) / (y - algebraMap T.K F θ)) ≤ 1 := by
  classical
  have le {θ} (h : T.abs (D.radius θ) ≤ ν (y - algebraMap T.K F θ)) :
      ν (algebraMap T.K F (D.radius θ) / (y - algebraMap T.K F θ)) ≤ 1 := by
    rw [map_div₀, hν]; exact div_le_one_of_le₀ h zero_le
  refine (le_or_gt _ _).elim le fun lt => ?_
  rw [eq_sub_of_add_eq (add_sum_erase _ (fun θ => algebraMap T.K F (D.radius θ) / (y - algebraMap T.K F θ)) hθ)]
  refine ν.map_sub_le h (ν.map_sum_le fun θ' h' => le ?_)
  obtain ⟨ne, h'⟩ := mem_erase.1 h'
  rw [← sub_add_sub_cancel y (algebraMap T.K F θ), ← map_sub, ν.map_add_eq_of_lt_right] <;> rw [hν]
  exacts [(D.apart _ h' _ hθ ne).trans_eq (T.abs.map_sub_swap ..), lt.trans_le (D.apart _ hθ _ h' ne.symm)]

theorem regular_of_one_lt {z : T.K} (h : 1 < T.abs (∑ θ ∈ D.centres, D.radius θ / (z - θ))) :
    z ∉ B ∧ ∑ θ ∈ D.centres, D.radius θ / (z - θ) / (z - θ) ≠ 0 := by
  classical
  obtain ⟨θ, hθ, h⟩ : ∃ θ ∈ D.centres, 1 < T.abs (D.radius θ / (z - θ)) := by
    contrapose! h; exact T.abs.map_sum_le h
  have pos : 0 < T.abs (z - θ) := T.abs.pos_iff.2 fun e => by simp [e] at h
  have lt : T.abs (z - θ) < T.abs (D.radius θ) := by rwa [map_div₀, one_lt_div₀ pos] at h
  refine ⟨fun hz => lt.not_ge ((D.radius_le θ z hz).trans_eq (T.abs.map_sub_swap ..)), T.abs.pos_iff.1 ?_⟩
  rw [T.abs.map_sum_eq_of_lt hθ, map_div₀]
  · exact div_pos (one_pos.trans h) pos
  intro θ' h'
  obtain ⟨h', ne⟩ : θ' ∈ D.centres ∧ θ' ≠ θ := by simpa using h'
  have far := lt.trans_le (D.apart _ hθ _ h' ne.symm)
  have e : T.abs (z - θ') = T.abs (θ - θ') := by rw [← T.abs.map_add_eq_of_lt_right far, sub_add_sub_cancel]
  rw [map_div₀, map_div₀, map_div₀ _ (_ / _), e]
  exact div_lt_div₀ ((div_le_one_of_le₀ ((D.apart _ h' _ hθ ne).trans_eq (T.abs.map_sub_swap ..)) zero_le).trans_lt h)
    far.le zero_le pos

def critical (θ : T.K) : Multiset T.K :=
  (∏ a ∈ B, (X - C a)).derivative.roots.filter fun z => T.abs (z - θ) < T.abs (D.radius θ)

theorem le_sum_card_critical : #B - 1 ≤ ∑ θ ∈ D.centres, (D.critical θ).card := by
  classical
  rw [← Multiset.card_sum, ← natDegree_finsetProd_X_sub_C_eq_card B fun a => a, ← natDegree_derivative,
    (IsAlgClosed.splits _).natDegree_eq_card_roots]
  refine Multiset.card_le_card (Multiset.le_iff_count.2 fun z => ?_)
  by_cases hz : z ∈ (∏ a ∈ B, (X - C a)).derivative.roots
  · obtain ⟨θ, hθ, h⟩ := D.roots z hz
    refine le_trans ?_ (Multiset.count_le_of_le z (single_le_sum (fun _ _ => zero_le) hθ))
    rw [critical, Multiset.count_filter_of_pos (by exact h)]
  · simp only [Multiset.count_eq_zero.2 hz, zero_le]

theorem exists_polynomial (hθ : θ ∈ D.centres) : ∃ (q : T.O[X]) (c : T.K),
    q.map (algebraMap T.O T.K) = C c * (∏ a ∈ B, (X - C a)).comp (C (D.radius θ) * X + C θ) ∧
      (q.map (T.special : T.O →+* k)).eval 0 = 1 ∧ (q.map (T.special : T.O →+* k)).derivative ≠ 0 ∧
        X ^ (D.critical θ).card ∣ (q.map (T.special : T.O →+* k)).derivative := by
  choose! ε hε using fun a ha => exists_eq_div (D.radius_le θ a ha)
  have ne := D.radius_ne θ hθ
  let q := ∏ a ∈ B, (C (ε a) * X + 1)
  have e : q.map (algebraMap T.O T.K) =
      C (∏ a ∈ B, (θ - a)⁻¹) * (∏ a ∈ B, (X - C a)).comp (C (D.radius θ) * X + C θ) := by
    rw [Polynomial.map_prod, map_prod, Polynomial.prod_comp, ← prod_mul_distrib]
    refine prod_congr rfl fun a ha => Polynomial.funext fun t => ?_
    have := sub_ne_zero.2 (ne_of_mem_of_not_mem ha (D.notMem hθ)).symm
    simp [hε a ha]
    field
  have one : (q.map (T.special : T.O →+* k)).eval 0 = 1 := by simp [q, Polynomial.map_prod, eval_prod]
  have := (algebraMap k T.K).charZero
  refine ⟨q, _, e, one, fun h => ?_, ?_⟩
  · have : ε (θ - D.radius θ) = 1 := IsFractionRing.injective T.O T.K (by simp [hε _ (D.sub_radius θ), ne])
    have zero : (q.map (T.special : T.O →+* k)).eval (-1) = 0 := by
      rw [Polynomial.map_prod, eval_prod]; exact prod_eq_zero (D.sub_radius θ) (by simp [this])
    rw [eq_C_of_derivative_eq_zero h, eval_C] at one zero
    exact one_ne_zero (one.symm.trans zero)
  choose! ζ hζ using fun z (hz : z ∈ D.critical θ) => exists_eq_div (Multiset.mem_filter.1 hz).2.le
  have : ((D.critical θ).map fun z => X - C (ζ z)).prod ∣ q.derivative := by
    rw [← map_dvd_map _ (IsFractionRing.injective T.O T.K) (monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _),
      ← derivative_map, e, derivative_C_mul, derivative_comp]
    refine ((Dvd.dvd.trans ?_ (_root_.map_dvd (compRingHom _) ((Multiset.prod_dvd_prod_of_le (Multiset.map_le_map
      (show D.critical θ ≤ _ from Multiset.filter_le ..))).trans (prod_multiset_X_sub_C_dvd _)))).mul_left _).mul_left _
    rw [Polynomial.map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine Multiset.prod_dvd_prod_of_dvd _ _ fun z hz => ⟨C (D.radius θ), Polynomial.funext fun t => ?_⟩
    simp [hζ z hz]
    field
  rw [derivative_map]
  refine .trans (dvd_of_eq ?_) (Polynomial.map_dvd _ this)
  rw [Polynomial.map_multiset_prod, Multiset.map_map, ← Multiset.prod_replicate, ← Multiset.map_const']
  refine congrArg _ (Multiset.map_congr rfl fun z hz => ?_)
  have : T.special (ζ z) = 0 := by
    rw [← T.abs_lt_one_iff, hζ z hz, map_div₀, div_lt_one₀ (T.abs.pos_iff.2 ne)]
    exact (Multiset.mem_filter.1 hz).2
  simp [this]

end Discs
end MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
