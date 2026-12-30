import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerMatching.Statements

noncomputable section

namespace PadicSections
namespace G
namespace ConstantSubfieldAlgClosed

open Polynomial

variable {F : Type} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP (HE.Cl F) p]

omit hp [CharP (HE.Cl F) p] in
theorem iter {x : HE.Cl F} {a : ℕ} (hx : x ^ (p ^ a) = x) (t : ℕ) : x ^ (p ^ (a * t)) = x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

def kSub : Subfield (HE.Cl F) where
  carrier := HE.kSet (K := F) p
  mul_mem' := by
    rintro x y ⟨a, ha, hxa⟩ ⟨b, hb, hyb⟩
    refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [mul_pow, iter p hxa b, mul_comm a b, iter p hyb a]
  one_mem' := ⟨1, le_rfl, one_pow _⟩
  add_mem' := by
    rintro x y ⟨a, ha, hxa⟩ ⟨b, hb, hyb⟩
    refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [add_pow_char_pow, iter p hxa b, mul_comm a b, iter p hyb a]
  zero_mem' := ⟨1, le_rfl, by rw [pow_one, zero_pow hp.out.ne_zero]⟩
  neg_mem' := by
    rintro x ⟨a, ha, hxa⟩
    refine ⟨a, ha, ?_⟩
    rw [← zero_sub, sub_pow_char_pow, hxa, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  inv_mem' := by
    rintro x ⟨a, ha, hxa⟩
    exact ⟨a, ha, by rw [inv_pow, hxa]⟩

theorem mem_kSub {x : HE.Cl F} : x ∈ kSub (F := F) p ↔ x ∈ HE.kSet (K := F) p := Iff.rfl

theorem pow_inj {x z : HE.Cl F} (e : ℕ) (h : x ^ (p ^ e) = z ^ (p ^ e)) : x = z := by
  have h2 : (x - z) ^ (p ^ e) = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.1 h2)

theorem eval_frob (f : (HE.Cl F)[X]) {a : ℕ} (hc : ∀ n, f.coeff n ^ (p ^ a) = f.coeff n)
    (s : HE.Cl F) : f.eval (s ^ (p ^ a)) = (f.eval s) ^ (p ^ a) := by
  have hg : ∀ z : HE.Cl F, iterateFrobenius (HE.Cl F) p a z = z ^ (p ^ a) :=
    fun z => iterateFrobenius_def _ _ _
  have hmap : f.map (iterateFrobenius (HE.Cl F) p a) = f := by
    ext n; rw [coeff_map, hg, hc]
  rw [← hg, ← hg, ← eval₂_hom, ← eval_map, hmap]


theorem root_mem (f : (HE.Cl F)[X]) (hf : f ≠ 0) (hc : ∀ n, f.coeff n ∈ HE.kSet (K := F) p)
    (r : HE.Cl F) (hr : f.eval r = 0) : r ∈ HE.kSet (K := F) p := by
  classical
  choose e he hce using hc
  set a := ∏ n ∈ f.support, e n with ha
  have ha1 : 1 ≤ a := by
    rw [ha, Nat.one_le_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 (fun n _ => by have := he n; omega)
  have hca : ∀ n, f.coeff n ^ (p ^ a) = f.coeff n := by
    intro n
    by_cases hn : n ∈ f.support
    · obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem e hn
      rw [← ha] at ht
      rw [ht, iter p (hce n) t]
    · rw [notMem_support_iff.1 hn, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  have hroot : ∀ k : ℕ, f.eval (r ^ (p ^ (a * k))) = 0 := by
    intro k
    induction k with
    | zero => simpa using hr
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, pow_mul, eval_frob p f hca, ih, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  have hni : ¬ Function.Injective (fun k : ℕ => r ^ (p ^ (a * k))) := by
    intro hinj
    have hinf := Set.infinite_of_injective_forall_mem (s := (f.roots.toFinset : Set (HE.Cl F))) hinj
      (fun k => by
        simp only [Finset.mem_coe, Multiset.mem_toFinset]
        exact (mem_roots hf).2 (hroot k))
    exact hinf (Finset.finite_toSet _)
  obtain ⟨k, m, hkm, hne⟩ : ∃ k m : ℕ, r ^ (p ^ (a * k)) = r ^ (p ^ (a * m)) ∧ k ≠ m := by
    by_contra hcon
    exact hni (fun k m h => by
      by_contra hc
      exact hcon ⟨k, m, h, hc⟩)
  have key : ∀ k m : ℕ, k < m → r ^ (p ^ (a * k)) = r ^ (p ^ (a * m)) →
      r ∈ HE.kSet (K := F) p := by
    intro k m hlt h
    refine ⟨a * (m - k), Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    have hsplit : p ^ (a * m) = p ^ (a * (m - k)) * p ^ (a * k) := by
      rw [← pow_add]; congr 1
      rw [← Nat.mul_add]; congr 1; omega
    rw [hsplit, pow_mul r (p ^ (a * (m - k))) (p ^ (a * k))] at h
    exact (pow_inj p (a * k) h).symm
  rcases lt_or_gt_of_ne hne with h | h
  · exact key k m h hkm
  · exact key m k h hkm.symm

instance isAlgClosed : IsAlgClosed (kSub (F := F) p) := by
  refine IsAlgClosed.of_exists_root _ (fun f hm hirr => ?_)
  have hdeg : (f.map (kSub (F := F) p).subtype).degree ≠ 0 := by
    rw [degree_map]; exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
  have hmem := root_mem p (f.map (kSub (F := F) p).subtype) (Polynomial.map_ne_zero hm.ne_zero)
    (fun n => by rw [coeff_map]; exact (f.coeff n).2) r hr
  refine ⟨⟨r, hmem⟩, ?_⟩
  have h0 : (kSub (F := F) p).subtype (f.eval ⟨r, hmem⟩) = 0 := by
    rw [← eval₂_hom, ← eval_map]; exact hr
  exact (injective_iff_map_eq_zero _).1 Subtype.val_injective _ h0

end ConstantSubfieldAlgClosed
end G
end PadicSections
