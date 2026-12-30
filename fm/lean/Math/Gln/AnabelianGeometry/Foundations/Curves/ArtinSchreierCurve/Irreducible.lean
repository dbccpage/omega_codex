import Mathlib

namespace PadicSections
namespace G

open Polynomial

theorem mem_range_zmodCastHom_of_pow_eq {E : Type} [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p] (u : E)
    (hu : u ^ p = u) : u ∈ (ZMod.castHom (dvd_refl p) E).range := by
  classical
  by_contra hn
  set ι := ZMod.castHom (dvd_refl p) E
  have hinj : Function.Injective ι := ι.injective
  set Q : E[X] := X ^ p - X
  have hp2 : 1 < p := hp.out.one_lt
  have hQ0 : Q ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)] at this
    simp at this; omega
  have hQdeg : Q.natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)]; simp
  set s : Finset E := insert u (Finset.univ.image ι)
  have hs : s ⊆ Q.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hQ0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hu
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      rw [← map_pow, ZMod.pow_card]
  have hcard : s.card = p + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      ZMod.card]
    intro h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    exact hn ⟨i, rfl⟩
  have h1 := Finset.card_le_card hs
  have h2 := Multiset.toFinset_card_le Q.roots
  have h3 := card_roots' Q
  omega

end G
end PadicSections

namespace PadicSections
namespace G
open Polynomial

theorem monic_X_pow_sub_X_sub_C {L : Type} [Field L] (p : ℕ) (hp : 2 ≤ p) (a : L) :
    (X ^ p - X - C a : L[X]).Monic := by
  rw [sub_sub]
  refine monic_X_pow_sub ?_
  have h1 : (X + C a : L[X]).degree ≤ 1 :=
    (degree_add_le _ _).trans (max_le degree_X_le ((degree_C_le).trans (by decide)))
  exact lt_of_le_of_lt h1 (by exact_mod_cast (show 1 < p by omega))

theorem natDegree_X_pow_sub_X_sub_C {L : Type} [Field L] (p : ℕ) (hp : 2 ≤ p) (a : L) :
    (X ^ p - X - C a : L[X]).natDegree = p := by
  rw [sub_sub, natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · rw [natDegree_X_pow]
    refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
    simp; omega

theorem artinSchreier_exists_root_of_dvd_key {L : Type} [Field L] (p : ℕ) [hp : Fact p.Prime] [CharP L p] (a : L)
    (f : L[X]) (hfm : f.Monic) (hdvd : f ∣ (X ^ p - X - C a : L[X])) (hd0 : 0 < f.natDegree)
    (hdp : f.natDegree < p) : ∃ c : L, c ^ p - c = a := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  set P : L[X] := X ^ p - X - C a with hPdef
  set E := SplittingField P
  set ι := algebraMap L E
  have : CharP E p := charP_of_injective_algebraMap ι.injective p
  have hP0 : P ≠ 0 := (monic_X_pow_sub_X_sub_C p hp2 a).ne_zero
  have hPs : (P.map ι).Splits := SplittingField.splits P
  have hPm0 : P.map ι ≠ 0 := Polynomial.map_ne_zero hP0
  have hfs : (f.map ι).Splits := hPs.of_dvd hPm0 (Polynomial.map_dvd _ hdvd)
  set m := (f.map ι).roots
  have hcard : Multiset.card m = f.natDegree := by
    rw [← hfs.natDegree_eq_card_roots, natDegree_map]
  obtain ⟨g, hg⟩ := hdvd
  have hroot : ∀ x ∈ m, x ^ p - x - ι a = 0 := by
    intro x hx
    have hx' := (mem_roots (Polynomial.map_ne_zero hfm.ne_zero)).1 hx
    have e := congrArg (fun q => eval x (q.map ι)) hg
    simp only [Polynomial.map_mul, eval_mul] at e
    rw [IsRoot.def] at hx'
    rw [hx', zero_mul] at e
    have e' : eval x (map ι (X ^ p - X - C a)) = 0 := e
    simpa using e'
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card m)
  set R := ι.range
  have hcast : ZMod.castHom (dvd_refl p) E = ι.comp (ZMod.castHom (dvd_refl p) L) :=
    Subsingleton.elim _ _
  have hdiff : ∀ x ∈ m, x - r ∈ R := by
    intro x hx
    have h1 : (x - r) ^ p = x - r := by
      rw [sub_pow_char]
      have := hroot x hx; have := hroot r hr
      linear_combination (hroot x hx) - (hroot r hr)
    obtain ⟨i, hi⟩ := mem_range_zmodCastHom_of_pow_eq p (x - r) h1
    rw [← hi, hcast]
    exact ⟨_, rfl⟩
  have hsum : m.sum ∈ R := by
    have := hfs.nextCoeff_eq_neg_sum_roots_of_monic (hfm.map ι)
    rw [nextCoeff_map ι.injective] at this
    have e : m.sum = ι (-f.nextCoeff) := by rw [map_neg, this, neg_neg]
    rw [e]; exact ⟨_, rfl⟩
  have hsub : (m.map fun x => x - r).sum ∈ R :=
    Subring.multiset_sum_mem _ _ (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      exact hdiff x hx)
  have hmul : (f.natDegree : E) * r ∈ R := by
    have e : (m.map fun x => x - r).sum = m.sum - (f.natDegree : E) * r := by
      rw [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
        hcard, nsmul_eq_mul]
    have := R.sub_mem hsum hsub
    rw [e, sub_sub_cancel] at this
    exact this
  have hd : (f.natDegree : L) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff L p]
    intro h; exact absurd (Nat.le_of_dvd hd0 h) (by omega)
  obtain ⟨w, hw⟩ := hmul
  refine ⟨(f.natDegree : L)⁻¹ * w, ?_⟩
  apply ι.injective
  have hr' : ι ((f.natDegree : L)⁻¹ * w) = r := by
    rw [map_mul, hw, map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀, one_mul]
    rw [← map_natCast ι]; exact (map_ne_zero ι).2 hd
  rw [map_sub, map_pow, hr']
  exact sub_eq_zero.1 (hroot r hr)

theorem irreducible_X_pow_char_sub_X_sub_C {L : Type} [Field L] (p : ℕ) [hp : Fact p.Prime] [CharP L p] (a : L)
    (h : ∀ c : L, c ^ p - c ≠ a) : Irreducible (X ^ p - X - C a : L[X]) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hm := monic_X_pow_sub_X_sub_C p hp2 a
  rw [hm.irreducible_iff_natDegree]
  refine ⟨?_, ?_⟩
  · intro h1
    have := congrArg natDegree h1
    rw [natDegree_X_pow_sub_X_sub_C p hp2 a, natDegree_one] at this
    omega
  · intro f g hf hg hfg
    by_contra hne
    simp only [not_or] at hne
    have hsum : f.natDegree + g.natDegree = p := by
      rw [← hf.natDegree_mul hg, hfg, natDegree_X_pow_sub_X_sub_C p hp2 a]
    obtain ⟨c, hc⟩ := artinSchreier_exists_root_of_dvd_key p a f hf ⟨g, hfg.symm⟩ (Nat.pos_of_ne_zero hne.1) (by omega)
    exact h c hc

end G
end PadicSections
