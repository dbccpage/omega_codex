import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.JointDefs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}
  {R R' M : Type} [CommRing R] [CommRing R'] [CommGroup M] {N : ℕ} {v : S.primes} {x : Pt O (S.Tor (n + 1)) R} {t : Fin n → R} {K : Ideal R} {a : S.H}
open Fld.Lev

def cut (k : ℕ) (a : S.H) : S.Tor N := fun l => if k ≤ l.1 then a else 1

theorem emb_cut (i : Fin N) : S.emb i a = cut i a / cut (i + 1) a := funext fun l => by
  change _ = cut i a l / cut (i + 1) a l
  simp only [Sd.emb_apply, cut]; split_ifs <;> first | omega | simp

theorem cut_top {k} (h : N ≤ k) : (cut k a : S.Tor N) = 1 := funext fun _ => if_neg (by omega)

theorem torusElementOfFamily_prod (I : Finset (Fin N)) : S.torusElementOfFamily (fun _ => I) a = ∏ i ∈ I, S.emb i a := by
  rw [torusElementOfFamily_const]
  refine funext fun l => Eq.trans ?_ (Finset.prod_apply l I fun i => S.emb i a).symm
  simp [Sd.emb_apply]

theorem exists_sep {P : Fin (n + 1) → Prop} {a c} (ha : P a) (hc : ¬ P c) : ∃ i : Fin n, ¬ (P i.castSucc ↔ P i.succ) := by
  by_contra h
  have k (i) : P 0 ↔ P i := Fin.induction .rfl (fun i e => e.trans (not_not.1 fun k => h ⟨i, k⟩)) i
  exact hc ((k c).1 ((k a).2 ha))

theorem exists_fam {x : Pt O (S.Tor N) R} [pr : K.IsPrime] (h : (S.bdry O N).map x ≤ K) :
    ∃ I : Finset (Fin N), (∃ i, i ∈ I) ∧ (∃ i, i ∉ I) ∧ ∀ a ∈ S.U, (x.chr (∏ i ∈ I, S.emb i a) : R) - 1 ∈ K := by
  obtain ⟨I, m, le⟩ := (pr.comap x).prod_le.1 (Ideal.map_le_iff_le_comap.1 h)
  obtain ⟨-, a, b⟩ := Finset.mem_filter.1 m
  rw [← Ideal.map_le_iff_le_comap, famIdeal, Pt.map_augIdeal, Ideal.span_le] at le
  exact ⟨I, Finset.nonempty_iff_ne_empty.2 a, not_forall.1 (mt Finset.eq_univ_of_forall b), fun a h => le ⟨_, ⟨a, h, torusElementOfFamily_prod I⟩, rfl⟩⟩

theorem mem_iff_chr {u} : (x.chr u : R) - 1 ∈ K ↔ (x.map (Ideal.Quotient.mk K)).chr u = 1 := (Units.ext_iff.trans Ideal.Quotient.eq).symm

variable (v x t) in
structure Cuts : Prop where
  det : ∀ a ∈ S.U, (x.chr (cut 0 a) : R) = 1
  dvd : ∀ i, ∀ a ∈ S.U, t i ∣ x.chr (cut (i + 1) a) - 1
  unit : ∀ i : Fin n, ∃ a : S.U₀, S.proj v a = 1 ∧ (x.chr (cut (i + 1) a.1) : R) - 1 ∣ t i

namespace Cuts
variable (h : Cuts v x t)
include h

theorem map (g : R →+* R') : Cuts v (x.map g) (g ∘ t) :=
  ⟨fun a m => by rw [Pt.coe_chr_map, h.det a m, map_one], fun i a m => by simpa using map_dvd g (h.dvd i a m),
    fun i => (h.unit i).imp fun a k => ⟨k.1, by simpa using map_dvd g k.2⟩⟩

theorem cut_eq (ha : a ∈ S.U) {k : ℕ} (m : ∀ i : Fin n, i + 1 = k → t i ∈ K) : (x.map (Ideal.Quotient.mk K)).chr (cut k a) = 1 := by
  obtain _ | k := k
  · rw [← mem_iff_chr, h.det a ha]; simp
  by_cases lt : k < n
  · exact mem_iff_chr.1 (K.mem_of_dvd (h.dvd ⟨k, lt⟩ a ha) (m _ rfl))
  · rw [cut_top (by omega), map_one]

theorem u_mem (ha : a ∈ S.U) {k : Fin (n + 1)} (m : ∀ i, k ≤ i.succ → t i ∈ K) : (x.chr (S.emb k a) : R) - 1 ∈ K := by
  rw [mem_iff_chr, emb_cut, map_div, h.cut_eq ha, h.cut_eq ha, div_one] <;> exact fun i e => m i (by rw [Fin.le_def, Fin.val_succ]; omega)

theorem exists_u (k : Fin n) (m : ∀ i > k, t i ∈ K) (ne : t k ∉ K) :
    ∃ a : S.U₀, S.proj v a = 1 ∧ (x.chr (S.emb k.succ a) : R) - 1 ∉ K ∧
      ∀ c ∈ S.U, (x.chr (S.emb k.succ c) : R) - 1 ∈ Ideal.span {(x.chr (S.emb k.succ a) : R) - 1} ⊔ K := by
  obtain ⟨a, one, d⟩ := h.unit k
  have key {K'} (le : K ≤ K') (e : (x.chr (S.emb k.succ a) : R) - 1 ∈ K') : t k ∈ K' := by
    rw [mem_iff_chr, emb_cut, map_div, div_eq_one] at e
    exact K'.mem_of_dvd d (mem_iff_chr.2 (e.trans (h.cut_eq a.2.1 fun i e => le (m i (by rw [Fin.val_succ] at e; omega)))))
  refine ⟨a, one, mt (key le_rfl) ne, fun c hc => h.u_mem hc fun i le => ?_⟩
  obtain rfl | lt := (Fin.succ_le_succ_iff.1 le).eq_or_lt
  exacts [key le_sup_right (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)), Ideal.mem_sup_right (m i lt)]

theorem t_mem {I : Finset (Fin (n + 1))} {i : Fin n} (sep : ¬ (i.castSucc ∈ I ↔ i.succ ∈ I)) (m : ∀ l ≠ i, t l ∈ K)
    (H : ∀ a ∈ S.U, (x.chr (∏ i ∈ I, S.emb i a) : R) - 1 ∈ K) : t i ∈ K := by
  obtain ⟨a, -, d⟩ := h.unit i
  refine K.mem_of_dvd d (mem_iff_chr.2 ?_)
  have := mem_iff_chr.1 (H a a.2.1)
  generalize hc : (x.map (Ideal.Quotient.mk K)).chr (cut (i + 1) a.1) = c
  have e (k : ℕ) : (x.map (Ideal.Quotient.mk K)).chr (cut k a.1) = if k = i + 1 then c else 1 := by
    split_ifs with e
    exacts [e ▸ hc, h.cut_eq a.2.1 fun l _ => m l (by omega)]
  have e (l) : (x.map (Ideal.Quotient.mk K)).chr (S.emb l a) = (if l = i.succ then c else 1) / if l = i.castSucc then c else 1 := by
    simp only [emb_cut, map_div, e, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Nat.add_right_cancel_iff]
  simp only [map_prod, e, Finset.prod_div_distrib, Finset.prod_ite_eq'] at this
  clear * - this sep
  split_ifs at this <;> simp_all

end Cuts
end ArtinAllFields.EisensteinContinuation₃.WildCollision
