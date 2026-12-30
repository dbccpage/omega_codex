import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharactersOnTheLine
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.LucasSequences
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
section
open Polynomial
noncomputable section
namespace DworkFamily.StickelbergerRootsOfUnity
variable {p m : ℕ} [Fact p.Prime]

lemma exists_ord (hm : m ∣ p - 1) : ∃ a : ZMod p, IsPrimitiveRoot a m := by
  have pp := (Fact.out : p.Prime)
  obtain ⟨e, he⟩ := hm
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have o : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
  have e0 : e ≠ 0 := by
    rintro rfl; have := pp.two_le; simp at he; omega
  have o2 : orderOf (g ^ e) = m := by
    rw [orderOf_pow_of_dvd e0 ⟨m, by rw [o, he, mul_comm]⟩, o, he, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero e0)]
  refine ⟨((g ^ e : (ZMod p)ˣ) : ZMod p), ?_⟩
  have := IsPrimitiveRoot.orderOf (g ^ e)
  rw [o2] at this
  exact this.map_of_injective (f := Units.coeHom _) Units.val_injective

lemma tz0 (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
    ← PadicInt.norm_lt_one_iff_dvd]

lemma norm_unit {x : ℤ_[p]} (h : PadicInt.toZMod x ≠ 0) : ‖x‖ = 1 := by
  by_contra hn
  exact h ((tz0 x).2 (lt_of_le_of_ne (PadicInt.norm_le_one x) hn))

theorem exists_root (m0 : 0 < m) (hm : m ∣ p - 1) : ∃ z : ℤ_[p], IsPrimitiveRoot z m := by
  have pp := (Fact.out : p.Prime)
  have : NeZero p := ⟨pp.ne_zero⟩
  obtain ⟨a, ha⟩ := exists_ord (p := p) hm
  let a0 : ℤ_[p] := (a.val : ℤ_[p])
  have h0 : PadicInt.toZMod a0 = a := by simp [a0]
  have a00 : a ≠ 0 := ha.ne_zero m0.ne'
  have mp : (m : ZMod p) ≠ 0 := fun h => by
    have h1 := (ZMod.natCast_eq_zero_iff _ _).1 h
    have h2 := Nat.le_of_dvd m0 h1
    have h3 := Nat.le_of_dvd (by have := pp.two_le; omega) hm
    have := pp.two_le; omega
  let F : ℤ_[p][X] := X ^ m - 1
  have e1 : ∀ x : ℤ_[p], aeval x F = x ^ m - 1 := fun x => by simp [F]
  have e2 : ∀ x : ℤ_[p], aeval x (derivative F) = m * x ^ (m - 1) := fun x => by
    simp [F, derivative_X_pow]
  have n2 : ‖aeval a0 (derivative F)‖ = 1 := norm_unit (by
    rw [e2, map_mul, map_pow, map_natCast, h0]
    exact mul_ne_zero mp (pow_ne_zero _ a00))
  have n1 : ‖aeval a0 F‖ < ‖aeval a0 (derivative F)‖ ^ 2 := by
    rw [n2, one_pow, e1, ← tz0, map_sub, map_pow, h0, ha.pow_eq_one]
    simp
  obtain ⟨z, z1, z2, -⟩ := hensels_lemma n1
  rw [e1, sub_eq_zero] at z1
  rw [n2, ← tz0, map_sub, h0, sub_eq_zero] at z2
  refine ⟨z, z1, fun d hd => ha.dvd_of_pow_eq_one d ?_⟩
  rw [← z2, ← map_pow, hd, map_one]
end DworkFamily.StickelbergerRootsOfUnity
end
end
section
open Finset
noncomputable section
namespace DworkFamily.StickelbergerRootsOfUnity
section count
variable {k E : Type} [Field k] [Field E] {p m e s : ℕ} [Fact p.Prime]

def e1 (μ : Finset k) (t : k → E) (p c : ℕ) (u : k) : E := by
  classical exact ∑ ξ ∈ μ, (if u ^ p = ξ * u then t ξ ^ c else 0)

lemma count1 (μ Bs : Finset k) (hμ : ∀ x, x ∈ μ ↔ x ^ m = 1) (hB : ∀ x, x ∈ Bs ↔ x ^ (m * (p - 1)) = 1)
    (ξ : Fin s → k) (hξ : ∀ i, ξ i ∈ μ) :
    ((Nat.card {x : Fin s → k // x ≠ 0 ∧ ∑ i, x i ^ m = 0 ∧ ∀ i, x i ^ p = ξ i * x i} : ℕ) : E) =
      by classical exact ∑ x ∈ Fintype.piFinset (fun _ : Fin s => insert 0 Bs),
        if x ≠ 0 ∧ ∑ i, x i ^ m = 0 ∧ ∀ i, x i ^ p = ξ i * x i then (1 : E) else 0 := by
  classical
  have pp := (Fact.out : p.Prime)
  rw [Finset.sum_boole]
  congr 1
  refine Nat.subtype_card _ fun x => ?_
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  by_cases h0 : x i = 0
  · exact Or.inl h0
  · refine Or.inr ((hB _).2 ?_)
    have h1 : x i ^ (p - 1) = ξ i := by
      have h2 := h.2.2 i
      rw [← Nat.sub_add_cancel pp.one_le, pow_succ] at h2
      exact mul_right_cancel₀ h0 h2
    rw [mul_comm, pow_mul, h1]
    exact (hμ _).1 (hξ i)
lemma e1_zero (μ : Finset k) (t : k → E) {c : ℕ} (ht : ∑ ξ ∈ μ, t ξ ^ c = 0) : e1 μ t p c 0 = 0 := by
  classical
  have pp := (Fact.out : p.Prime)
  simp [e1, zero_pow pp.ne_zero, ht]

lemma e1_unit (μ Bs : Finset k) (hμ : ∀ x, x ∈ μ ↔ x ^ m = 1) (hB : ∀ x, x ∈ Bs ↔ x ^ (m * (p - 1)) = 1) (hm : 0 < m)
    (t : k → E) (c : ℕ) {u : k} (hu : u ∈ Bs) : e1 μ t p c u = t (u ^ (p - 1)) ^ c := by
  classical
  have pp := (Fact.out : p.Prime)
  have h1 := (hB u).1 hu
  have u0 : u ≠ 0 := fun h => by
    rw [h, zero_pow (Nat.mul_ne_zero hm.ne' (by have := pp.two_le; omega))] at h1
    exact zero_ne_one h1
  have h2 : ∀ ξ, u ^ p = ξ * u ↔ u ^ (p - 1) = ξ := fun ξ => by
    nth_rw 1 [← Nat.sub_add_cancel pp.one_le]
    rw [pow_succ]
    exact mul_left_inj' u0
  have h3 : u ^ (p - 1) ∈ μ := (hμ _).2 (by rw [← pow_mul, mul_comm]; exact h1)
  simp only [e1, h2]
  rw [Finset.sum_ite_eq, if_pos h3]

open Classical in
lemma count2 (hs : 0 < s) (μ Bs : Finset k) (hμ : ∀ x, x ∈ μ ↔ x ^ m = 1) (hB : ∀ x, x ∈ Bs ↔ x ^ (m * (p - 1)) = 1)
    (hm : 0 < m) (t : k → E) (ht1 : ∀ ξ ∈ μ, t ξ ^ m = 1) (ht2 : ∀ c, 0 < c → c < m → ∑ ξ ∈ μ, t ξ ^ c = 0)
    (a : Fin s → ℕ) (a0 : ∀ i, 0 < a i) (a1 : ∀ i, a i < m) :
    ∑ ξ ∈ Fintype.piFinset (fun _ : Fin s => μ), (∏ i, t (ξ i) ^ a i)⁻¹ *
      ((Nat.card {x : Fin s → k // x ≠ 0 ∧ ∑ i, x i ^ m = 0 ∧ ∀ i, x i ^ p = ξ i * x i} : ℕ) : E) =
    ∑ x ∈ Fintype.piFinset (fun _ : Fin s => Bs), if ∑ i, x i ^ m = 0 then ∏ i, t (x i ^ (p - 1)) ^ (m - a i) else 0 := by
  have c_eq : ∀ ξ ∈ Fintype.piFinset (fun _ : Fin s => μ), (∏ i, t (ξ i) ^ a i)⁻¹ = ∏ i, t (ξ i) ^ (m - a i) :=
    fun ξ hξ => by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 := ht1 _ (Fintype.mem_piFinset.1 hξ i)
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_add, Nat.add_sub_cancel' (a1 i).le, h1]
  have key : ∀ x : Fin s → k, ∑ ξ ∈ Fintype.piFinset (fun _ : Fin s => μ), (∏ i, t (ξ i) ^ (m - a i)) *
      (if x ≠ 0 ∧ ∑ i, x i ^ m = 0 ∧ ∀ i, x i ^ p = ξ i * x i then (1 : E) else 0) =
      if x ≠ 0 ∧ ∑ i, x i ^ m = 0 then ∏ i, e1 μ t p (m - a i) (x i) else 0 := fun x => by
    by_cases hc : x ≠ 0 ∧ ∑ i, x i ^ m = 0
    · rw [if_pos hc]
      have h1 : ∏ i, e1 μ t p (m - a i) (x i) = ∑ ξ ∈ Fintype.piFinset (fun _ : Fin s => μ),
          ∏ i, (if x i ^ p = ξ i * x i then t (ξ i) ^ (m - a i) else 0) := by
        simp only [e1]; rw [Finset.prod_univ_sum]
      rw [h1]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Finset.prod_ite_zero]
      by_cases h2 : ∀ i, x i ^ p = ξ i * x i
      · simp [hc, h2]
      · simp [hc, h2]
    · rw [if_neg hc]
      exact Finset.sum_eq_zero fun ξ _ => by rw [if_neg fun h => hc ⟨h.1, h.2.1⟩, mul_zero]
  calc _ = ∑ ξ ∈ Fintype.piFinset (fun _ : Fin s => μ), ∑ x ∈ Fintype.piFinset (fun _ : Fin s => insert 0 Bs),
        (∏ i, t (ξ i) ^ (m - a i)) *
        (if x ≠ 0 ∧ ∑ i, x i ^ m = 0 ∧ ∀ i, x i ^ p = ξ i * x i then (1 : E) else 0) :=
        Finset.sum_congr rfl fun ξ hξ => by
          rw [c_eq ξ hξ, count1 μ Bs hμ hB ξ (Fintype.mem_piFinset.1 hξ), Finset.mul_sum]
    _ = ∑ x ∈ Fintype.piFinset (fun _ : Fin s => insert 0 Bs),
        if x ≠ 0 ∧ ∑ i, x i ^ m = 0 then ∏ i, e1 μ t p (m - a i) (x i) else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => key x
    _ = _ := by
        symm
        have hsub : Fintype.piFinset (fun _ : Fin s => Bs) ⊆ Fintype.piFinset (fun _ : Fin s => insert 0 Bs) :=
          fun x hx => Fintype.mem_piFinset.2 fun i => Finset.mem_insert_of_mem (Fintype.mem_piFinset.1 hx i)
        rw [← Finset.sum_subset hsub fun x hx hn => ?_]
        · refine Finset.sum_congr rfl fun x hx => ?_
          have hx' := Fintype.mem_piFinset.1 hx
          have x0 : x ≠ 0 := fun h => by
            have h1 := (hB _).1 (hx' ⟨0, hs⟩)
            rw [h, Pi.zero_apply, zero_pow (Nat.mul_ne_zero hm.ne' (by have := (Fact.out : p.Prime).two_le; omega))] at h1
            exact zero_ne_one h1
          simp only [ne_eq, x0, not_false_eq_true, true_and]
          simp only [e1_unit μ Bs hμ hB hm t _ (hx' _)]
        · obtain ⟨i, hi⟩ : ∃ i, x i ∉ Bs := by
            simpa [Fintype.mem_piFinset] using hn
          have h0 : x i = 0 := by
            have := Fintype.mem_piFinset.1 hx i
            rcases Finset.mem_insert.1 this with h | h
            · exact h
            · exact absurd h hi
          have hz : ∏ i, e1 μ t p (m - a i) (x i) = 0 := Finset.prod_eq_zero (mem_univ i) (by
            rw [h0]
            exact e1_zero μ t (ht2 _ (by have := a1 i; omega) (by have := a0 i; have := a1 i; omega)))
          simp [hz]
open Classical in
lemma count3 (ι : ZMod p →+* k) (Bs : Finset k) (hm : 0 < m) (he : m * e = p - 1)
    (hr : ∀ x ∈ Bs, ∃ y, y ≠ 0 ∧ x ^ m = ι y) (hf : ∀ y, y ≠ 0 → (Bs.filter fun u => u ^ m = ι y).card = m)
    (t : k → E) (a : Fin s → ℕ) (a1 : ∀ i, a i < m) (w : ZMod p → E)
    (hw0 : w 0 = 0) (hw : ∀ y, y ≠ 0 → w y = t (ι y ^ e)) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin s => Bs), (if ∑ i, x i ^ m = 0 then ∏ i, t (x i ^ (p - 1)) ^ (m - a i) else 0) =
      (m : E) ^ s * ∑ y : Fin s → ZMod p, if ∑ i, y i = 0 then ∏ i, w (y i) ^ (m - a i) else 0 := by
  have inj : Function.Injective ι := ι.injective
  let r : k → ZMod p := Function.invFun ι
  have ri : ∀ y, r (ι y) = y := Function.leftInverse_invFun inj
  let ρ : (Fin s → k) → Fin s → ZMod p := fun x i => r (x i ^ m)
  let G : (Fin s → ZMod p) → E := fun y => if ∑ i, y i = 0 then ∏ i, w (y i) ^ (m - a i) else 0
  let Y : Finset (Fin s → ZMod p) := Fintype.piFinset fun _ => univ.erase 0
  have hρ : ∀ u ∈ Bs, r (u ^ m) ≠ 0 ∧ u ^ m = ι (r (u ^ m)) := fun u hu => by
    obtain ⟨y, y0, e1⟩ := hr u hu
    rw [e1, ri]; exact ⟨y0, rfl⟩
  have maps : ∀ x ∈ Fintype.piFinset (fun _ : Fin s => Bs), ρ x ∈ Y := fun x hx =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_erase.2 ⟨(hρ _ (Fintype.mem_piFinset.1 hx i)).1, mem_univ _⟩
  have fx : ∀ x ∈ Fintype.piFinset (fun _ : Fin s => Bs),
      (if ∑ i, x i ^ m = 0 then ∏ i, t (x i ^ (p - 1)) ^ (m - a i) else 0) = G (ρ x) := fun x hx => by
    have hx' := Fintype.mem_piFinset.1 hx
    have h1 : ∑ i, x i ^ m = ι (∑ i, ρ x i) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (hρ _ (hx' i)).2
    have h2 : (∑ i, x i ^ m = 0) ↔ ∑ i, ρ x i = 0 := by
      rw [h1]; exact map_eq_zero ι
    have h3 : ∀ i, t (x i ^ (p - 1)) = w (ρ x i) := fun i => by
      rw [hw _ (hρ _ (hx' i)).1, ← he, pow_mul]
      exact congrArg (fun z => t (z ^ e)) (hρ _ (hx' i)).2
    simp only [G, h2, h3]
  have card : ∀ y ∈ Y, ((Fintype.piFinset (fun _ : Fin s => Bs)).filter fun x => ρ x = y).card = m ^ s := fun y hy => by
    have hy' := Fintype.mem_piFinset.1 hy
    have : ((Fintype.piFinset (fun _ : Fin s => Bs)).filter fun x => ρ x = y) =
        Fintype.piFinset fun i => Bs.filter fun u => u ^ m = ι (y i) := by
      ext x
      simp only [Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨h1, h2⟩ i
        refine ⟨h1 i, ?_⟩
        rw [← h2]; exact (hρ _ (h1 i)).2
      · intro h
        refine ⟨fun i => (h i).1, funext fun i => ?_⟩
        show r (x i ^ m) = y i
        rw [(h i).2, ri]
    rw [this, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => hf _ (Finset.ne_of_mem_erase (hy' i))]
    simp
  rw [Finset.sum_congr rfl fx, ← Finset.sum_fiberwise_of_maps_to maps]
  have h4 : ∀ y ∈ Y, ∑ x ∈ (Fintype.piFinset (fun _ : Fin s => Bs)).filter (fun x => ρ x = y), G (ρ x) =
      (m : E) ^ s * G y := fun y hy => by
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, card y hy]
    simp
  rw [Finset.sum_congr rfl h4, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
  obtain ⟨i, hi⟩ : ∃ i, y i = 0 := by
    simpa [Y, Fintype.mem_piFinset] using hy
  show (if _ then _ else _) = _
  rw [Finset.prod_eq_zero (mem_univ i) (by rw [hi, hw0, zero_pow (by have := a1 i; omega)])]
  simp
end count
end DworkFamily.StickelbergerRootsOfUnity
end
end
section
open Finset Polynomial
noncomputable section
namespace DworkFamily.StickelbergerRootsOfUnity
section modp
variable {p : ℕ} [Fact p.Prime]

lemma sum_zmod {M : Type} [AddCommMonoid M] (g : ZMod p → M) : ∑ x : ZMod p, g x = ∑ y ∈ range p, g (y : ZMod p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine (Finset.sum_bij' (fun x _ => x.val) (fun y _ => (y : ZMod p)) (fun x _ => mem_range.2 (ZMod.val_lt x))
    (fun _ _ => mem_univ _) (fun x _ => ZMod.natCast_zmod_val x) (fun y h => ZMod.val_cast_of_lt (mem_range.1 h))
    (fun x _ => by rw [ZMod.natCast_zmod_val])) 

lemma sum_eval_lt (f : (ZMod p)[X]) (h : f.natDegree < p - 1) : ∑ x : ZMod p, f.eval x = 0 := by
  simp only [Polynomial.eval_eq_sum_range]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) r (by
    rw [ZMod.card]; have := mem_range.1 hr; omega), mul_zero]

lemma sum_pow_top : ∑ x : ZMod p, x ^ (p - 1) = -1 := by
  have hp := (Fact.out : p.Prime)
  have e : ∀ x : ZMod p, x ^ (p - 1) = if x = 0 then 0 else 1 := fun x => by
    split_ifs with h
    · rw [h, zero_pow (by have := hp.two_le; omega)]
    · exact ZMod.pow_card_sub_one_eq_one h
  simp only [e]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.filter_ne' , Finset.card_erase_of_mem (mem_univ _),
    Finset.card_univ, ZMod.card]
  simp [Nat.cast_sub hp.one_le]

lemma sum_eval_top (f : (ZMod p)[X]) (hm : f.Monic) (h : f.natDegree = p - 1) : ∑ x : ZMod p, f.eval x = -1 := by
  have hp := (Fact.out : p.Prime)
  have e : f = (f - X ^ (p - 1)) + X ^ (p - 1) := by ring
  have d : (f - X ^ (p - 1)).natDegree < p - 1 ∨ f - X ^ (p - 1) = 0 := by
    by_cases z : f - X ^ (p - 1) = 0
    · exact Or.inr z
    · left
      have := Polynomial.degree_sub_lt_left (p := f) (q := X ^ (p - 1)) (by
        rw [Polynomial.degree_eq_natDegree hm.ne_zero, h, Polynomial.degree_X_pow]) hm.ne_zero (by
        rw [hm.leadingCoeff]; simp)
      rw [Polynomial.degree_eq_natDegree z, Polynomial.degree_eq_natDegree hm.ne_zero, h] at this
      exact_mod_cast this
  have z : ∑ x : ZMod p, (f - X ^ (p - 1)).eval x = 0 := by
    rcases d with d | d
    · exact sum_eval_lt _ d
    · simp [d]
  have t : ∑ x : ZMod p, f.eval x = ∑ x : ZMod p, (f - X ^ (p - 1)).eval x + ∑ x : ZMod p, x ^ (p - 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by simp
  rw [t, z, zero_add, sum_pow_top]

def bs (p e i : ℕ) : ℕ := ∑ y ∈ Ico 1 p, y ^ e * y.choose i

lemma factorial_mul_bs_cast {e i : ℕ} (he : 0 < e) :
    (i.factorial : ZMod p) * (bs p e i : ZMod p) = ∑ x : ZMod p, (X ^ e * descPochhammer (ZMod p) i).eval x := by
  rw [sum_zmod, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Fact.out : p.Prime).pos]
  simp only [eval_mul, eval_pow, eval_X, Nat.cast_zero, zero_pow he.ne', zero_mul, zero_add]
  rw [bs, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast; ring

lemma dvd_bs_of_add_lt {e i : ℕ} (he : 0 < e) (h : e + i < p - 1) (hi : i < p) : p ∣ bs p e i := by
  have hp := (Fact.out : p.Prime)
  have h1 := factorial_mul_bs_cast (p := p) (i := i) he
  rw [sum_eval_lt _ (by
    rw [(monic_X_pow e).natDegree_mul (monic_descPochhammer _ i), natDegree_X_pow, descPochhammer_natDegree]
    exact h)] at h1
  have h2 : (i.factorial : ZMod p) ≠ 0 := fun h0 => by
    have := (ZMod.natCast_eq_zero_iff _ _).1 h0
    exact absurd ((hp.dvd_factorial).1 this) (by omega)
  exact (ZMod.natCast_eq_zero_iff _ _).1 ((mul_eq_zero.1 h1).resolve_left h2)

lemma not_dvd_bs_of_add_eq {e i : ℕ} (he : 0 < e) (h : e + i = p - 1) : ¬ p ∣ bs p e i := by
  intro hd
  have h1 := factorial_mul_bs_cast (p := p) (i := i) he
  rw [sum_eval_top _ ((monic_X_pow e).mul (monic_descPochhammer _ i)) (by
    rw [(monic_X_pow e).natDegree_mul (monic_descPochhammer _ i), natDegree_X_pow, descPochhammer_natDegree]
    exact h), (ZMod.natCast_eq_zero_iff _ _).2 hd, mul_zero] at h1
  exact neg_ne_zero.2 one_ne_zero h1.symm
end modp
section norm
variable {C : Type} [NormedField C] [IsUltrametricDist C]

lemma norm_root {x : C} {n : ℕ} (h : x ^ n = 1) (hn : n ≠ 0) : ‖x‖ = 1 := by
  have : ‖x‖ ^ n = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 this

lemma sum_le_one {I : Type} (s : Finset I) (g : I → C) (h : ∀ i ∈ s, ‖g i‖ ≤ 1) : ‖∑ i ∈ s, g i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one h

lemma sum_lt {I : Type} (s : Finset I) (g : I → C) {c : ℝ} (c0 : 0 < c) (h : ∀ i ∈ s, ‖g i‖ < c) :
    ‖∑ i ∈ s, g i‖ < c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using c0
  · obtain ⟨i, hi, e⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs g
    exact e.trans_lt (h i hi)

lemma root_sub_le {p : ℕ} [Fact p.Prime] {ζ μ : C} (hz : IsPrimitiveRoot ζ p) (hm : μ ^ p = 1) :
    ‖1 - μ‖ ≤ ‖1 - ζ‖ := by
  have hp := (Fact.out : p.Prime)
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨i, -, rfl⟩ := hz.eq_pow_of_pow_eq_one hm
  rw [← mul_neg_geom_sum, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) (sum_le_one _ _ fun t _ => ?_)
  rw [norm_pow, norm_root hz.pow_eq_one hp.ne_zero, one_pow]

lemma norm_pi {p : ℕ} [Fact p.Prime] [CharZero C] {ζ : C} (hz : IsPrimitiveRoot ζ p) :
    ‖1 - ζ‖ ^ (p - 1) = ‖(p : C)‖ := by
  have hp := (Fact.out : p.Prime)
  have : NeZero p := ⟨hp.ne_zero⟩
  have e := congrArg (Polynomial.eval 1) (cyclotomic_eq_prod_X_sub_primitiveRoots hz)
  rw [eval_one_cyclotomic_prime, Polynomial.eval_prod] at e
  rw [e, norm_prod, Finset.prod_congr rfl (g := fun _ => ‖1 - ζ‖) fun μ hμ => ?_, Finset.prod_const,
    hz.card_primitiveRoots, Nat.totient_prime hp]
  have hμ' := (mem_primitiveRoots hp.pos).1 hμ
  simp only [eval_sub, eval_X, eval_C]
  exact le_antisymm (root_sub_le hz hμ'.pow_eq_one) (root_sub_le hμ' hz.pow_eq_one)

lemma nat_norm_lt {p n : ℕ} (hp : ‖(p : C)‖ < 1) (h : p ∣ n) : ‖(n : C)‖ < 1 := by
  obtain ⟨t, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hp (IsUltrametricDist.norm_natCast_le_one C t)

lemma nat_norm_one {p n : ℕ} (pp : p.Prime) (hp : ‖(p : C)‖ < 1) (h : ¬ p ∣ n) : ‖(n : C)‖ = 1 := by
  have nt : Nontrivial C := inferInstance
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one C n) (not_lt.1 fun hn => ?_)
  have c : IsCoprime (n : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 h).symm)
  obtain ⟨a, b, e⟩ := c
  have e2 : (a : C) * n + b * p = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → C) e
  have h1 : ‖(a : C) * n‖ < 1 := by
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one C a) (norm_nonneg _) hn
  have h2 : ‖(b : C) * p‖ < 1 := by
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one C b) (norm_nonneg _) hp
  have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)
  rw [e2, norm_one] at this
  exact lt_irrefl _ this

theorem gauss_norm {p : ℕ} [Fact p.Prime] [CharZero C] (hp : ‖(p : C)‖ < 1) (A : Subring C)
    (hA1 : ∀ x ∈ A, ‖x‖ ≤ 1) (hA2 : ∀ x ∈ A, ‖x‖ < 1 → ‖x‖ ≤ ‖(p : C)‖) {ζ : C} (hz : IsPrimitiveRoot ζ p)
    {k : ℕ} (k0 : 0 < k) (k1 : k < p - 1) (c : ℕ → C) (hc : ∀ y, c y ∈ A)
    (hc2 : ∀ y, 0 < y → y < p → ‖c y - (y : C) ^ (p - 1 - k)‖ < 1) :
    ‖∑ y ∈ Ico 1 p, c y * ζ ^ y‖ ^ (p - 1) = ‖(p : C)‖ ^ k := by
  have pp := (Fact.out : p.Prime)
  set π : C := ζ - 1 with hπ
  set r : ℝ := ‖π‖ with hr
  have r1 : r ^ (p - 1) = ‖(p : C)‖ := by
    rw [hr, hπ, ← norm_neg, neg_sub, norm_pi hz]
  have r0 : 0 < r := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    exact pp.one_lt.ne' (hz.unique (h ▸ IsPrimitiveRoot.one))
  have rlt : r < 1 := by
    by_contra hn
    have : 1 ≤ r ^ (p - 1) := one_le_pow₀ (not_lt.1 hn)
    linarith
  let d : ℕ → C := fun i => ∑ y ∈ Ico 1 p, c y * (y.choose i : C)
  have hd : ∑ y ∈ Ico 1 p, c y * ζ ^ y = ∑ i ∈ range p, π ^ i * d i := by
    simp only [d, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy' := Finset.mem_Ico.1 hy
    have e : ζ ^ y = ∑ i ∈ range p, π ^ i * (y.choose i : C) := by
      rw [show ζ = π + 1 by simp [hπ], add_pow]
      simp only [one_pow, mul_one]
      rw [← Finset.sum_subset (s₁ := range (y + 1)) (s₂ := range p)
        (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_]
      rw [Nat.choose_eq_zero_of_lt (by simpa using hi)]; simp
    rw [e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have dA : ∀ i, d i ∈ A := fun i => A.sum_mem fun y _ => A.mul_mem (hc y) (natCast_mem A _)
  have hcl : ∀ i, ‖d i - (bs p (p - 1 - k) i : C)‖ < 1 := fun i => by
    have e : d i - (bs p (p - 1 - k) i : C) =
        ∑ y ∈ Ico 1 p, (c y - (y : C) ^ (p - 1 - k)) * (y.choose i : C) := by
      simp only [d, bs, Nat.cast_sum, sub_mul, Finset.sum_sub_distrib, Nat.cast_mul, Nat.cast_pow]
    rw [e]
    refine sum_lt _ _ one_pos fun y hy => ?_
    have hy' := Finset.mem_Ico.1 hy
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hc2 y hy'.1 hy'.2)
      (IsUltrametricDist.norm_natCast_le_one C _)
  have ge : ∀ {a b : C}, ‖a - b‖ < 1 → ‖a‖ < 1 → ‖b‖ < 1 := fun {a b} h1 h2 => by
    have := (IsUltrametricDist.norm_add_le_max a (-(a - b))).trans_lt (max_lt h2 (by rwa [norm_neg]))
    simpa using this
  have dk : ‖d k‖ = 1 := by
    refine le_antisymm (hA1 _ (dA k)) (not_lt.1 fun h => ?_)
    have h1 := ge (hcl k) h
    rw [nat_norm_one pp hp (not_dvd_bs_of_add_eq (by omega) (by omega))] at h1
    exact lt_irrefl _ h1
  have dle : ∀ i, ‖d i‖ ≤ 1 := fun i => hA1 _ (dA i)
  have dlt : ∀ i < k, ‖d i‖ ≤ r ^ (p - 1) := fun i hi => by
    rw [r1]
    refine hA2 _ (dA i) ?_
    have h1 := nat_norm_lt (C := C) hp (dvd_bs_of_add_lt (p := p) (e := p - 1 - k) (i := i) (by omega) (by omega) (by omega))
    have h2 : ‖(bs p (p - 1 - k) i : C) - d i‖ < 1 := by rw [norm_sub_rev]; exact hcl i
    exact ge h2 h1
  have hk : k ∈ range p := Finset.mem_range.2 (by omega)
  rw [hd, ← Finset.add_sum_erase _ _ hk]
  have t1 : ‖π ^ k * d k‖ = r ^ k := by rw [norm_mul, norm_pow, dk, mul_one]
  have t2 : ‖∑ i ∈ (range p).erase k, π ^ i * d i‖ < r ^ k := by
    refine sum_lt _ _ (pow_pos r0 k) fun i hi => ?_
    have hi' := Finset.mem_erase.1 hi
    have hip := Finset.mem_range.1 hi'.2
    rw [norm_mul, norm_pow]
    rcases lt_or_gt_of_ne hi'.1 with h | h
    · calc r ^ i * ‖d i‖ ≤ r ^ i * r ^ (p - 1) := by gcongr; exact dlt i h
        _ = r ^ (i + (p - 1)) := (pow_add _ _ _).symm
        _ < r ^ k := pow_lt_pow_right_of_lt_one₀ r0 rlt (by omega)
    · calc r ^ i * ‖d i‖ ≤ r ^ i * 1 := by gcongr; exact dle i
        _ = r ^ i := mul_one _
        _ < r ^ k := pow_lt_pow_right_of_lt_one₀ r0 rlt h
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [t1]; exact t2.ne'), t1, max_eq_left t2.le,
    ← pow_mul, mul_comm, pow_mul, r1]
end norm
end DworkFamily.StickelbergerRootsOfUnity
end
end
section
open Finset
noncomputable section
namespace DworkFamily.StickelbergerRootsOfUnity
section gauss
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C]

lemma mc_prod {I : Type} (S : Finset I) (χ : I → MulChar (ZMod p) C) (t : (ZMod p)ˣ) :
    (∏ i ∈ S, χ i) t = ∏ i ∈ S, χ i t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [MulChar.one_apply t.isUnit]
  | insert a S h ih => rw [Finset.prod_insert h, Finset.prod_insert h, MulChar.mul_apply, ih]

lemma ac_sum {I : Type} (S : Finset I) (ψ : AddChar (ZMod p) C) (f : I → ZMod p) :
    ψ (∑ i ∈ S, f i) = ∏ i ∈ S, ψ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S h ih => rw [Finset.sum_insert h, Finset.prod_insert h, AddChar.map_add_eq_mul, ih]

theorem jac_gauss {s : ℕ} (hs : 0 < s) (χ : Fin s → MulChar (ZMod p) C) (h1 : ∀ i, χ i ≠ 1) (h2 : ∏ i, χ i = 1)
    (ψ : AddChar (ZMod p) C) (hψ : ψ.IsPrimitive) :
    (p : C) * ∑ y : Fin s → ZMod p, (if ∑ i, y i = 0 then ∏ i, χ i (y i) else 0) =
      ((p : C) - 1) * ∏ i, gaussSum (χ i) ψ := by
  have pp := (Fact.out : p.Prime)
  have : NeZero p := ⟨pp.ne_zero⟩
  have e1 : ∀ y : Fin s → ZMod p, (p : C) * (if ∑ i, y i = 0 then ∏ i, χ i (y i) else 0) =
      ∑ t : ZMod p, ∏ i, (χ i (y i) * ψ (t * y i)) := fun y => by
    have h3 : ∀ t, ∏ i, (χ i (y i) * ψ (t * y i)) = (∏ i, χ i (y i)) * ψ (t * ∑ i, y i) := fun t => by
      rw [Finset.prod_mul_distrib, Finset.mul_sum, ac_sum]
    simp only [h3]
    rw [← Finset.mul_sum, AddChar.sum_mulShift _ hψ, ZMod.card]
    split_ifs <;> simp [mul_comm]
  have e2 : ∀ t : ZMod p, ∑ y : Fin s → ZMod p, ∏ i, (χ i (y i) * ψ (t * y i)) =
      ∏ i, ∑ x, χ i x * ψ (t * x) := fun t => by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have e3 : ∏ i, ∑ x, χ i x * ψ (0 * x) = 0 :=
    Finset.prod_eq_zero (mem_univ (⟨0, hs⟩ : Fin s)) (by
      simpa using MulChar.sum_eq_zero_of_ne_one (h1 ⟨0, hs⟩))
  have e4 : ∀ t : ZMod p, t ≠ 0 → ∏ i, ∑ x, χ i x * ψ (t * x) = ∏ i, gaussSum (χ i) ψ := fun t ht => by
    let u : (ZMod p)ˣ := Units.mk0 t ht
    have h3 : ∏ i, χ i u = 1 := by
      rw [← mc_prod, h2, MulChar.one_apply u.isUnit]
    have h4 : ∀ i, χ i u * ∑ x, χ i x * ψ (t * x) = gaussSum (χ i) ψ := fun i => gaussSum_mulShift (χ i) ψ u
    simp only [← h4]
    rw [Finset.prod_mul_distrib, h3, one_mul]
  rw [Finset.mul_sum]
  simp only [e1]
  rw [Finset.sum_comm]
  simp only [e2]
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), e3, zero_add,
    Finset.sum_congr rfl fun t ht => e4 t (Finset.ne_of_mem_erase ht), Finset.sum_const,
    Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub pp.one_le]
  simp
end gauss
section stick
variable {C : Type} [NormedField C] [IsUltrametricDist C]

lemma pow_close {a d : C} (n : ℕ) (h : ‖a - d‖ < 1) (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) : ‖a ^ n - d ^ n‖ < 1 := by
  rw [← Commute.mul_geom_sum₂ (Commute.all a d), norm_mul]
  refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h (sum_le_one _ _ fun i _ => ?_)
  rw [norm_mul, norm_pow, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ha) (by positivity) (pow_le_one₀ (norm_nonneg _) hd)

theorem stick_sum {p : ℕ} [Fact p.Prime] [CharZero C] (hp : ‖(p : C)‖ < 1) (A : Subring C)
    (hA1 : ∀ x ∈ A, ‖x‖ ≤ 1) (hA2 : ∀ x ∈ A, ‖x‖ < 1 → ‖x‖ ≤ ‖(p : C)‖) {ζ : C} (hz : IsPrimitiveRoot ζ p)
    {m : ℕ} (m0 : 0 < m) (hm : m ∣ p - 1) (ω : MulChar (ZMod p) C) (hω : ω ^ m = 1) (hωA : ∀ y, ω y ∈ A)
    (hcong : ∀ y : ℕ, 0 < y → y < p → ‖ω (y : ZMod p) - (y : C) ^ ((p - 1) / m)‖ < 1)
    {s : ℕ} (hs : 0 < s) (b : Fin s → ℕ) (b0 : ∀ i, 0 < b i) (b1 : ∀ i, b i < m) (n : ℕ) (bn : ∑ i, b i = m * n) :
    ‖(p : C)‖ * ‖∑ y : Fin s → ZMod p, (if ∑ i, y i = 0 then ∏ i, ω (y i) ^ (m - b i) else 0)‖ = ‖(p : C)‖ ^ n := by
  have pp := (Fact.out : p.Prime)
  have : NeZero p := ⟨pp.ne_zero⟩
  obtain ⟨e, he⟩ := hm
  have e0 : 0 < e := Nat.pos_of_ne_zero fun h => by
    have := pp.two_le; simp [h] at he; omega
  have hdiv : (p - 1) / m = e := by rw [he]; exact Nat.mul_div_cancel_left _ m0
  let χ : Fin s → MulChar (ZMod p) C := fun i => ω ^ (m - b i)
  have χa : ∀ i x, χ i x = ω x ^ (m - b i) := fun i x => MulChar.pow_apply' _ (by have := b1 i; omega) _
  let ψ : AddChar (ZMod p) C := AddChar.zmodChar p hz.pow_eq_one
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hz
  have hnp : ∀ x ∈ A, ‖x‖ ≤ 1 := hA1
  have gs : ∀ χ' : MulChar (ZMod p) C, gaussSum χ' ψ = ∑ y ∈ Ico 1 p, χ' (y : ZMod p) * ζ ^ y := fun χ' => by
    rw [gaussSum, sum_zmod, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot pp.pos]
    simp only [Nat.cast_zero, MulChar.map_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [show ψ (y : ZMod p) = ζ ^ y from AddChar.zmodChar_apply' _ _]
  have gn : ∀ i, ‖gaussSum (χ i) ψ‖ ^ m = ‖(p : C)‖ ^ b i := fun i => by
    have bi := b1 i
    have bi0 := b0 i
    have kk : e * b i < e * m := Nat.mul_lt_mul_of_pos_left bi e0
    have h1 := gauss_norm hp A hA1 hA2 hz (k := e * b i) (Nat.mul_pos e0 bi0) (by rw [he, mul_comm m e]; exact kk)
      (fun y => χ i (y : ZMod p)) (fun y => by rw [χa]; exact A.pow_mem (hωA _) _) (fun y y0 y1 => by
        rw [χa]
        have ex : p - 1 - e * b i = e * (m - b i) := by
          rw [he, Nat.mul_sub, mul_comm m e]
        rw [ex, pow_mul]
        refine pow_close _ ?_ (hA1 _ (hωA _)) ?_
        · have := hcong y y0 y1; rwa [hdiv] at this
        · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one C y))
    rw [← gs] at h1
    have h2 : (‖gaussSum (χ i) ψ‖ ^ m) ^ (p - 1) = (‖(p : C)‖ ^ b i) ^ (p - 1) := by
      rw [← pow_mul, mul_comm m, pow_mul, h1, ← pow_mul, ← pow_mul, he]
      congr 1; ring
    exact (pow_left_inj₀ (by positivity) (by positivity) (by have := pp.two_le; omega)).1 h2
  have nt : ∀ i, χ i ≠ 1 := fun i h => by
    have h1 := gn i
    have t : ∑ a, ψ a = 0 := by simpa using AddChar.sum_mulShift (1 : ZMod p) hψ
    have t1 : gaussSum (χ i) ψ = -1 := by
      rw [h, gaussSum, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))] at t
      have t2 : ∑ a ∈ univ.erase (0 : ZMod p), (1 : MulChar (ZMod p) C) a * ψ a = ∑ a ∈ univ.erase (0 : ZMod p), ψ a :=
        Finset.sum_congr rfl fun a ha => by
          rw [MulChar.one_apply (isUnit_iff_ne_zero.2 (Finset.ne_of_mem_erase ha)), one_mul]
      rw [t2, MulChar.map_zero, zero_mul, zero_add]
      rw [AddChar.map_zero_eq_one] at t
      exact eq_neg_of_add_eq_zero_right t
    rw [t1, norm_neg, norm_one, one_pow] at h1
    exact absurd h1 (pow_lt_one₀ (norm_nonneg _) hp (b0 i).ne').ne'
  have pr : ∏ i, χ i = 1 := by
    have h1 : ∑ i, (m - b i) + ∑ i, b i = s * m := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (b1 i).le]
      simp
    have h2 : m ∣ ∑ i, (m - b i) := (Nat.dvd_add_left (bn ▸ Dvd.intro n rfl)).1 (h1 ▸ Dvd.intro_left s rfl)
    obtain ⟨t, ht⟩ := h2
    show ∏ i, ω ^ (m - b i) = 1
    rw [Finset.prod_pow_eq_pow_sum, ht, pow_mul, hω, one_pow]
  have main := jac_gauss hs χ nt pr ψ hψ
  simp only [χa] at main
  have n1 : ‖(p : C) - 1‖ = 1 := by
    have : (p : C) - 1 = ((p - 1 : ℕ) : C) := by rw [Nat.cast_sub pp.one_le]; simp
    rw [this]
    exact nat_norm_one pp hp fun h => by
      have := Nat.le_of_dvd (by have := pp.two_le; omega) h
      have := pp.two_le; omega
  have main2 := congrArg norm main
  rw [norm_mul, norm_mul, n1, one_mul, norm_prod] at main2
  refine (pow_left_inj₀ (by positivity) (by positivity) m0.ne').1 ?_
  rw [main2, ← Finset.prod_pow, Finset.prod_congr rfl fun i _ => gn i, Finset.prod_pow_eq_pow_sum, bn, ← pow_mul,
    mul_comm n m]
end stick
end DworkFamily.StickelbergerRootsOfUnity
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R
set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.StickelbergerRootsOfUnity
section
variable {K : Fld} [NumberField K]

theorem fin_exp (η : AutomorphicRepresentationsGL.Hecke K) (a : (K →+* ℂ) → ℤ) (h : LocalCoefficients.Alg η a) :
    ∃ c : ℕ, 0 < c ∧ ∀ u : IdeleGroup₄ K, u.1 = 1 → u ∈ IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 K))) → η.χ u ^ c = 1 := by
  let ν0 : IdeleGroup₄ K →* ℂˣ := η.χ * ∏ τ, archimedeanComponentAt τ ^ a τ
  have e0 : ∀ x, ν0 x = η.χ x * ∏ τ, archimedeanComponentAt τ x ^ a τ := fun x => by simp [ν0]
  have c0 : Continuous ν0 := by
    rw [show ⇑ν0 = _ from funext e0]
    exact η.cont.mul (continuous_finsetProd _ fun τ _ => (iAt_cont τ).zpow _)
  have p0 : ∀ x, LocalCoefficients.Gal.Pos x → ν0 (x, 1) = 1 := fun x p => by
    rw [e0, h (x, 1) rfl p, ← Finset.prod_mul_distrib]; simp
  have hk := LocalCoefficients.Gal.open_ker c0 p0
  let U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ := (IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 K)))).comap (MonoidHom.inr _ _)
  have ci : Continuous (MonoidHom.inr _ _ : (FiniteAdeleRing (𝓞 K) K)ˣ →* IdeleGroup₄ K) :=
    continuous_const.prodMk continuous_id
  have o : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := (isOpen_idelesUnitOutside _).preimage ci
  have : T2Space (FiniteAdeleRing (𝓞 K) K) := inferInstanceAs (T2Space (RestrictedProduct _ _ _))
  have : CompactSpace U := isCompact_iff_compactSpace.1 (LocalCoefficients.Gal.cptU.of_isClosed_subset (U.isClosed_of_isOpen o)
    fun c hc => ⟨fun v => (mem_idelesUnitOutside₂.1 hc v id).le, fun v => (mem_idelesUnitOutside₂.1 (U.inv_mem hc) v id).le⟩)
  let f : U →* ℂˣ := (ν0.comp (MonoidHom.inr _ _)).comp U.subtype
  have fo : IsOpen (f.ker : Set U) := by
    refine Subgroup.isOpen_of_mem_nhds (g := 1) _ ?_
    have cf : ContinuousAt (fun u : U => (MonoidHom.inr _ _ : (FiniteAdeleRing (𝓞 K) K)ˣ →* IdeleGroup₄ K) u.1) 1 :=
      (ci.comp continuous_subtype_val).continuousAt
    have h1 : (fun u : U => (MonoidHom.inr _ _ : (FiniteAdeleRing (𝓞 K) K)ˣ →* IdeleGroup₄ K) u.1) 1 = 1 := by simp
    have := cf.eventually (by rw [h1]; exact hk)
    exact this
  have : Finite (U ⧸ f.ker) := Subgroup.quotient_finite_of_isOpen _ fo
  have i0 : f.ker.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  refine ⟨f.ker.index, Nat.pos_of_ne_zero i0, fun u h1 h2 => ?_⟩
  have eu : u = (MonoidHom.inr _ _ : (FiniteAdeleRing (𝓞 K) K)ˣ →* IdeleGroup₄ K) u.2 := Prod.ext h1 rfl
  have hu : u.2 ∈ U := by
    have : (MonoidHom.inr _ _ : (FiniteAdeleRing (𝓞 K) K)ˣ →* IdeleGroup₄ K) u.2 ∈ IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 K))) := by
      rw [← eu]; exact h2
    exact this
  have m := Subgroup.pow_index_mem f.ker (⟨u.2, hu⟩ : U)
  have m2 : f ⟨u.2, hu⟩ ^ f.ker.index = 1 := by rw [← map_pow]; exact m
  have m3 : f ⟨u.2, hu⟩ = η.χ u := by
    show ν0 ((MonoidHom.inr _ _ : (FiniteAdeleRing (𝓞 K) K)ˣ →* IdeleGroup₄ K) u.2) = _
    rw [← eu, e0, Finset.prod_eq_one fun τ _ => by rw [iAt_fin τ h1, one_zpow], mul_one]
  rwa [m3] at m2

lemma cg_aux {M : Type} [CommGroup M] (p t a : M) : p = t * a * (p * t⁻¹ * a⁻¹) := by
  simp [mul_left_comm, mul_assoc]

theorem at_place (η : AutomorphicRepresentationsGL.Hecke K) (a : (K →+* ℂ) → ℤ) (h : LocalCoefficients.Alg η a) {c : ℕ}
    (hc : ∀ u : IdeleGroup₄ K, u.1 = 1 → u ∈ IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 K))) → η.χ u ^ c = 1)
    (α : Kˣ) (hpos : ∀ w, 0 < ((principalIdele₄ K α).1.1 w : ℝ)) (v : HeightOneSpectrum (𝓞 K))
    (b : (v.adicCompletion K)ˣ)
    (h1 : ∀ w, w ≠ v → Valued.v (evI w (principalIdele₄ K α) : w.adicCompletion K) = 1)
    (h2 : Valued.v (evI v (principalIdele₄ K α) : v.adicCompletion K) = Valued.v (b : v.adicCompletion K)) :
    η.χ (atF v b) ^ c = ∏ τ, archimedeanComponentAt τ (principalIdele₄ K α) ^ (a τ * c) := by
  let t : IdeleGroup₄ K := ((principalIdele₄ K α).1, 1)
  have et : ∀ τ, archimedeanComponentAt τ t = archimedeanComponentAt τ (principalIdele₄ K α) := fun τ => by
    have : principalIdele₄ K α = t * (1, (principalIdele₄ K α).2) := Prod.ext (by simp [t]) (by simp [t])
    rw [this, map_mul, iAt_fin τ (x := (1, (principalIdele₄ K α).2)) rfl, mul_one]
  have ht : η.χ t = ∏ τ, archimedeanComponentAt τ (principalIdele₄ K α) ^ (-a τ) := by
    rw [h t rfl hpos]
    exact Finset.prod_congr rfl fun τ _ => by rw [et]
  let X : IdeleGroup₄ K := principalIdele₄ K α * t⁻¹ * (atF v b)⁻¹
  have X1 : X.1 = 1 := by simp [X, t, localIdele_fst₃]
  have et1 : ∀ w, evI w t = 1 := fun w => Units.ext (by rw [coe_ideleComponent₃]; rfl)
  have X2 : X ∈ IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 K))) := by
    refine mem_idelesUnitOutside₂.2 fun w _ => ?_
    have e : evI w X = evI w (principalIdele₄ K α) * (evI w (atF v b))⁻¹ := by
      simp only [X, map_mul, map_inv, et1, inv_one, mul_one]
    rw [e]
    by_cases hw : w = v
    · subst hw
      rw [(localIdele_spec w b).self, Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, h2]
      exact mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 b.ne_zero)
    · rw [(localIdele_spec v b).ne hw, inv_one, mul_one]; exact h1 w hw
  have e1 : principalIdele₄ K α = t * atF v b * X := cg_aux _ _ _
  have e2 : η.χ (principalIdele₄ K α) = 1 := η.triv α
  rw [e1, map_mul, map_mul] at e2
  have e3 := congrArg (· ^ c) e2
  simp only [mul_pow, one_pow, hc X X1 X2, mul_one] at e3
  rw [ht, ← Finset.prod_pow] at e3
  have e4 : (∏ τ, archimedeanComponentAt τ (principalIdele₄ K α) ^ (a τ * c)) * ∏ τ, (archimedeanComponentAt τ (principalIdele₄ K α) ^ (-a τ)) ^ c = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun τ _ => ?_
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
    simp
  rw [eq_inv_of_mul_eq_one_right e3, eq_inv_of_mul_eq_one_left e4]
lemma val_gen {v : HeightOneSpectrum (𝓞 K)} {h : ℕ} {β : 𝓞 K} (hb : β ≠ 0)
    (e : Ideal.span {β} = v.asIdeal ^ h) :
    v.intValuation β = WithZero.exp (-(h : ℤ)) ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → w.intValuation β = 1 := by
  refine ⟨?_, fun w hw => ?_⟩
  · rw [v.intValuation_eq_exp_neg_multiplicity hb, e, multiplicity_pow_self_of_prime v.prime]
  · refine (w.intValuation_eq_one_iff_mem_primeCompl _).2 fun hm => hw ?_
    have h1 : v.asIdeal ^ h ≤ w.asIdeal := e ▸ (Ideal.span_singleton_le_iff_mem _).2 hm
    have h2 : v.asIdeal ≤ w.asIdeal := w.isPrime.le_of_pow_le h1
    exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top h2).symm

theorem frob_form {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (η : AutomorphicRepresentationsGL.Hecke K) (a : (K →+* ℂ) → ℤ) (μ : G → Ql l)
    (hμ : AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι η μ) (hA : LocalCoefficients.Alg η a) :
    ∃ c : ℕ, 0 < c ∧ ∀ (P : Ideal Zb) (hP : P.IsMaximal), (l : Zb) ∉ P → ∀ (h : ℕ) (β : 𝓞 K), 0 < h → β ≠ 0 →
      Ideal.span {β} = (P.under (𝓞 K)) ^ h →
      ι (μ (Phi K P)) ^ (2 * h * c) = ∏ τ : K →+* ℂ, (τ (β : K)) ^ (2 * a τ * c) := by
  obtain ⟨c, c0, hc⟩ := fin_exp η a hA
  refine ⟨c, c0, fun P hP hl h β h0 hb e => ?_⟩
  let x : Pt := AutomorphicRepresentationsGL.ptk K P hP
  have hW := (weil.phi x).1
  let w0 : x.W := ⟨Phi K P, hW⟩
  let v : HeightOneSpectrum (𝓞 K) := x.v
  let b0 : (v.adicCompletion K)ˣ := weilReciprocityMap x w0
  have hb0 : Valued.v (b0 : v.adicCompletion K) = WithZero.exp (-1 : ℤ) :=
    ((rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).val x w0).trans (congrArg _ (weil.phi x).2.1)
  have hkb : (β : K) ≠ 0 := by simpa using hb
  let β' : Kˣ := Units.mk0 (β : K) hkb
  let α : Kˣ := β' ^ 2
  obtain ⟨v1, v2⟩ := val_gen (v := v) hb e
  have ev : ∀ w : HeightOneSpectrum (𝓞 K), (Valued.v (evI w (principalIdele₄ K α) : w.adicCompletion K)) = (w.intValuation β) ^ 2 := fun w => by
    rw [ideleComponent_principalIdele₂]
    show Valued.v (algebraMap K (w.adicCompletion K) (α : K)) = _
    have := w.valuedAdicCompletion_eq_valuation' (K := K) (α : K)
    refine Eq.trans this ?_
    rw [show (α : K) = (algebraMap (𝓞 K) K β) ^ 2 from rfl, map_pow, w.valuation_of_algebraMap]
  have hloc : ((η.χ (atF v b0) : ℂˣ) : ℂ) = ι (μ (Phi K P)) := by
    have h1 := hμ.2 P hP hl w0
    rw [AutomorphicRepresentationsGL.Hecke.loc_apply] at h1
    rw [show atF v b0 = AutomorphicRepresentationsGL.localIdeleEmbedding₂ v b0 from R.eq_of_isLocalIdeleAtFinitePlace (R.localIdele_spec _ _) (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion v _)]
    exact h1.symm
  have key := at_place η a hA hc α ?_ v (b0 ^ (2 * h)) ?_ ?_
  · rw [map_pow, map_pow] at key
    have k2 := congrArg Units.val key
    simp only [Units.val_pow_eq_pow_val, Units.coe_prod, Units.val_zpow_eq_zpow_val, archimedeanComponentAt_principal, hloc] at k2
    rw [pow_mul, k2]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [show (α : K) = (β : K) ^ 2 from rfl, map_pow, ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast; ring
  · intro w
    rw [show principalIdele₄ K α = (principalIdele₄ K β') ^ 2 from map_pow _ _ _]
    show 0 < (((principalIdele₄ K β').1.1 w ^ 2 : ℝˣ) : ℝ)
    rw [Units.val_pow_eq_pow_val]
    exact sq_pos_iff.2 (Units.ne_zero _)
  · intro w hw
    rw [ev, v2 w hw, one_pow]
  · rw [ev, v1, Units.val_pow_eq_pow_val, map_pow]
    rw [hb0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul]
    congr 1
    simp
end
end DworkFamily.StickelbergerRootsOfUnity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.StickelbergerRootsOfUnity
variable {p m : ℕ} [Fact p.Prime] {P : Ideal Zb}

lemma m_not_mem (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (hm : ¬ p ∣ m) : (m : Zb) ∉ P := fun h => by
  have pp := (Fact.out : p.Prime)
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 (pp.coprime_iff_not_dvd.2 hm)
  have e2 : (a : Zb) * p + b * m = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e2 ▸ P.add_mem (P.mul_mem_left _ hp) (P.mul_mem_left _ h)))

lemma root_inj (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (m0 : 0 < m) (hm : ¬ p ∣ m) {z z' : Zb} (h : z ^ m = 1)
    (h' : z' ^ m = 1) (e : z - z' ∈ P) : z = z' := by
  by_contra ne
  set w : Zb := z * z' ^ (m - 1) with hw
  have z1 : z' ^ (m - 1) * z' = 1 := by rw [← pow_succ, Nat.sub_add_cancel m0, h']
  have w1 : w ^ m = 1 := by rw [hw, mul_pow, h, one_mul, ← pow_mul, mul_comm, pow_mul, h', one_pow]
  have w2 : w - 1 ∈ P := by
    have : w - 1 = (z - z') * z' ^ (m - 1) := by
      rw [hw, sub_mul, mul_comm z' (z' ^ (m - 1)), z1]
    exact this ▸ P.mul_mem_right _ e
  have w3 : w ≠ 1 := fun hw1 => ne (by
    have : w * z' = z := by rw [hw, mul_assoc, z1, mul_one]
    rw [← this, hw1, one_mul])
  have w4 : ∑ i ∈ range m, w ^ i = 0 := by
    have := geom_sum_mul w m
    rw [w1, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 w3)
  have w5 : ∀ i, w ^ i - 1 ∈ P := fun i => by
    have := sub_dvd_pow_sub_pow w 1 i
    rw [one_pow] at this
    obtain ⟨c, hc⟩ := this
    rw [hc]; exact P.mul_mem_right _ w2
  have w6 : (m : Zb) ∈ P := by
    have : (m : Zb) = - ∑ i ∈ range m, (w ^ i - 1) := by
      rw [Finset.sum_sub_distrib, w4]; simp
    rw [this]
    exact P.neg_mem (P.sum_mem fun i _ => w5 i)
  exact m_not_mem hP hp hm w6

def integralMk (x : Qb) (h : IsIntegral ℤ x) : Zb := (⟨x, h⟩ : integralClosure ℤ Qb)
lemma coe_integralMk (x : Qb) (h : IsIntegral ℤ x) : ((integralMk x h : Zb) : Qb) = x := rfl

lemma exists_prim (m0 : 0 < m) : ∃ z : Zb, IsPrimitiveRoot z m := by
  have : NeZero (m : Qb) := ⟨by exact_mod_cast m0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb m
  have hi : IsIntegral ℤ ζ := hζ.isIntegral m0
  have h2 : IsPrimitiveRoot (algebraMap Zb Qb (integralMk ζ hi)) m := hζ
  exact ⟨integralMk ζ hi, h2.of_map_of_injective RingOfIntegers.coe_injective⟩

lemma exists_lift (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (m0 : 0 < m) (hm : ¬ p ∣ m) {ξ : Zb ⧸ P} (h : ξ ^ m = 1) :
    ∃ z : Zb, z ^ m = 1 ∧ Ideal.Quotient.mk P z = ξ := by
  obtain ⟨z0, hz⟩ := exists_prim m0
  have : NeZero m := ⟨m0.ne'⟩
  have : IsDomain (Zb ⧸ P) := Ideal.Quotient.isDomain P
  have hx : IsPrimitiveRoot (Ideal.Quotient.mk P z0) m := by
    refine ⟨by rw [← map_pow, hz.pow_eq_one, map_one], fun d hd => hz.dvd_of_pow_eq_one d ?_⟩
    rw [← map_pow, ← map_one (Ideal.Quotient.mk P), Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hd
    exact root_inj hP hp m0 hm (by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]) (one_pow _) hd
  obtain ⟨i, -, rfl⟩ := hx.eq_pow_of_pow_eq_one h
  exact ⟨z0 ^ i, by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow], map_pow _ _ _⟩

lemma tch_mk_of_pow_eq_one (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (m0 : 0 < m) (hm : ¬ p ∣ m) {z : Zb} (h : z ^ m = 1) :
    tch m P (Ideal.Quotient.mk P z) = (z : Qb) := by
  have ex : ∃ c : Zb, c ^ m = 1 ∧ Ideal.Quotient.mk P c = Ideal.Quotient.mk P z := ⟨z, h, rfl⟩
  rw [tch, dif_pos ex]
  have := ex.choose_spec
  congr 1
  exact root_inj hP hp m0 hm this.1 h (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.1 this.2)
end DworkFamily.StickelbergerRootsOfUnity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Finset Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.StickelbergerRootsOfUnity
variable {p m e : ℕ} [Fact p.Prime] {P : Ideal Zb}

def zmodToResidueField (hp : (p : Zb) ∈ P) [hP : P.IsMaximal] : ZMod p →+* Zb ⧸ P :=
  haveI : Nontrivial (Zb ⧸ P) := Ideal.Quotient.nontrivial_iff.2 hP.ne_top
  haveI : CharP (Zb ⧸ P) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (Ideal.Quotient.mk P)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hp)
  ZMod.castHom (dvd_refl p) (Zb ⧸ P)

def powerResidueTeichmullerChar (m e : ℕ) (P : Ideal Zb) (ι : ZMod p →+* Zb ⧸ P) (y : ZMod p) : Qb :=
  if y = 0 then 0 else tch m P (ι y ^ e)

lemma exists_eq_zmodToResidueField_of_pow_eq_one (hp : (p : Zb) ∈ P) [hP : P.IsMaximal] {z : Zb ⧸ P} (hz : z ^ (p - 1) = 1) :
    ∃ y : ZMod p, y ≠ 0 ∧ z = zmodToResidueField hp y := by
  classical
  let _ : Field (Zb ⧸ P) := Ideal.Quotient.field P
  have pp := (Fact.out : p.Prime)
  have p1 : 0 < p - 1 := by have := pp.two_le; omega
  let ι := zmodToResidueField hp
  have inj : Function.Injective ι := ι.injective
  have sub : ((univ.erase (0 : ZMod p)).image ι) ⊆ nthRootsFinset (p - 1) (1 : Zb ⧸ P) := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [mem_nthRootsFinset p1, ← map_pow, ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase hy), map_one]
  have cd : (nthRootsFinset (p - 1) (1 : Zb ⧸ P)).card ≤ ((univ.erase (0 : ZMod p)).image ι).card := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have e1 := Finset.eq_of_subset_of_card_le sub cd
  have : z ∈ nthRootsFinset (p - 1) (1 : Zb ⧸ P) := (mem_nthRootsFinset p1 _).2 hz
  rw [← e1] at this
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 this
  exact ⟨y, Finset.ne_of_mem_erase hy, rfl⟩

lemma exists_pow_eq_residueField (m0 : 0 < m) (x : Zb ⧸ P) : ∃ u : Zb ⧸ P, u ^ m = x := by
  obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x' : Qb) m0
  have hi : IsIntegral ℤ z := IsIntegral.of_pow m0 (hz ▸ x'.2)
  refine ⟨Ideal.Quotient.mk P (integralMk z hi), ?_⟩
  rw [← map_pow]
  congr 1
  exact RingOfIntegers.ext (by simpa [coe_integralMk] using hz)

lemma ht1_aux (hp : (p : Zb) ∈ P) (m0 : 0 < m) (hm : ¬ p ∣ m) [hP : P.IsMaximal] {ξ : Zb ⧸ P} (h : ξ ^ m = 1) :
    tch m P ξ ^ m = 1 := by
  obtain ⟨z, h1, rfl⟩ := exists_lift hP hp m0 hm h
  rw [tch_mk_of_pow_eq_one hP hp m0 hm h1]
  exact_mod_cast congrArg (fun x : Zb => (x : Qb)) h1

lemma teichmuller_mul₂ (hp : (p : Zb) ∈ P) (m0 : 0 < m) (hm : ¬ p ∣ m) [hP : P.IsMaximal] {ξ ξ' : Zb ⧸ P} (h : ξ ^ m = 1)
    (h' : ξ' ^ m = 1) : tch m P (ξ * ξ') = tch m P ξ * tch m P ξ' := by
  obtain ⟨z, h1, rfl⟩ := exists_lift hP hp m0 hm h
  obtain ⟨z', h2, rfl⟩ := exists_lift hP hp m0 hm h'
  rw [← map_mul, tch_mk_of_pow_eq_one hP hp m0 hm h1, tch_mk_of_pow_eq_one hP hp m0 hm h2, tch_mk_of_pow_eq_one hP hp m0 hm (by rw [mul_pow, h1, h2, one_mul])]
  rfl

lemma ht2_aux (hp : (p : Zb) ∈ P) (m0 : 0 < m) (hm : ¬ p ∣ m) [hP : P.IsMaximal] (μ : Finset (Zb ⧸ P))
    (hμ : ∀ x, x ∈ μ ↔ x ^ m = 1) {c : ℕ} (c0 : 0 < c) (c1 : c < m) : ∑ ξ ∈ μ, tch m P ξ ^ c = 0 := by
  obtain ⟨z0, hz⟩ := exists_prim m0
  set x0 := Ideal.Quotient.mk P z0 with hx0
  have x1 : x0 ^ m = 1 := by rw [hx0, ← map_pow, hz.pow_eq_one, map_one]
  have t0 : tch m P x0 = (z0 : Qb) := tch_mk_of_pow_eq_one hP hp m0 hm hz.pow_eq_one
  have shift : (z0 : Qb) ^ c * ∑ ξ ∈ μ, tch m P ξ ^ c = ∑ ξ ∈ μ, tch m P ξ ^ c := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun ξ _ => x0 * ξ) (fun ξ _ => x0 ^ (m - 1) * ξ) (fun ξ h => ?_) (fun ξ h => ?_)
      (fun ξ _ => ?_) (fun ξ _ => ?_) (fun ξ h => ?_)
    · rw [hμ] at h ⊢; rw [mul_pow, x1, h, one_mul]
    · rw [hμ] at h ⊢; rw [mul_pow, ← pow_mul, Nat.mul_comm (m - 1) m, pow_mul, x1, one_pow, h, one_mul]
    · rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel m0, x1, one_mul]
    · rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel m0, x1, one_mul]
    · rw [teichmuller_mul₂ hp m0 hm x1 ((hμ _).1 h), t0, mul_pow]
  have ne : (z0 : Qb) ^ c ≠ 1 := fun h => hz.pow_ne_one_of_pos_of_lt c0.ne' c1
    (RingOfIntegers.ext (by simpa using h))
  have : ((z0 : Qb) ^ c - 1) * ∑ ξ ∈ μ, tch m P ξ ^ c = 0 := by rw [sub_mul, shift, one_mul, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ne)
lemma prim_mk (hp : (p : Zb) ∈ P) (m0 : 0 < m) (hm : ¬ p ∣ m) [hP : P.IsMaximal] {z0 : Zb} (hz : IsPrimitiveRoot z0 m) :
    IsPrimitiveRoot (Ideal.Quotient.mk P z0) m := by
  refine ⟨by rw [← map_pow, hz.pow_eq_one, map_one], fun d hd => hz.dvd_of_pow_eq_one d ?_⟩
  rw [← map_pow, ← map_one (Ideal.Quotient.mk P), Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hd
  exact root_inj hP hp m0 hm (by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]) (one_pow _) hd

theorem fermatJacobiTwistedCount_eq (hp : (p : Zb) ∈ P) (m0 : 0 < m) (hm : ¬ p ∣ m) [hP : P.IsMaximal] (he : m * e = p - 1) {s : ℕ}
    (hs : 0 < s) (a : Fin s → ZMod m) (ha : ∀ i, a i ≠ 0) :
    fermatJacobiTwistedCount m s a P p = ((p : Qb) - 1)⁻¹ * ∑ y : Fin s → ZMod p, if ∑ i, y i = 0 then
      ∏ i, powerResidueTeichmullerChar m e P (zmodToResidueField hp) (y i) ^ (m - (a i).val) else 0 := by
  classical
  let _ : Field (Zb ⧸ P) := Ideal.Quotient.field P
  have : NeZero m := ⟨m0.ne'⟩
  have pp := (Fact.out : p.Prime)
  let μ : Finset (Zb ⧸ P) := nthRootsFinset m (1 : Zb ⧸ P)
  let Bs : Finset (Zb ⧸ P) := nthRootsFinset (m * (p - 1)) (1 : Zb ⧸ P)
  have hμ : ∀ x, x ∈ μ ↔ x ^ m = 1 := fun x => mem_nthRootsFinset m0 _
  have hB : ∀ x, x ∈ Bs ↔ x ^ (m * (p - 1)) = 1 := fun x =>
    mem_nthRootsFinset (Nat.mul_pos m0 (by have := pp.two_le; omega)) _
  let a' : Fin s → ℕ := fun i => (a i).val
  have a0 : ∀ i, 0 < a' i := fun i => Nat.pos_of_ne_zero fun h => ha i ((ZMod.val_eq_zero _).1 h)
  have a1 : ∀ i, a' i < m := fun i => ZMod.val_lt _
  have c2 := count2 (p := p) hs μ Bs hμ hB m0 (tch m P) (fun ξ h => ht1_aux hp m0 hm ((hμ _).1 h))
    (fun c c0 c1 => ht2_aux hp m0 hm μ hμ c0 c1) a' a0 a1
  have hr : ∀ x ∈ Bs, ∃ y, y ≠ 0 ∧ x ^ m = zmodToResidueField hp y := fun x hx => by
    refine exists_eq_zmodToResidueField_of_pow_eq_one hp ?_
    rw [← pow_mul]; exact (hB x).1 hx
  obtain ⟨z0, hz⟩ := exists_prim m0
  have cμ : μ.card = m := (prim_mk hp m0 hm hz).card_nthRootsFinset
  have hf : ∀ y, y ≠ 0 → (Bs.filter fun u => u ^ m = zmodToResidueField hp y).card = m := fun y y0 => by
    obtain ⟨u0, hu⟩ := exists_pow_eq_residueField m0 (zmodToResidueField hp y)
    have i0 : zmodToResidueField hp y ≠ 0 := (_root_.map_ne_zero _).2 y0
    have u0' : u0 ≠ 0 := fun h => i0 (by rw [← hu, h, zero_pow m0.ne'])
    have e1 : (Bs.filter fun u => u ^ m = zmodToResidueField hp y) = μ.image (u0 * ·) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_image, hB, hμ]
      constructor
      · rintro ⟨-, h2⟩
        refine ⟨u0⁻¹ * u, ?_, mul_inv_cancel_left₀ u0' u⟩
        rw [mul_pow, h2, inv_pow, hu, inv_mul_cancel₀ i0]
      · rintro ⟨ξ, h1, rfl⟩
        have h2 : (u0 * ξ) ^ m = zmodToResidueField hp y := by rw [mul_pow, h1, mul_one, hu]
        refine ⟨?_, h2⟩
        rw [pow_mul, h2, ← map_pow, ZMod.pow_card_sub_one_eq_one y0, map_one]
    rw [e1, Finset.card_image_of_injective _ (mul_right_injective₀ u0'), cμ]
  have c3 := count3 (zmodToResidueField hp) Bs m0 he hr hf (tch m P) a' a1 (powerResidueTeichmullerChar m e P (zmodToResidueField hp)) (by simp [powerResidueTeichmullerChar])
    (fun y y0 => by simp [powerResidueTeichmullerChar, y0])
  let HF : Finset (Fin s → Zb ⧸ P) := Fintype.piFinset fun _ => μ
  have hH : {ξ : Fin s → Zb ⧸ P | ∀ i, ξ i ^ m = 1} = ↑HF := by
    ext ξ
    simp [HF, hμ]
  have c4 := c2.trans c3
  have cH : Nat.card ({ξ : Fin s → Zb ⧸ P | ∀ i, ξ i ^ m = 1} : Set (Fin s → Zb ⧸ P)) = m ^ s := by
    rw [hH, Nat.card_coe_set_eq, Set.ncard_coe_finset, Fintype.card_piFinset]
    simp [cμ]
  simp only [fermatJacobiTwistedCount, twistedPointCount]
  rw [cH, hH, finsum_mem_coe_finset]
  have mne : ((m : Qb)) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast m0.ne')
  refine Eq.trans (congrArg _ c4) ?_
  rw [Nat.cast_pow, mul_inv, mul_comm (((m : Qb) ^ s)⁻¹), mul_assoc, inv_mul_cancel_left₀ mne]
end DworkFamily.StickelbergerRootsOfUnity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.StickelbergerRootsOfUnity
variable {p m e : ℕ} [Fact p.Prime] {P : Ideal Zb}

def PadicIntImage (p : ℕ) [Fact p.Prime] : Subring (Ql p) :=
  ((algebraMap ℚ_[p] (Ql p)).comp (PadicInt.Coe.ringHom (p := p))).range

lemma p_norm : ‖(p : Ql p)‖ = (p : ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [Padic.norm_p] at h
  simpa using h

lemma p_lt : ‖(p : Ql p)‖ < 1 := by
  rw [p_norm]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

lemma Ap_norm {x : ℤ_[p]} : ‖algebraMap ℚ_[p] (Ql p) (x : ℚ_[p])‖ = ‖x‖ := PadicAlgCl.norm_extends p _

lemma norm_le_one_of_mem_padicIntImage : ∀ x ∈ PadicIntImage p, ‖x‖ ≤ 1 := by
  rintro _ ⟨x, rfl⟩
  exact Ap_norm.trans_le (PadicInt.norm_le_one x)

lemma norm_le_norm_p_of_mem_padicIntImage : ∀ x ∈ PadicIntImage p, ‖x‖ < 1 → ‖x‖ ≤ ‖(p : Ql p)‖ := by
  rintro _ ⟨x, rfl⟩ h
  have h1 : ‖algebraMap ℚ_[p] (Ql p) (x : ℚ_[p])‖ < 1 := h
  rw [Ap_norm] at h1
  obtain ⟨c, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd x).1 h1
  show ‖algebraMap ℚ_[p] (Ql p) (((p : ℤ_[p]) * c : ℤ_[p]) : ℚ_[p])‖ ≤ _
  rw [Ap_norm, norm_mul]
  have e1 : ‖(p : ℤ_[p])‖ = ‖(p : Ql p)‖ := by
    have := Ap_norm (p := p) (x := (p : ℤ_[p]))
    simpa using this.symm
  rw [e1]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one c)

lemma root_Ap (m0 : 0 < m) (hm : m ∣ p - 1) {x : Ql p} (h : x ^ m = 1) : x ∈ PadicIntImage p := by
  obtain ⟨z, hz⟩ := exists_root (p := p) m0 hm
  let g : ℤ_[p] →+* Ql p := (algebraMap ℚ_[p] (Ql p)).comp (PadicInt.Coe.ringHom (p := p))
  have gi : Function.Injective g := (algebraMap ℚ_[p] (Ql p)).injective.comp (Subtype.val_injective)
  have hz2 : IsPrimitiveRoot (g z) m := hz.map_of_injective gi
  have : NeZero m := ⟨m0.ne'⟩
  obtain ⟨i, -, rfl⟩ := hz2.eq_pow_of_pow_eq_one h
  exact ⟨z ^ i, map_pow g z i⟩
section om
variable (f : Qb →+* Ql p) (hf : PadicHodge.Ind f P) (hp : (p : Zb) ∈ P) (m0 : 0 < m) (he : m * e = p - 1) [hP : P.IsMaximal]
include hp m0 he

lemma not_dvd : ¬ p ∣ m := fun h => by
  have pp := (Fact.out : p.Prime)
  have h1 := Nat.le_of_dvd m0 h
  have e0 : e ≠ 0 := by
    rintro rfl; have := pp.two_le; simp at he; omega
  have : m ≤ m * e := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero e0)
  have := pp.two_le; omega

lemma iota_root (y : ZMod p) (hy : y ≠ 0) : (zmodToResidueField hp y ^ e) ^ m = 1 := by
  rw [← pow_mul, mul_comm, he, ← map_pow, ZMod.pow_card_sub_one_eq_one hy, map_one]

lemma teichmullerPowChar_pow_eq_one (y : ZMod p) (hy : y ≠ 0) : powerResidueTeichmullerChar m e P (zmodToResidueField hp) y ^ m = 1 := by
  rw [powerResidueTeichmullerChar, if_neg hy]
  exact ht1_aux hp m0 (not_dvd hp m0 he) (iota_root hp m0 he y hy)

lemma teichmullerPowChar_mul (y y' : ZMod p) : powerResidueTeichmullerChar m e P (zmodToResidueField hp) (y * y') = powerResidueTeichmullerChar m e P (zmodToResidueField hp) y * powerResidueTeichmullerChar m e P (zmodToResidueField hp) y' := by
  by_cases h : y = 0
  · simp [powerResidueTeichmullerChar, h]
  by_cases h' : y' = 0
  · simp [powerResidueTeichmullerChar, h']
  rw [powerResidueTeichmullerChar, powerResidueTeichmullerChar, powerResidueTeichmullerChar, if_neg h, if_neg h', if_neg (mul_ne_zero h h'), map_mul, mul_pow]
  exact teichmuller_mul₂ hp m0 (not_dvd hp m0 he) (iota_root hp m0 he y h) (iota_root hp m0 he y' h')

lemma powerResidueChar_one : powerResidueTeichmullerChar m e P (zmodToResidueField hp) (1 : ZMod p) = 1 := by
  rw [powerResidueTeichmullerChar, if_neg one_ne_zero, map_one, one_pow]
  have := tch_mk_of_pow_eq_one hP hp m0 (not_dvd hp m0 he) (z := 1) (one_pow m)
  simpa using this

def om (hp : (p : Zb) ∈ P) (m0 : 0 < m) (he : m * e = p - 1) : MulChar (ZMod p) (Ql p) where
  toFun y := f (powerResidueTeichmullerChar m e P (zmodToResidueField hp) y)
  map_one' := by rw [powerResidueChar_one hp m0 he, map_one]
  map_mul' y y' := by rw [teichmullerPowChar_mul hp m0 he, map_mul]
  map_nonunit' y h := by
    have : y = 0 := by
      by_contra h0
      exact h (isUnit_iff_ne_zero.2 h0)
    simp [powerResidueTeichmullerChar, this]

lemma padicTeichmullerChar_apply (y : ZMod p) : om f hp m0 he y = f (powerResidueTeichmullerChar m e P (zmodToResidueField hp) y) := rfl

lemma padicTeichmullerChar_pow_eq_one : om f hp m0 he ^ m = 1 := by
  refine MulChar.ext fun u => ?_
  rw [MulChar.pow_apply' _ m0.ne', padicTeichmullerChar_apply, ← map_pow, teichmullerPowChar_pow_eq_one hp m0 he _ u.ne_zero, map_one, MulChar.one_apply u.isUnit]

lemma om_mem_Ap (y : ZMod p) : om f hp m0 he y ∈ PadicIntImage p := by
  by_cases h : y = 0
  · rw [h, MulChar.map_zero]; exact (PadicIntImage p).zero_mem
  · refine root_Ap m0 ⟨e, he.symm⟩ ?_
    rw [padicTeichmullerChar_apply, ← map_pow, teichmullerPowChar_pow_eq_one hp m0 he _ h, map_one]

include hf in
lemma norm_om_sub_pow_lt_one (y : ℕ) (y0 : 0 < y) (y1 : y < p) : ‖om f hp m0 he (y : ZMod p) - (y : Ql p) ^ e‖ < 1 := by
  have yne : (y : ZMod p) ≠ 0 := fun h => by
    have := Nat.le_of_dvd y0 ((ZMod.natCast_eq_zero_iff _ _).1 h); omega
  have h1 := iota_root hp m0 he _ yne
  obtain ⟨z, hz, hz2⟩ := exists_lift hP hp m0 (not_dvd hp m0 he) h1
  have ey : zmodToResidueField hp (y : ZMod p) ^ e = Ideal.Quotient.mk P ((y : Zb) ^ e) := by
    rw [map_natCast, map_pow, map_natCast]
  have t1 : powerResidueTeichmullerChar m e P (zmodToResidueField hp) (y : ZMod p) = (z : Qb) := by
    rw [powerResidueTeichmullerChar, if_neg yne, ← hz2, tch_mk_of_pow_eq_one hP hp m0 (not_dvd hp m0 he) hz]
  have m1 : z - (y : Zb) ^ e ∈ P := by
    rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, hz2, ey]
  have := (hf _).1 m1
  rw [padicTeichmullerChar_apply, t1]
  simpa using this
include hf in
theorem fermatJacobiTwistedCount_norm {s : ℕ} (hs : 0 < s) (a : Fin s → ZMod m) (ha : ∀ i, a i ≠ 0) (n : ℕ)
    (hn : ∑ i, (a i).val = m * n) : ‖f (fermatJacobiTwistedCount m s a P p)‖ * ‖(p : Ql p)‖ = ‖(p : Ql p)‖ ^ n := by
  have pp := (Fact.out : p.Prime)
  have : NeZero m := ⟨m0.ne'⟩
  have : NeZero (p : Ql p) := ⟨by exact_mod_cast pp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql p) p
  have hdiv : (p - 1) / m = e := by rw [← he]; exact Nat.mul_div_cancel_left _ m0
  have st := stick_sum p_lt (PadicIntImage p) norm_le_one_of_mem_padicIntImage norm_le_norm_p_of_mem_padicIntImage hζ m0 ⟨e, he.symm⟩ (om f hp m0 he) (padicTeichmullerChar_pow_eq_one f hp m0 he) (om_mem_Ap f hp m0 he)
    (fun y y0 y1 => by rw [hdiv]; exact norm_om_sub_pow_lt_one f hf hp m0 he y y0 y1) hs (fun i => (a i).val)
    (fun i => Nat.pos_of_ne_zero fun h => ha i ((ZMod.val_eq_zero _).1 h)) (fun i => ZMod.val_lt _) n hn
  have n1 : ‖((p : Ql p) - 1)‖ = 1 := by
    have : (p : Ql p) - 1 = ((p - 1 : ℕ) : Ql p) := by rw [Nat.cast_sub pp.one_le]; simp
    rw [this]
    exact nat_norm_one pp p_lt fun h => by
      have := Nat.le_of_dvd (by have := pp.two_le; omega) h
      have := pp.two_le; omega
  rw [fermatJacobiTwistedCount_eq hp m0 (not_dvd hp m0 he) he hs a ha, map_mul, map_inv₀, norm_mul, norm_inv, map_sub, map_natCast, map_one, n1,
    inv_one, one_mul, ← st, mul_comm]
  congr 2
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [apply_ite f, map_prod, map_zero]
  simp only [map_pow, padicTeichmullerChar_apply]
end om
lemma pow_modEq {M : Type} [Monoid M] {w : M} {m i j : ℕ} (h : w ^ m = 1) (e : i ≡ j [MOD m]) : w ^ i = w ^ j := by
  rw [pow_eq_pow_mod i h, pow_eq_pow_mod j h, e]

theorem fermatJacobiTwistedCount_gal (hp : (p : Zb) ∈ P) (m0 : 0 < m) (he : m * e = p - 1) [hP : P.IsMaximal] {s : ℕ} (hs : 0 < s)
    (a : Fin s → ZMod m) (ha : ∀ i, a i ≠ 0) (g : G) (t : ZMod m) (ht : ∀ z : Qb, z ^ m = 1 → g z = z ^ t.val)
    (tu : IsUnit t) : g (fermatJacobiTwistedCount m s a P p) = fermatJacobiTwistedCount m s (fun i => t * a i) P p := by
  have : NeZero m := ⟨m0.ne'⟩
  have ha' : ∀ i, t * a i ≠ 0 := fun i h => ha i (tu.mul_right_eq_zero.1 h)
  rw [fermatJacobiTwistedCount_eq hp m0 (not_dvd hp m0 he) he hs a ha, fermatJacobiTwistedCount_eq hp m0 (not_dvd hp m0 he) he hs _ ha', map_mul, map_inv₀,
    map_sub, map_natCast, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [apply_ite g, map_prod, map_zero]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have b1 : (a i).val < m := ZMod.val_lt _
  have c1 : (t * a i).val < m := ZMod.val_lt _
  rw [map_pow]
  by_cases y0 : y i = 0
  · rw [y0, show powerResidueTeichmullerChar m e P (zmodToResidueField hp) (0 : ZMod p) = 0 by simp [powerResidueTeichmullerChar], map_zero, zero_pow (by omega), zero_pow (by omega)]
  · have w1 := teichmullerPowChar_pow_eq_one hp m0 he _ y0
    rw [ht _ w1, ← pow_mul]
    refine pow_modEq w1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_)
    rw [Nat.cast_mul, Nat.cast_sub b1.le, Nat.cast_sub c1.le]
    simp
end DworkFamily.StickelbergerRootsOfUnity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.StickelbergerRootsOfUnity
variable {p m : ℕ} [Fact p.Prime] {P : Ideal Zb}

lemma mem_cyc {z : Qb} (h : z ^ m = 1) : z ∈ cyc m := IntermediateField.subset_adjoin _ _ h

lemma fix_cyc (ρ : G) (h : ∀ z : Qb, z ^ m = 1 → ρ z = z) {x : Qb} (hx : x ∈ cyc m) : ρ x = x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz => exact h z hz
  | algebraMap r => exact ρ.commutes r
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

lemma exists_eq_algebraMap_padic_of_mem_cyclotomic (f : Qb →+* Ql p) (m0 : 0 < m) (hm : m ∣ p - 1) {x : Qb} (hx : x ∈ cyc m) :
    ∃ q : ℚ_[p], f x = algebraMap ℚ_[p] (Ql p) q := by
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨c, hc⟩ := root_Ap (p := p) m0 hm (x := f z) (by rw [← map_pow, hz, map_one])
    exact ⟨c, hc.symm⟩
  | algebraMap r =>
    refine ⟨(r : ℚ_[p]), ?_⟩
    rw [show algebraMap ℚ Qb r = (r : Qb) from rfl]
    simp
  | add a b _ _ ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u + v, by rw [map_add, hu, hv, map_add]⟩
  | inv a _ ha =>
    obtain ⟨u, hu⟩ := ha
    exact ⟨u⁻¹, by rw [map_inv₀, hu, map_inv₀]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u * v, by rw [map_mul, hu, hv, map_mul]⟩

lemma emb_ext {L : Type} [Field L] [IsAlgClosed L] {K : Fld} (σ : K →+* L) :
    ∃ τ : Qb →+* L, ∀ x : K, τ (x : Qb) = σ x := by
  let _ := σ.toAlgebra
  exact ⟨(IsAlgClosed.lift : Qb →ₐ[K] L).toRingHom, fun x => (IsAlgClosed.lift : Qb →ₐ[K] L).commutes x⟩

lemma card_quot {R : Type} [CommRing R] {I : Ideal R} (hI : I.IsMaximal) (hp : (p : R) ∈ I)
    (h : ∀ x, ∃ n : ℕ, x - (n : R) ∈ I) : Nat.card (R ⧸ I) = p := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI.ne_top
  have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (Ideal.Quotient.mk I)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hp)
  let _ : Field (R ⧸ I) := Ideal.Quotient.field I
  let φ : ZMod p →+* R ⧸ I := ZMod.castHom (dvd_refl p) (R ⧸ I)
  have b : Function.Bijective φ := ⟨φ.injective, fun x => by
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨n, hn⟩ := h x'
    refine ⟨(n : ZMod p), ?_⟩
    rw [map_natCast, ← map_natCast (Ideal.Quotient.mk I)]
    exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 hn).symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ b), Nat.card_zmod]
lemma norm_map_integral_le_one (f : Qb →+* Ql p) (y : Zb) : ‖f (y : Qb)‖ ≤ 1 :=
  mem_padicClosureIntegers_iff_norm_le_one₂.1 (Valuation.Integers.mem_of_integral (Valuation.integer.integers (Valued.v : Valuation (Ql p) NNReal))
    (x := f y) (map_isIntegral_int f y.isIntegral_coe).tower_top)

lemma coe_smul (g : G) (y : Zb) : ((g • y : Zb) : Qb) = g (y : Qb) := rfl

section place
variable [NumberField (cyc m)]

lemma coeZ (x : 𝓞 (cyc m)) : ((algebraMap (𝓞 (cyc m)) Zb x : Zb) : Qb) = ((x : cyc m) : Qb) := rfl

lemma under_mem {f : Qb →+* Ql p} (hf : PadicHodge.Ind f P) (x : 𝓞 (cyc m)) :
    x ∈ P.under (𝓞 (cyc m)) ↔ ‖f ((x : cyc m) : Qb)‖ < 1 := by
  rw [Ideal.under_def, Ideal.mem_comap]
  exact hf _

lemma res_nat {f : Qb →+* Ql p} (hf : PadicHodge.Ind f P) (m0 : 0 < m) (hm : m ∣ p - 1) (x : 𝓞 (cyc m)) :
    ∃ n : ℕ, x - (n : 𝓞 (cyc m)) ∈ P.under (𝓞 (cyc m)) := by
  obtain ⟨q, hq⟩ := exists_eq_algebraMap_padic_of_mem_cyclotomic f m0 hm ((x : cyc m)).2
  have h1 : ‖q‖ ≤ 1 := by
    rw [← PadicAlgCl.norm_extends p q]
    show ‖algebraMap ℚ_[p] (Ql p) q‖ ≤ 1
    rw [← hq]
    exact norm_map_integral_le_one f (algebraMap (𝓞 (cyc m)) Zb x)
  let q' : ℤ_[p] := ⟨q, h1⟩
  obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range q'
  refine ⟨n, (under_mem hf _).2 ?_⟩
  have h2 : ‖q' - n‖ < 1 := PadicInt.mem_nonunits.1 hn
  rw [← Ap_norm] at h2
  have e1 : ((x - (n : 𝓞 (cyc m)) : 𝓞 (cyc m)) : cyc m) = (x : cyc m) - (n : cyc m) := by simp
  rw [e1]
  simpa [hq] using h2

theorem residueCard_cyclotomic_eq_prime {f : Qb →+* Ql p} (hf : PadicHodge.Ind f P) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (m0 : 0 < m) (hm : m ∣ p - 1) :
    GaloisComparison.qq (cyc m) P = p := by
  have hI : (P.under (𝓞 (cyc m))).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  refine card_quot hI ?_ (res_nat hf m0 hm)
  rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
  exact hp

theorem rho_norm {f : Qb →+* Ql p} (hf : PadicHodge.Ind f P) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (m0 : 0 < m)
    (hm : m ∣ p - 1) {β : 𝓞 (cyc m)} {h : ℕ} (h0 : 0 < h) (hb : Ideal.span {β} = (P.under (𝓞 (cyc m))) ^ h)
    (ρ : G) {z : Qb} (hz : z ^ m = 1) (hne : ρ z ≠ z) : ‖f (ρ ((β : cyc m) : Qb))‖ = 1 := by
  refine le_antisymm (norm_map_integral_le_one f (ρ • algebraMap (𝓞 (cyc m)) Zb β)) (not_lt.1 fun hlt => hne ?_)
  have b1 : ρ • algebraMap (𝓞 (cyc m)) Zb β ∈ P := (hf _).2 hlt
  have hI : ∀ x ∈ P.under (𝓞 (cyc m)), ρ • algebraMap (𝓞 (cyc m)) Zb x ∈ P := fun x hx => by
    have h2 : x ^ h ∈ Ideal.span {β} := hb ▸ Ideal.pow_mem_pow hx h
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 h2
    have h3 : (ρ • algebraMap (𝓞 (cyc m)) Zb x) ^ h = ρ • algebraMap (𝓞 (cyc m)) Zb w * ρ • algebraMap (𝓞 (cyc m)) Zb β := by
      rw [← smul_pow', ← map_pow, ← hw, map_mul, smul_mul']
    exact hP.isPrime.mem_of_pow_mem h (h3 ▸ P.mul_mem_left _ b1)
  have hi : IsIntegral ℤ z := IsIntegral.of_pow m0 (by rw [hz]; exact isIntegral_one)
  let zk : cyc m := ⟨z, mem_cyc hz⟩
  have hik : IsIntegral ℤ zk := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap (cyc m) Qb).injective).1 hi
  let zK : 𝓞 (cyc m) := (⟨zk, hik⟩ : integralClosure ℤ (cyc m))
  obtain ⟨n, hn⟩ := res_nat hf m0 hm zK
  let zZ : Zb := algebraMap (𝓞 (cyc m)) Zb zK
  have zc : (zZ : Qb) = z := rfl
  have z1 : zZ ^ m = 1 := RingOfIntegers.ext (by simpa [zc] using hz)
  have h1 : zZ - (n : Zb) ∈ P := by
    have : algebraMap (𝓞 (cyc m)) Zb (zK - n) ∈ P := by
      rw [Ideal.under_def, Ideal.mem_comap] at hn; exact hn
    rwa [map_sub, map_natCast] at this
  have h2 : ρ • zZ - (n : Zb) ∈ P := by
    have := hI _ hn
    have sn : ρ • (n : Zb) = (n : Zb) := RingOfIntegers.ext (by rw [coe_smul]; simp)
    rwa [map_sub, map_natCast, smul_sub, sn] at this
  have h3 : ρ • zZ - zZ ∈ P := by
    have := P.sub_mem h2 h1
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨e, he⟩ := hm
  have h4 := root_inj hP hp m0 (not_dvd hp m0 he.symm) (by rw [← smul_pow', z1, smul_one]) z1 h3
  exact congrArg (fun y : Zb => (y : Qb)) h4

theorem beta_norm {f : Qb →+* Ql p} (hf : PadicHodge.Ind f P) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (m0 : 0 < m)
    (hm : m ∣ p - 1) {β : 𝓞 (cyc m)} {h : ℕ} (h0 : 0 < h) (hb : Ideal.span {β} = (P.under (𝓞 (cyc m))) ^ h) :
    ‖f ((β : cyc m) : Qb)‖ = ‖(p : Ql p)‖ ^ h := by
  have e1 : Ideal.absNorm (Ideal.span {β}) = p ^ h := by
    rw [hb, map_pow]
    congr 1
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact residueCard_cyclotomic_eq_prime hf hP hp m0 hm
  rw [Ideal.absNorm_span_singleton] at e1
  let fK : cyc m →ₐ[ℚ] Ql p := (f.comp (algebraMap (cyc m) Qb)).toRatAlgHom
  have e2 := Algebra.norm_eq_prod_embeddings ℚ (Ql p) (β : cyc m)
  have e3 : ‖algebraMap ℚ (Ql p) (Algebra.norm ℚ (β : cyc m))‖ = ‖(p : Ql p)‖ ^ h := by
    rw [← Algebra.coe_norm_int β, eq_ratCast, Rat.cast_intCast]
    rcases Int.natAbs_eq (Algebra.norm ℤ β) with h1 | h1 <;> rw [h1, e1] <;> simp
  rw [e2, norm_prod, Finset.prod_eq_single fK (fun σ _ hσ => ?_) (fun h => absurd (mem_univ _) h)] at e3
  · exact e3
  · obtain ⟨τ, hτ⟩ := emb_ext (σ : cyc m →+* Ql p)
    obtain ⟨g, hg⟩ := WeilDeligneTheory.S.emb_rel' f τ
    by_cases hall : ∀ z : Qb, z ^ m = 1 → g z = z
    · refine absurd (AlgHom.ext fun x => ?_) hσ
      show σ x = f (x : Qb)
      have := hτ x
      rw [← hg, fix_cyc g hall x.2] at this
      exact this.symm
    · push_neg at hall
      obtain ⟨z, hz, hne⟩ := hall
      have := rho_norm hf hP hp m0 hm h0 hb g hz hne
      rw [hg, hτ] at this
      exact this
end place
end DworkFamily.StickelbergerRootsOfUnity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.StickelbergerRootsOfUnity
variable {p m : ℕ} [Fact p.Prime] {P : Ideal Zb} [NumberField (cyc m)]

theorem wt_eq {f : Qb →+* Ql p} (hf : PadicHodge.Ind f P) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (m0 : 0 < m)
    (hm : m ∣ p - 1) {β : 𝓞 (cyc m)} {h c : ℕ} (h0 : 0 < h) (c0 : 0 < c) (β0 : β ≠ 0)
    (hb : Ideal.span {β} = (P.under (𝓞 (cyc m))) ^ h) (T : Qb →+* ℂ) (a : (cyc m →+* ℂ) → ℤ) (Jn : Qb)
    (hE : T Jn ^ (2 * h * c) = ∏ τ : cyc m →+* ℂ, (τ (β : cyc m)) ^ (2 * a τ * c)) (g : G) (n : ℕ)
    (hg : ‖f (g Jn)‖ * ‖(p : Ql p)‖ = ‖(p : Ql p)‖ ^ n) :
    a ((T.comp ((g⁻¹ : G) : Qb →+* Qb)).comp (algebraMap (cyc m) Qb)) = (n : ℤ) - 1 := by
  have ex : ∀ τ : cyc m →+* ℂ, ∃ ρ : G, ∀ x : cyc m, T (ρ (x : Qb)) = τ x := fun τ => by
    obtain ⟨τ', h1⟩ := emb_ext τ
    obtain ⟨g', hg'⟩ := WeilDeligneTheory.emb_rel T τ'
    exact ⟨g', fun x => (hg' _).trans (h1 x)⟩
  choose ρ hρ using ex
  set B : Qb := ((β : cyc m) : Qb) with hB
  let τs : cyc m →+* ℂ := (T.comp ((g⁻¹ : G) : Qb →+* Qb)).comp (algebraMap (cyc m) Qb)
  have E : Jn ^ (2 * h * c) = ∏ τ : cyc m →+* ℂ, (ρ τ B) ^ (2 * a τ * c) := T.injective (by
    rw [map_pow, hE, map_prod]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [map_zpow₀, hρ])
  have N : ‖f (g Jn)‖ ^ (2 * h * c) = ∏ τ : cyc m →+* ℂ, ‖f (g (ρ τ B))‖ ^ (2 * a τ * c) := by
    have := congrArg (fun y => ‖f (g y)‖) E
    simp only [map_pow, map_prod, map_zpow₀, norm_pow, norm_prod, norm_zpow] at this
    exact this
  rw [Finset.prod_eq_single τs (fun τ _ hτ => ?_) (fun hh => absurd (mem_univ _) hh)] at N
  · have e1 : ∀ x : cyc m, ρ τs (x : Qb) = (g⁻¹ : G) (x : Qb) := fun x => T.injective (hρ τs x)
    have e2 : g (ρ τs B) = B := by
      rw [hB, e1]; exact g.apply_symm_apply _
    rw [e2, beta_norm hf hP hp m0 hm h0 hb] at N
    have r0 : 0 < ‖(p : Ql p)‖ := lt_of_le_of_ne (norm_nonneg _) (fun h => by
      have := norm_eq_zero.1 h.symm
      exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this))
    have r1 : ‖(p : Ql p)‖ ≠ 1 := p_lt.ne
    have X : ‖f (g Jn)‖ = ‖(p : Ql p)‖ ^ ((n : ℤ) - 1) := by
      rw [zpow_sub₀ r0.ne', zpow_natCast, zpow_one]
      exact eq_div_of_mul_eq r0.ne' hg
    rw [X, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at N
    have N2 := (zpow_right_inj₀ r0 r1).1 N
    have c2 : ((2 * h * c : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (Nat.mul_pos two_pos h0) c0).ne'
    refine mul_right_cancel₀ c2 ?_
    push_cast at N2 ⊢
    show a τs * _ = _
    linear_combination -N2
  · by_cases hall : ∀ z : Qb, z ^ m = 1 → (g * ρ τ) z = z
    · refine absurd (RingHom.ext fun x => ?_) hτ
      have h1 : g (ρ τ (x : Qb)) = x := fix_cyc (g * ρ τ) hall x.2
      have h2 : (g⁻¹ : G) (x : Qb) = ρ τ (x : Qb) :=
        (congrArg (g⁻¹ : G) h1).symm.trans (g.symm_apply_apply _)
      show τ x = T ((g⁻¹ : G) (x : Qb))
      rw [h2, hρ]
    · obtain ⟨z, hz, hne⟩ := not_forall₂.1 hall
      have := rho_norm hf hP hp m0 hm h0 hb (g * ρ τ) hz hne
      have e3 : ‖f (g (ρ τ B))‖ = 1 := this
      rw [e3, one_zpow]
end DworkFamily.StickelbergerRootsOfUnity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.StickelbergerRootsOfUnity

lemma exists_gen {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (I : Ideal R) (hI : I ≠ ⊥) : ∃ h : ℕ, 0 < h ∧ ∃ β : R, β ≠ 0 ∧ Ideal.span {β} = I ^ h := by
  have h1 : I ∈ nonZeroDivisors (Ideal R) := mem_nonZeroDivisors_of_ne_zero hI
  have h2 := pow_card_eq_one (x := ClassGroup.mk0 ⟨I, h1⟩)
  rw [← map_pow] at h2
  have h3 : ((⟨I, h1⟩ ^ Fintype.card (ClassGroup R) : nonZeroDivisors (Ideal R)) : Ideal R).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)).1 h2
  obtain ⟨β, hβ⟩ := h3.principal
  refine ⟨Fintype.card (ClassGroup R), Fintype.card_pos, β, ?_, ?_⟩
  · rintro rfl
    have : I ^ Fintype.card (ClassGroup R) = ⊥ := by
      simpa using hβ
    exact pow_ne_zero _ hI this
  · simpa using hβ.symm

theorem ex_weights {l : ℕ} [Fact l.Prime] (j : Qb →+* Ql l) (J : Jac l j) {m s : ℕ} (a : Fin s → ZMod m) (m0 : 0 < m)
    (hl : ¬ l ∣ m) (s2 : 2 ≤ s) (ha : ∀ i, a i ≠ 0) (hs : ∑ i, a i = 0) [NumberField (cyc m)] (ι : Ql l ≃+* ℂ)
    (η : AutomorphicRepresentationsGL.Hecke (cyc m)) (b : (cyc m →+* ℂ) → ℤ)
    (hrc : AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι η (fun g => ((J.th m s a g : Ol l) : Ql l))) (hA : LocalCoefficients.Alg η b) (g : G) (t : ZMod m)
    (ht : ∀ z : Qb, z ^ m = 1 → g z = z ^ t.val) (tu : IsUnit t) :
    b (((ι.toRingHom.comp j).comp ((g⁻¹ : G) : Qb →+* Qb)).comp (algebraMap (cyc m) Qb)) = Z.wt m s a t := by
  have : NeZero m := ⟨m0.ne'⟩
  obtain ⟨c, c0, hform⟩ := frob_form ι η b _ hrc hA
  obtain ⟨p, pp, hpl, hpm⟩ := Nat.exists_prime_gt_modEq_one (k := m) (l + m) m0.ne'
  have : Fact p.Prime := ⟨pp⟩
  have hm : m ∣ p - 1 := (Nat.modEq_iff_dvd' pp.one_le).1 hpm.symm
  obtain ⟨e, he⟩ := id hm
  let f : Qb →+* Ql p := (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom
  obtain ⟨P, hP, hpP, hf⟩ := (PadicHodge.trans p).ind f
  have := hP
  have lt_nd : ∀ n : ℕ, 0 < n → n < p → ¬ p ∣ n := fun n n0 n1 h => by
    have := Nat.le_of_dvd n0 h; omega
  have hlP : (l : Zb) ∉ P := m_not_mem hP hpP (lt_nd l (Fact.out : l.Prime).pos (by omega))
  have hmP : (m : Zb) ∉ P := m_not_mem hP hpP (lt_nd m m0 (by omega))
  have hI : (P.under (𝓞 (cyc m))).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  obtain ⟨h, h0, β, β0, hβ⟩ := exists_gen (P.under (𝓞 (cyc m)))
    (Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField _))
  have fp : IsFrob (cyc m) P (Classical.epsilon (IsFrob (cyc m) P)) := Classical.epsilon_spec (WeilDeligneTheory.ex_frob (cyc m) P)
  have fr := J.frob m s a P _ m0 hl s2 ha hs hP hlP hmP fp
  rw [residueCard_cyclotomic_eq_prime hf hP hpP m0 hm] at fr
  have F := hform P hP hlP h β h0 β0 hβ
  let Jn : Qb := (-1) ^ s * fermatJacobiTwistedCount m s a P p
  let T : Qb →+* ℂ := ι.toRingHom.comp j
  have hT : T Jn = ι ((J.th m s a (WeilDeligneTheory.Phi (cyc m) P) : Ol l) : Ql l) := by
    show ι (j Jn) = ι _
    congr 1
    rw [show WeilDeligneTheory.Phi (cyc m) P = (Classical.epsilon (IsFrob (cyc m) P))⁻¹ from rfl, fr]
    simp [Jn]
  have hE : T Jn ^ (2 * h * c) = ∏ τ : cyc m →+* ℂ, (τ (β : cyc m)) ^ (2 * b τ * c) := by
    rw [hT]; exact F
  have tU : ∀ i, t * a i ≠ 0 := fun i hh => ha i (tu.mul_right_eq_zero.1 hh)
  have dv : m ∣ ∑ i, (t * a i).val := (ZMod.natCast_eq_zero_iff _ _).1 (by
    rw [Nat.cast_sum]
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
    rw [← Finset.mul_sum, hs, mul_zero])
  obtain ⟨n, hn⟩ := dv
  have gj : g Jn = (-1) ^ s * fermatJacobiTwistedCount m s (fun i => t * a i) P p := by
    simp only [Jn]
    rw [map_mul, map_pow, map_neg, map_one, fermatJacobiTwistedCount_gal hpP m0 he.symm (by omega) a ha g t ht tu]
  have jn := fermatJacobiTwistedCount_norm f hf hpP m0 he.symm (by omega) (fun i => t * a i) tU n hn
  have hg : ‖f (g Jn)‖ * ‖(p : Ql p)‖ = ‖(p : Ql p)‖ ^ n := by
    rw [gj, map_mul, norm_mul, map_pow, map_neg, map_one, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact jn
  have w := wt_eq hf hP hpP m0 hm h0 c0 β0 hβ T b Jn hE g n hg
  refine w.trans ?_
  have hz : ∑ i, ((t * a i).val : ℤ) = (m : ℤ) * n := by exact_mod_cast hn
  rw [Z.wt, hz, Int.mul_ediv_cancel_left _ (by exact_mod_cast m0.ne')]
end DworkFamily.StickelbergerRootsOfUnity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Finset
open PolarisedDeformation
set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.Z
open DworkFamily.StickelbergerRootsOfUnity

theorem key_wt {l : ℕ} [Fact l.Prime] (j : Qb →+* Ql l) (J : Jac l j) {m s : ℕ} (a : Fin s → ZMod m) (m0 : 0 < m)
    (hl : ¬ l ∣ m) (s2 : 2 ≤ s) (ha : ∀ i, a i ≠ 0) (hs : ∑ i, a i = 0) [NumberField (cyc m)] (ι : Ql l ≃+* ℂ)
    (η : AutomorphicRepresentationsGL.Hecke (cyc m)) (b : (cyc m →+* ℂ) → ℤ)
    (hrc : AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι η (fun g => ((J.th m s a g : Ol l) : Ql l))) (hA : LocalCoefficients.Alg η b) (τ : Qb →+* Ql l) :
    b (ι.toRingHom.comp (τ.comp (algebraMap (cyc m) Qb))) = wt m s a (tOf m τ j) := by
  have : NeZero m := ⟨m0.ne'⟩
  have : NeZero (m : Qb) := ⟨by exact_mod_cast m0.ne'⟩
  obtain ⟨ρ, hρ⟩ := WeilDeligneTheory.S.emb_rel' j τ
  obtain ⟨z0, hz0⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb m
  let g : G := ρ⁻¹
  have gρ : ∀ x, ρ (g x) = x := fun x => ρ.apply_symm_apply x
  have hj : ∀ x, τ (g x) = j x := fun x => by rw [← hρ, gρ]
  have g1 : (g z0) ^ m = 1 := by rw [← map_pow, hz0.pow_eq_one, map_one]
  obtain ⟨i, hi, e1⟩ := hz0.eq_pow_of_pow_eq_one g1
  have hex : ∃ t : ZMod m, ∀ z : Qb, z ^ m = 1 → j z = τ z ^ t.val := by
    refine ⟨(i : ZMod m), fun z hz => ?_⟩
    obtain ⟨r, -, rfl⟩ := hz0.eq_pow_of_pow_eq_one hz
    rw [ZMod.val_cast_of_lt hi, ← hj, map_pow, ← e1, ← pow_mul, mul_comm, pow_mul, map_pow]
  have ht0 : tOf m τ j = hex.choose := dif_pos hex
  rw [ht0]
  set t := hex.choose with htd
  have ht1 := hex.choose_spec
  rw [← htd] at ht1
  have ht : ∀ z : Qb, z ^ m = 1 → g z = z ^ t.val := fun z hz => τ.injective (by
    rw [hj, ht1 z hz, map_pow])
  have tu : IsUnit t := by
    have h1 : IsPrimitiveRoot (g z0) m := hz0.map_of_injective (f := g) g.injective
    rw [ht _ hz0.pow_eq_one, hz0.pow_iff_coprime m0] at h1
    have := (ZMod.isUnit_iff_coprime t.val m).2 h1
    rwa [ZMod.natCast_zmod_val] at this
  have w := StickelbergerRootsOfUnity.ex_weights j J a m0 hl s2 ha hs ι η b hrc hA g t ht tu
  rw [← w]
  congr 1
  refine RingHom.ext fun x => ?_
  show ι (τ (x : Qb)) = ι (j ((g⁻¹ : G) (x : Qb)))
  rw [show (g⁻¹ : G) = ρ from inv_inv ρ, hρ]

theorem stk : StickelbergerHodgeTateWeights := by
  refine ⟨1, Or.inl rfl, fun l _ j J m s a m0 hlm s2 ha hs P hP hl => ?_⟩
  have pl := (Fact.out : l.Prime)
  have : NeZero m := ⟨m0.ne'⟩
  have m1 : m ≠ 1 := by
    rintro rfl
    exact ha ⟨0, by omega⟩ (Subsingleton.elim _ _)
  have hlnm : ¬ l ∣ m := fun h => by
    have h1 : m ∣ l - 1 := (Nat.modEq_iff_dvd' pl.one_le).1 hlm.symm
    have h2 := Nat.le_of_dvd m0 h
    have h3 := Nat.le_of_dvd (by have := pl.two_le; omega) h1
    have := pl.two_le; omega
  have nf : NumberField (cyc m) := { to_finiteDimensional := DworkFamily.M.MonodromyTraceIdentity.fd_cyc m0 }
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have hr := J.rep m s a m0 hlnm s2 ha hs
  have hbox := fun (P : Ideal Zb) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) => J.cris m s a P m0 hlnm s2 ha hs hP hl
  obtain ⟨η, b, ν, hrc, hw, hν, he⟩ := PolarisedDeformation.quotientKrullDim.setup ι (J.th m s a) hr fun P hP hl => by
    obtain ⟨-, M, h, -⟩ := hbox P hP hl
    exact ⟨M, h⟩
  have hA := LocalCoefficients.alg_of_wt hw
  obtain ⟨-, M, hdR, -⟩ := hbox P hP hl
  refine ⟨hdR.1, fun τ hτ => ⟨(hdR.2 τ hτ).1, ?_⟩⟩
  have o := ((PadicHodge.trans l).op P τ (cyc m) hτ inferInstance).1
  have h1 := ((LocalCoefficients.rChar_at_l hν P hP hl).1.2 τ hτ).2
  have t := (PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws l) o le_rfl (fun g hg => PolarisedDeformation.quotientKrullDim.pull_eq he hg)).2.2.2.1
    ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ (hdR.2 τ hτ).1)
  have h2 := (t.2 1 _).2 h1
  have e : ({wt m s a (((1 : ℤ) : ZMod m) * tOf m τ j)} : Multiset ℤ) =
      {b (ι.toRingHom.comp (τ.comp (algebraMap (cyc m) Qb)))} := by
    rw [key_wt j J a m0 hlnm s2 ha hs ι η b hrc hA τ]
    simp
  show PadicHodge.HasHT _ _ 1 {wt m s a (((1 : ℤ) : ZMod m) * tOf m τ j)}
  rw [e]
  exact h2
end DworkFamily.Z
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.F.FrobeniusOrderModulo

lemma sq_mod {p e : ℕ} (hp : p.Prime) (he : e.Prime) (hpe : e ≠ p) (h8 : 8 * p ∣ e + 1) : IsSquare (p : ZMod e) := by
  have : Fact e.Prime := ⟨he⟩
  have : Fact p.Prime := ⟨hp⟩
  have d8 : 8 ∣ e + 1 := (Dvd.intro _ rfl).trans h8
  have dp : p ∣ e + 1 := (Dvd.intro_left _ rfl).trans h8
  have e2 : e ≠ 2 := by
    rintro rfl
    omega
  have e3 : e % 4 = 3 := by omega
  have ee : (e : ZMod p) = -1 := by
    have : ((e + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dp
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  rcases hp.eq_two_or_odd with rfl | ho
  · have := (ZMod.exists_sq_eq_two_iff e2).2 (Or.inr (by omega))
    exact_mod_cast this
  · have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · refine (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 e2).1 ?_
      rw [ee]
      exact ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
    · by_contra hn
      have := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 e3 hpe.symm).2 hn
      rw [ee] at this
      exact ZMod.exists_sq_eq_neg_one_iff.1 this h4

lemma ord_coprime {n p e k : ℕ} (hn : n.Prime) (hn2 : n ≠ 2) (hp : p.Prime) (he : e.Prime) (hpe : e ≠ p)
    (hD : 8 * p * (n - 1) ∣ e + 1) (h2 : e ≡ 1 + n [MOD n ^ 2]) (hk : e - 1 = n * k) (hr : (p : ZMod e) ^ k = 1) :
    Nat.Coprime (orderOf (p : ZMod e)) (2 * n * (n - 1)) := by
  have : Fact e.Prime := ⟨he⟩
  have d8p : 8 * p ∣ e + 1 := (Dvd.intro _ rfl).trans hD
  have d8 : 8 ∣ e + 1 := (Dvd.intro _ rfl).trans d8p
  have dn : n - 1 ∣ e + 1 := (Dvd.intro_left _ rfl).trans hD
  have e1 : 1 ≤ e := he.pos
  have ho : e % 2 = 1 := by omega
  have p0 : (p : ZMod e) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff _ _).1 h
    exact hpe ((Nat.prime_dvd_prime_iff_eq he hp).1 this)
  have sq := (ZMod.euler_criterion e p0).1 (sq_mod hp he hpe d8p)
  have nodd : n % 2 = 1 := hn.eq_two_or_odd.resolve_left hn2
  obtain ⟨m, rfl⟩ : 2 ∣ k := by
    have : 2 ∣ n * k := by rw [← hk]; omega
    exact ((Nat.prime_two.dvd_mul).1 this).resolve_left (by omega)
  have hh : e / 2 = n * m := by
    have : e = 2 * (n * m) + 1 := by
      have : n * (2 * m) = 2 * (n * m) := by ring
      omega
    omega
  rw [hh] at sq
  have o1 := orderOf_dvd_of_pow_eq_one sq
  have o2 := orderOf_dvd_of_pow_eq_one hr
  have o3 : orderOf (p : ZMod e) ∣ m := by
    have := Nat.dvd_gcd o1 o2
    rwa [Nat.gcd_mul_right, show Nat.gcd n 2 = 1 from (Nat.coprime_primes hn Nat.prime_two).2 hn2, one_mul] at this
  refine Nat.Coprime.coprime_dvd_left o3 ?_
  have ev : e = 2 * (n * m) + 1 := by
    have : n * (2 * m) = 2 * (n * m) := by ring
    omega
  have m2 : ¬ 2 ∣ m := by
    rintro ⟨s, rfl⟩
    have : n * (2 * s) = 2 * (n * s) := by ring
    omega
  have c2 : Nat.Coprime m 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 m2).symm
  have cn : Nat.Coprime m n := by
    refine ((Nat.Prime.coprime_iff_not_dvd hn).2 ?_).symm
    rintro ⟨s, rfl⟩
    have a1 : (e : ℤ) ≡ 1 + n [ZMOD ((n ^ 2 : ℕ) : ℤ)] := by exact_mod_cast (Int.natCast_modEq_iff.2 h2)
    have a2 : ((n ^ 2 : ℕ) : ℤ) ∣ (1 + n : ℤ) - e := a1.dvd
    have a3 : ((n ^ 2 : ℕ) : ℤ) ∣ (n : ℤ) := by
      have : (n : ℤ) = ((1 + n : ℤ) - e) + (n ^ 2 : ℕ) * (2 * s) := by
        rw [ev]; push_cast; ring
      rw [this]
      exact dvd_add a2 (Dvd.intro _ rfl)
    have a4 : n ^ 2 ∣ n := by exact_mod_cast a3
    have := Nat.le_of_dvd hn.pos a4
    nlinarith [hn.two_le]
  have c3 : Nat.Coprime m (n - 1) := by
    set g := Nat.gcd m (n - 1) with hg
    have g1 : g ∣ m := Nat.gcd_dvd_left _ _
    have g2 : g ∣ n - 1 := Nat.gcd_dvd_right _ _
    have g3 : g ∣ e + 1 := g2.trans dn
    have g4 : g ∣ 2 * (n * m) := Dvd.dvd.mul_left (Dvd.dvd.mul_left g1 n) 2
    have g5 : g ∣ 2 := by
      have : e + 1 = 2 * (n * m) + 2 := by omega
      rw [this] at g3
      exact (Nat.dvd_add_right g4).1 g3
    rcases (Nat.dvd_prime Nat.prime_two).1 g5 with h | h
    · exact h
    · exact absurd (h ▸ g1) m2
  exact Nat.Coprime.mul_right (Nat.Coprime.mul_right c2 cn) c3

lemma frob_data {M n p t e : ℕ} {ζ a : Qb} {σ φ : G} {N : Fld} {P : Ideal Zb} (hM : 0 < M) (hn : 0 < n)
    (hz : IsPrimitiveRoot ζ M) (ha : a ^ n = p) (hs1 : σ ζ = ζ ^ t) (hs2 : σ a = a) (hzN : ζ ∈ N) (haN : a ∈ N)
    (he : e.Prime) (hP : P.IsMaximal) (heP : (e : Zb) ∈ P) (hF : IsFrob ⊥ P φ) (hφ : φ⁻¹ * σ ∈ Gal N)
    (heM : ¬ e ∣ M) (hte : t < e) (hpe : e ≠ p) (hp : p.Prime) :
    e ≡ t [MOD M] ∧ ∀ k, e - 1 = n * k → (p : ZMod e) ^ k = 1 := by
  have : Fact e.Prime := ⟨he⟩
  have fix : ∀ x ∈ N, σ x = φ x := fun x hx => by
    have e1 : φ⁻¹ (σ x) = x := mem_Gal.1 hφ x hx
    have : φ (φ⁻¹ (σ x)) = σ x := φ.apply_symm_apply _
    rw [← this, e1]
  have iz : IsIntegral ℤ ζ := hz.isIntegral hM
  have ia : IsIntegral ℤ a := by
    refine IsIntegral.of_pow (n := n) hn ?_
    rw [ha]
    exact isIntegral_algebraMap (R := ℤ) (A := Qb) (x := (p : ℤ)) |> fun h => by simpa using h
  let Z : Zb := ⟨ζ, iz⟩
  let A : Zb := ⟨a, ia⟩
  have cardl := card_bot he hP heP
  have f1 := hF.2 Z
  have f2 := hF.2 A
  rw [cardl] at f1 f2
  have eZ : φ • Z = Z ^ t := NumberField.RingOfIntegers.ext (by
    change φ ζ = ζ ^ t
    rw [← fix ζ hzN, hs1])
  have eA : φ • A = A := NumberField.RingOfIntegers.ext (by
    change φ a = a
    rw [← fix a haN, hs2])
  have z1 : Z ^ M = 1 := NumberField.RingOfIntegers.ext (by
    change ζ ^ M = 1
    exact hz.pow_eq_one)
  have a1 : A ^ n = p := NumberField.RingOfIntegers.ext (by
    change a ^ n = p
    rw [ha])
  rw [eZ] at f1
  rw [eA] at f2
  have eq : Z ^ t = Z ^ e := DworkFamily.StickelbergerRootsOfUnity.root_inj hP heP hM heM
    (by rw [← pow_mul, mul_comm, pow_mul, z1, one_pow]) (by rw [← pow_mul, mul_comm, pow_mul, z1, one_pow]) f1
  have eq' : ζ ^ t = ζ ^ e := congrArg (fun x : Zb => (x : Qb)) eq
  have z0 : ζ ≠ 0 := hz.ne_zero hM.ne'
  constructor
  · have : ζ ^ (e - t) = 1 := by
      have : ζ ^ t * ζ ^ (e - t) = ζ ^ t * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hte.le, mul_one, eq']
      exact mul_left_cancel₀ (pow_ne_zero _ z0) this
    exact ((Nat.modEq_iff_dvd' hte.le).2 (hz.dvd_of_pow_eq_one _ this)).symm
  · intro k hk
    have : P.IsPrime := hP.isPrime
    let _ : Field (Zb ⧸ P) := Ideal.Quotient.field P
    let π : Zb →+* Zb ⧸ P := Ideal.Quotient.mk P
    have y1 : π A ^ n = (p : Zb ⧸ P) := by rw [← map_pow, a1]; simp
    have y2 : π A ^ e = π A := by
      have := (Ideal.Quotient.eq_zero_iff_mem).2 f2
      rw [map_sub, map_pow] at this
      exact (sub_eq_zero.1 this).symm
    have pn : (p : Zb ⧸ P) ≠ 0 := fun h => by
      have : ((p : ℤ) : Zb) ∈ P := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]; simpa using h
      have d := (int_mem he hP heP p).1 this
      exact hpe ((Nat.prime_dvd_prime_iff_eq he hp).1 (by exact_mod_cast d))
    have y0 : π A ≠ 0 := fun h => by
      rw [h, zero_pow hn.ne'] at y1
      exact pn y1.symm
    have y3 : π A ^ (e - 1) = 1 := by
      have : π A ^ (e - 1) * π A = 1 * π A := by
        rw [← pow_succ, Nat.sub_add_cancel he.pos, y2, one_mul]
      exact mul_right_cancel₀ y0 this
    have q1 : (p : Zb ⧸ P) ^ k = 1 := by rw [← y1, ← pow_mul, ← hk, y3]
    have dv : (e : ℤ) ∣ (p : ℤ) ^ k - 1 := by
      refine (int_mem he hP heP _).1 ?_
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have e' : (Ideal.Quotient.mk P) (((p : ℤ) ^ k - 1 : ℤ) : Zb) = (p : Zb ⧸ P) ^ k - 1 := by simp
      rw [e', q1, sub_self]
    have e2 := (CharP.intCast_eq_zero_iff (ZMod e) e _).2 dv
    push_cast at e2
    exact sub_eq_zero.1 e2

end DworkFamily.F.FrobeniusOrderModulo
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.F

theorem auxiliaryPrimeChoice_of_chebotarev (hC : CharactersWithLocalConditions.Chebotarev) : DworkFamily.F.AuxiliaryPrimeChoice₂ := by
  intro n p B hn hn2 hp hpn _
  have n3 : 3 ≤ n := by
    have := hn.two_le
    omega
  set D := 8 * p * (n - 1) with hD
  have D0 : 0 < D := Nat.mul_pos (Nat.mul_pos (by norm_num) hp.pos) (by omega)
  have n0 : 0 < n ^ 2 := by positivity
  have nodd : n % 2 = 1 := hn.eq_two_or_odd.resolve_left hn2
  have cDn : Nat.Coprime D n := by
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
    · exact Nat.Coprime.pow_left 3 ((Nat.coprime_primes Nat.prime_two hn).2 (Ne.symm hn2)) |> fun h => by simpa using h
    · exact (Nat.coprime_primes hp hn).2 hpn
    · refine ((Nat.Prime.coprime_iff_not_dvd hn).2 fun h => ?_).symm
      have := Nat.le_of_dvd (by omega) h
      omega
  have cD : Nat.Coprime D (n ^ 2) := Nat.Coprime.pow_right 2 cDn
  obtain ⟨t, ht1, ht2⟩ := Nat.chineseRemainder cD (D - 1) (1 + n)
  set M := D * n ^ 2 with hMdef
  have M0 : 0 < M := Nat.mul_pos D0 n0
  have ct : t.Coprime M := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, ht1.gcd_eq]
      have : Nat.Coprime D (D - 1) := (Nat.coprime_self_sub_right (by omega)).2 (by simp)
      exact this.symm
    · rw [Nat.Coprime, ht2.gcd_eq]
      refine Nat.Coprime.pow_right 2 ?_
      simp
  have nM : n ∣ M := Dvd.dvd.mul_left (dvd_pow_self n (by norm_num)) D
  obtain ⟨ζ, a, σ, hz, ha, s1, s2⟩ := FrobeniusOrderModulo.exists_galois_pow_root_fix_radical hn hn2 hp M0 nM ct
  have fz : IsIntegral ℚ ζ := Algebra.IsIntegral.isIntegral ζ
  have fa : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have f1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) := IntermediateField.adjoin.finiteDimensional fz
  have f2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {a}) := IntermediateField.adjoin.finiteDimensional fa
  obtain ⟨N, fN, hle, hnn⟩ := exists_normal (IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ {a})
  have hzN : ζ ∈ N := hle (le_sup_left (b := IntermediateField.adjoin ℚ {a})
    (IntermediateField.mem_adjoin_simple_self ℚ ζ))
  have haN : a ∈ N := hle (le_sup_right (a := IntermediateField.adjoin ℚ {ζ})
    (IntermediateField.mem_adjoin_simple_self ℚ a))
  let W := B + M + p + t + 2
  obtain ⟨P, hP, hoff, -, φ, hF, hφ⟩ := hC ⊥ N fN ⟨bot_le, fun g _ => hnn g⟩ σ (AutomorphicTensorProduct.mem_Gal_bot σ)
    ((Finset.range W).filter Nat.Prime) (fun q hq => (Finset.mem_filter.1 hq).2)
  obtain ⟨e, he, heP⟩ := exists_prime_under P
  have eW : W ≤ e := by
    by_contra h
    exact hoff e (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), he⟩) heP
  have heM : ¬ e ∣ M := fun h => by
    have := Nat.le_of_dvd M0 h
    omega
  have hpe : e ≠ p := by omega
  obtain ⟨c1, c2⟩ := FrobeniusOrderModulo.frob_data M0 hn.pos hz ha s1 s2 hzN haN he hP heP hF hφ heM (by omega) hpe hp
  have m1 : e ≡ D - 1 [MOD D] := (c1.of_mul_right _).trans ht1
  have m2 : e ≡ 1 + n [MOD n ^ 2] := (c1.of_mul_left _).trans ht2
  have dD : D ∣ e + 1 := by
    have := m1.add_right 1
    rw [Nat.sub_add_cancel D0] at this
    exact (Nat.modEq_zero_iff_dvd).1 (this.trans (by simp [Nat.ModEq]))
  have m3 : e ≡ 1 [MOD n] := by
    have := m2.of_dvd (dvd_pow_self n (by norm_num : 2 ≠ 0))
    exact this.trans (by simp [Nat.ModEq])
  obtain ⟨k, hk⟩ : n ∣ e - 1 := (Nat.modEq_iff_dvd' (by omega)).1 m3.symm
  refine ⟨e, he, by omega, m3, hpe, ?_⟩
  exact FrobeniusOrderModulo.ord_coprime hn hn2 hp he hpe dD m2 hk (c2 k hk)

end DworkFamily.F

end
end
