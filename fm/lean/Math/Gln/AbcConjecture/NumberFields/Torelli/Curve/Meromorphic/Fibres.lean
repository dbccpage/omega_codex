import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter
open scoped Topology

namespace MeromorphicFunctionFibres

private lemma del_sub_const {S : Surf} (x : S.C → ℂ) (t : ℂ) :
    S.del 0 (fun Q => x Q - t) = S.del 0 x := by
  funext P
  simp only [Surf.del, Surf.chartCoeff_type_zero_zero, dz, fderiv_sub_const]

private lemma del_const {S : Surf} (r : ℂ) : S.del 0 (fun _ => r) = fun _ => 0 := by
  funext P
  simp only [Surf.del, Surf.chartCoeff_type_zero_zero]
  exact wirtingerDz_const r

private lemma ord_sub_const_of_not_holAt {S : Surf} {x : S.C → ℂ} (hx : S.Nice 0 x) {P : S.C}
    (hP : ¬ S.HolAt 0 x P) (t : ℂ) :
    S.ord 0 x P < 0 ∧ S.ord 0 (fun Q => x Q - t) P = S.ord 0 x P := by
  have hneg : S.ord 0 x P < 0 := by
    by_contra h
    exact hP (hx.2 P (not_lt.1 h))
  refine ⟨hneg, ?_⟩
  have e : S.rd 0 0 (fun Q => x Q - t) P = S.rd 0 0 x P + fun _ => -t := by
    funext u
    simp [Surf.chartCoeff_type_zero_zero, sub_eq_add_neg]
  have hc : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun _ : ℂ => -t) (S.pt P) :=
    (analyticAt_const (v := -t)).meromorphicOrderAt_nonneg
  change meromorphicOrderAt (S.rd 0 0 (fun Q => x Q - t) P) (S.pt P) =
    meromorphicOrderAt (S.rd 0 0 x P) (S.pt P)
  rw [e]
  exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _) (lt_of_lt_of_le hneg hc)

private theorem const_of_del {S : Surf} {x : S.C → ℂ} (hx : S.IsMeromorphicTensor 0 x)
    (h0 : S.del 0 x =ᶠ[cofinite] 0) : ∃ r, x =ᶠ[cofinite] fun _ => r := by
  obtain ⟨b, hb, hbx, -⟩ := hx.exists_nice
  have hF : {Q | ¬ b Q = x Q}.Finite := Filter.eventually_cofinite.1 hbx
  have hdel : S.del 0 b =ᶠ[cofinite] S.del 0 x := by
    refine Filter.eventually_cofinite.2 (hF.subset fun Q hQ => ?_)
    by_contra hbQ
    apply hQ
    refine S.del_congr ?_
    filter_upwards [hF.isClosed.isOpen_compl.mem_nhds hbQ] with R hR
    simpa using hR
  have hdb : S.del 0 b =ᶠ[cofinite] 0 := hdel.trans h0
  have hhol : ∀ P, S.HolAt 0 b P := by
    intro P
    by_cases h : 0 ≤ S.ord 0 b P
    · exact hb.2 P h
    exfalso
    have hne : S.ord 0 b P ≠ ⊤ := fun e => h (e ▸ le_top)
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hne
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact h (hm ▸ le_rfl)
    have h1 := S.ord_del (hb.1 P) hm.symm hm0
    have htop : S.ord 1 (S.del 0 b) P = ⊤ :=
      S.ord_eq_top_iff.2 (Filter.EventuallyEq.filter_mono hdb (S.nhdsNE_le_cofinite P))
    rw [h1] at htop
    exact WithTop.coe_ne_top htop
  obtain ⟨r, hr⟩ := S.const_of_hol hhol
  exact ⟨r, hbx.symm.trans (Filter.EventuallyEq.of_eq hr)⟩

variable [UptoParts]

private theorem fibres {S : Surf} {x : S.C → ℂ} (hx : S.Nice 0 x)
    (h0 : ¬ S.del 0 x =ᶠ[cofinite] 0) :
    ∃ E : Multiset S.C, E ≠ 0 ∧
    (∀ P, P ∉ E ↔ S.HolAt 0 x P) ∧ ∀ t : ℂ, ∃ Z : Multiset S.C, Z.card = E.card ∧
      S.IsDiv 0 (fun P => x P - t) (divisorOfMultiset Z - divisorOfMultiset E) ∧ (∀ P, P ∈ Z ↔ P ∉ E ∧ x P = t) ∧
        (Z.Nodup ↔ ∀ P ∈ Z, S.del 0 x P ≠ 0) := by
  classical
  have hpole : ∃ P, ¬ S.HolAt 0 x P := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨r, hr⟩ := S.const_of_hol h
    apply h0
    rw [hr, del_const]
    exact Filter.EventuallyEq.rfl
  have hdiv : ∀ t : ℂ, ∃ D, S.IsDiv 0 (fun Q => x Q - t) D := by
    intro t
    have hm : S.IsMeromorphicTensor 0 (fun Q => x Q - t) := fun P => (hx.1 P).sub (Surf.IsMeromorphicTensorAt.const t)
    rcases hm.zero_or_div with hz | hD
    · exfalso
      obtain ⟨P, hP⟩ := hpole
      obtain ⟨hneg, heq⟩ := ord_sub_const_of_not_holAt hx hP t
      have htop : S.ord 0 (fun Q => x Q - t) P = ⊤ :=
        S.ord_eq_top_iff.2 (Filter.EventuallyEq.filter_mono hz (S.nhdsNE_le_cofinite P))
      rw [heq] at htop
      rw [htop] at hneg
      exact not_top_lt hneg
    · exact hD
  obtain ⟨D0, hD0⟩ := hdiv 0
  obtain ⟨E, hE⟩ := (exists_multisetDivisor (D := (-D0) ⊔ 0)).2 le_sup_right
  have hcountE : ∀ P, (E.count P : ℤ) = max (-D0 P) 0 := by
    intro P
    rw [← multisetDivisor_apply, hE]
    rfl
  have hmemE : ∀ P, P ∈ E ↔ ¬ S.HolAt 0 x P := by
    intro P
    rw [← Multiset.count_pos, ← Int.natCast_pos, hcountE]
    have hord : S.ord 0 (fun Q => x Q - 0) P = (D0 P : ℤ) := hD0.2 P
    simp only [sub_zero] at hord
    constructor
    · intro h hP
      have := hP.ord_nonneg
      rw [hord] at this
      have : (0 : ℤ) ≤ D0 P := by exact_mod_cast this
      omega
    · intro hP
      have hneg := (ord_sub_const_of_not_holAt hx hP 0).1
      rw [hord] at hneg
      have : D0 P < 0 := by exact_mod_cast hneg
      omega
  have hnotE : ∀ P, P ∉ E ↔ S.HolAt 0 x P := fun P => by rw [hmemE, not_not]
  refine ⟨E, ?_, hnotE, ?_⟩
  · obtain ⟨P, hP⟩ := hpole
    intro hE0
    have hm := (hmemE P).2 hP
    simp [hE0] at hm
  intro t
  obtain ⟨D, hD⟩ := hdiv t
  have hordD : ∀ P, S.ord 0 (fun Q => x Q - t) P = (D P : ℤ) := hD.2
  have hpole_eq : ∀ P, ¬ S.HolAt 0 x P → D P = D0 P ∧ D0 P < 0 := by
    intro P hP
    have ht := (ord_sub_const_of_not_holAt hx hP t).2
    have h00 := ord_sub_const_of_not_holAt hx hP 0
    rw [hordD, ← h00.2, hD0.2 P] at ht
    have hneg := h00.1
    rw [← h00.2, hD0.2 P] at hneg
    exact ⟨by exact_mod_cast ht, by exact_mod_cast hneg⟩
  have hpos : 0 ≤ D + divisorOfMultiset E := by
    intro P
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply]
    rw [multisetDivisor_apply]
    by_cases hP : S.HolAt 0 x P
    · have hy : S.HolAt 0 (fun Q => x Q - t) P := hP.sub (Surf.HolAt.const t)
      have := hy.ord_nonneg
      rw [hordD] at this
      have : (0 : ℤ) ≤ D P := by exact_mod_cast this
      omega
    · obtain ⟨h1, h2⟩ := hpole_eq P hP
      rw [hcountE P, h1]
      omega
  obtain ⟨Z, hZ⟩ := (exists_multisetDivisor (D := D + divisorOfMultiset E)).2 hpos
  have hZD : divisorOfMultiset Z - divisorOfMultiset E = D := by rw [hZ]; abel
  have hcountZ : ∀ P, (Z.count P : ℤ) = D P + E.count P := by
    intro P
    rw [← multisetDivisor_apply, ← multisetDivisor_apply, hZ]
    rfl
  have hmemZ : ∀ P, P ∈ Z ↔ P ∉ E ∧ x P = t := by
    intro P
    rw [← Multiset.count_pos, ← Int.natCast_pos, hcountZ]
    by_cases hP : S.HolAt 0 x P
    · have hE0 : E.count P = 0 := Multiset.count_eq_zero.2 ((hnotE P).2 hP)
      have hy : S.HolAt 0 (fun Q => x Q - t) P := hP.sub (Surf.HolAt.const t)
      have h1 := hy.ord_pos_iff
      rw [hordD, sub_eq_zero] at h1
      simp only [hE0, Nat.cast_zero, add_zero, (hnotE P).2 hP, not_false_eq_true, true_and]
      rw [← h1]
      exact_mod_cast Iff.rfl
    · obtain ⟨h1, h2⟩ := hpole_eq P hP
      have hnE : ¬ P ∉ E := by rw [hnotE]; exact hP
      simp only [hnE, false_and, iff_false, not_lt]
      rw [hcountE P, h1]
      omega
  refine ⟨Z, ?_, by rw [hZD]; exact hD, hmemZ, ?_⟩
  · have h1 := hD.degree_zero
    have h2 : (divisorOfMultiset Z).degree = (Z.card : ℤ) := multisetDivisor_degree Z
    have h3 : (divisorOfMultiset E).degree = (E.card : ℤ) := multisetDivisor_degree E
    rw [← hZD, map_sub, h2, h3, sub_eq_zero] at h1
    exact_mod_cast h1
  · have hsimple : ∀ P ∈ Z, (Z.count P ≤ 1 ↔ S.del 0 x P ≠ 0) := by
      intro P hP
      obtain ⟨hPE, -⟩ := (hmemZ P).1 hP
      have hPh := (hnotE P).1 hPE
      have hy : S.HolAt 0 (fun Q => x Q - t) P := hPh.sub (Surf.HolAt.const t)
      have hcz := hcountZ P
      rw [Multiset.count_eq_zero.2 hPE, Nat.cast_zero, add_zero] at hcz
      have hord : S.ord 0 (fun Q => x Q - t) P = ((Z.count P : ℤ) : WithTop ℤ) := by
        rw [hordD, ← hcz]
      have hpos' := Multiset.count_pos.2 hP
      have hne : ((Z.count P : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpos'.ne'
      have hd := S.ord_del hy.merAt hord hne
      rw [del_sub_const] at hd
      have hiff := (hPh.del).ord_pos_iff
      rw [hd] at hiff
      rw [← not_iff_not, not_not, ← hiff, not_le]
      constructor
      · intro h
        exact_mod_cast (show (0 : ℤ) < (Z.count P : ℤ) - 1 by omega)
      · intro h
        have : (0 : ℤ) < (Z.count P : ℤ) - 1 := by exact_mod_cast h
        omega
    rw [Multiset.nodup_iff_count_le_one]
    constructor
    · intro h P hP
      exact (hsimple P hP).1 (h P)
    · intro h P
      by_cases hP : P ∈ Z
      · exact (hsimple P hP).2 (h P hP)
      · rw [Multiset.count_eq_zero.2 hP]
        exact zero_le_one

end MeromorphicFunctionFibres

theorem surfaceFibreLemmas_holds : SurfaceFibreLemmasOf := by
  intro _
  exact ⟨MeromorphicFunctionFibres.fibres, MeromorphicFunctionFibres.const_of_del⟩

end AbcNumberFields.Torelli
