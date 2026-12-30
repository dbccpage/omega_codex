import Gln.ArtinConjecture.AllFields.RigidSpaces.Defs
import Mathlib.RingTheory.Depth.Rees
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open RingTheory.Sequence Ideal IsLocalRing CategoryTheory Abelian Limits Pointwise IsSMulRegular
open ArtinAllFields (IsCM)

namespace ArtinAllFieldsProofs.RCm1

variable {A : Type} [CommRing A]

abbrev QuotientBySequence (M : Type) [AddCommGroup M] [Module A M] (z : List A) : Type :=
  M ⧸ (Ideal.ofList z • ⊤ : Submodule A M)

theorem smul_top_self (I : Ideal A) : (I • ⊤ : Submodule A A) = I := by
  simp only [smul_eq_mul, Ideal.mul_top]

theorem isSMulRegular_iff' {M : Type} [AddCommGroup M] [Module A M] (a : A) :
    IsSMulRegular M a ↔ ∀ u : M, a • u = 0 → u = 0 :=
  ⟨fun h u hu => h (by simpa using hu), fun h u v huv => sub_eq_zero.1 (h _ (by
    rw [smul_sub]; exact sub_eq_zero.2 huv))⟩

theorem mk_eq_zero_iff {z : List A} (u : A) :
    (Submodule.Quotient.mk u : QuotientBySequence A z) = 0 ↔ u ∈ Ideal.ofList z := by
  rw [Submodule.Quotient.mk_eq_zero, smul_top_self]

theorem ofList_le {z : List A} {I : Ideal A} : Ideal.ofList z ≤ I ↔ ∀ a ∈ z, a ∈ I :=
  Ideal.span_le

section
variable {M : Type} [AddCommGroup M] [Module A M]

theorem append_singleton {z : List A} (hz : IsWeaklyRegular M z) {a : A}
    (ha : IsSMulRegular (QuotientBySequence M z) a) : IsWeaklyRegular M (z ++ [a]) :=
  (isWeaklyRegular_append_iff M z [a]).2 ⟨hz, (isWeaklyRegular_singleton_iff _ a).2 ha⟩

theorem cut [IsNoetherianRing A] [Module.Finite A M] {I : Ideal A}
    (hI : I • (⊤ : Submodule A M) ≠ ⊤) {x : A} (hx : x ∈ I) (hreg : IsSMulRegular M x)
    {m : List A} (hm : ∀ a ∈ m, a ∈ I) (hmr : IsWeaklyRegular M m) {n : ℕ} (hn : n + 1 ≤ m.length) :
    I • (⊤ : Submodule A (QuotSMulTop x M)) ≠ ⊤ ∧
      ∃ rs : List A, rs.length = n ∧ (∀ a ∈ rs, a ∈ I) ∧ IsWeaklyRegular (QuotSMulTop x M) rs := by
  have hI' : I • (⊤ : Submodule A (QuotSMulTop x M)) ≠ ⊤ := by
    by_contra eq
    absurd congrArg (Submodule.comap (Submodule.mkQ _)) eq
    simpa [Submodule.comap_smul_top_of_surjective I _ (Submodule.mkQ_surjective _),
      Submodule.smul_mono_left ((Ideal.span_singleton_le_iff_mem I).mpr hx),
      ← Submodule.ideal_span_singleton_smul] using hI
  have hR : IsRegular M m := ⟨hmr, fun e => hI (top_le_iff.1
    (e.le.trans (Submodule.smul_mono_left (ofList_le.2 hm))))⟩
  let N := ModuleCat.of A (A ⧸ I)
  let MM := ModuleCat.of A M
  have hsupp : Module.support A N = PrimeSpectrum.zeroLocus I := by
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  have hregM : IsSMulRegular MM x := hreg
  have hext := ModuleCat.subsingleton_ext_of_exists_isRegular I N hsupp.subset MM hI.lt_top m hm hR
  have hext' : ∀ i < n, Subsingleton (Ext N (ModuleCat.of A (QuotSMulTop x M)) i) := by
    intro i hi
    have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext i (by omega))
    have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext (i + 1) (by omega))
    exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
      ((Ext.covariant_sequence_exact₃' N hregM.smulShortComplex_shortExact) i (i + 1) rfl)
      (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)
  obtain ⟨rs, h1, h2, h3⟩ := ModuleCat.exists_isRegular_of_exists_subsingleton_ext I n
    (ModuleCat.of A (QuotSMulTop x M)) hI'.lt_top N hsupp hext'
  exact ⟨hI', rs, h1, h2, h3.toIsWeaklyRegular⟩

end

theorem extend [IsNoetherianRing A] {I : Ideal A} :
    ∀ (l : List A) (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
      I • (⊤ : Submodule A M) ≠ ⊤ → (∀ a ∈ l, a ∈ I) → IsWeaklyRegular M l →
      ∀ (m : List A), (∀ a ∈ m, a ∈ I) → IsWeaklyRegular M m → ∀ k : ℕ, l.length + k ≤ m.length →
      ∃ z : List A, z.length = k ∧ (∀ a ∈ z, a ∈ I) ∧ IsWeaklyRegular (QuotientBySequence M l) z := by
  intro l
  induction l with
  | nil =>
    intro M _ _ _ _ _ _ m hm hmr k hk
    refine ⟨m.take k, by simpa using hk, fun a ha => hm a (List.mem_of_mem_take ha), ?_⟩
    have h0 : (Ideal.ofList ([] : List A) • ⊤ : Submodule A M) = ⊥ := by
      rw [Ideal.ofList_nil, Submodule.bot_smul]
    rw [(Submodule.quotEquivOfEqBot _ h0).isWeaklyRegular_congr]
    rw [← List.take_append_drop k m] at hmr
    exact ((isWeaklyRegular_append_iff M _ _).1 hmr).1
  | cons x l ih =>
    intro M _ _ _ hI hl hlr m hm hmr k hk
    obtain ⟨hx, hlr'⟩ := (isWeaklyRegular_cons_iff M x l).1 hlr
    rw [List.length_cons] at hk
    obtain ⟨hI', rs, h1, h2, h3⟩ :=
      cut hI (hl x List.mem_cons_self) hx hm hmr (n := l.length + k) (by omega)
    obtain ⟨z, z1, z2, z3⟩ := ih (QuotSMulTop x M) hI' (fun a ha => hl a (List.mem_cons_of_mem _ ha))
      hlr' rs h2 h3 k (by omega)
    exact ⟨z, z1, z2, ((Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x l).isWeaklyRegular_congr z).2 z3⟩

theorem extend_self [IsNoetherianRing A] {I : Ideal A} (hI : I ≠ ⊤) {l m : List A}
    (hl : ∀ a ∈ l, a ∈ I) (hlr : IsWeaklyRegular A l) (hm : ∀ a ∈ m, a ∈ I)
    (hmr : IsWeaklyRegular A m) {k : ℕ} (hk : l.length + k ≤ m.length) :
    ∃ z : List A, z.length = k ∧ (∀ a ∈ z, a ∈ I) ∧ IsWeaklyRegular (QuotientBySequence A l) z :=
  extend l A (by rwa [smul_top_self]) hl hlr m hm hmr k hk

theorem exists_assoc [IsNoetherianRing A] {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    {P : Ideal A} (h : ∀ a ∈ P, ¬ IsSMulRegular M a) :
    ∃ q : Ideal A, q.IsPrime ∧ P ≤ q ∧ ∃ u : M, u ≠ 0 ∧ ∀ a, a ∈ q ↔ a • u = 0 := by
  have hsub : (P : Set A) ⊆ ⋃ p ∈ associatedPrimes A M, p := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    intro a ha
    have := h a ha
    rw [isSMulRegular_iff'] at this
    push Not at this
    obtain ⟨u, h1, h2⟩ := this
    exact ⟨u, h2, h1⟩
  obtain ⟨q, hq, hle⟩ := (Ideal.subset_union_prime_finite (associatedPrimes.finite A M) ⊥ ⊥
    (fun q hq _ _ => hq.isPrime)).1 hsub
  obtain ⟨hp, u, hu⟩ := isAssociatedPrime_iff.1 hq
  refine ⟨q, hp, hle, u, ?_, fun a => by rw [hu, Submodule.mem_colon_singleton, Submodule.mem_bot]⟩
  rintro rfl
  exact hp.ne_top (by simp [hu])

theorem ischebeck_height_add_length_le [IsNoetherianRing A] [IsLocalRing A] :
    ∀ (w : List A) (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
      (∀ a ∈ w, a ∈ maximalIdeal A) → IsWeaklyRegular M w →
      ∀ q : Ideal A, q.IsPrime → (∃ u : M, u ≠ 0 ∧ ∀ a ∈ q, a • u = 0) →
      q.height + w.length ≤ (maximalIdeal A).height := by
  intro w
  induction w with
  | nil =>
    intro M _ _ _ _ _ q hq _
    simpa using Ideal.height_mono (le_maximalIdeal hq.ne_top)
  | cons x w ih =>
    intro M _ _ _ hw hwr q hq ⟨u, hu0, hu⟩
    obtain ⟨hx, hwr'⟩ := (isWeaklyRegular_cons_iff M x w).1 hwr
    let N : Submodule A M := Submodule.torsionBySet A M q
    have hxm : x ∈ maximalIdeal A := hw x List.mem_cons_self
    have : ∃ v ∈ N, v ∉ (x • ⊤ : Submodule A M) := by
      by_contra hcon
      push Not at hcon
      have hle : N ≤ Ideal.span {x} • N := by
        intro v hv
        obtain ⟨v', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (hcon v hv)
        refine Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) ?_
        rw [Submodule.mem_torsionBySet_iff]
        rintro ⟨a, ha⟩
        apply hx
        have := (Submodule.mem_torsionBySet_iff _ _).1 hv ⟨a, ha⟩
        simp only [smul_zero]
        rw [smul_comm]
        exact this
      have hbot : N = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ N
        (IsNoetherian.noetherian N) hle ((Ideal.span_singleton_le_iff_mem _).2
          (maximalIdeal_le_jacobson _ hxm))
      have huN : u ∈ N := (Submodule.mem_torsionBySet_iff _ _).2 fun a => hu a a.2
      rw [hbot, Submodule.mem_bot] at huN
      exact hu0 huN
    obtain ⟨v, hvN, hvx⟩ := this
    have hv' : (Submodule.Quotient.mk v : QuotSMulTop x M) ≠ 0 :=
      fun e => hvx ((Submodule.Quotient.mk_eq_zero _).1 e)
    obtain ⟨q', hq', hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A _ hv'
    obtain ⟨hq'p, v', hv''⟩ := isAssociatedPrime_iff.1 hq'
    have hsub : q ≤ q' := fun a ha => hle (by
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
        (Submodule.mem_torsionBySet_iff _ _).1 hvN ⟨a, ha⟩]
      rfl)
    have hxq' : x ∈ q' := hle (by
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_pointwise_smul v x ⊤ Submodule.mem_top)
    have hxq : x ∉ q := fun h => hu0 (hx (by simpa using hu x h))
    have hlt : q < q' := lt_of_le_of_ne hsub fun e => hxq (e ▸ hxq')
    have hv'0 : v' ≠ 0 := by
      rintro rfl
      exact hq'p.ne_top (by simp [hv''])
    have := ih (QuotSMulTop x M) (fun a ha => hw a (List.mem_cons_of_mem _ ha)) hwr' q' hq'p
      ⟨v', hv'0, fun a ha => by rwa [hv'', Submodule.mem_colon_singleton, Submodule.mem_bot] at ha⟩
    calc q.height + ((x :: w).length : ℕ∞) = (q.height + 1) + w.length := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
      _ ≤ q'.height + w.length := by gcongr; exact Ideal.height_add_one_le_of_lt_of_isPrime hlt
      _ ≤ _ := this

theorem length_le_height_of_le : ∀ (l : List A), IsWeaklyRegular A l →
    ∀ P : Ideal A, P.IsPrime → Ideal.ofList l ≤ P → (l.length : ℕ∞) ≤ P.height := by
  intro l
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    intro h P hP hle
    obtain ⟨hl, ha⟩ := (isWeaklyRegular_append_iff A l [a]).1 h
    rw [isWeaklyRegular_singleton_iff] at ha
    rw [Ideal.ofList_append, sup_le_iff, Ideal.ofList_singleton, Ideal.span_singleton_le_iff_mem] at hle
    obtain ⟨p, hp, hpP⟩ := Ideal.exists_minimalPrimes_le hle.1
    have hp' : p.IsPrime := hp.1.1
    have hap : a ∉ p := by
      refine ha.notMem_of_mem_minimalPrimes ?_
      rwa [smul_top_self, Ideal.annihilator_quotient]
    have hlt : p < P := lt_of_le_of_ne hpP fun e => hap (e ▸ hle.2)
    calc ((l ++ [a]).length : ℕ∞) = (l.length : ℕ∞) + 1 := by simp
      _ ≤ p.height + 1 := by gcongr; exact ih hl p hp' hp.1.2
      _ ≤ _ := Ideal.height_add_one_le_of_lt_of_isPrime hlt

theorem length_le_height {l : List A} (h : IsWeaklyRegular A l) :
    (l.length : ℕ∞) ≤ (Ideal.ofList l).height := by
  rw [Ideal.height_eq_inf_minimalPrimes]
  exact le_iInf₂ fun p hp => length_le_height_of_le l h p hp.1.1 hp.1.2

theorem height_comap_quotient [IsNoetherianRing A] {I : Ideal A} {n : ℕ}
    (hn : ∀ Q : Ideal A, Q.IsPrime → I ≤ Q → (n : ℕ∞) ≤ Q.height) :
    ∀ (k : ℕ) (P : Ideal (A ⧸ I)), P.IsPrime → (k : ℕ∞) ≤ P.height →
      (k : ℕ∞) + n ≤ (P.comap (Ideal.Quotient.mk I)).height := by
  intro k
  induction k with
  | zero =>
    intro P hP _
    simpa using hn (P.comap (Ideal.Quotient.mk I)) (hP.comap _)
      (by conv_lhs => rw [← Ideal.mk_ker (I := I)]
          exact Ideal.comap_mono bot_le)
  | succ k ih =>
    intro P hP hk
    have : ∃ q : Ideal (A ⧸ I), q.IsPrime ∧ q < P ∧ (k : ℕ∞) ≤ q.height := by
      by_contra hcon
      push Not at hcon
      have := Ideal.height_le_iff.2 hcon
      have := hk.trans this
      norm_cast at this
      omega
    obtain ⟨q, hq, hlt, hkq⟩ := this
    have := ih q hq hkq
    have hq' : (q.comap (Ideal.Quotient.mk I)).IsPrime := hq.comap _
    have hP' : (P.comap (Ideal.Quotient.mk I)).IsPrime := hP.comap _
    calc ((k + 1 : ℕ) : ℕ∞) + n = ((k : ℕ∞) + n) + 1 := by push_cast; ring
      _ ≤ (q.comap (Ideal.Quotient.mk I)).height + 1 := by gcongr
      _ ≤ _ := Ideal.height_add_one_le_of_lt_of_isPrime
        (lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun e =>
          hlt.ne (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective e))

theorem davis {a : A} {J : Ideal A} (S : Finset (Ideal A)) :
    (∀ q ∈ S, q.IsPrime) → (∀ q ∈ S, a ∈ q → ¬ J ≤ q) → ∃ b ∈ J, ∀ q ∈ S, a + b ∉ q := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hp hJ
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, J.zero_mem, by simp⟩
    obtain ⟨q, hq, hmin⟩ := S.exists_minimal hne
    classical
    obtain ⟨b, hb, hav⟩ := ih (S.erase q) (Finset.erase_ssubset hq)
      (fun r hr => hp r (Finset.mem_of_mem_erase hr)) (fun r hr => hJ r (Finset.mem_of_mem_erase hr))
    by_cases hab : a + b ∈ q
    · have hJq : ¬ J ≤ q := fun h => hJ q hq (by simpa using q.sub_mem hab (h hb)) h
      obtain ⟨t, htJ, htq⟩ := SetLike.not_le_iff_exists.1 hJq
      have : ∃ s ∈ (S.erase q).inf id, s ∉ q := by
        apply SetLike.not_le_iff_exists.1
        intro hle
        obtain ⟨r, hr, hrq⟩ := ((hp q hq).inf_le').1 hle
        exact (Finset.ne_of_mem_erase hr) (le_antisymm hrq (hmin (Finset.mem_of_mem_erase hr) hrq))
      obtain ⟨s, hs, hsq⟩ := this
      refine ⟨b + s * t, J.add_mem hb (J.mul_mem_left _ htJ), fun r hr hmem => ?_⟩
      by_cases hrq : r = q
      · subst hrq
        have : s * t ∈ r := by
          have := r.sub_mem hmem hab
          convert this using 1
          ring
        exact ((hp r hq).mem_or_mem this).elim hsq htq
      · have hr' : r ∈ S.erase q := Finset.mem_erase.2 ⟨hrq, hr⟩
        have hst : s * t ∈ r := r.mul_mem_right _ (Finset.inf_le (f := id) hr' hs)
        apply hav r hr'
        have := r.sub_mem hmem hst
        convert this using 1
        ring
    · refine ⟨b, hb, fun r hr => ?_⟩
      by_cases hrq : r = q
      · exact hrq ▸ hab
      · exact hav r (Finset.mem_erase.2 ⟨hrq, hr⟩)

theorem height_le_of_assoc [IsNoetherianRing A] [IsCM A] {z : List A} (hz : IsWeaklyRegular A z)
    {q : Ideal A} (hq : q.IsPrime) (hzq : ∀ a ∈ z, a ∈ q) {u : QuotientBySequence A z} (hu : u ≠ 0)
    (hqu : ∀ a ∈ q, a • u = 0) : q.height ≤ z.length := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, hm, hmr, hmh⟩ := IsCM.out (A := A) q hq
  have : (z.length : ℕ∞) < m.length := hlt.trans_le hmh
  norm_cast at this
  obtain ⟨w, w1, w2, w3⟩ := extend_self hq.ne_top hzq hz hm hmr (k := 1) (by omega)
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 w1
  rw [isWeaklyRegular_singleton_iff] at w3
  exact hu (w3 (by simpa using hqu a (w2 a (List.mem_singleton_self a))))

theorem isCohenMacaulay_of_height_le_length [IsNoetherianRing A]
    (h : ∀ P : Ideal A, P.IsPrime → ∀ z : List A, (∀ a ∈ z, a ∈ P) → IsWeaklyRegular A z →
      (∀ a ∈ P, ¬ IsSMulRegular (QuotientBySequence A z) a) → P.height ≤ z.length) : IsCM A := by
  refine ⟨fun P hP => ?_⟩
  have : ∀ k : ℕ, ∃ z : List A, (∀ a ∈ z, a ∈ P) ∧ IsWeaklyRegular A z ∧
      (P.height ≤ z.length ∨ k ≤ z.length) := by
    intro k
    induction k with
    | zero => exact ⟨[], by simp, IsWeaklyRegular.nil A A, Or.inr le_rfl⟩
    | succ k ih =>
      obtain ⟨z, z1, z2, z3⟩ := ih
      rcases z3 with z3 | z3
      · exact ⟨z, z1, z2, Or.inl z3⟩
      by_cases he : ∀ a ∈ P, ¬ IsSMulRegular (QuotientBySequence A z) a
      · exact ⟨z, z1, z2, Or.inl (h P hP z z1 z2 he)⟩
      push Not at he
      obtain ⟨a, ha, har⟩ := he
      refine ⟨z ++ [a], fun b hb => ?_, append_singleton z2 har, Or.inr (by simpa using z3)⟩
      rcases List.mem_append.1 hb with hb | hb
      · exact z1 b hb
      · rw [List.mem_singleton.1 hb]; exact ha
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top_of_isPrime (I := P))
  obtain ⟨z, z1, z2, z3⟩ := this n
  refine ⟨z, z1, z2, z3.elim id fun z3 => ?_⟩
  rw [← hn]
  exact_mod_cast z3

theorem of_artinian [IsArtinianRing A] : IsCM A := by
  refine ⟨fun P hP => ⟨[], by simp, IsWeaklyRegular.nil A A, ?_⟩⟩
  have : P ∈ minimalPrimes A := ⟨⟨hP, bot_le⟩, fun q hq hqP =>
    ((haveI := hq.1; IsArtinianRing.isMaximal_of_isPrime q).eq_of_le hP.ne_top hqP).ge⟩
  rw [Ideal.height_eq_zero_iff.2 this]
  exact bot_le

theorem of_regular [IsNoetherianRing A] [IsLocalRing A] {l : List A}
    (hl : ∀ a ∈ l, a ∈ maximalIdeal A) (h : IsWeaklyRegular A l)
    (d : (maximalIdeal A).height ≤ l.length) : IsCM A := by
  refine isCohenMacaulay_of_height_le_length fun P hP z hz hzr he => ?_
  obtain ⟨q, hq, hPq, u, hu, hqu⟩ := exists_assoc he
  have hzm : ∀ a ∈ z, a ∈ maximalIdeal A := fun a ha => le_maximalIdeal hP.ne_top (hz a ha)
  have hzl : z.length ≤ l.length := by
    have := ((length_le_height_of_le z hzr (maximalIdeal A) inferInstance (ofList_le.2 hzm)).trans d)
    exact_mod_cast this
  obtain ⟨w, w1, w2, w3⟩ := extend_self (maximalIdeal.isMaximal A).ne_top hzm hzr hl h
    (k := l.length - z.length) (by omega)
  have hb := (ischebeck_height_add_length_le w (QuotientBySequence A z) w2 w3 q hq ⟨u, hu, fun a ha => (hqu a).1 ha⟩).trans d
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top_of_isPrime (I := q))
  rw [← hn, w1] at hb
  refine (Ideal.height_mono hPq).trans ?_
  rw [← hn]
  norm_cast at hb ⊢
  omega

theorem of_isLocalization {B : Type} [CommRing B] [IsCM A] [Algebra A B] (S : Submonoid A)
    [IsLocalization S B] : IsCM B := by
  refine ⟨fun Q hQ => ?_⟩
  obtain ⟨m, m1, m2, m3⟩ := IsCM.out (A := A) (Q.under A) inferInstance
  refine ⟨m.map (algebraMap A B), ?_, m2.of_isLocalization B S, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact m1 a ha
  · rw [List.length_map, ← IsLocalization.height_under S]
    exact m3

theorem of_equiv {B : Type} [CommRing B] [IsCM A] (e : A ≃+* B) : IsCM B := by
  let : Algebra A B := e.toRingHom.toAlgebra
  have : IsLocalization (⊥ : Submonoid A) A := IsLocalization.self (fun a ha => by
    rw [Submonoid.mem_bot.1 ha]; exact isUnit_one)
  have : IsLocalization (⊥ : Submonoid A) B :=
    IsLocalization.isLocalization_of_algEquiv _ (AlgEquiv.ofRingEquiv (f := e) fun _ => rfl)
  exact of_isLocalization (A := A) ⊥

theorem of_maximal [IsNoetherianRing A]
    (h : ∀ (P : Ideal A) [P.IsMaximal], IsCM (Localization.AtPrime P)) : IsCM A := by
  refine isCohenMacaulay_of_height_le_length fun P hP z hz hzr he => ?_
  obtain ⟨q, hq, hPq, u, hu, hqu⟩ := exists_assoc he
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q hq.ne_top
  let B := Localization.AtPrime m
  let f := algebraMap A B
  have : IsCM B := h m
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing m.primeCompl B inferInstance
  have hdis : Disjoint (m.primeCompl : Set A) (q : Set A) :=
    Set.disjoint_left.2 fun a ha haq => ha (hqm haq)
  have hq' : (q.map f).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl B q hq hdis
  have hmap : Ideal.ofList (z.map f) = (Ideal.ofList z).map f := (Ideal.map_ofList f z).symm
  have hne : (Submodule.Quotient.mk (f u) : QuotientBySequence B (z.map f)) ≠ 0 := by
    rw [Ne, mk_eq_zero_iff, hmap, IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl]
    rintro ⟨s, hs, hsu⟩
    apply hs
    apply hqm
    rw [hqu, ← Submodule.Quotient.mk_smul, mk_eq_zero_iff]
    exact hsu
  have hzero : ∀ b ∈ q.map f, b • (Submodule.Quotient.mk (f u) : QuotientBySequence B (z.map f)) = 0 := by
    intro b hb
    rw [← Submodule.Quotient.mk_smul, mk_eq_zero_iff, hmap]
    have hle : q * Ideal.span {u} ≤ Ideal.ofList z := by
      rw [Ideal.mul_le]
      intro a ha c hc
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
      have := (hqu a).1 ha
      rw [← Submodule.Quotient.mk_smul, mk_eq_zero_iff, smul_eq_mul] at this
      rw [mul_left_comm]
      exact Ideal.mul_mem_left _ _ this
    apply Ideal.map_mono hle
    rw [Ideal.map_mul]
    exact Ideal.mul_mem_mul hb (Ideal.mem_map_of_mem f (Ideal.mem_span_singleton_self u))
  have hzq : ∀ b ∈ z.map f, b ∈ q.map f := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact Ideal.mem_map_of_mem f (hPq (hz a ha))
  have := height_le_of_assoc (hzr.of_isLocalization B m.primeCompl) hq' hzq hne hzero
  rw [List.length_map, IsLocalization.height_map_of_disjoint m.primeCompl q hdis] at this
  exact (Ideal.height_mono hPq).trans this

theorem quotient_regular [IsNoetherianRing A] [IsCM A] {l : List A} (h : IsWeaklyRegular A l) :
    IsCM (A ⧸ Ideal.ofList l) := by
  refine ⟨fun P' hP' => ?_⟩
  let P := P'.comap (Ideal.Quotient.mk (Ideal.ofList l))
  have hP : P.IsPrime := hP'.comap _
  have hlP : ∀ a ∈ l, a ∈ P := fun a ha => by
    show Ideal.Quotient.mk (Ideal.ofList l) a ∈ P'
    have h0 : Ideal.Quotient.mk (Ideal.ofList l) a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ha)
    rw [h0]
    exact P'.zero_mem
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top_of_isPrime (I := P'))
  obtain ⟨m, m1, m2, m3⟩ := IsCM.out (A := A) P hP
  have := (height_comap_quotient (length_le_height_of_le l h) n P' hP' hn.le).trans m3
  norm_cast at this
  obtain ⟨z, z1, z2, z3⟩ := extend_self hP.ne_top hlP h m1 m2 (k := n) (by omega)
  refine ⟨z.map (algebraMap A (A ⧸ Ideal.ofList l)), ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact z2 a ha
  · rw [isWeaklyRegular_map_algebraMap_iff]
    exact ((Submodule.quotEquivOfEq _ _ (smul_top_self _)).isWeaklyRegular_congr z).1 z3
  · rw [List.length_map, z1, hn]

theorem exists_regular_gen [IsNoetherianRing A] [IsCM A] {I : Ideal A} :
    ∀ (r y : List A), IsWeaklyRegular A y → Ideal.ofList y ⊔ Ideal.ofList r = I →
      ((y.length + r.length : ℕ) : ℕ∞) ≤ I.height →
      ∃ y' : List A, IsWeaklyRegular A y' ∧ Ideal.ofList y' = I := by
  intro r
  induction r with
  | nil =>
    intro y hy hI _
    exact ⟨y, hy, by simpa using hI⟩
  | cons a r ih =>
    intro y hy hI hh
    have hfin : (associatedPrimes A (QuotientBySequence A y)).Finite := associatedPrimes.finite A _
    obtain ⟨b, hb, hav⟩ := davis (a := a) (J := Ideal.ofList r) hfin.toFinset
      (fun q hq => (hfin.mem_toFinset.1 hq).isPrime) (fun q hq haq hrq => by
        obtain ⟨hqp, u, hu⟩ := isAssociatedPrime_iff.1 (hfin.mem_toFinset.1 hq)
        have hu0 : u ≠ 0 := by
          rintro rfl
          exact hqp.ne_top (by simp [hu])
        have hyq : ∀ c ∈ y, c ∈ q := by
          intro c hc
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ u
          rw [hu, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
            mk_eq_zero_iff, smul_eq_mul]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span hc)
        have hIq : I ≤ q := by
          rw [← hI, Ideal.ofList_cons, sup_le_iff, sup_le_iff, Ideal.span_singleton_le_iff_mem]
          exact ⟨ofList_le.2 hyq, haq, hrq⟩
        have := (hh.trans (Ideal.height_mono hIq)).trans (height_le_of_assoc hy hqp hyq hu0
          (fun c hc => by rwa [hu, Submodule.mem_colon_singleton, Submodule.mem_bot] at hc))
        norm_cast at this
        simp only [List.length_cons] at this
        omega)
    have hreg : IsSMulRegular (QuotientBySequence A y) (a + b) := by
      rw [isSMulRegular_iff']
      intro u hu
      by_contra hu0
      have : a + b ∈ ⋃ p ∈ associatedPrimes A (QuotientBySequence A y), (p : Set A) := by
        rw [biUnion_associatedPrimes_eq_zero_divisors]
        exact ⟨u, hu0, hu⟩
      simp only [Set.mem_iUnion] at this
      obtain ⟨p, hp, hp'⟩ := this
      exact hav p (hfin.mem_toFinset.2 hp) hp'
    refine ih (y ++ [a + b]) (append_singleton hy hreg) ?_ (le_of_eq_of_le (by simp; ring) hh)
    rw [← hI, Ideal.ofList_append, Ideal.ofList_singleton, Ideal.ofList_cons, sup_assoc]
    congr 1
    apply le_antisymm
    · refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 (add_mem ?_ ?_)) le_sup_right
      · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)
      · exact Ideal.mem_sup_right hb
    · refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) le_sup_right
      have := sub_mem (Ideal.mem_sup_left (S := Ideal.span {a + b}) (T := Ideal.ofList r)
        (Ideal.mem_span_singleton_self (a + b))) (Ideal.mem_sup_right hb)
      simpa using this

theorem quotient [IsNoetherianRing A] [IsCM A] {ι : Type} [Fintype ι] (x : ι → A)
    (h : (Fintype.card ι : ℕ∞) ≤ (Ideal.span (Set.range x)).height) :
    IsCM (A ⧸ Ideal.span (Set.range x)) := by
  have hl : Ideal.ofList ((Finset.univ.toList).map x) = Ideal.span (Set.range x) := by
    apply congrArg Ideal.span
    ext a
    simp
  obtain ⟨y, hy, he⟩ := exists_regular_gen (I := Ideal.span (Set.range x)) (Finset.univ.toList.map x)
    [] (IsWeaklyRegular.nil A A) (by simp [hl]) (by simpa using h)
  have := quotient_regular hy
  exact of_equiv (Ideal.quotEquivOfEq he)

theorem of_quotient [IsNoetherianRing A] [IsLocalRing A] {l : List A} (h : IsRegular A l)
    [IsCM (A ⧸ Ideal.ofList l)] : IsCM A := by
  let I := Ideal.ofList l
  have hI : I ≠ ⊤ := fun e => h.top_ne_smul (by rw [smul_top_self]; exact e.symm)
  have hle : I ≤ maximalIdeal A := le_maximalIdeal hI
  have hP : ((maximalIdeal A).map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hle
  obtain ⟨z, z1, z2, z3⟩ := IsCM.out (A := A ⧸ Ideal.ofList l) _ hP
  have hsurj : Function.Surjective (algebraMap A (A ⧸ I)) := Ideal.Quotient.mk_surjective
  let w := z.map (Function.surjInv hsurj)
  have hw : w.map (algebraMap A (A ⧸ I)) = z := by
    rw [List.map_map, show (algebraMap A (A ⧸ I)) ∘ Function.surjInv hsurj = id from
      funext (Function.surjInv_eq hsurj), List.map_id]
  have hwr : IsWeaklyRegular (QuotientBySequence A l) w := by
    rw [← hw, isWeaklyRegular_map_algebraMap_iff] at z2
    exact ((Submodule.quotEquivOfEq _ _ (smul_top_self _)).isWeaklyRegular_congr w).2 z2
  refine of_regular (l := l ++ w) ?_ ((isWeaklyRegular_append_iff A l w).2 ⟨h.1, hwr⟩) ?_
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact ofList_le.1 hle a ha
    · have : Ideal.Quotient.mk I a ∈ (maximalIdeal A).map (Ideal.Quotient.mk I) := by
        apply z1
        rw [← hw]
        exact List.mem_map.2 ⟨a, ha, rfl⟩
      obtain ⟨c, hc, hca⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 this
      simpa using sub_mem hc (hle (Ideal.Quotient.eq.1 hca))
  · refine (Ideal.height_le_height_add_encard_of_subset {r | r ∈ l}
      (fun a ha => ofList_le.1 hle a ha)).trans ?_
    rw [List.length_append, Nat.cast_add, add_comm (l.length : ℕ∞)]
    refine add_le_add (z3.trans ?_) ?_
    · simp [w]
    · classical
      rw [show {r | r ∈ l} = (l.toFinset : Set A) by ext; simp, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast List.toFinset_card_le l

end ArtinAllFieldsProofs.RCm1
