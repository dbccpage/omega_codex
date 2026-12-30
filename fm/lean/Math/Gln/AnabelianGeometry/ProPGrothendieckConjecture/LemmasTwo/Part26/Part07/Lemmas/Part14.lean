import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part13

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open ProPGrothendieck.CurveTowers Multiplicative Polynomial
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt mem_level_iff_pow_dvd isOpen_level_of_continuous)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup)
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {N H V D O S W : Subgroup P} {E y : P → ℤ_[p]} {a d : P} {γ c : MulAut P} {τ : P →* Multiplicative ℤ_[p]} {n : ℕ}
theorem sum_range_succ_shift_eq_of_periodic {G : ℕ → ℤ_[p]} {m : ℕ} (h : G m = G 0) : ∑ j ∈ Finset.range m, G (j + 1) = ∑ j ∈ Finset.range m, G j :=
  add_right_cancel ((Finset.sum_range_succ' G m).symm.trans (h ▸ Finset.sum_range_succ G m))
theorem exists_mem_pmC_apply_eq_sum {ι : Type} (s : Finset ι) {u : ι → P} (m : ∀ i, u i ∈ H) : ∃ t ∈ H, ∀ E ∈ pmC p N H, E t = ∑ i ∈ s, E (u i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, one_mem _, fun E h => map_one (pmH h)⟩
  | insert i s n ih =>
    obtain ⟨t, a, b⟩ := ih
    exact ⟨u i * t, mul_mem (m i) a, fun E h => by rw [Finset.sum_insert n, h.2.1 _ (m i) _ a, b E h]⟩
omit [TopologicalSpace P] in
theorem apply_pow_apply_eq_on_subgroup (k : ∀ d ∈ H, γ d ∈ H) (h : ∀ d ∈ H, E (γ d) = E d) (i : ℕ) : ∀ d ∈ H, E ((γ ^ i) d) = E d := fun d x =>
  sub_eq_zero.1 (zero_dvd_iff.1 (dvd_apply_pow_sub_of_dvd_apply_sub k (fun d x => by rw [h d x, sub_self]) i d x))
omit [TopologicalSpace P] in
theorem mem_of_conj_mem_of_normalizesSubgroup (k : normalizesSubgroup V D) (m : a ∈ V) (h : a⁻¹ * d * a ∈ D) : d ∈ D := by simpa [mul_assoc] using k _ h _ (inv_mem m)
omit [TopologicalSpace P] in
theorem sum_quotient_const_eq_relIndex_mul (V D : Subgroup P) [Fintype (V ⧸ D.subgroupOf V)] (x : ℤ_[p]) : ∑ _ : V ⧸ D.subgroupOf V, x = D.relIndex V * x := by
  rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card, ← nsmul_eq_mul]; exact Finset.sum_const _
theorem padicInt_not_dvd_mul {x y : ℤ_[p]} (h : ¬ (p : ℤ_[p]) ∣ x) (k : ¬ (p : ℤ_[p]) ∣ y) : ¬ (p : ℤ_[p]) ∣ x * y := fun o => (PadicInt.prime_p.dvd_or_dvd o).elim h k
variable [IsTopologicalGroup P] [CompactSpace P] {σ : P → ℤ_[p]} {t : P}
theorem exists_subgroup_isolating_class_mod_prime (f : fewClassesModPrime p P) (q : HasOrderPrimeToP p c) (o : IsOpen (O : Set P)) (l1 : N ≤ O) (l2 : O ≤ V) (k1 : StabilisesSubgroupJointly c V O) (k2 : StabilisesSubgroupJointly c V N) (g : ∀ d ∈ V, c d ∈ V) (r : ¬ p ∣ O.relIndex V)
    (h : σ ∈ pmC p N V) (e : ∀ d ∈ V, σ (c d) = σ d) (m : t ∈ O) (u : ¬ (p : ℤ_[p]) ∣ σ t) : ∃ W : Subgroup P, IsOpen (W : Set P) ∧ W ≤ O ∧ StabilisesSubgroupJointly c V W ∧ (∀ d ∈ O, (∀ E ∈ pmC p N O, (p : ℤ_[p]) ∣ E d) → d ∈ W) ∧
      (∃ t ∈ W, ¬ (p : ℤ_[p]) ∣ σ t) ∧ ∀ d ∈ W, σ d = 0 → ∀ E ∈ pmC p N O, (p : ℤ_[p]) ∣ E d := by
  have g1 := fun d m => (k1 d m).1
  have g2 := fun d m => (k2 d m).1
  have n1 := normalizesSubgroup_of_kp k1
  have h' := mem_pmC_of_le h l2
  obtain ⟨M, pM, hM⟩ := exists_coprime_aut_pow_fixes_padicHomOn f q o l1 g1 g2
  have := finiteIndex_of_isOpen_subgroup₂ o
  let _ := (O.subgroupOf V).fintypeQuotientOfFiniteIndex
  obtain ⟨T, mT, eT⟩ := exists_mem_pmC_apply_eq_sum (p := p) (N := N) (Finset.range M ×ˢ Finset.univ) fun x : ℕ × (V ⧸ O.subgroupOf V) => mulAut_pow_apply_mem_of_maps_to g1 x.1 _ (n1 t m _ x.2.out.2)
  simp only [Finset.sum_product] at eT
  have uT : ¬ (p : ℤ_[p]) ∣ σ T := by
    simp only [eT σ h', fun j (s : V) => (apply_pow_apply_eq_on_subgroup g e j _ (normalizesSubgroup_self t (l2 m) s s.2)).trans (pmC_apply_conj h (l2 m) s.2), sum_quotient_const_eq_relIndex_mul]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact padicInt_not_dvd_mul (padicInt_not_dvd_natCast_of_not_dvd pM) (padicInt_not_dvd_mul (padicInt_not_dvd_natCast_of_not_dvd r) u)
  let W : Subgroup P := {
    carrier := {d | d ∈ O ∧ ∀ E ∈ pmC p N O, (p : ℤ_[p]) ∣ σ T * E d - σ d * E T}
    mul_mem' := fun {a b} x z => ⟨mul_mem x.1 z.1, fun E k => by convert (x.2 E k).add (z.2 E k) using 1; rw [k.2.1 a x.1 b z.1, h'.2.1 a x.1 b z.1]; ring⟩
    one_mem' := ⟨one_mem _, fun E k => by rw [k.2.2 1 (one_mem _), h.2.2 1 (one_mem _)]; simp⟩
    inv_mem' := fun {a} x => ⟨inv_mem x.1, fun E k => by convert (x.2 E k).neg_right using 1; rw [padicHomOn_map_inv k x.1, padicHomOn_map_inv h' x.1]; ring⟩ }
  have w : ∀ d ∈ O, (∀ E ∈ pmC p N O, (p : ℤ_[p]) ∣ E d) → d ∈ W := fun d x z => ⟨x, fun E k => ((z E k).mul_left _).sub ((z σ h').mul_right _)⟩
  obtain ⟨U, u1, u2, u3⟩ := f O o
  refine ⟨W, Subgroup.isOpen_mono (fun d x => w d (u2 x) fun E k => u3 N E k d x) u1, fun d x => x.1, fun d x => ⟨⟨g1 d x.1, fun E k => ?_⟩, fun s z => ?_⟩, w, ⟨T, ⟨mT, by simp⟩, uT⟩,
    fun d x z E k => (PadicInt.prime_p.dvd_or_dvd (by simpa [z] using x.2 E k)).resolve_left uT⟩
  · have k' := padicHomOn_comp k q.1 (map_mul c) g1 g2
    convert x.2 _ k' using 3
    · exact e d (l2 x.1)
    rw [eT _ k', eT _ k, ← sum_range_succ_shift_eq_of_periodic (Finset.sum_congr rfl fun s _ => hM E k _ (n1 t m _ s.out.2))]
    simp only [pow_succ', MulAut.mul_apply]
  obtain ⟨s, rfl⟩ := inv_surjective s
  rw [inv_mem_iff] at z
  rw [inv_inv]
  refine ⟨n1 d x.1 s z, fun E k => ?_⟩
  have k' := padicHomOn_comp_conj k n1 (normalizesSubgroup_of_kp k2) z
  convert x.2 _ k' using 3
  · exact pmC_apply_conj h (l2 x.1) z
  rw [eT _ k', eT _ k]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨v, rfl⟩ := (c ^ j).surjective s
  have z := mem_of_pow_apply_mem_of_pq q (Subgroup.isOpen_mono l2 o) g j v z
  rw [← sum_eq_sum_of_isTransversalFamily (isTransversalFamily_quotient_out V O) (isTransversalFamily_comp (isTransversalFamily_quotient_out V O) (· * v) (fun a x => mul_mem x z) fun a _ b _ x => mem_of_conj_mem_of_normalizesSubgroup n1 z (by simpa [mul_assoc] using x)) (fun s => E ((c ^ j) (s⁻¹ * t * s))) (pmC_apply_conj_mul (padicHomOn_comp_aut_pow k q.1 g1 g2 j) n1 m)]
  simp [mul_assoc]
theorem exists_cyclotomic_annihilated_ne_zero (f : fewClassesModPrime p P) (fk : EveryKillingClassIsNorm p N O) (q : HasOrderPrimeToP p γ) (o : IsOpen (W : Set P)) (l1 : N ≤ W) (l2 : W ≤ S) (l3 : W ≤ O) (l4 : S ≤ V) (l5 : O ≤ V) (k1 : StabilisesSubgroupJointly γ V W) (k2 : StabilisesSubgroupJointly γ V N) (k3 : StabilisesSubgroupJointly γ V O)
    (g : ∀ d ∈ S, γ d ∈ S) (r : ¬ p ∣ W.relIndex S) (h : σ ∈ pmC p N V) (e : ∀ d ∈ W, σ (γ d) = σ d) (m : t ∈ W) (u : ¬ (p : ℤ_[p]) ∣ σ t) (w : ∀ d ∈ O, (∀ E ∈ pmC p N O, (p : ℤ_[p]) ∣ E d) → d ∈ W)
    (n0 : 0 < n) {b} (mb : b ∈ O) (hb : ∀ l, ∀ s ∈ S, ((γ ^ l) b)⁻¹ * (s * b * s⁻¹) ∈ W → n ∣ l) : ∃ E ∈ pmC p N S, (∀ d ∈ S, autPolynomialEnd γ (cyclotomic n ℤ) E d = 0) ∧ ∃ d ∈ S, E d ≠ 0 := by
  classical
  have g1 := fun d m => (k1 d m).1
  have g2 := fun d m => (k2 d m).1
  have g3 := fun d m => (k3 d m).1
  have n1 := normalizesSubgroup_of_kp k1
  have n2 := normalizesSubgroup_of_kp k2
  have n3 : normalizesSubgroup O W := fun d m s x => n1 d m s (l5 x)
  have n4 : normalizesSubgroup S W := fun d m s x => n1 d m s (l4 x)
  have n5 : normalizesSubgroup S N := fun d m s x => n2 d m s (l4 x)
  have := finiteIndex_of_isOpen_subgroup₂ o
  have := normal_subgroupOf_of_normalizesSubgroup n3
  let _ := (W.subgroupOf O).fintypeQuotientOfFiniteIndex
  let _ := (W.subgroupOf S).fintypeQuotientOfFiniteIndex
  obtain ⟨M, pM, hM⟩ := exists_coprime_aut_pow_fixes_padicHomOn f q (Subgroup.isOpen_mono l2 o) (l1.trans l2) g g2
  obtain ⟨y0, h0, e0⟩ := exists_pmC_eq_sum_conj_transversal fk le_rfl (isTransversalFamily_quotient_out O W) o l1 l3 n3 (mem_pmC_of_le h l5)
  obtain ⟨y1, h1, e1⟩ := exists_padicHomOn_eq_sum_conj (isTransversalFamily_quotient_out S W) o l1 l2 n4 n5 h0
  obtain ⟨y, hy, iy, uy⟩ : ∃ y ∈ pmC p N S, (∀ d ∈ S, y (γ d) = y d) ∧ ¬ (p : ℤ_[p]) ∣ ∑ β : O ⧸ W.subgroupOf O, y (β.out.1⁻¹ * t * β.out.1) := by
    refine ⟨_, sum_mem_padicHomOn (Finset.range M) (padicHomOn_comp_aut_pow h1 q.1 g g2), fun d x => ?_, ?_⟩
    · rw [← sum_range_succ_shift_eq_of_periodic (G := fun j => y1 ((γ ^ j) d)) (hM y1 h1 d x)]; simp only [pow_succ, MulAut.mul_apply]
    convert padicInt_not_dvd_mul (padicInt_not_dvd_natCast_of_not_dvd pM) (padicInt_not_dvd_mul (padicInt_not_dvd_natCast_of_not_dvd r) u) using 2
    rw [Finset.sum_comm, ← nsmul_eq_mul, ← sum_quotient_const_eq_relIndex_mul]
    refine (Finset.sum_eq_card_nsmul fun j _ => ?_).trans (by rw [Finset.card_range])
    simp only [fun β : O => e1 _ (mulAut_pow_apply_mem_of_maps_to g1 j _ (n3 t m β β.2))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨s, z⟩ := s.out
    have x := n4 _ (mulAut_pow_apply_mem_of_maps_to g1 j t m) s z
    rw [← apply_pow_apply_eq_on_subgroup g1 e j t m, ← pmC_apply_conj h (l5 (l3 (mulAut_pow_apply_mem_of_maps_to g1 j t m))) (l4 z), e0 _ x, ← sum_eq_sum_of_isTransversalFamily (isTransversalFamily_quotient_out O W) (isTransversalFamily_comp (isTransversalFamily_quotient_out O W) (fun v => s⁻¹ * (γ ^ j) v * s) (fun a x => normalizesSubgroup_of_kp k3 _ (mulAut_pow_apply_mem_of_maps_to g3 j a x) s (l4 z))
      fun a _ b _ x => mem_of_pow_apply_mem_of_pq q o g1 j _ (mem_of_conj_mem_of_normalizesSubgroup n4 z (by simpa [mul_assoc] using x))) (fun v => y0 (v⁻¹ * (s⁻¹ * (γ ^ j) t * s) * v)) (pmC_apply_conj_mul h0 n3 x)]
    simp [mul_assoc]
  have hw := mem_pmC_of_le hy l2
  obtain ⟨F, hF, eF⟩ := exists_padicHomOn_eq_sum_conj (isTransversalFamily_quotient_out S W) o l1 l2 n4 n5 (padicHomOn_comp_conj hw n1 n2 (l5 mb))
  obtain ⟨Ψ, eΨ⟩ := cyclotomic.dvd_X_pow_sub_one n ℤ
  have c0 : Ψ.coeff 0 ≠ 0 := fun x => by simpa [x, coeff_X_pow, n0.ne] using congrArg (coeff · 0) eΨ
  have dg : Ψ.natDegree < n := by
    have := congrArg natDegree eΨ
    rw [← C_1, natDegree_X_pow_sub_C, (cyclotomic.monic n ℤ).natDegree_mul' (fun x => c0 (by simp [x])), natDegree_cyclotomic] at this
    have := Nat.totient_pos.2 n0
    omega
  refine ⟨_, autPolynomialEnd_mem_padicHomOn (sum_mem_padicHomOn (Finset.range M) fun j => padicHomOn_comp_aut_pow hF q.1 g g2 (n * j)) q.1 g g2 Ψ, fun d x => ?_, by_contra fun z => ?_⟩
  · rw [← autPolynomialEnd_mul, ← eΨ, autPolynomialEnd_X_pow_sub_one, ← sum_range_succ_shift_eq_of_periodic (G := fun j => F ((γ ^ (n * j)) d)) (by rw [pow_mul']; exact apply_pow_apply_eq_on_subgroup (mulAut_pow_apply_mem_of_maps_to g M) (hM F hF) n d x), sub_eq_zero]
    simp only [mul_add, mul_one, pow_add, MulAut.mul_apply]
  push Not at z
  have : ∀ x : ℕ × ℕ × (S ⧸ W.subgroupOf S), ∃ v : O, (γ ^ (n * x.2.1 + x.1)) v = x.2.2.out * b * x.2.2.out.1⁻¹ := fun x => by
    obtain ⟨v, hv⟩ := (γ ^ (n * x.2.1 + x.1)).surjective (x.2.2.out * b * x.2.2.out.1⁻¹)
    exact ⟨⟨v, mem_of_pow_apply_mem_of_pq q (Subgroup.isOpen_mono l3 o) g3 _ v (hv ▸ (k3 b mb).2 _ (l4 x.2.2.out.2))⟩, hv⟩
  choose U hU using this
  let s := Ψ.support ×ˢ Finset.range M ×ˢ (Finset.univ : Finset (S ⧸ W.subgroupOf S))
  have := eq_zero_of_sum_mul_translate_eq_zero_of_not_dvd_sum (a := fun β => ∑ x ∈ s with (U x : O ⧸ W.subgroupOf O) = β, (Ψ.coeff x.1 : ℤ_[p])) (fun a b => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact QuotientGroup.eq.2 (w _ ((a * b)⁻¹ * (b * a)).2 fun E k => show _ ∣ toAdd (pmH k ((a * b)⁻¹ * (b * a))) by rw [map_mul (pmH k), map_inv, map_mul (pmH k), map_mul (pmH k), mul_comm (pmH k a), inv_mul_cancel]; exact dvd_zero _)) (fun a => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    exact (QuotientGroup.eq_one_iff (a ^ p)).2 (w _ (a ^ p).2 fun E k => show _ ∣ E (a ^ p) from padicHomOn_map_pow k a.2 p ▸ dvd_mul_right _ _)) uy (fun β => by
    have x := n3 t m _ β.out.2
    rw [← z _ (l2 x), autPolynomialEnd_apply, sum_def]
    refine ((Finset.sum_congr rfl fun a _ => ?_).trans (Finset.sum_fiberwise s (fun x => (U x : O ⧸ W.subgroupOf O)) fun x => Ψ.coeff x.1 * y ((β.out * U x).1⁻¹ * t * (β.out * U x).1))).trans ?_
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i x => congrArg _ (pmC_apply_conj_eq_of_inv_mul_mem hw n3 m (Subtype.prop _) ((QuotientGroup.eq (s := W.subgroupOf O)).1 ?_))
      rw [QuotientGroup.mk_mul, (Finset.mem_filter.1 x).2, QuotientGroup.out_eq', QuotientGroup.out_eq']
    simp only [s, Finset.sum_product, ← Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [← MulAut.mul_apply, ← pow_add, eF _ (mulAut_pow_apply_mem_of_maps_to g1 _ _ x)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have x := l2 (n3 t m _ (β.out * U (i, j, s)).2)
    rw [← apply_pow_apply_eq_on_subgroup g iy (n * j + i) _ x, ← pmC_apply_conj hy (mulAut_pow_apply_mem_of_maps_to g _ _ x) s.out.2]
    simp [hU (i, j, s), mul_assoc]) (⟨b, mb⟩ : O)
  rw [Finset.sum_eq_card_nsmul (b := (Ψ.coeff 0 : ℤ_[p])) fun x k => ?_, nsmul_eq_mul, mul_eq_zero, Int.cast_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero] at this
  · refine Finset.notMem_empty (0, 0, ((1 : S) : S ⧸ W.subgroupOf S)) (this.resolve_right c0 ▸ Finset.mem_filter.2 ⟨by simpa [s, c0] using Nat.pos_of_ne_zero fun x : M = 0 => pM (x ▸ dvd_zero p), QuotientGroup.eq.2 ?_⟩)
    have x : _ * 1 ∈ W := (QuotientGroup.eq (s := W.subgroupOf S)).1 (QuotientGroup.out_eq' ((1 : S) : S ⧸ W.subgroupOf S))
    change (U _).1⁻¹ * b ∈ W
    rw [show (U _).1 = _ from hU (0, 0, ((1 : S) : S ⧸ W.subgroupOf S))]
    simpa [mul_assoc] using mul_mem (inv_mem x) (n3 _ x b mb)
  obtain ⟨k, x'⟩ := Finset.mem_filter.1 k
  have := hb _ _ x.2.2.out.2 (by rw [← hU, ← map_inv, ← map_mul]; exact mulAut_pow_apply_mem_of_maps_to g1 _ _ ((QuotientGroup.eq (s := W.subgroupOf O)).1 x'.symm))
  rw [Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right (dvd_mul_right n _)).1 this) ((le_natDegree_of_mem_supp _ (Finset.mem_product.1 k).1).trans_lt dg)]
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
