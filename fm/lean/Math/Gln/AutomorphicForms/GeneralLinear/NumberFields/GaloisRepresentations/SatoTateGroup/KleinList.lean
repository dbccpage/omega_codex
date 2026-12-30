import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.Steps

open MulAction Subgroup
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
namespace klein
variable {Q X : Type} [Group Q] [MulAction Q X] {p q : ℕ}

theorem fix (h : Poles Q X p q) {s : Q} (hs : s ≠ 1) : ∃ y : X, s ∈ stabilizer Q y := by
  obtain ⟨⟨y, hy⟩⟩ := (Nat.card_pos_iff.1 (by rw [h.two s hs]; norm_num : 0 < Nat.card (fixedBy X s))).1
  exact ⟨y, hy⟩

theorem card_stab {x y : X} (hy : y ∈ orbit Q x) : Nat.card (stabilizer Q y) = Nat.card (stabilizer Q x) :=
  Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel (G := Q) hy).toEquiv

theorem orderOf_dvd_and_card_centralizer_le (h : Poles Q X p q) {s : Q} (hs : s ≠ 1) :
    ∃ e, (e = 2 ∨ e = p ∨ e = q) ∧ orderOf s ∣ e ∧ Nat.card (centralizer {s}) ≤ e * 2 := by
  have := h.fin
  obtain ⟨y, hy⟩ := fix h hs
  obtain ⟨x, hx, hc⟩ := h.orbits
  obtain ⟨i, hi, -⟩ := hx y
  refine ⟨Nat.card (stabilizer Q y), ?_, orderOf_dvd_natCard _ hy, ?_⟩
  · rw [card_stab hi, (hc i).2]; fin_cases i <;> simp
  rw [← (stabilizer (centralizer {s}) y).card_mul_index, index_stabilizer]
  refine Nat.mul_le_mul (Nat.card_le_card_of_injective (fun g => ⟨g.1.1, g.2⟩) fun a b e => Subtype.ext (Subtype.ext congr(($e).1))) ?_
  rw [← h.two s hs]
  refine Set.ncard_le_ncard ?_ (Set.finite_of_ncard_ne_zero (by rw [← Nat.card_coe_set_eq, h.two s hs]; norm_num))
  rintro _ ⟨g, rfl⟩
  show s • g.1 • y = g.1 • y
  rw [smul_smul, g.2 s rfl, ← smul_smul, mem_stabilizer_iff.1 hy]

theorem cls [Finite Q] (H : Subgroup Q) [hH : H.Normal] {s : Q} (hs : s ∈ H) : Nat.card Q ≤ Nat.card (centralizer {s}) * Nat.card H := by
  rw [nat_card_centralizer_nat_card_stabilizer]
  refine (stabilizer (ConjAct Q) s).card_mul_index.symm.le.trans (Nat.mul_le_mul_left _ ?_)
  rw [index_stabilizer]
  refine Set.ncard_le_ncard (t := (H : Set Q)) ?_
  rintro _ ⟨g, rfl⟩
  exact hH.conj_mem _ hs _

theorem cauchy [Finite Q] (H : Subgroup Q) (l : ℕ) [Fact l.Prime] (hl : l ∣ Nat.card H) : ∃ s ∈ H, s ≠ 1 ∧ orderOf s = l := by
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' l hl
  rw [← orderOf_coe] at hs
  exact ⟨s, s.2, fun e => (Fact.out : l.Prime).ne_one (by rw [← hs, e, orderOf_one]), hs⟩

theorem even (h : Poles Q X 3 q) (H : Subgroup Q) [H.Normal] (hl : 2 ∣ Nat.card H) :
    Nat.card Q ≤ 4 * Nat.card H ∨ 2 ∣ q ∧ Nat.card Q ≤ q * 2 * Nat.card H := by
  have := h.fin
  obtain ⟨s, hs, h1, ho⟩ := cauchy H 2 hl
  obtain ⟨e, he, hd, hc⟩ := orderOf_dvd_and_card_centralizer_le h h1
  have := (cls H hs).trans (Nat.mul_le_mul_right _ hc)
  rw [ho] at hd
  rcases he with rfl | rfl | rfl
  exacts [.inl this, by omega, .inr ⟨hd, this⟩]

theorem three (h : Poles Q X 3 q) (hq : 0 < q ∧ q < 6) (H : Subgroup Q) [H.Normal] (hl : 3 ∣ Nat.card H) : Nat.card Q ≤ 3 * Nat.card H := by
  have := h.fin
  obtain ⟨s, hs, h1, ho⟩ := cauchy H 3 hl
  obtain ⟨e, he, hd, hc⟩ := orderOf_dvd_and_card_centralizer_le h h1
  refine (cls H hs).trans (Nat.mul_le_mul_right _ ?_)
  have h3 := orderOf_dvd_natCard (centralizer {s}) (x := s) (by rintro _ rfl; rfl)
  rw [ho] at hd h3
  by_contra
  obtain ⟨t, ht, -, h2⟩ := cauchy (centralizer {s}) 2 (by omega)
  have h6 := Commute.orderOf_mul_eq_mul_orderOf_of_coprime (show Commute s t from ht s rfl) (by rw [ho, h2]; norm_num)
  rw [ho, h2] at h6
  obtain ⟨e, he, hd, -⟩ := orderOf_dvd_and_card_centralizer_le h (s := s * t) fun e => by simp [e] at h6
  rw [h6] at hd
  omega

theorem act [Finite Q] (K : Subgroup Q) {n : ℕ} (hn : K.index = n) :
    ∃ f : Q →* Equiv.Perm (Fin n), f.ker ≤ K ∧ f.ker.index * f.range.index = n.factorial := by
  let e : Q ⧸ K ≃ Fin n := Finite.equivFinOfCardEq hn
  refine ⟨(e.permCongrHom : _ →* _).comp (toPermHom Q (Q ⧸ K)), ?_, ?_⟩
  · rw [MonoidHom.ker_comp_of_injective _ _ e.permCongrHom.injective, ← normalCore_eq_ker]; exact K.normalCore_le
  · rw [index_ker, card_mul_index, Nat.card_perm, Nat.card_fin]

theorem emb [Finite Q] (K : Subgroup Q) {n : ℕ} (hn : K.index = n) (h : ∀ H : Subgroup Q, H.Normal → Nat.card H ∣ Nat.card K → Nat.card H = 1) :
    ∃ R : Subgroup (Equiv.Perm (Fin n)), Nonempty (Q ≃* R) ∧ Nat.card Q * R.index = n.factorial := by
  obtain ⟨f, hf, e⟩ := act K hn
  have := card_eq_one.1 (h _ inferInstance (card_dvd_of_le hf))
  exact ⟨_, ⟨f.ofInjective (f.ker_eq_bot_iff.1 this)⟩, by rwa [this, index_bot] at e⟩

theorem dihedral (h : Poles Q X 2 q) (hq : 2 ≤ q) (hN : Nat.card Q = 2 * q) : Nonempty (Q ≃* DihedralGroup q) := by
  have := h.fin
  obtain ⟨x, hx, hc⟩ := h.orbits
  obtain ⟨hcy, hS : _ = q⟩ := hc 2
  set S := stabilizer Q (x 2) with hS'
  have hi : S.index = 2 := by have := S.card_mul_index; rw [hS, hN] at this; nlinarith
  have hn := normal_of_index_eq_two hi
  have inv : ∀ s ∉ S, s * s = 1 := fun s hs => by
    obtain ⟨y, hy⟩ := fix h (s := s) fun e => hs (e ▸ S.one_mem)
    obtain ⟨i, hi, -⟩ := hx y
    have := orderOf_dvd_natCard _ hy
    rw [card_stab hi, (hc i).2, orderOf_dvd_iff_pow_eq_one] at this
    fin_cases i
    · simpa [sq] using this
    · simpa [sq] using this
    obtain ⟨g, rfl⟩ := hi
    rw [stabilizer_smul_eq_stabilizer_map_conj] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    exact (hs (hn.conj_mem t ht g)).elim
  obtain ⟨a, ha⟩ : ∃ a, a ∉ S := by
    by_contra! e; rw [(eq_top_iff' S).2 e, index_top] at hi; omega
  subst hS
  let c (i : ZMod (Nat.card S)) : Q := (zmodCyclicMulEquiv hcy (.ofAdd i)).1
  have add i j : c (i + j) = c i * c j := by simp [c]
  have sub i j : c (j - i) = (c i)⁻¹ * c j := by rw [eq_inv_mul_iff_mul_eq, ← add]; simp
  have sw i : c i * a = a * (c i)⁻¹ := by
    have := inv (a * c i) (by rwa [S.mul_mem_cancel_right (Subtype.prop _)])
    rw [eq_mul_inv_iff_mul_eq, ← mul_right_inj a, inv a ha, ← this]; group
  have su : ∀ s ∈ S, ∃ i, c i = s := fun s hs => ⟨((zmodCyclicMulEquiv hcy).symm ⟨s, hs⟩).toAdd, by simp [c]⟩
  let f : DihedralGroup (Nat.card S) →* Q := .mk' (fun g => g.casesOn c fun i => a * c i) <| by
    rintro (i | i) (j | j)
    · exact add i j
    · exact (show a * c (j - i) = c i * (a * c j) by rw [sub, ← mul_assoc, ← mul_assoc, sw])
    · exact (show a * c (i + j) = a * c i * c j by rw [add, mul_assoc])
    · exact (show c (j - i) = a * c i * (a * c j) by rw [sub, ← mul_assoc, mul_assoc a, sw, ← mul_assoc, inv a ha, one_mul])
  have : NeZero (Nat.card S) := ⟨by omega⟩
  refine ⟨(MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).2 ⟨fun s => ?_, by rw [DihedralGroup.nat_card, hN]⟩)).symm⟩
  by_cases hs : s ∈ S
  · obtain ⟨i, e⟩ := su s hs; exact ⟨.r i, e⟩
  · obtain ⟨i, e⟩ := su (a * s) ((mul_mem_iff_of_index_two hi).2 (by simp [ha, hs]))
    exact ⟨.sr i, show a * c i = s by rw [e, ← mul_assoc, inv a ha, one_mul]⟩

theorem iso_alternatingGroup_four_of_tetrahedral (h : Poles Q X 3 3) (hN : Nat.card Q = 12) : Nonempty (Q ≃* alternatingGroup (Fin 4)) := by
  have := h.fin
  obtain ⟨x, -, hc⟩ := h.orbits
  obtain ⟨-, hS : _ = 3⟩ := hc 2
  obtain ⟨R, e, hR⟩ := emb (stabilizer Q (x 2)) (n := 4) (by have := (stabilizer Q (x 2)).card_mul_index; rw [hS] at this; omega) fun H _ d => by
    have := three h (by omega) H
    rw [hS, Nat.dvd_prime Nat.prime_three] at d
    omega
  rwa [Equiv.Perm.eq_alternatingGroup_of_index_eq_two (G := R) (by rw [hN] at hR; simp [Nat.factorial] at hR; omega)] at e

theorem sylow_card_and_normalizer_index [Finite Q] (l k m : ℕ) [Fact l.Prime] (hN : Nat.card Q = l ^ k * m) (hm : ¬l ∣ m) (P : Sylow l Q) :
    Nat.card P = l ^ k ∧ (normalizer (P : Set Q)).index ∣ m ∧ (normalizer (P : Set Q)).index % l = 1 % l := by
  have hl : l.Prime := Fact.out
  have c : Nat.card P = l ^ k := by
    rw [P.card_eq_multiplicity, hN, Nat.factorization_mul (pow_ne_zero _ hl.ne_zero) (by rintro rfl; simp at hm)]
    simp [hl.factorization_self, Nat.factorization_eq_zero_of_not_dvd hm]
  have i := P.1.card_mul_index
  rw [hN, show Nat.card P.1 = l ^ k from c, Nat.mul_right_inj (pow_ne_zero _ hl.ne_zero)] at i
  rw [← P.card_eq_index_normalizer]
  exact ⟨c, i ▸ P.card_dvd_index, card_sylow_modEq_one l Q⟩

theorem nonempty_mulEquiv_perm_four_of_poles (h : Poles Q X 3 4) (hN : Nat.card Q = 24) : Nonempty (Q ≃* Equiv.Perm (Fin 4)) := by
  have := h.fin
  have no (H : Subgroup Q) (_ : H.Normal) (d : Nat.card H ∣ 6) : Nat.card H = 1 := by
    have := three h (by omega) H
    have := even h H
    have := Nat.le_of_dvd (by omega) d
    interval_cases Nat.card H <;> omega
  obtain ⟨P⟩ : Nonempty (Sylow 3 Q) := inferInstance
  obtain ⟨c : Nat.card P.1 = _, d, m⟩ := sylow_card_and_normalizer_index 3 1 8 hN (by omega) P
  have n : (normalizer (P : Set Q)).index ≠ 1 := fun e => by
    have := no P (P.normal_of_normalizer_normal (index_eq_one.1 e ▸ inferInstance))
    rw [c] at this; omega
  have i : (normalizer (P : Set Q)).index = 4 := by
    have := Nat.le_of_dvd (by omega) d
    interval_cases (normalizer (P : Set Q)).index <;> omega
  have := (normalizer (P : Set Q)).card_mul_index
  rw [i, hN, show 24 = 6 * 4 from rfl, Nat.mul_left_inj (by omega)] at this
  obtain ⟨R, ⟨e⟩, hR⟩ := emb _ i fun H k d => no H k (this ▸ d)
  obtain rfl : R = ⊤ := index_eq_one.1 (by rw [hN] at hR; simp only [Nat.factorial] at hR; omega)
  exact ⟨e.trans topEquiv⟩

theorem iso_alternatingGroup_five_of_icosahedral (h : Poles Q X 3 5) (hN : Nat.card Q = 60) : Nonempty (Q ≃* alternatingGroup (Fin 5)) := by
  have := h.fin
  obtain ⟨P⟩ : Nonempty (Sylow 2 Q) := inferInstance
  obtain ⟨c : Nat.card P.1 = _, d, -⟩ := sylow_card_and_normalizer_index 2 2 15 hN (by omega) P
  set N := normalizer (P : Set Q) with hN'
  have ci := N.card_mul_index
  have nn : ¬N.Normal := fun e => by
    have := P.normal_of_normalizer_normal e
    have := even h P; omega
  have n1 : N.index ≠ 1 := fun e => nn (index_eq_one.1 e ▸ inferInstance)
  have n3 : N.index ≠ 3 := fun e => by
    obtain ⟨f, hf, k⟩ := act N e
    refine nn (eq_of_le_of_card_ge hf ?_ ▸ inferInstance)
    have := even h f.ker
    have := three h (by omega) f.ker
    have := card_le_of_le hf
    have := f.ker.card_mul_index
    have := Nat.le_of_dvd (by decide) (Dvd.intro _ k)
    rw [e] at ci
    simp only [Nat.factorial] at this
    interval_cases f.ker.index <;> omega
  have n15 : N.index ≠ 15 := fun e => by
    have e4 : P.1 = N := eq_of_le_of_card_ge le_normalizer (by rw [e] at ci; omega)
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq c
    have hP : N ≤ centralizer (P : Set Q) := e4 ▸ le_centralizer P.1
    have := (MonoidHom.ker_transferSylow_isComplement' P hP).card_mul_card
    have := three h (by omega) (MonoidHom.transferSylow P hP).ker
    rw [c] at *; omega
  have i : N.index = 5 := by
    have := Nat.le_of_dvd (by omega) d
    interval_cases N.index <;> omega
  rw [i] at ci
  obtain ⟨R, e, hR⟩ := emb N i fun H _ d => by
    rw [show Nat.card N = 12 by omega] at d
    have := three h (by omega) H
    have := even h H
    have := Nat.le_of_dvd (by omega) d
    interval_cases Nat.card H <;> omega
  rwa [Equiv.Perm.eq_alternatingGroup_of_index_eq_two (G := R) (by rw [hN] at hR; simp [Nat.factorial] at hR; omega)] at e

end klein

theorem s_klein : St_klein := fun Q X _ _ p q h => by
  rcases h.list with ⟨rfl, hq, hN⟩ | ⟨rfl, hl⟩
  · exact .inl ⟨rfl, hq, klein.dihedral h hq hN⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hl
  rcases hl with ⟨rfl, hN⟩ | ⟨rfl, hN⟩ | ⟨rfl, hN⟩
  exacts [.inr ⟨rfl, .inl ⟨rfl, klein.iso_alternatingGroup_four_of_tetrahedral h hN⟩⟩, .inr ⟨rfl, .inr (.inl ⟨rfl, klein.nonempty_mulEquiv_perm_four_of_poles h hN⟩)⟩, .inr ⟨rfl, .inr (.inr ⟨rfl, klein.iso_alternatingGroup_five_of_icosahedral h hN⟩)⟩]

end GeneralLinearForms.Link.SatoTateGroupIdentification
