import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.CohenMacaulayFlatness
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
namespace ArtinAllFields.CyclicPatchedModules.Cv
open Ideal IsLocalRing
open scoped Classical
variable {R : Type} [CommRing R] {𝔞 𝔰 𝔢 I K K' G X P Q : Ideal R} {k M h : ℕ} {t γ p : R}

def Gen (K : Ideal R) (k : ℕ) : Prop := ∃ s : Finset R, s.card ≤ k ∧ span s = K

theorem gen_one (t : R) : Gen (span {t}) 1 := ⟨{t}, le_rfl, by simp⟩
theorem gen_range {ι : Type} [Fintype ι] (x : ι → R) (h : Fintype.card ι = k) : Gen (span (.range x)) k := ⟨Finset.univ.image x, Finset.card_image_le.trans h.le, by simp⟩
theorem Gen.sup : Gen K k → Gen K' M → Gen (K ⊔ K') (k + M) := by
  rintro ⟨s, a, rfl⟩ ⟨s', b, rfl⟩; exact ⟨s ∪ s', (Finset.card_union_le ..).trans (by omega), by simp [span_union]⟩

noncomputable def ht (I : Ideal R) : ℕ := I.height.toNat

variable [IsNoetherianRing R]

theorem height_eq (h : I ≠ ⊤) : I.height = ht I := (ENat.coe_toNat (height_ne_top h)).symm

theorem le_ht {B : Type} [CommRing B] [IsNoetherianRing B] {f : B →+* R} (fl : f.Flat) [pr : P.IsPrime] {J : Ideal B} (h : k ≤ J.height) (le : J ≤ P.comap f) : k ≤ ht P := by
  algebraize [f]
  exact Nat.cast_le.1 (h.trans ((height_mono le).trans (le_self_add.trans ((height_eq_height_add_of_liesOver_of_hasGoingDown (P.under B) P).ge.trans (height_eq pr.1).le))))

variable [IsCM R]

theorem Gen.cut (g : Gen K k) [Q.IsPrime] [P.IsPrime] (le : Q ≤ P) (hK : K ≤ P) : ∃ Q' : Ideal R, Q'.IsPrime ∧ Q ≤ Q' ∧ K ≤ Q' ∧ Q' ≤ P ∧ ht Q' ≤ ht Q + k := by
  obtain ⟨s, c, rfl⟩ := g
  induction s using Finset.induction_on generalizing k with
  | empty => exact ⟨Q, ‹_›, le_rfl, by simp, le, by omega⟩
  | insert x s n ih =>
    rw [Finset.card_insert_of_notMem n] at c
    rw [Finset.coe_insert, span_insert] at hK ⊢
    obtain ⟨A, pr, a, b, d, e⟩ := ih le_rfl (le_sup_right.trans hK)
    obtain ⟨B, m, l⟩ := exists_minimalPrimes_le (sup_le d (le_sup_left.trans hK))
    obtain ⟨u, v⟩ := sup_le_iff.1 m.1.2
    have pr' := m.1.1
    have := (IsCM.height_add_height u).ge.trans (add_le_add le_rfl (map_height_le_one_of_mem_minimalPrimes m))
    rw [height_eq pr.1, height_eq pr'.1] at this; norm_cast at this
    exact ⟨B, pr', a.trans u, sup_le v (b.trans u), l, by omega⟩

theorem chain [Q.IsPrime] [P.IsPrime] (lo : G ≤ Q) (le : Q ≤ P) (h : ht Q + k ≤ ht P) : (Q.map (Ideal.Quotient.mk G)).height + k ≤ (P.map (Ideal.Quotient.mk G)).height := by
  induction k generalizing Q with
  | zero => simpa using height_mono (map_mono le)
  | succ k ih =>
    obtain ⟨x, m, n⟩ := SetLike.exists_of_lt (le.lt_of_ne (by rintro rfl; omega))
    obtain ⟨A, _, a, b, c, d⟩ := (gen_one x).cut le ((span_singleton_le_iff_mem _).2 m)
    have := isPrime_map_quotientMk_of_isPrime lo
    have := isPrime_map_quotientMk_of_isPrime (lo.trans a)
    rw [Nat.cast_succ, ← add_assoc, add_right_comm]
    exact (add_le_add (height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge (map_mono a) fun l =>
      n ((mem_quotient_iff_mem lo).1 (l (mem_map_of_mem _ (b (mem_span_singleton_self x))))))) le_rfl).trans (ih (lo.trans a) c (by omega))

variable [IsLocalRing R]

theorem le_height (cm : IsCM (R ⧸ 𝔞)) [P.IsPrime] (le : 𝔞 ≤ P) (h : ht 𝔞 + k ≤ ht P) : k ≤ (P.map (Ideal.Quotient.mk 𝔞)).height := by
  obtain ⟨Q, m, l⟩ := exists_minimalPrimes_le le
  have := m.1.1
  exact le_add_self.trans (chain m.1.2 l (by rwa [ht, LocalRingTheory.height_min cm m]))

theorem ht_ann (cm : IsCM (R ⧸ 𝔞)) (ann : Ann 𝔞 γ t) (m : Q ∈ (𝔞 ⊔ span {t}).minimalPrimes) : ht Q ≤ ht 𝔞 := not_lt.1 fun lt => by
  have := m.1.1
  obtain ⟨l, mem, reg, len⟩ := IsCM.exists_regular _ (le_height (k := 1) cm (le_sup_left.trans m.1.2) lt)
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 len
  obtain ⟨x, hx, rfl⟩ := (mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (mem x (by simp))
  obtain ⟨y, n, e⟩ := exists_mul_mem_of_mem_minimalPrimes m hx
  rw [← ann, mul_left_comm] at e
  exact n ((ann y).1 (Ideal.Quotient.eq_zero_iff_mem.1 (((RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).1 reg).right_eq_zero_of_smul
    (Ideal.Quotient.eq_zero_iff_mem.2 e))))

theorem le_of_slice (reg : IsRegularLocalRing (R ⧸ 𝔢)) [pr : X.IsPrime] (le : G ≤ X) (g : Gen K k) (hK : K ≤ maximalIdeal R) (sl : 𝔢 ≤ G ⊔ K)
    (h : ht X + k ≤ ht 𝔢) : X ≤ G := by
  have ne : 𝔢 ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have su (I : Ideal R) := Ideal.Quotient.mk_surjective (I := I)
  have d := IsCM.height_add_dim ne
  obtain ⟨s, c, e⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal (R ⧸ 𝔢)))
  rw [← reg.spanFinrank_maximalIdeal, ← c, ← maximalIdeal_height_eq_ringKrullDim, height_eq ne, height_eq (maximalIdeal.isMaximal R).ne_top] at d
  replace d : ht 𝔢 + s.card = ht (maximalIdeal R) := by exact_mod_cast d
  choose u hu using su 𝔢
  have m : 𝔢 ⊔ span ↑(s.image u) = maximalIdeal R := by
    have := IsLocalHom.of_surjective _ (su 𝔢)
    rw [← comap_map_quotientMk, map_span, ← maximalIdeal_comap (Ideal.Quotient.mk 𝔢), ← e]; simp [Set.image_image, hu]
  obtain ⟨w, cw, ew⟩ := g.sup ⟨s.image u, Finset.card_image_le, rfl⟩
  have := LocalRingTheory.loc_quot (ne_top_of_le_ne_top pr.1 le)
  have mx := map_maximalIdeal_of_surjective _ (su G)
  have eq : maximalIdeal R = G ⊔ span w := by
    rw [ew, ← sup_assoc]
    exact le_antisymm (m.ge.trans (sup_le_sup_right sl _)) (sup_le (sup_le (le.trans (le_maximalIdeal pr.1)) hK) (le_sup_right.trans m.le))
  have sp : (maximalIdeal (R ⧸ G)).spanFinrank ≤ k + s.card := by
    rw [← mx, eq, Ideal.map_sup, map_quotient_self, bot_sup_eq, map_span]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ((Set.ncard_image_le w.finite_toSet).trans (by simpa))
  have ch := chain (k := k + s.card) le (le_maximalIdeal pr.1) (by omega)
  rw [mx] at ch
  have r : IsRegularLocalRing (R ⧸ G) := .of_spanFinrank_maximalIdeal_le _
    ((WithBot.coe_le_coe.2 ((Nat.cast_le.2 sp).trans (le_add_self.trans ch))).trans maximalIdeal_height_eq_ringKrullDim.le)
  have : IsDomain (R ⧸ G) := by first | infer_instance | exact ArtinAllFields.RegularLocalRings.isDomain _
  have pr' := isPrime_map_quotientMk_of_isPrime le
  replace ch := ch.trans (height_le_spanFinrank _ (maximalIdeal.isMaximal _).ne_top)
  rw [height_eq pr'.1] at ch; norm_cast at ch
  exact ((map_eq_bot_iff_le_ker _).1 (height_eq_zero_iff_eq_bot.1 ((height_eq pr'.1).trans (Nat.cast_eq_zero.2 (by omega))))).trans mk_ker.le

theorem exists_curve (cm : IsCM (R ⧸ 𝔞)) (ann : Ann 𝔞 γ t) (reg : IsRegularLocalRing (R ⧸ 𝔢)) (gI : Gen I h) (gK : Gen K M) (gK' : Gen K' M) [pr : P.IsPrime]
    (aP : 𝔞 ⊔ span {t} ≤ P) (IP : I ≤ P) (KP : K ≤ P) (pm : p ∈ maximalIdeal R) (K'm : K' ≤ maximalIdeal R) (min : X ∈ 𝔞.minimalPrimes) (tX : t ∉ X)
    (cusp : ∀ Q : Ideal R, Q.IsPrime → Q ≤ P ∨ Q ≤ X → t ∉ Q → 𝔞 ≤ Q → G ≤ Q) (sl : ∀ J, G ≤ J → t ∈ J → K ≤ J → p ∈ J → 𝔢 ≤ J) (big : ht 𝔞 + M + 2 ≤ ht 𝔢)
    (link : ∀ J, X ≤ J → t ∈ J → K' ≤ J → K ≤ J) (meet : ∀ J, 𝔞 ⊔ span {t} ≤ J → 𝔰 ≤ J → I ≤ J)
    (low : ∀ Q ≤ P, Q.IsPrime → 𝔞 ⊔ span {t} ≤ Q → I ≤ Q → K ≤ Q → ht 𝔞 + M + h ≤ ht Q)
    (curveCondition : ∀ Q ≤ P, Q.IsPrime → 𝔞 ⊔ span {t} ≤ Q → I ≤ Q → h ≤ (Q.map (Ideal.Quotient.mk 𝔞)).height → ∃ C < Q, C.IsPrime ∧ 𝔞 ⊔ 𝔰 ≤ C) :
    ∃ C ≤ P, C.IsPrime ∧ X ≤ C ∧ K' ≤ C ∧ 𝔰 ≤ C ∧ t ∉ C := by
  have one {x : R} {J} := span_singleton_le_iff_mem J (x := x)
  have low' (Q) (l : Q ≤ P) [Q.IsPrime] (a : 𝔞 ⊔ span {t} ≤ Q) (i : I ≤ Q) : ht 𝔞 + h ≤ ht Q := by
    obtain ⟨A, pr, b, c, d, e⟩ := gK.cut l KP
    have := low A d pr (a.trans b) (i.trans b) c; omega
  have := min.1.1
  have hX : ht X = ht 𝔞 := congrArg ENat.toNat (LocalRingTheory.height_min cm min)
  have Pm := le_maximalIdeal pr.1
  have tP := le_sup_right.trans aP
  replace sl := sl (G ⊔ (span {t} ⊔ K) ⊔ span {p}) (by order) (one.1 (by order)) (by order) (one.1 (by order))
  have GX := cusp X this (.inr le_rfl) tX min.1.2
  have XG := le_of_slice reg GX (((gen_one t).sup gK).sup (gen_one p)) (sup_le ((sup_le tP KP).trans Pm) (one.2 pm)) (by rwa [← sup_assoc]) (by omega)
  have K'X : K' ≤ G ⊔ (span {t} ⊔ K) := by
    obtain ⟨A, _, a, b, -, d⟩ := ((gen_one t).sup gK').cut (le_maximalIdeal this.1) (sup_le (tP.trans Pm) K'm)
    rw [sup_le_iff] at b
    exact b.2.trans (le_of_slice reg (sup_le (GX.trans a) (sup_le b.1 (link A a (one.1 b.1) b.2))) (gen_one p) (one.2 pm) sl (by omega))
  obtain ⟨A, m, l⟩ := exists_minimalPrimes_le aP
  have := m.1.1
  have := ht_ann cm ann m
  obtain ⟨B, pB, a, b, BP, hB⟩ := gI.cut l IP
  replace a := m.1.2.trans a
  obtain ⟨C, lt, pC, aC⟩ := curveCondition B BP pB a b (le_height cm (le_sup_left.trans a) (low' B BP a b))
  obtain ⟨aC, sC⟩ := sup_le_iff.1 aC
  have hC := height_add_one_le_of_lt_of_isPrime lt
  rw [height_eq pB.1, height_eq pC.1] at hC; norm_cast at hC
  have CP := lt.le.trans BP
  have GC := cusp C pC (.inl CP) (fun m => by have a := sup_le aC (one.2 m); have := low' C CP a (meet C a sC); omega) aC
  obtain ⟨D, pD, CD, KD, DP, hD⟩ := gK'.cut CP (K'X.trans (sup_le (GC.trans CP) (sup_le tP KP)))
  have XD := XG.trans (GC.trans CD)
  refine ⟨D, DP, pD, XD, KD, sC.trans CD, fun m => ?_⟩
  have a := sup_le (aC.trans CD) (one.2 m)
  have := low D DP pD a (meet D a (sC.trans CD)) (link D XD m KD); omega

end ArtinAllFields.CyclicPatchedModules.Cv
