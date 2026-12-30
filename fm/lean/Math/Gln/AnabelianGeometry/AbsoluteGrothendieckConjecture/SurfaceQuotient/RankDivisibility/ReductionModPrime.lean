import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.SemilinearStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RankDivisibility.ConcaveSequence

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open Module RingTheory.Sequence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def isSuccessivelyNonZeroDivisor {A : Type} [CommRing A] (xs : List A) : Prop :=
  ∀ (i : ℕ) (h : i < xs.length) (a : A), xs[i] * a ∈ Ideal.ofList (xs.take i) → a ∈ Ideal.ofList (xs.take i)

theorem isRegular_of_isSuccessivelyNonZeroDivisor {A : Type} [CommRing A] [IsLocalRing A] {xs : List A} (h : isSuccessivelyNonZeroDivisor xs)
    (hm : Ideal.ofList xs = IsLocalRing.maximalIdeal A) : IsRegular A xs := by
  have e : ∀ J : Ideal A, (J • ⊤ : Submodule A A) = J := fun J => by rw [Ideal.smul_eq_mul, Ideal.mul_top]
  refine ⟨⟨fun i hi => ?_⟩, ?_⟩
  · rw [e, isSMulRegular_quotient_iff_mem_of_smul_mem]
    exact h i hi
  · rw [e, hm]
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top.symm

theorem El_map_quotient_of_cons {A : Type} [CommRing A] {x : A} {ys : List A} (h : isSuccessivelyNonZeroDivisor (x :: ys)) :
    isSuccessivelyNonZeroDivisor (ys.map (Ideal.Quotient.mk (Ideal.span {x}))) := by
  intro i hi a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hi' : i < ys.length := by simpa using hi
  have h1 := h (i + 1) (by simpa using hi') a
  rw [List.take_succ_cons, Ideal.ofList_cons, List.getElem_cons_succ, sup_comm] at h1
  rw [List.getElem_map, ← List.map_take, ← Ideal.map_ofList, ← map_mul, Ideal.mem_quotient_iff_mem_sup,
    Ideal.mem_quotient_iff_mem_sup]
  exact h1

theorem index_eq_prime_pow_of_chain {G : Type} [Group G] {Z B : Subgroup G} (h : IndexPCharacterChain p Z ⊤ B) : ∃ k : ℕ, B.index = p ^ k := by
  induction h with
  | refl _ => exact ⟨0, by simp⟩
  | step B B' lam _ hs _ hle h ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by rw [← Subgroup.relIndex_mul_index hle, relIndex_eq_prime_of_surjective_zmod_sq lam hs h, hk, pow_succ']⟩

def quotientByPAction (p : ℕ) {G : Type} [Group G] {S : Type} [CommRing S] (θ : G →* (S ≃+* S)) :
    G →* ((S ⧸ Ideal.span {(p : S)}) ≃+* (S ⧸ Ideal.span {(p : S)})) where
  toFun y := Ideal.quotientEquiv _ _ (θ y) (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
  map_one' := RingEquiv.ext fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk _ (θ 1 a) = Ideal.Quotient.mk _ a
    rw [map_one]
    rfl
  map_mul' y z := RingEquiv.ext fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk _ (θ (y * z) a) = Ideal.Quotient.mk _ (θ y (θ z a))
    rw [map_mul]
    rfl

theorem quotientByPAction_mk (p : ℕ) {G : Type} [Group G] {S : Type} [CommRing S] (θ : G →* (S ≃+* S)) (y : G) (a : S) :
    quotientByPAction p θ y (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (θ y a) := rfl

theorem DvP_of_card_quotient_eq_pow_relIndex (hD : Div_Cut p) (G : Type) [Group G] (S : Type) [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] (W Z : Subgroup G) (θ : G →* (S ≃+* S)) (κ : W →* Sˣ) (ys : List S) (hpr : Prime (p : S))
    (hc : Cro W θ κ) (hn : Z.Normal) (hZW : Z ≤ W) (hk : ∃ k : ℕ, Z.index = p ^ k) (hch : IndexPCharacterChain p Z ⊤ W)
    (hel : isSuccessivelyNonZeroDivisor ((p : S) :: ys)) (hm : Ideal.ofList ((p : S) :: ys) = IsLocalRing.maximalIdeal S)
    (hsp : Ideal.span ({(p : S)} ∪ {a : S | ∃ w : W, a = (κ w : S) - 1}) = IsLocalRing.maximalIdeal S)
    (h1 : Nat.card (S ⧸ IsLocalRing.maximalIdeal S) = p)
    (h2 : Nat.card (S ⧸ Ideal.span ({(p : S)} ∪ {a : S | ∃ w : W, (w : G) ∈ Z ∧ a = (κ w : S) - 1})) =
      p ^ Z.relIndex W) : DvP p W θ κ := by
  haveI : (Ideal.span {(p : S)}).IsPrime := (Ideal.span_singleton_prime hpr.ne_zero).2 hpr
  haveI : IsDomain (S ⧸ Ideal.span {(p : S)}) := Ideal.Quotient.isDomain _
  haveI : IsLocalRing (S ⧸ Ideal.span {(p : S)}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let π := Ideal.Quotient.mk (Ideal.span {(p : S)})
  let κ' : W →* (S ⧸ Ideal.span {(p : S)})ˣ := (Units.map π.toMonoidHom).comp κ
  have hκ : ∀ w : W, (κ' w : S ⧸ Ideal.span {(p : S)}) = π (κ w) := fun _ => rfl
  have hmm : (IsLocalRing.maximalIdeal S).map π = IsLocalRing.maximalIdeal (S ⧸ Ideal.span {(p : S)}) :=
    IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective
  have hm' : Ideal.ofList (ys.map π) = IsLocalRing.maximalIdeal (S ⧸ Ideal.span {(p : S)}) := by
    rw [← hmm, ← hm, Ideal.ofList_cons, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_ofList]
  have s1 : π '' {a : S | ∃ w : W, a = (κ w : S) - 1} =
      {a : S ⧸ Ideal.span {(p : S)} | ∃ w : W, a = (κ' w : S ⧸ Ideal.span {(p : S)}) - 1} := by
    ext a
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨_, ⟨w, rfl⟩, rfl⟩
  have s2 : π '' {a : S | ∃ w : W, (w : G) ∈ Z ∧ a = (κ w : S) - 1} =
      {a : S ⧸ Ideal.span {(p : S)} | ∃ w : W, (w : G) ∈ Z ∧ a = (κ' w : S ⧸ Ideal.span {(p : S)}) - 1} := by
    ext a
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  have cd : ∀ J : Ideal S, (p : S) ∈ J → Nat.card ((S ⧸ Ideal.span {(p : S)}) ⧸ J.map π) = Nat.card (S ⧸ J) :=
    fun J hJ => Nat.card_congr (DoubleQuot.quotQuotEquivQuotOfLE
      ((Ideal.span_singleton_le_iff_mem _).2 hJ)).toEquiv
  have hR : DvR W (quotientByPAction p θ) κ' := by
    refine hD G _ W Z (quotientByPAction p θ) κ' (ys.map π) ⟨hc.1, fun w hw => RingEquiv.ext fun a => ?_, fun y w w' h => ?_⟩
      hn hZW hk hch (isRegular_of_isSuccessivelyNonZeroDivisor (El_map_quotient_of_cons hel) hm') hm' ?_ ?_ ?_
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [quotientByPAction_mk, hc.2.1 w hw]
      rfl
    · rw [hκ, hκ, quotientByPAction_mk, hc.2.2 y w w' h]
    · rw [← hmm, ← hsp, Ideal.map_span, Set.image_union, Set.image_singleton, map_natCast, s1]
    · rw [← hmm, cd _ (hsp ▸ Ideal.subset_span (Or.inl rfl)), h1]
    · rw [← h2, ← cd _ (Ideal.subset_span (Or.inl rfl)), Ideal.map_span, Set.image_union, Set.image_singleton,
        map_natCast, s2]
  intro M _ _ _ τ hτ hp ⟨m, hm0⟩
  have ht : Module.IsTorsionBySet S M (Ideal.span {(p : S)}) :=
    (Module.isTorsionBySet_span_singleton_iff _).2 fun x => hp x
  letI := ht.module
  have hs : ∀ (a : S) (x : M), π a • x = a • x := fun _ _ => rfl
  haveI : IsScalarTower S (S ⧸ Ideal.span {(p : S)}) M := ht.isScalarTower
  haveI : Module.Finite (S ⧸ Ideal.span {(p : S)}) M := Module.Finite.of_restrictScalars_finite S _ M
  have hd := hR M τ ⟨fun y a x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact hτ.1 y a x, fun w x => hτ.2 w x⟩
  have hl : LinearIndependent (S ⧸ Ideal.span {(p : S)}) fun _ : Fin 1 => m := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one] at hg
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g 0)
    rw [Subsingleton.elim i 0, ← ha, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hm0 a (by rw [← hs]; exact ha ▸ hg)
  have hpos : 0 < finrank (S ⧸ Ideal.span {(p : S)}) M :=
    lt_of_lt_of_le (by simp) hl.fintype_card_le_finrank
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (Nat.le_of_dvd hpos hd)
  refine ⟨v, fun c hc0 i => ?_⟩
  have h3 := Fintype.linearIndependent_iff.1 hv (fun j => π (c j)) hc0 i
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h3)

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
