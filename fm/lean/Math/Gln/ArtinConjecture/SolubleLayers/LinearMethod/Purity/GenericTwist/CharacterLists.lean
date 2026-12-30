import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Defs
namespace ArtinSoluble.L.Purity₂.Gen
variable {k Γ ι : Type} [Field k] [Group Γ] {N M L K : Subgroup Γ} {χ η : Γ → kˣ} {θ : ι → Γ → kˣ}

def hom (h : IsChar L χ) : L →* kˣ := .mk' (χ ·) fun a b => h _ a.2 _ b.2

theorem c1 : CharOf N L (1 : Γ → kˣ) := ⟨by simp [IsChar], fun _ _ => rfl⟩
theorem isChar_mul₂ (h : IsChar L χ) (c : IsChar L η) : IsChar L (χ * η) := fun a p b q => by simp [h a p b q, c a p b q, mul_mul_mul_comm]
theorem charOf_mul (h : CharOf N L χ) (c : CharOf N L η) : CharOf N L (χ * η) := ⟨isChar_mul₂ h.1 c.1, fun g m => by simp [h.2 g m, c.2 g m]⟩
theorem charOf_inv (h : CharOf N L χ) : CharOf N L χ⁻¹ := ⟨fun a p b q => by simp [h.1 a p b q, mul_comm], by simpa using h.2⟩
theorem charOf_mono (h : CharOf N L χ) (a : K ≤ N) (b : M ≤ L) : CharOf K M χ := ⟨fun _ p _ q => h.1 _ (b p) _ (b q), fun _ p => h.2 _ (a p)⟩

theorem rle (h : Reach L M) : M ≤ L := by induction h with | refl => rfl | tail _ a b => exact a.1.trans b

theorem reach (h : Reach K N) (a : N ≤ L) (b : L ≤ K) : Reach L N := by
  rw [← inf_eq_left.2 a]; clear a
  induction h with
  | refl => rw [inf_eq_right.2 b]; exact .refl
  | tail _ h ih => exact ih.tail ⟨inf_le_inf_right _ h.1, le_inf ((Subgroup.commutator_mono inf_le_left inf_le_left).trans h.2)
      ((Subgroup.commutator_le_self _).trans inf_le_right)⟩

theorem rel_ne (N L : Subgroup Γ) [N.FiniteIndex] : N.relIndex L ≠ 0 := (inferInstance : (N.subgroupOf L).FiniteIndex).1

variable [N.FiniteIndex]

theorem card_le (c : ∀ i, CharOf N L (θ i)) (inj : ∀ i j, (∀ g ∈ L, θ i g = θ j g) → i = j) : Finite ι ∧ Nat.card ι ≤ N.relIndex L := by
  have := Fintype.ofFinite (L ⧸ N.subgroupOf L)
  have li : LinearIndependent k fun i (q : L ⧸ N.subgroupOf L) => (θ i q.out : k) := by
    refine .of_comp (LinearMap.funLeft k k QuotientGroup.mk) ((congrArg (fun v : ι → L → k => LinearIndependent k v) ?_).mp ((linearIndependent_monoidHom L k).comp
      (fun i => (Units.coeHom k).comp (hom (c i).1)) fun i j e => inj i j fun g h => Units.ext (DFunLike.congr_fun e (⟨g, h⟩ : L) :)))
    ext i g
    obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf L) g
    simp [hom, e, (c i).1 _ g.2 _ n.1.2, (c i).2 n.1.1 n.2]
  have := @Fintype.ofFinite _ li.finite
  exact ⟨li.finite, by simpa [Subgroup.relIndex, Subgroup.index] using li.fintype_card_le_finrank⟩

theorem reps (c : ∀ i, CharOf N L (θ i)) : ∃ (Q : Type) (_ : Fintype Q) (o : Q → ι), (∀ i j, (∀ g ∈ L, θ (o i) g = θ (o j) g) → i = j) ∧
    ∀ i, ∃ q, ∀ g ∈ L, θ (o q) g = θ i g := by
  let s := Setoid.ker fun i (g : L) => θ i g
  have inj : ∀ i j : Quotient s, (∀ g ∈ L, θ i.out g = θ j.out g) → i = j := fun _ _ h => Quotient.out_equiv_out.1 (funext fun g : L => h g g.2)
  exact ⟨_, @Fintype.ofFinite _ (card_le (fun _ => c _) inj).1, _, inj, fun i => ⟨⟦i⟧, fun g h => congrFun (Quotient.mk_out (s := s) i) ⟨g, h⟩⟩⟩

variable (N) in
theorem finite_above : Finite {M // N ≤ M} := .of_injective (fun M => {q : Γ ⧸ N | q.out ∈ M.1}) fun A B e => by
  ext g
  obtain ⟨n, h⟩ := QuotientGroup.mk_out_eq_mul N g
  simpa [h, mul_mem_cancel_right (A.2 n.2), mul_mem_cancel_right (B.2 n.2)] using Set.ext_iff.1 e g

variable (k N L) in
theorem factors : ∃ (I : Type) (_ : Finite I) (M : I → Subgroup Γ) (η : I → Γ → kˣ), (∀ i, N ≤ M i ∧ Reach L (M i) ∧ CharOf N (M i) (η i)) ∧
    ∀ M' χ, N ≤ M' → Reach L M' → CharOf N M' χ → ∃ i, M i = M' ∧ ∀ g ∈ M', η i g = χ g := by
  have := finite_above N
  choose Q _ o _ h using fun M : {M : {M // N ≤ M} // Reach L M.1} => reps fun η : {η : Γ → kˣ // CharOf N M.1.1 η} => η.2
  exact ⟨Sigma Q, inferInstance, (·.1.1), fun i => o i.1 i.2, fun i => ⟨i.1.1.2, i.1.2, (o _ _).2⟩,
    fun M χ a b c => let ⟨q, e⟩ := h ⟨⟨M, a⟩, b⟩ ⟨χ, c⟩; ⟨⟨_, q⟩, rfl, e⟩⟩

variable [Fintype ι] (l : Lists N L θ)
include l

theorem surj (c : CharOf N L η) : ∃ i, ∀ g ∈ L, θ i g = η g := by
  by_contra n
  have := card_le (N := N) (L := L) (θ := Option.elim' η θ) (Option.forall.2 ⟨c, l.char⟩) (by
    rintro (_ | i) (_ | j) h
    exacts [rfl, (n ⟨j, fun g m => (h g m).symm⟩).elim, (n ⟨i, h⟩).elim, congrArg _ (l.inj i j h)])
  simp [l.card] at this

theorem abel : ⁅L, L⁆ ≤ N := by
  have : (N ⊔ ⁅L, L⁆).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  have h := (card_le (N := N ⊔ ⁅L, L⁆) (fun i => ⟨(l.char i).1, fun g h => by
    have : N ⊔ ⁅L, L⁆ ≤ (hom (l.char i).1).ker.map L.subtype := sup_le (fun g h => ⟨⟨g, l.le h⟩, (l.char i).2 g h, rfl⟩)
      (L.map_subtype_commutator.ge.trans (Subgroup.map_mono (Abelianization.commutator_subset_ker _)))
    obtain ⟨g, m, rfl⟩ := this h; exact m⟩) l.inj).2
  rw [Nat.card_eq_fintype_card, l.card, ← Subgroup.relIndex_mul_relIndex N _ L le_sup_left (sup_le l.le L.commutator_le_self),
    mul_le_iff_le_one_left (Nat.pos_of_ne_zero (rel_ne _ _))] at h
  exact le_sup_right.trans (Subgroup.relIndex_eq_one.1 (h.antisymm (Nat.pos_of_ne_zero (rel_ne _ _))))

theorem between {q : ℕ} (hq : q.Prime) (d : q ∣ N.relIndex L) : ∃ M, N ≤ M ∧ M ≤ L ∧ N.relIndex M = q := by
  have cm : commutator L ≤ N.subgroupOf L := Subgroup.commutator_le.2 fun a _ b _ => abel l (Subgroup.commutator_mem_commutator a.2 b.2)
  have : (N.subgroupOf L).Normal := by apply Subgroup.Normal.of_commutator_le; exact cm
  have := Fact.mk hq
  obtain ⟨g, e⟩ := exists_prime_orderOf_dvd_card' (G := L ⧸ N.subgroupOf L) q d
  refine ⟨((Subgroup.zpowers g).comap (QuotientGroup.mk' _)).map L.subtype,
    fun x h => ⟨⟨x, l.le h⟩, QuotientGroup.le_comap_mk' (N.subgroupOf L) _ h, rfl⟩, Subgroup.map_subtype_le _, ?_⟩
  rw [← Subgroup.relIndex_comap, ← show _ = N.comap L.subtype from QuotientGroup.ker_mk' (N.subgroupOf L), Subgroup.relIndex_ker,
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _), Nat.card_zpowers, e]

theorem split (a : N ≤ M) (b : M ≤ L) : ∃ (Q A : Type) (_ : Fintype Q) (_ : Fintype A) (u : Q → ι) (v : A → ι) (e : Q × A ≃ ι),
    Lists N M (θ ∘ u) ∧ Lists M L (θ ∘ v) ∧ ∀ x, ∀ g ∈ L, θ (e x) g = θ (u x.1) g * θ (v x.2) g := by
  have := Subgroup.finiteIndex_of_le a
  have c := fun i => charOf_mono (l.char i) le_rfl b
  obtain ⟨Q, _, u, inj, sur⟩ := reps c
  let A := {i // CharOf M L (θ i)}
  have := Fintype.ofFinite A
  have inj' := fun (i j : A) h => Subtype.ext (l.inj i j h)
  choose e he using fun x : Q × A => surj l (charOf_mul (l.char (u x.1)) (l.char x.2))
  have s : Function.Surjective e := fun i => by
    obtain ⟨q, h⟩ := sur i
    obtain ⟨j, z⟩ := surj l (charOf_mul (charOf_inv (l.char (u q))) (l.char i))
    exact ⟨⟨q, j, (l.char j).1, fun g m => by simp [z g (b m), h g m]⟩, l.inj _ _ fun g m => by simp [he _ g m, z g m]⟩
  have h1 := (Nat.card_eq_fintype_card (α := Q)).symm.trans_le (card_le (fun _ => c _) inj).2
  have h2 := (Nat.card_eq_fintype_card (α := A)).symm.trans_le (card_le (fun i : A => i.2) inj').2
  have h3 := Fintype.card_le_of_surjective e s
  have h4 := l.card.trans (Subgroup.relIndex_mul_relIndex N M L a b).symm
  rw [Fintype.card_prod, h4] at h3
  obtain ⟨x, y⟩ := (mul_eq_mul_iff_eq_and_eq_of_pos h1 h2 (Fintype.card_pos_iff.2 (sur (surj l c1).choose).nonempty)
    (Nat.pos_of_ne_zero (rel_ne _ _))).1 ((Nat.mul_le_mul h1 h2).antisymm h3)
  exact ⟨Q, A, _, _, u, (·.1), .ofBijective e ((Fintype.bijective_iff_surjective_and_card e).2 ⟨s, by rw [Fintype.card_prod, x, y, h4]⟩),
    ⟨a, fun _ => c _, inj, x⟩, ⟨b, (·.2), inj', y⟩, he⟩

end ArtinSoluble.L.Purity₂.Gen
