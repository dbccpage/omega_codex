import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bundles.Defs

set_option linter.unusedSectionVars false

namespace ArtinSoluble.R.Bundle

variable {R : Type} [CommRing R] {S : Type} [Semiring S] {I I' G : Type} [Group G]
variable {M M' : Type} [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

section Fn
variable {N N' : Subgroup G} {Q Q' : Finset I} {v v' : I → G → M}

@[simp] theorem mem_fn [Module S M] : v ∈ fn S N Q M ↔ IsFn N Q v := Iff.rfl
@[simp] theorem act_apply (g : G) (i h) : act g v i h = v i (g⁻¹ * h) := rfl
@[simp] theorem rep_apply [Module S M] (g : G) : rep S I G M g v = act g v := rfl
@[simp] theorem push_apply (φ : M → M') (i g) : push φ v i g = φ (v i g) := rfl
@[simp] theorem tens_apply (w : I → G → R) (x : M) (i g) : tens w x i g = w i g • x := rfl
theorem cut_of_mem {i} (h : i ∈ Q) (g) : cut Q v i g = v i g := if_pos h
theorem cut_of_notMem {i} (h : i ∉ Q) (g) : cut Q v i g = 0 := if_neg h
@[simp] theorem cut_zero : cut Q (0 : I → G → M) = 0 := by funext i g; simp [cut]
theorem cut_add : cut Q (v + v') = cut Q v + cut Q v' := by
  funext i g; by_cases h : i ∈ Q <;> simp [cut, h]
theorem cut_sub : cut Q (v - v') = cut Q v - cut Q v' := by
  funext i g; by_cases h : i ∈ Q <;> simp [cut, h]
theorem cut_smul [Module S M] (s : S) : cut Q (s • v) = s • cut Q v := by
  funext i g; by_cases h : i ∈ Q <;> simp [cut, h]
theorem cut_tens (w : I → G → R) (x : M) : cut Q (tens w x) = tens (cut Q w) x := by
  funext i g; by_cases h : i ∈ Q <;> simp [cut, h]
theorem cut_act (g : G) : cut Q (act g v) = act g (cut Q v) := rfl
theorem cut_push {φ : M → M'} (h0 : φ 0 = 0) : cut Q (push φ v) = push φ (cut Q v) := by
  funext i g; by_cases h : i ∈ Q <;> simp [cut, h, h0]
theorem cut_cut (hQ : Q ⊆ Q') : cut Q (cut Q' v) = cut Q v := by
  funext i g; by_cases h : i ∈ Q
  · simp [cut, h, hQ h]
  · simp [cut, h]

theorem IsFn.zero : IsFn N Q (0 : I → G → M) := (fn ℤ N Q M).zero_mem
theorem IsFn.add (h : IsFn N Q v) (h' : IsFn N Q v') : IsFn N Q (v + v') := (fn ℤ N Q M).add_mem h h'
theorem IsFn.sub (h : IsFn N Q v) (h' : IsFn N Q v') : IsFn N Q (v - v') := (fn ℤ N Q M).sub_mem h h'
theorem IsFn.smul [Module S M] (h : IsFn N Q v) (s : S) : IsFn N Q (s • v) := (fn S N Q M).smul_mem s h
theorem IsFn.mono (h : IsFn N Q v) (hN : N' ≤ N) (hQ : Q ⊆ Q') : IsFn N' Q' v :=
  ⟨fun i hi => h.supp i fun x => hi (hQ x), fun i g n hn => h.inv i g n (hN hn)⟩
protected theorem IsFn.act (h : IsFn N Q v) (g : G) : IsFn N Q (act g v) :=
  ⟨fun i hi _ => h.supp i hi _, fun i x n hn => by simp [← mul_assoc, h.inv i _ n hn]⟩
protected theorem IsFn.push (h : IsFn N Q v) {φ : M → M'} (h0 : φ 0 = 0) : IsFn N Q (push φ v) :=
  ⟨fun i hi _ => by simp [h.supp i hi, h0], fun i x n hn => by simp [h.inv i _ n hn]⟩
protected theorem IsFn.tens {w : I → G → R} (h : IsFn N Q w) (x : M) : IsFn N Q (tens w x) :=
  h.push (φ := fun r : R => r • x) (zero_smul _ _)
protected theorem IsFn.cut (h : IsFn N Q' v) : IsFn N Q (cut Q v) :=
  ⟨fun _ hi _ => cut_of_notMem hi _, fun i x n hn => by simp [cut, h.inv i _ n hn]⟩
theorem IsFn.cut_eq (h : IsFn N Q v) : cut Q v = v := by
  funext i g; by_cases hi : i ∈ Q <;> simp [cut, hi, h.supp]
theorem IsFn.of_push {φ : M → M'} (h : IsFn N Q (push φ v)) (h0 : φ 0 = 0) (hφ : φ.Injective) :
    IsFn N Q v := ⟨fun i hi g => hφ ((h.supp i hi g).trans h0.symm), fun i g n hn => hφ (h.inv i g n hn)⟩
theorem IsFn.out (h : IsFn N Q v) (i) (g : G) : v i (g : G ⧸ N).out = v i g := by
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N g
  rw [hn, h.inv _ _ _ n.2]
theorem IsFn.act_eq [hN : N.Normal] (h : IsFn N Q v) {n} (hn : n ∈ N) : act n v = v := by
  funext i g
  simpa [mul_assoc] using h.inv i g _ (hN.conj_mem' _ (N.inv_mem hn) g)
theorem IsFn.of_act_eq [hN : N'.Normal] (h : IsFn N Q v) (H : ∀ n ∈ N', act n v = v) : IsFn N' Q v :=
  ⟨h.supp, fun i g n hn => by
    simpa [mul_assoc] using congrFun₂ (H _ (hN.conj_mem _ (N'.inv_mem hn) g)) i g⟩

open Classical in
noncomputable def delta (R : Type) [CommRing R] (a : Q × G ⧸ N) : I → G → R :=
  fun i g => if a.1.1 = i ∧ a.2 = (g : G ⧸ N) then 1 else 0

theorem isFn_delta (a : Q × G ⧸ N) : IsFn N Q (delta R a) :=
  ⟨fun _ hi _ => if_neg (by rintro ⟨rfl, _⟩; exact hi a.1.2), fun i g n hn => by
    unfold delta; rw [QuotientGroup.mk_mul_of_mem g hn]⟩

theorem IsFn.sum_delta [Fintype (G ⧸ N)] (h : IsFn N Q v) :
    ∑ a : Q × G ⧸ N, tens (delta R a) (v a.1 a.2.out) = v := by
  funext i g
  simp only [Finset.sum_apply, tens_apply]
  by_cases hi : i ∈ Q
  · rw [Fintype.sum_eq_single (⟨i, hi⟩, (g : G ⧸ N))]
    · simp [delta, h.out]
    · intro a ha
      rw [delta, if_neg fun h => ha (Prod.ext (Subtype.ext h.1) h.2), zero_smul]
  · simp [(isFn_delta (R := R) _).supp i hi, h.supp i hi]

variable (R) in
theorem IsFn.induction [N.FiniteIndex] {C : (I → G → M) → Prop} (h : IsFn N Q v) (h0 : C 0)
    (ha : ∀ a b, C a → C b → C (a + b)) (ht : ∀ (w : I → G → R) (x : M), IsFn N Q w → C (tens w x)) :
    C v := by
  have := Fintype.ofFinite (G ⧸ N)
  rw [← h.sum_delta (R := R)]
  exact Finset.sum_induction _ C ha h0 fun a _ => ht _ _ (isFn_delta a)

noncomputable def op [Fintype (G ⧸ N)] (k : Q × G ⧸ N → I' → G → R) :
    (I → G → M) →ₗ[R] (I' → G → M) where
  toFun v := ∑ a : Q × G ⧸ N, tens (k a) (v a.1 a.2.out)
  map_add' a b := by funext i g; simp [Finset.sum_add_distrib]
  map_smul' r a := by funext i g; simp [Finset.smul_sum, smul_comm r]

theorem op_apply [Fintype (G ⧸ N)] (k : Q × G ⧸ N → I' → G → R) (v : I → G → M) :
    op k v = ∑ a : Q × G ⧸ N, tens (k a) (v a.1 a.2.out) := rfl

theorem op_push [Fintype (G ⧸ N)] (k : Q × G ⧸ N → I' → G → R) (φ : M →ₗ[R] M') (v : I → G → M) :
    op k (push φ v) = push φ (op k v) := by funext i g; simp [op_apply]

theorem op_tens [Fintype (G ⧸ N)] (k : Q × G ⧸ N → I' → G → R) (w : I → G → R) (x : M) :
    op k (tens w x) = tens (op k w) x := op_push k (LinearMap.toSpanSingleton R M x) w

theorem tens_eq_smul (w : I → G → R) (r : R) : tens w r = r • w := by funext i g; simp [mul_comm]

theorem op_delta [Fintype (G ⧸ N)] (E : (I → G → R) →ₗ[R] (I' → G → R)) {w : I → G → R}
    (h : IsFn N Q w) : op (fun a : Q × G ⧸ N => E (delta R a)) w = E w := by
  conv_rhs => rw [← h.sum_delta (R := R)]
  simp [op_apply, tens_eq_smul]

end Fn

section Lives
variable {u : R} {m m' : ℕ} {T T' : Submonoid R}

theorem Lives.mono (h : Lives u m T M) (hm : m ≤ m') (hT : T' ≤ T) : Lives u m' T' M :=
  ⟨fun x => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [pow_add, mul_smul, h.kill],
    fun t ht => h.bij t (hT ht)⟩

theorem Lives.of_algebra (A : Type) [CommRing A] [Algebra R A] [Module A M] [IsScalarTower R A M]
    (hu : algebraMap R A (u ^ m) = 0) (hT : ∀ t ∈ T, IsUnit (algebraMap R A t)) : Lives u m T M :=
  ⟨fun x => by rw [← algebraMap_smul A, hu, zero_smul], fun t ht => by
    simpa using (hT t ht).smul_bijective (β := M)⟩

noncomputable def Lives.div (h : Lives u m T M) {t} (ht : t ∈ T) : M →ₗ[R] M :=
  (LinearEquiv.ofBijective (LinearMap.lsmul R M t) (h.bij t ht)).symm

@[simp] theorem Lives.smul_div (h : Lives u m T M) {t} (ht : t ∈ T) (x : M) : t • h.div ht x = x :=
  (LinearEquiv.ofBijective (LinearMap.lsmul R M t) (h.bij t ht)).apply_symm_apply x

theorem Lives.map_div (h : Lives u m T M) (h' : Lives u m' T M') {t} (ht : t ∈ T) (φ : M →ₗ[R] M') (x : M) :
    φ (h.div ht x) = h'.div ht (φ x) := (h'.bij t ht).1 (by simp only [← φ.map_smul, Lives.smul_div])

theorem exists_mem_of_local (J : Ideal R) (hu : u ^ m ∈ J)
    (h : ∀ (y : Ideal R) [y.IsPrime], u ∈ y → T ≤ y.primeCompl → ∃ t ∈ y.primeCompl, t ∈ J) :
    ∃ t ∈ T, t ∈ J := by
  by_contra! hc
  obtain ⟨y, hy, hle, hd⟩ := J.exists_le_prime_disjoint T (Set.disjoint_right.2 hc)
  obtain ⟨t, ht, htJ⟩ := h y (hy.mem_of_pow_mem _ (hle hu)) fun t ht => Set.disjoint_right.1 hd ht
  exact ht (hle htJ)

theorem smul_eq_of_dvd {a b c : R} {x : M} (h : c ∣ a - b) (hx : c • x = 0) : a • x = b • x := by
  obtain ⟨d, hd⟩ := h
  rw [← sub_eq_zero, ← sub_smul, hd, mul_comm, mul_smul, hx, smul_zero]

end Lives

variable {u : R} {P : Type} {W W' : Bundle u P G} {N N' : Subgroup G} {Q : Finset P} {v v' : P ⊕ P → G → M}

@[simp] theorem mem_sec [Module S M] [SMulCommClass S R M] : v ∈ W.sec S N Q M ↔ W.Mem N Q v := Iff.rfl

theorem Mem.sub (h : W.Mem N Q v) (h' : W.Mem N Q v') : W.Mem N Q (v - v') := (W.sec R N Q M).sub_mem h h'

theorem Mem.smul [Module S M] [SMulCommClass S R M] (h : W.Mem N Q v) (s : S) : W.Mem N Q (s • v) :=
  (W.sec S N Q M).smul_mem s h

theorem Mem.isFn (h : W.Mem N Q v) : IsFn N (Q.disjSum Q) v := by
  induction h with
  | zero => exact .zero
  | add _ _ ha hb => exact ha.add hb
  | tens _ h _ => exact h.tens _

theorem IsFn.inl (h : IsFn N (Q.disjSum Q) v) : IsFn N Q (v ∘ Sum.inl) :=
  ⟨fun _ hi => h.supp _ (by simpa), fun _ => h.inv _⟩

theorem IsFn.inr (h : IsFn N (Q.disjSum Q) v) : IsFn N Q (v ∘ Sum.inr) :=
  ⟨fun _ hi => h.supp _ (by simpa), fun _ => h.inv _⟩

theorem Mem.mono (h : W.Mem N Q v) (hW : W ≤ W') (hN : N' ≤ N) : W'.Mem N' Q v := by
  induction h with
  | zero => exact .zero
  | add _ _ ha hb => exact ha.add hb
  | tens h1 h2 h3 => exact .tens (hW _ _ h1) (h2.mono hN le_rfl) h3

protected theorem Mem.act (h : W.Mem N Q v) (g : G) : W.Mem N Q (act g v) := by
  induction h with
  | zero => exact .zero
  | add _ _ ha hb => exact ha.add hb
  | tens h1 h2 h3 => exact .tens (W.act_mem _ _ g _ h1) (h2.act g) h3

end ArtinSoluble.R.Bundle
