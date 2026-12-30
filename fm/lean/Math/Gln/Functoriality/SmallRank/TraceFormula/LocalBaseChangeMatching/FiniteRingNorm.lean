import Mathlib
section
open Finset
noncomputable section
namespace SimpleTraceFormula.Unit
variable {C : Type} [CommRing C]
def CyclicNorm (s : C ≃+* C) (d : ℕ) (x : C) : C := ∏ i ∈ range d, (s ^ i) x
theorem cyclicNorm_mul (s : C ≃+* C) (d : ℕ) (x y : C) : CyclicNorm s d (x * y) = CyclicNorm s d x * CyclicNorm s d y := by
  simp [CyclicNorm, Finset.prod_mul_distrib]
theorem map_cyclicNorm_eq_self (s : C ≃+* C) {d : ℕ} (hs : s ^ d = 1) (x : C) : s (CyclicNorm s d x) = CyclicNorm s d x := by
  unfold CyclicNorm
  rw [map_prod]
  cases d with
  | zero => simp
  | succ d =>
    rw [Finset.prod_range_succ' (fun i => (s ^ i) x), Finset.prod_range_succ (fun i => s ((s ^ i) x))]
    have : s ((s ^ d) x) = (s ^ 0) x := by
      rw [show s ((s ^ d) x) = (s ^ (d + 1)) x by rw [pow_succ']; rfl, hs]; rfl
    rw [this]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_succ']; rfl
theorem prod_one_sub (I : Finset ℕ) (c : ℕ → C) (z : C) : ∃ r, ∏ i ∈ I, (1 - c i * z) = 1 - (∑ i ∈ I, c i) * z + z ^ 2 * r := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a I ha ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r - c a * z * r + c a * (∑ i ∈ I, c i), ?_⟩
    rw [Finset.prod_insert ha, Finset.sum_insert ha, hr]; ring
theorem lift_step (s : C ≃+* C) {d : ℕ} (hs : s ^ d = 1) {c : C} (hc : ∑ i ∈ range d, (s ^ i) c = 1) (a : Cˣ)
    (ha : s a = a) (I : Ideal C) (hI : I ≤ nilradical C) (k : ℕ) (hk : 1 ≤ k) (t : C) (ht : CyclicNorm s d t - a ∈ I ^ k) :
    ∃ t', CyclicNorm s d t' - a ∈ I ^ (k + 1) := by
  set z : C := (↑a⁻¹ : C) * CyclicNorm s d t - 1 with hz
  have hzI : z ∈ I ^ k := by
    have : z = (↑a⁻¹ : C) * (CyclicNorm s d t - a) := by rw [hz, mul_sub, Units.inv_mul]
    rw [this]; exact Ideal.mul_mem_left _ _ ht
  have hai : s (↑a⁻¹ : C) = (↑a⁻¹ : C) := by
    have h1 : s (↑a⁻¹ : C) * (a : C) = 1 := by
      conv_lhs => rw [← ha]
      rw [← map_mul, Units.inv_mul, map_one]
    calc s (↑a⁻¹ : C) = s (↑a⁻¹ : C) * ((a : C) * ↑a⁻¹) := by rw [Units.mul_inv, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  have hsz : ∀ i, (s ^ i) z = z := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ]
      change (s ^ i) (s z) = z
      rw [show s z = z by rw [hz, map_sub, map_mul, hai, map_cyclicNorm_eq_self s hs, map_one], ih]
  refine ⟨t * (1 - c * z), ?_⟩
  obtain ⟨r, hr⟩ := prod_one_sub (range d) (fun i => (s ^ i) c) z
  have hN : CyclicNorm s d (1 - c * z) = 1 - z + z ^ 2 * r := by
    have : CyclicNorm s d (1 - c * z) = ∏ i ∈ range d, (1 - (s ^ i) c * z) :=
      Finset.prod_congr rfl fun i _ => by rw [map_sub, map_mul, hsz, map_one]
    rw [this, hr, hc, one_mul]
  have hNt : CyclicNorm s d t = a * (1 + z) := by
    rw [hz, add_sub_cancel, ← mul_assoc, Units.mul_inv, one_mul]
  rw [cyclicNorm_mul, hN, hNt]
  have hz2 : z ^ 2 ∈ I ^ (k + 1) := by
    rw [pow_two]
    exact Ideal.pow_le_pow_right (by omega : k + 1 ≤ k + k) (by rw [pow_add]; exact Ideal.mul_mem_mul hzI hzI)
  have : (a : C) * (1 + z) * (1 - z + z ^ 2 * r) - a = z ^ 2 * ((a : C) * (r + z * r - 1)) := by ring
  rw [this]; exact Ideal.mul_mem_right _ _ hz2
theorem lift_all [IsNoetherianRing C] (s : C ≃+* C) {d : ℕ} (hs : s ^ d = 1) {c : C} (hc : ∑ i ∈ range d, (s ^ i) c = 1)
    (a : Cˣ) (ha : s a = a) (I : Ideal C) (hI : I ≤ nilradical C) (t : C) (ht : CyclicNorm s d t - a ∈ I) :
    ∃ t', CyclicNorm s d t' = a := by
  have h : ∀ k, ∃ t', CyclicNorm s d t' - a ∈ I ^ (k + 1) := fun k => by
    induction k with
    | zero => exact ⟨t, by simpa using ht⟩
    | succ k ih => obtain ⟨t', h'⟩ := ih; exact lift_step s hs hc a ha I hI _ (by omega) t' h'
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := I) (J := ⊥) (by simpa [nilradical] using hI) (IsNoetherian.noetherian I)
  obtain ⟨t', h'⟩ := h k
  refine ⟨t', sub_eq_zero.1 ?_⟩
  have := Ideal.pow_le_pow_right (I := I) (Nat.le_succ k) h'
  simpa using hk this
end SimpleTraceFormula.Unit
end
end
section
open Finset
noncomputable section
namespace SimpleTraceFormula.Unit
theorem fld_norm {κ : Type} [Field κ] [Finite κ] (s : κ ≃+* κ) {d : ℕ} (hd : d.Prime) (hs : s ^ d = 1) (hne : s ≠ 1)
    (a : κ) (ha : s a = a) : ∃ t, CyclicNorm s d t = a := by
  classical
  let K₀ : Subfield κ := RingHom.eqLocusField s.toRingHom (RingHom.id κ)
  let ŝ : κ ≃ₐ[K₀] κ := AlgEquiv.ofRingEquiv (f := s) (fun x => x.2)
  have hpow : ∀ (i : ℕ) x, (ŝ ^ i) x = (s ^ i) x := fun i x => by
    induction i generalizing x with
    | zero => rfl
    | succ i ih => rw [pow_succ, pow_succ]; exact ih _
  have : Finite K₀ := inferInstance
  have : Fintype K₀ := Fintype.ofFinite _
  have : Fintype κ := Fintype.ofFinite _
  have : FiniteDimensional K₀ κ := inferInstance
  have : IsGalois K₀ κ := inferInstance
  have hord : orderOf ŝ = d := by
    haveI := Fact.mk hd
    refine orderOf_eq_prime (AlgEquiv.ext fun x => ?_) fun h => hne (RingEquiv.ext fun x => ?_)
    · rw [hpow, hs]; rfl
    · exact DFunLike.congr_fun h x
  have htop : ∀ τ : κ ≃ₐ[K₀] κ, τ ∈ Subgroup.zpowers ŝ := fun τ => by
    have hb : IntermediateField.fixedField (Subgroup.zpowers ŝ) = ⊥ := by
      refine eq_bot_iff.2 fun x hx => ?_
      have : s x = x := hx ⟨ŝ, Subgroup.mem_zpowers ŝ⟩
      exact IntermediateField.mem_bot.2 ⟨⟨x, this⟩, rfl⟩
    have := IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers ŝ)
    rw [← this, hb]
    exact fun x => by obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 x.2; rw [← hy]; exact τ.commutes y
  obtain ⟨x, hx⟩ := FiniteField.norm_surjective K₀ (K' := κ) ⟨a, ha⟩
  refine ⟨x, ?_⟩
  have h1 := Algebra.norm_eq_prod_automorphisms K₀ x
  rw [hx] at h1
  have himg : Finset.image (fun i => ŝ ^ i) (range d) = Finset.univ := by
    ext τ
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 (htop τ)
    exact ⟨k % d, Nat.mod_lt _ hd.pos, by rw [← hord, pow_mod_orderOf]; exact hk⟩
  have hinj : Set.InjOn (fun i => ŝ ^ i) (range d : Set ℕ) := fun i hi j hj h => by
    have := pow_injOn_Iio_orderOf (x := ŝ)
    refine this ?_ ?_ h <;> simp_all
  rw [← himg, Finset.prod_image hinj] at h1
  unfold CyclicNorm
  rw [show a = algebraMap K₀ κ ⟨a, ha⟩ from rfl, h1]
  exact Finset.prod_congr rfl fun i _ => (hpow i x).symm
variable {C : Type} [CommRing C]
theorem comap_pow_comp (s : C ≃+* C) (i j : ℕ) (m : Ideal C) :
    (m.comap (s ^ i : C ≃+* C)).comap (s ^ j : C ≃+* C) = m.comap (s ^ (i + j) : C ≃+* C) := by
  ext x; simp only [Ideal.mem_comap]; rw [pow_add]; rfl
theorem res_norm [Finite C] (s : C ≃+* C) {d : ℕ} (hd : d.Prime) (hs : s ^ d = 1) {y : C} (hy : IsUnit (s y - y))
    (m : Ideal C) [hm : m.IsMaximal] (hmap : ∀ x, s x ∈ m ↔ x ∈ m) (a : C) (ha : s a = a) :
    ∃ t, CyclicNorm s d t - a ∈ m := by
  letI : Field (C ⧸ m) := Ideal.Quotient.field m
  have hmap' : m = m.map (s : C →+* C) := le_antisymm (fun x hx => by
      have := Ideal.mem_map_of_mem (s : C →+* C) ((hmap (s.symm x)).1 (by simpa using hx))
      simpa using this) (Ideal.map_le_iff_le_comap.2 fun x hx => (hmap x).2 hx)
  let sb : (C ⧸ m) ≃+* (C ⧸ m) := Ideal.quotientEquiv m m s hmap'
  have hsb : ∀ x, sb (Ideal.Quotient.mk m x) = Ideal.Quotient.mk m (s x) := fun x => rfl
  have hpow : ∀ (i : ℕ) x, (sb ^ i) (Ideal.Quotient.mk m x) = Ideal.Quotient.mk m ((s ^ i) x) := fun i x => by
    induction i generalizing x with
    | zero => rfl
    | succ i ih => rw [pow_succ, pow_succ]; exact (ih (s x))
  have h1 : sb ^ d = 1 := RingEquiv.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hpow, hs]; rfl
  have h2 : sb ≠ 1 := fun h => by
    have h3 : Ideal.Quotient.mk m (s y) = Ideal.Quotient.mk m y := by rw [← hsb, h]; rfl
    have h4 : s y - y ∈ m := Ideal.Quotient.eq.1 h3
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ h4 hy)
  have : Finite (C ⧸ m) := Finite.of_surjective (Ideal.Quotient.mk m) Ideal.Quotient.mk_surjective
  obtain ⟨t, ht⟩ := fld_norm sb hd h1 h2 (Ideal.Quotient.mk m a) (by rw [hsb, ha])
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  refine ⟨t, Ideal.Quotient.eq.1 ?_⟩
  rw [← ht]
  simp only [CyclicNorm, map_prod, hpow]
def IdealComapPow (s : C ≃+* C) (i : ℕ) (m : Ideal C) : Ideal C := m.comap (s ^ i : C ≃+* C)
theorem mem_idealComapPow_iff (s : C ≃+* C) (i : ℕ) (m : Ideal C) (x : C) : x ∈ IdealComapPow s i m ↔ (s ^ i) x ∈ m := Iff.rfl
theorem Rr_Rr_eq_Rr_add (s : C ≃+* C) (i j : ℕ) (m : Ideal C) : IdealComapPow s j (IdealComapPow s i m) = IdealComapPow s (i + j) m := comap_pow_comp s i j m
theorem Rr_zero_eq_self (s : C ≃+* C) (m : Ideal C) : IdealComapPow s 0 m = m := by ext x; rfl
theorem Rr_order_eq_self (s : C ≃+* C) {d : ℕ} (hs : s ^ d = 1) (m : Ideal C) : IdealComapPow s d m = m := by
  ext x; rw [mem_idealComapPow_iff, hs]; rfl
theorem Rr_add_order (s : C ≃+* C) {d : ℕ} (hs : s ^ d = 1) (i : ℕ) (m : Ideal C) : IdealComapPow s (i + d) m = IdealComapPow s i m := by
  rw [← Rr_Rr_eq_Rr_add, Rr_order_eq_self s hs]
theorem Rr_mod_order (s : C ≃+* C) {d : ℕ} (hs : s ^ d = 1) (i : ℕ) (m : Ideal C) : IdealComapPow s (i % d) m = IdealComapPow s i m := by
  conv_rhs => rw [← Nat.mod_add_div i d]
  generalize i / d = k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← add_assoc, Rr_add_order s hs, ih]
theorem Rr_mul_eq_self_of_fixed (s : C ≃+* C) {e : ℕ} {m : Ideal C} (h : IdealComapPow s e m = m) (k : ℕ) : IdealComapPow s (e * k) m = m := by
  induction k with
  | zero => simpa using Rr_zero_eq_self s m
  | succ k ih => rw [Nat.mul_succ, ← Rr_Rr_eq_Rr_add, ih, h]
theorem idealComapPow_inj (s : C ≃+* C) {d : ℕ} (hd : d.Prime) (hs : s ^ d = 1) {m : Ideal C} (hn : IdealComapPow s 1 m ≠ m) {i j : ℕ}
    (hi : i < d) (hj : j < d) (h : IdealComapPow s i m = IdealComapPow s j m) : i = j := by
  have key : ∀ {i j : ℕ}, i < j → j < d → IdealComapPow s i m ≠ IdealComapPow s j m := fun {i j} hij hj h => by
    have h1 : IdealComapPow s (j - i) m = m := by
      have := congrArg (IdealComapPow s (d - i)) h
      rw [Rr_Rr_eq_Rr_add, Rr_Rr_eq_Rr_add, show i + (d - i) = d by omega, Rr_order_eq_self s hs,
        show j + (d - i) = (j - i) + d by omega, Rr_add_order s hs] at this
      exact this.symm
    have hc : Nat.Coprime (j - i) d :=
      (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hd).2 fun hdv => by
        have := Nat.le_of_dvd (by omega) hdv; omega))
    obtain ⟨k, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hd.one_lt
    apply hn
    rw [← hk.2, Rr_mod_order s hs]
    exact Rr_mul_eq_self_of_fixed s h1 k
  rcases lt_trichotomy i j with h' | h' | h'
  · exact (key h' hj h).elim
  · exact h'
  · exact (key h' hi h.symm).elim
theorem fin_norm [Finite C] (s : C ≃+* C) {d : ℕ} (hd : d.Prime) (hs : s ^ d = 1) {y : C} (hy : IsUnit (s y - y))
    {c : C} (hc : ∑ i ∈ range d, (s ^ i) c = 1) (a : Cˣ) (ha : s a = a) : ∃ t, CyclicNorm s d t = a := by
  classical
  have hmax : ∀ (i : ℕ) (m : Ideal C), m.IsMaximal → (IdealComapPow s i m).IsMaximal := fun i m hm =>
    Ideal.comap_isMaximal_of_equiv _
  let M := {m : Ideal C // m.IsMaximal}
  have : Finite (Ideal C) := Finite.of_injective (fun I : Ideal C => (I : Set C)) SetLike.coe_injective
  have : Finite M := inferInstance
  have : Fintype M := Fintype.ofFinite _
  let f : M → ℕ := fun m => (Fintype.equivFin M m : ℕ)
  have finj : Function.Injective f := fun a b h => (Fintype.equivFin M).injective (Fin.ext h)
  let RM : ℕ → M → M := fun i m => ⟨IdealComapPow s i m.1, hmax i _ m.2⟩
  let isRep : M → Prop := fun m => ∀ i, f m ≤ f (RM i m)
  let Fx : M → Prop := fun m => IdealComapPow s 1 m.1 = m.1
  have hsa : ∀ i, (s ^ i) (a : C) = a := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ]; change (s ^ i) (s a) = a; rw [ha, ih]
  have hf : ∀ m : M, Fx m → ∃ t, CyclicNorm s d t - a ∈ m.1 := fun m h => by
    have : m.1.IsMaximal := m.2
    have h' : IdealComapPow s 1 m.1 = m.1 := h
    exact res_norm s hd hs hy m.1 (fun x => by
      have := SetLike.ext_iff.1 h' x
      rw [mem_idealComapPow_iff, pow_one] at this; exact this) a ha
  let τ : M → C := fun m => if h : Fx m then (hf m h).choose else if isRep m then a else 1
  have hco : Pairwise (Function.onFun IsCoprime fun m : M => m.1) := fun a b hab => by
    have := a.2
    have := b.2
    exact Ideal.isCoprime_iff_sup_eq.2 (Ideal.IsMaximal.coprime_of_ne a.2 b.2 fun h => hab (Subtype.ext h))
  obtain ⟨t, ht⟩ := Ideal.exists_forall_sub_mem_ideal hco τ
  have hfac : ∀ (m : M) i, Ideal.Quotient.mk m.1 ((s ^ i) t) = Ideal.Quotient.mk m.1 ((s ^ i) (τ (RM i m))) :=
    fun m i => Ideal.Quotient.eq.2 (by rw [← map_sub]; exact ht (RM i m))
  have hN : ∀ m : M, CyclicNorm s d t - a ∈ m.1 := fun m => by
    refine Ideal.Quotient.eq.1 ?_
    have e1 : Ideal.Quotient.mk m.1 (CyclicNorm s d t) = ∏ i ∈ range d, Ideal.Quotient.mk m.1 ((s ^ i) (τ (RM i m))) := by
      simp only [CyclicNorm, map_prod]
      exact Finset.prod_congr rfl fun i _ => hfac m i
    rw [e1]
    by_cases hx : Fx m
    · have hRi : ∀ i, RM i m = m := fun i => by
        induction i with
        | zero => exact Subtype.ext (Rr_zero_eq_self s _)
        | succ i ih =>
          refine Subtype.ext ?_
          change IdealComapPow s (i + 1) m.1 = m.1
          have := Rr_Rr_eq_Rr_add s i 1 m.1
          rw [← this]
          have h2 : IdealComapPow s i m.1 = m.1 := congrArg Subtype.val ih
          rw [h2]; exact hx
      have h3 := (hf m hx).choose_spec
      have h4 : τ m = (hf m hx).choose := dif_pos hx
      rw [← Ideal.Quotient.eq.2 h3, ← h4]
      simp only [hRi, CyclicNorm, map_prod, h4]
    have hn : IdealComapPow s 1 m.1 ≠ m.1 := hx
    have hnf : ∀ i, ¬ Fx (RM i m) := fun i hi => hn (by
      have h1 : IdealComapPow s 1 (IdealComapPow s i m.1) = IdealComapPow s i m.1 := hi
      have h2 := congrArg (IdealComapPow s (d * (i + 1) - i)) h1
      have hle : i ≤ d * (i + 1) := le_trans (by omega) (Nat.le_mul_of_pos_left _ hd.pos)
      rw [Rr_Rr_eq_Rr_add, Rr_Rr_eq_Rr_add, Rr_Rr_eq_Rr_add, show i + (d * (i + 1) - i) = d * (i + 1) by omega,
        show i + (1 + (d * (i + 1) - i)) = 1 + d * (i + 1) by omega] at h2
      have hz : ∀ k, IdealComapPow s (d * k) m.1 = m.1 := Rr_mul_eq_self_of_fixed s (Rr_order_eq_self s hs m.1)
      rw [hz, add_comm 1, ← Rr_Rr_eq_Rr_add, hz] at h2
      exact h2)
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image (range d) (fun i => f (RM i m)) ⟨0, by simpa using hd.pos⟩
    have hrep : isRep (RM i₀ m) := fun k => by
      have e : RM k (RM i₀ m) = RM ((i₀ + k) % d) m := Subtype.ext (by
        change IdealComapPow s k (IdealComapPow s i₀ m.1) = IdealComapPow s _ m.1
        rw [Rr_Rr_eq_Rr_add, Rr_mod_order s hs])
      rw [e]
      exact hmin _ (by simpa using Nat.mod_lt _ hd.pos)
    have huniq : ∀ i ∈ range d, isRep (RM i m) → i = i₀ := fun i hi h => by
      have hi' : i < d := by simpa using hi
      have hi₀' : i₀ < d := by simpa using hi₀
      have e1 : RM (i₀ + d - i) (RM i m) = RM i₀ m := Subtype.ext (by
        change IdealComapPow s _ (IdealComapPow s i m.1) = IdealComapPow s i₀ m.1
        rw [Rr_Rr_eq_Rr_add, show i + (i₀ + d - i) = i₀ + d by omega, Rr_add_order s hs])
      have e2 : RM (i + d - i₀) (RM i₀ m) = RM i m := Subtype.ext (by
        change IdealComapPow s _ (IdealComapPow s i₀ m.1) = IdealComapPow s i m.1
        rw [Rr_Rr_eq_Rr_add, show i₀ + (i + d - i₀) = i + d by omega, Rr_add_order s hs])
      have h1 := h (i₀ + d - i)
      have h2 := hrep (i + d - i₀)
      rw [e1] at h1
      rw [e2] at h2
      exact idealComapPow_inj s hd hs hn hi' hi₀' (congrArg Subtype.val (finj (le_antisymm h1 h2)))
    rw [Finset.prod_eq_single i₀ (fun i hi hne => ?_) (fun h => (h hi₀).elim)]
    · have : τ (RM i₀ m) = a := by simp only [τ, dif_neg (hnf i₀), if_pos hrep]
      rw [this, hsa]
    · have : τ (RM i m) = 1 := by
        simp only [τ, dif_neg (hnf i)]
        exact if_neg fun h => hne (huniq i hi h)
      rw [this, map_one, map_one]
  refine lift_all s hs hc a ha (nilradical C) le_rfl t ?_
  rw [nilradical, ← IsArtinianRing.jacobson_eq_radical, Ideal.jacobson, Ideal.mem_sInf]
  exact fun {I} hI => hN ⟨I, hI.2⟩
end SimpleTraceFormula.Unit
end
end
section
open Finset Polynomial
noncomputable section
namespace SimpleTraceFormula.Unit
variable {A : Type} [CommRing A]
theorem map_pow_eq (s : A ≃+* A) (q : A[X]) (i : ℕ) :
    Polynomial.mapEquiv (s ^ i) q = (Polynomial.mapEquiv s ^ i) q := by
  induction i generalizing q with
  | zero => ext; simp
  | succ i ih =>
    rw [pow_succ, pow_succ]
    change _ = (Polynomial.mapEquiv s ^ i) (Polynomial.mapEquiv s q)
    rw [← ih]
    ext k
    simp only [Polynomial.mapEquiv_apply, Polynomial.coeff_map]
    rfl
theorem poly_norm [Finite A] (s : A ≃+* A) {d : ℕ} (hd : d.Prime) (hs : s ^ d = 1) {y : A} (hy : IsUnit (s y - y))
    {c : A} (hc : ∑ i ∈ range d, (s ^ i) c = 1) (P : A[X]) (hP : P.Monic) (hfix : Polynomial.mapEquiv s P = P)
    (hu : IsUnit (P.coeff 0)) :
    ∃ p : A[X], P ∣ (∏ i ∈ range d, Polynomial.mapEquiv (s ^ i) p) - X := by
  classical
  have : Module.Finite A (AdjoinRoot P) := (AdjoinRoot.powerBasis' hP).finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite A
  have hI : Ideal.span {P} = (Ideal.span {P}).map (Polynomial.mapEquiv s : A[X] →+* A[X]) := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun q => Ideal.span {q}) hfix.symm
  let sC : AdjoinRoot P ≃+* AdjoinRoot P := Ideal.quotientEquiv _ _ (Polynomial.mapEquiv s) hI
  have h1 : ∀ q, sC (AdjoinRoot.mk P q) = AdjoinRoot.mk P (Polynomial.mapEquiv s q) := fun q => rfl
  have h2 : ∀ i q, (sC ^ i) (AdjoinRoot.mk P q) = AdjoinRoot.mk P (Polynomial.mapEquiv (s ^ i) q) := fun i q => by
    rw [map_pow_eq]
    induction i generalizing q with
    | zero => rfl
    | succ i ih => rw [pow_succ, pow_succ]; exact ih (Polynomial.mapEquiv s q)
  have h3 : sC ^ d = 1 := RingEquiv.ext fun x => by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
    have e0 : Polynomial.mapEquiv (1 : A ≃+* A) q = q := by ext k; simp
    rw [h2, hs, e0]; rfl
  have hroot : IsUnit (AdjoinRoot.root P) := by
    have e : AdjoinRoot.root P * AdjoinRoot.mk P P.divX + AdjoinRoot.of P (P.coeff 0) = 0 := by
      rw [AdjoinRoot.root, ← map_mul, AdjoinRoot.of, RingHom.comp_apply, ← map_add, Polynomial.X_mul_divX_add]
      exact AdjoinRoot.mk_self
    have e2 : IsUnit (AdjoinRoot.of P (P.coeff 0)) := hu.map _
    have e3 : AdjoinRoot.root P * (- AdjoinRoot.mk P P.divX) = AdjoinRoot.of P (P.coeff 0) := by
      linear_combination -e
    exact isUnit_of_mul_isUnit_left (e3 ▸ e2)
  obtain ⟨a, ha⟩ := hroot
  have hy' : IsUnit (sC (AdjoinRoot.of P y) - AdjoinRoot.of P y) := by
    have : sC (AdjoinRoot.of P y) - AdjoinRoot.of P y = AdjoinRoot.of P (s y - y) := by
      rw [map_sub, AdjoinRoot.of, RingHom.comp_apply, h1, RingHom.comp_apply]
      simp
    rw [this]; exact hy.map _
  have hc' : ∑ i ∈ range d, (sC ^ i) (AdjoinRoot.of P c) = 1 := by
    have : ∀ i, (sC ^ i) (AdjoinRoot.of P c) = AdjoinRoot.of P ((s ^ i) c) := fun i => by
      rw [AdjoinRoot.of, RingHom.comp_apply, h2, RingHom.comp_apply]
      simp
    simp only [this]
    rw [← map_sum, hc, map_one]
  have haf : sC a = a := by
    rw [ha, AdjoinRoot.root, h1]; simp
  obtain ⟨t, ht⟩ := fin_norm sC hd h3 hy' hc' a haf
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective t
  refine ⟨p, ?_⟩
  have e : AdjoinRoot.mk P (∏ i ∈ range d, Polynomial.mapEquiv (s ^ i) p) = AdjoinRoot.mk P X := by
    rw [map_prod]
    simp only [← h2]
    exact ht.trans ha
  exact AdjoinRoot.mk_eq_mk.1 e
end SimpleTraceFormula.Unit
end
end
section
open Finset Polynomial Matrix
noncomputable section
namespace SimpleTraceFormula.Unit
variable {O : Type} [CommRing O] {n : ℕ}
theorem aeval_map_mat {B : Type} [CommRing B] (f : O →+* B) (M : Matrix (Fin n) (Fin n) O) (q : O[X]) :
    (aeval M q).map f = aeval (M.map f) (q.map f) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, map_add, ← hp, ← hq]
    exact Matrix.map_add f (map_add f) _ _
  | monomial k a =>
    rw [aeval_monomial, Polynomial.map_monomial, aeval_monomial]
    have e : (M ^ k).map f = (M.map f) ^ k := (RingHom.mapMatrix f).map_pow M k
    rw [← e]
    ext i j
    simp [Matrix.map_apply, Matrix.algebraMap_matrix_apply, Matrix.mul_apply]
theorem mat_norm (s : O ≃+* O) {d : ℕ} (hd : d.Prime) (hs : s ^ d = 1) {y : O} (hy : IsUnit (s y - y))
    {c : O} (hc : ∑ i ∈ range d, (s ^ i) c = 1) (I : Ideal O) (hI : ∀ x, x ∈ I ↔ s x ∈ I) [Finite (O ⧸ I)]
    (M : Matrix (Fin n) (Fin n) O) (hM : M.map s = M) (hu : IsUnit M.det) :
    ∃ p : O[X], ∀ a b, (aeval M (∏ i ∈ range d, Polynomial.mapEquiv (s ^ i) p) - M) a b ∈ I := by
  classical
  let φ := Ideal.Quotient.mk I
  have hII : I = I.map (s : O →+* O) := le_antisymm (fun x hx => by
      have := Ideal.mem_map_of_mem (s : O →+* O) ((hI (s.symm x)).2 (by simpa using hx))
      simpa using this) (Ideal.map_le_iff_le_comap.2 fun x hx => (hI x).1 hx)
  let sA : (O ⧸ I) ≃+* (O ⧸ I) := Ideal.quotientEquiv I I s hII
  have h1 : ∀ x, sA (φ x) = φ (s x) := fun x => rfl
  have h2 : ∀ i x, (sA ^ i) (φ x) = φ ((s ^ i) x) := fun i x => by
    induction i generalizing x with
    | zero => rfl
    | succ i ih => rw [pow_succ, pow_succ]; exact ih (s x)
  have h3 : sA ^ d = 1 := RingEquiv.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have := h2 d x
    rw [hs] at this
    exact this
  have hP0 : M.charpoly.map (s : O →+* O) = M.charpoly := by
    rw [← Matrix.charpoly_map]; exact congrArg Matrix.charpoly hM
  have hmap : ∀ (i : ℕ) (q : O[X]), Polynomial.mapEquiv (sA ^ i) (q.map φ) = (Polynomial.mapEquiv (s ^ i) q).map φ :=
    fun i q => by ext k; simp [h2]
  have hfix : Polynomial.mapEquiv sA (M.charpoly.map φ) = M.charpoly.map φ := by
    have := hmap 1 M.charpoly
    simp only [pow_one] at this
    rw [this]
    congr 1
  have hu' : IsUnit ((M.charpoly.map φ).coeff 0) := by
    rw [coeff_map]
    refine IsUnit.map _ ?_
    have := Matrix.det_eq_sign_charpoly_coeff M
    rw [this] at hu
    exact isUnit_of_mul_isUnit_right hu
  obtain ⟨pb, b, hb⟩ := poly_norm sA hd h3 (y := φ y) (by
      rw [h1, ← map_sub]; exact hy.map _) (c := φ c) (by
      simp only [h2]; rw [← map_sum, hc, map_one]) (M.charpoly.map φ) ((Matrix.charpoly_monic M).map φ) hfix hu'
  obtain ⟨p, rfl⟩ := Polynomial.map_surjective φ Ideal.Quotient.mk_surjective pb
  obtain ⟨b, rfl⟩ := Polynomial.map_surjective φ Ideal.Quotient.mk_surjective b
  refine ⟨p, fun r t => ?_⟩
  set Q := ∏ i ∈ range d, Polynomial.mapEquiv (s ^ i) p with hQ
  have hZ : (Q - X - M.charpoly * b).map φ = 0 := by
    have e : (∏ i ∈ range d, Polynomial.mapEquiv (sA ^ i) (p.map φ)) = Q.map φ := by
      rw [hQ, Polynomial.map_prod]; exact Finset.prod_congr rfl fun i _ => hmap i p
    rw [e] at hb
    rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, hb, sub_self]
  have hZc : ∀ k, (Q - X - M.charpoly * b).coeff k ∈ I := fun k => by
    have := congrArg (fun q => q.coeff k) hZ
    simp only [coeff_map, coeff_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  have e2 : aeval M Q - M = aeval M (Q - X - M.charpoly * b) := by
    simp [Matrix.aeval_self_charpoly]
  rw [e2, aeval_eq_sum_range, Matrix.sum_apply]
  refine Ideal.sum_mem _ fun k _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (hZc k)
end SimpleTraceFormula.Unit
end
end
section
open Finset Polynomial
noncomputable section
namespace SimpleTraceFormula.Unit
variable {O : Type} [CommRing O] (s : O ≃+* O) {d : ℕ}
theorem pow_apply_eq_self_of_fixed₂ {x : O} (h : s x = x) (i : ℕ) : (s ^ i) x = x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ]; change (s ^ i) (s x) = x; rw [h, ih]
theorem pow_mod' (hs : s ^ d = 1) (i : ℕ) (x : O) : (s ^ (i % d)) x = (s ^ i) x := by
  conv_rhs => rw [← Nat.mod_add_div i d, pow_add, pow_mul, hs, one_pow, mul_one]
theorem tr_fix (hs : s ^ d = 1) (x : O) : s (∑ i ∈ range d, (s ^ i) x) = ∑ i ∈ range d, (s ^ i) x := by
  rw [map_sum]
  cases d with
  | zero => simp
  | succ d =>
    rw [Finset.sum_range_succ' (fun i => (s ^ i) x), Finset.sum_range_succ (fun i => s ((s ^ i) x))]
    have : s ((s ^ d) x) = (s ^ 0) x := by
      rw [show s ((s ^ d) x) = (s ^ (d + 1)) x by rw [pow_succ']; rfl, hs]; rfl
    rw [this]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']; rfl
variable [IsLocalRing O]
theorem diff_unit (hd : d.Prime) (hs : s ^ d = 1) {y : O} (hy : IsUnit (s y - y)) {k : ℕ} (hk : 0 < k) (hkd : k < d) :
    IsUnit ((s ^ k) y - y) := by
  by_contra h
  have hm : ∀ j x, x ∈ IsLocalRing.maximalIdeal O → (s ^ j) x ∈ IsLocalRing.maximalIdeal O := fun j x hx =>
    (IsLocalRing.mem_maximalIdeal _).2 fun h' => (IsLocalRing.mem_maximalIdeal _).1 hx ((isUnit_map_iff (s ^ j) x).1 h')
  have h1 : (s ^ k) y - y ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).2 h
  have h2 : ∀ l, (s ^ (k * l)) y - y ∈ IsLocalRing.maximalIdeal O := fun l => by
    induction l with
    | zero => simp
    | succ l ih =>
      have e : (s ^ (k * (l + 1))) y - y = (s ^ (k * l)) ((s ^ k) y - y) + ((s ^ (k * l)) y - y) := by
        rw [Nat.mul_succ, pow_add, map_sub]; change (s ^ (k * l)) ((s ^ k) y) - y = _; ring
      rw [e]; exact Ideal.add_mem _ (hm _ _ h1) ih
  have hc : Nat.Coprime k d := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hd).2 fun hdv => by
    have := Nat.le_of_dvd hk hdv; omega))
  obtain ⟨k', hk'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hd.one_lt
  have h3 := h2 k'
  rw [← pow_mod' s hs, hk'.2, pow_one] at h3
  exact (IsLocalRing.mem_maximalIdeal _).1 h3 hy
theorem gal (hd : d.Prime) (hs : s ^ d = 1) {y : O} (hy : IsUnit (s y - y)) :
    ∃ (N : ℕ) (a : ℕ → O), ∀ k < d, ∑ i ∈ range N, a i * (s ^ k) (y ^ i) = if k = 0 then 1 else 0 := by
  have hu : IsUnit (∏ k ∈ Ico 1 d, (y - (s ^ k) y)) := IsUnit.prod_iff.2 fun k hk => by
    have := diff_unit s hd hs hy (k := k) (by simp at hk; omega) (by simp at hk; omega)
    rw [show y - (s ^ k) y = -((s ^ k) y - y) by ring]
    exact this.neg
  obtain ⟨u, hu⟩ := hu
  let f : O[X] := C (↑u⁻¹ : O) * ∏ k ∈ Ico 1 d, (X - C ((s ^ k) y))
  refine ⟨f.natDegree + 1, f.coeff, fun k hk => ?_⟩
  have e : ∑ i ∈ range (f.natDegree + 1), f.coeff i * (s ^ k) (y ^ i) = f.eval ((s ^ k) y) := by
    rw [Polynomial.eval_eq_sum_range]; simp
  rw [e]
  simp only [f, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  split_ifs with h0
  · subst h0
    change (↑u⁻¹ : O) * ∏ k ∈ Ico 1 d, (y - (s ^ k) y) = 1
    rw [← hu, Units.inv_mul]
  · rw [Finset.prod_eq_zero (i := k) (by simp; omega) (by simp), mul_zero]
theorem tr_one (hd : d.Prime) (hs : s ^ d = 1) {y : O} (hy : IsUnit (s y - y)) :
    ∃ c : O, ∑ i ∈ range d, (s ^ i) c = 1 := by
  obtain ⟨N, a, ha⟩ := gal s hd hs hy
  let T : ℕ → O := fun i => ∑ k ∈ range d, (s ^ k) (y ^ i)
  have h1 : ∑ i ∈ range N, a i * T i = 1 := by
    simp only [T, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun k hk => ha k (by simpa using hk))]
    simp [hd.pos]
  have h2 : ∃ i, IsUnit (T i) := by
    by_contra h
    simp only [not_exists] at h
    have : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [← h1]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2 (h i))
    exact (IsLocalRing.mem_maximalIdeal _).1 this isUnit_one
  obtain ⟨i, v, hv⟩ := h2
  have hfix : s v = v := by rw [hv]; exact tr_fix s hs _
  have hfixi : s (↑v⁻¹ : O) = ↑v⁻¹ := by
    have h3 : s (↑v⁻¹ : O) * (v : O) = 1 := by
      conv_lhs => rw [← hfix]
      rw [← map_mul, Units.inv_mul, map_one]
    calc s (↑v⁻¹ : O) = s (↑v⁻¹ : O) * ((v : O) * ↑v⁻¹) := by rw [Units.mul_inv, mul_one]
      _ = _ := by rw [← mul_assoc, h3, one_mul]
  refine ⟨y ^ i * ↑v⁻¹, ?_⟩
  simp only [map_mul, pow_apply_eq_self_of_fixed₂ s hfixi]
  rw [← Finset.sum_mul]
  change T i * _ = 1
  rw [← hv, Units.mul_inv]
end SimpleTraceFormula.Unit
end
end
section
open Matrix
noncomputable section
namespace SimpleTraceFormula.Unit
theorem lat_basis {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] {n : ℕ} (N : Submodule O (Fin n → O))
    {c : O} (hc : c ≠ 0) (h : ∀ z : Fin n → O, c • z ∈ N) :
    ∃ B : Matrix (Fin n) (Fin n) O, B.det ≠ 0 ∧ (∀ z, B *ᵥ z ∈ N) ∧ ∀ v ∈ N, ∃ z, v = B *ᵥ z := by
  classical
  obtain ⟨r, β⟩ := Submodule.basisOfPid (Pi.basisFun O (Fin n)) N
  have h1 : r ≤ n := by
    have hv : LinearIndependent O (fun i => (β i : Fin n → O)) :=
      β.linearIndependent.map' N.subtype (Submodule.ker_subtype N)
    simpa using linearIndependent_le_basis (Pi.basisFun O (Fin n)) _ hv
  have h2 : n ≤ r := by
    have hv : LinearIndependent O (fun i : Fin n => (⟨c • Pi.single i 1, h _⟩ : N)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have e := congrFun (congrArg Subtype.val hg) i
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Submodule.coe_zero, Pi.zero_apply] at e
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)] at e
      exact (mul_eq_zero.1 e).resolve_right hc
    simpa using linearIndependent_le_basis β _ hv
  obtain rfl : r = n := le_antisymm h1 h2
  let B : Matrix (Fin r) (Fin r) O := of fun i j => (β j : Fin r → O) i
  have hcomb : ∀ z : Fin r → O, B *ᵥ z = ((∑ j, z j • β j : N) : Fin r → O) := fun z => by
    ext i
    simp [B, Matrix.mulVec, dotProduct, mul_comm]
  have hmem : ∀ v ∈ N, ∃ z, v = B *ᵥ z := fun v hv => by
    refine ⟨β.repr ⟨v, hv⟩, ?_⟩
    rw [hcomb]
    have := β.sum_repr ⟨v, hv⟩
    rw [this]
  refine ⟨B, ?_, fun z => ?_, hmem⟩
  · choose Z hZ using fun j => hmem _ (h (Pi.single j 1))
    have e : B * (of fun i j => Z j i) = c • (1 : Matrix (Fin r) (Fin r) O) := by
      ext i j
      have := congrFun (hZ j) i
      rw [Matrix.mul_apply]
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.single_apply, smul_eq_mul] at this
      simp only [of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [← this]
    intro h0
    have e2 := congrArg Matrix.det e
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at e2
    exact pow_ne_zero _ hc e2.symm
  · rw [hcomb]; exact Subtype.property _
end SimpleTraceFormula.Unit
end
end
