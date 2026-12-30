import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.GroupRingLinkage.FlatOverGroupRing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.AugmentedRing
open IsLocalRing Ideal ArtinAllFields ArtinAllFields.CyclicPatchedModules

theorem geom_sub_pow {A : Type} [CommRing A] {J : Ideal A} {p e : ℕ} {s : A} (hp : p.Prime) (hJ : (p : A) ∈ J) :
    (∑ i ∈ Finset.range (p ^ (e + 1)), (1 + s) ^ i) - s ^ (p ^ (e + 1) - 1) ∈ J := by
  haveI := Fact.mk hp
  let P : Polynomial ℤ := (∑ i ∈ Finset.range (p ^ (e + 1)), (1 + Polynomial.X) ^ i) - Polynomial.X ^ (p ^ (e + 1) - 1)
  have h0 : P.map (Int.castRingHom (ZMod p)) = 0 := by
    simp only [P, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_X, sub_eq_zero]
    refine mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod p)) ?_
    rw [← pow_succ' (Polynomial.X : Polynomial (ZMod p)), Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)]
    have := geom_sum_mul (1 + Polynomial.X : Polynomial (ZMod p)) (p ^ (e + 1))
    rw [add_pow_char_pow, one_pow, add_sub_cancel_left, add_sub_cancel_left] at this
    rw [mul_comm, this]
  have hd : Polynomial.C (p : ℤ) ∣ P := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ?_
    simpa [Polynomial.coeff_map] using congrArg (fun Q => Polynomial.coeff Q i) h0
  obtain ⟨Q, hQ⟩ := hd
  have : (∑ i ∈ Finset.range (p ^ (e + 1)), (1 + s) ^ i) - s ^ (p ^ (e + 1) - 1) = (p : A) * Polynomial.aeval s Q := by
    simpa [P] using congrArg (Polynomial.aeval s) hQ
  rw [this]
  exact J.mul_mem_right _ hJ

variable {A ι : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable {p q : ℕ} {u dL : ι → A} {σ a : ι} {𝔯 𝔞 : Ideal A} {L L' γ : A}

theorem one_lt_q (hr : IsRoot p q (u σ)) : 1 < q := by
  obtain ⟨e, rfl⟩ := hr.pow
  exact Nat.one_lt_pow (Nat.succ_ne_zero e) hr.prime.one_lt

theorem geom_mem (hr : IsRoot p q (u σ)) {J : Ideal A} (hJ : (p : A) ∈ J) :
    (∑ i ∈ Finset.range q, (1 + u σ) ^ i) - u σ ^ (q - 1) ∈ J ∧ u σ ^ q ∈ J := by
  obtain ⟨e, he⟩ := hr.pow
  have hg : (∑ i ∈ Finset.range q, (1 + u σ) ^ i) - u σ ^ (q - 1) ∈ J := he ▸ geom_sub_pow hr.prime hJ
  refine ⟨hg, ?_⟩
  have := geom_sum_mul (1 + u σ) q
  rw [hr.order, sub_self, add_sub_cancel_left] at this
  rw [show u σ ^ q = -(((∑ i ∈ Finset.range q, (1 + u σ) ^ i) - u σ ^ (q - 1)) * u σ) by
    rw [sub_mul, this, zero_sub, neg_neg, ← pow_succ, Nat.sub_add_cancel (one_lt_q hr).le]]
  exact neg_mem (J.mul_mem_right _ hg)

theorem chain {J : Ideal A} {s : A} {m : ℕ} (h : Ann J s (s ^ m)) :
    ∀ j ≤ m + 1, ∀ z, s ^ j * z ∈ J → z ∈ J ⊔ span {s ^ (m + 1 - j)} := by
  intro j
  induction j with
  | zero => exact fun _ z hz => mem_sup_left (by simpa using hz)
  | succ j ih =>
    intro hj z hz
    obtain ⟨v, hv⟩ := mem_sup.1 (ih (by omega) (s * z) (by rwa [← mul_assoc, ← pow_succ]))
    have hpow : s ^ (m + 1 - j) = s * s ^ (m + 1 - (j + 1)) := by rw [← pow_succ']; congr 1; omega
    obtain ⟨w, hw⟩ := mem_sup.1 ((h (z - v * s ^ (m + 1 - (j + 1)))).1 (by
      rw [show s * (z - v * s ^ (m + 1 - (j + 1))) = s * z - v * (s * s ^ (m + 1 - (j + 1))) by ring, ← hpow]
      exact hv))
    have hd : s ^ m = s ^ j * s ^ (m + 1 - (j + 1)) := by rw [← pow_add]; congr 1; omega
    exact mem_sup.2 ⟨v + w * s ^ j, by rw [hd] at hw; convert hw using 1; ring⟩

variable (h : IsStep p q u σ 𝔯 𝔞 L L' dL) (hr : IsRoot p q (u σ)) (d : IsSimple p σ 𝔯 L L' dL)

include d in
theorem Q_le : 𝔯 ⊔ span {(p : A), L} ≤ maximalIdeal A :=
  le_maximalIdeal fun e => d.ne (e ▸ Submodule.mem_top)

theorem sup_span_pair_eq_sup_span_singleton : 𝔯 ⊔ span {(p : A), L} = 𝔯 ⊔ span {(p : A)} ⊔ span {L} := by
  rw [span_insert, sup_assoc]

include hr in
theorem p_mem_max : (p : A) ∈ maximalIdeal A := hr.p_mem

include d in
theorem reg_K : Reg (𝔯 ⊔ span {L}) (p : A) := reg_swap d.reg_p d.reg_L

include h in
theorem exists_γ (un : IsUnit (dL a)) : ∃ γ, u σ - u a * γ ∈ 𝔞 := by
  obtain ⟨v, hv⟩ := mem_sup.1 (h.quot a un ▸ mem_sup_left (h.u_mem σ) : u σ ∈ 𝔞 ⊔ span {u a})
  exact ⟨v, by rwa [mul_comm]⟩

include h in
theorem I_sup_t (un : IsUnit (dL a)) (hγ : u σ - u a * γ ∈ 𝔞) :
    𝔞 ⊔ span {u σ} ⊔ span {u a} = 𝔯 ⊔ span {L} := by
  rw [sup_right_comm, ← h.quot a un]
  exact sup_eq_left.2 ((span_singleton_le_iff_mem _).2 (mem_sup.2 ⟨γ, by rwa [mul_comm]⟩))

include h in
theorem S_sup_t (un : IsUnit (dL a)) (hγ : u σ - u a * γ ∈ 𝔞) :
    𝔞 ⊔ span {(p : A)} ⊔ span {u σ} ⊔ span {u a} = 𝔯 ⊔ span {(p : A), L} := by
  rw [sup_span_pair_eq_sup_span_singleton, sup_right_comm 𝔞, sup_right_comm (𝔞 ⊔ span {u σ}), I_sup_t h un hγ, sup_right_comm]

include h d in
theorem step_link (co : IsCM (A ⧸ 𝔞 ⊔ span {u σ}) ∧ Reg (𝔞 ⊔ span {u σ}) (p : A)) (un : IsUnit (dL a))
    (hγ : u σ - u a * γ ∈ 𝔞) :
    Reg (𝔞 ⊔ span {u σ} ⊔ span {γ}) (p : A) ∧ Ann (𝔞 ⊔ span {(p : A)} ⊔ span {u σ}) (u a) γ ∧
      Ann (𝔞 ⊔ span {(p : A)} ⊔ span {u σ}) γ (u a) := by
  rw [sup_right_comm 𝔞 (span {(p : A)})]
  exact link_step (h.pair a γ un hγ).1 (h.pair a γ un hγ).2 co.2 (by rw [I_sup_t h un hγ]; exact reg_K d)

section group
variable {G : Type} [CommGroup G] [Fintype G] {χ : G →* A}

include d in
theorem triv_Q (pg : IsPGroup p G) (hp : p.Prime) (fl : FlatOver 𝔯 χ) : Triv χ (𝔯 ⊔ span {(p : A), L}) := by
  rw [sup_span_pair_eq_sup_span_singleton]
  exact (triv_of_flatOver fl).sup hp pg (mem_sup_right (mem_span_singleton_self _)) d.reg_L

include h hr d in
theorem triv_S (co : IsCM (A ⧸ 𝔞 ⊔ span {u σ}) ∧ Reg (𝔞 ⊔ span {u σ}) (p : A)) (un : IsUnit (dL a))
    (hγ : u σ - u a * γ ∈ 𝔞) (pg : IsPGroup p G) (fl : FlatOver 𝔯 χ) :
    Triv χ (𝔞 ⊔ span {(p : A)} ⊔ span {u σ}) := by
  obtain ⟨-, a1, a2⟩ := step_link h d co un hγ
  have HQ : Triv χ (𝔞 ⊔ span {(p : A)} ⊔ span {u σ} ⊔ span {u a}) := S_sup_t h un hγ ▸ triv_Q d pg hr.prime fl
  have tm : u a ∈ maximalIdeal A := Q_le d (S_sup_t (p := p) h un hγ ▸ mem_sup_right (mem_span_singleton_self _))
  have pS : (p : A) ∈ 𝔞 ⊔ span {(p : A)} ⊔ span {u σ} := mem_sup_left (mem_sup_right (mem_span_singleton_self _))
  revert pS HQ a1 a2
  generalize 𝔞 ⊔ span {(p : A)} ⊔ span {u σ} = S
  intro a1 a2 HQ pS
  let Z : Ideal A := Submodule.comap (LinearMap.mulLeft A (nrm χ)) S
  have hZ : ∀ z, z ∈ Z ↔ nrm χ * z ∈ S := fun z => Iff.rfl
  suffices hle : Z ≤ S ⊔ aug χ from fun z hz => hle ((hZ z).2 hz)
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian Z) (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge fun z hz => ?_
  have hz' : nrm χ * z ∈ S := (hZ z).1 hz
  obtain ⟨b, hb, i, hi, ez⟩ := Submodule.mem_sup.1 (HQ z (mem_sup_left hz'))
  obtain ⟨v, hv⟩ := mem_sup.1 hb
  have h1 : u a * (nrm χ * v) ∈ S := by
    convert sub_mem hz' (S.mul_mem_left (nrm χ) hv) using 1
    rw [← ez, mul_add, nrm_mul_aug hi]; ring
  obtain ⟨w, hw⟩ := mem_sup.1 ((a1 _).1 h1)
  have fix' : ∀ g, (χ g - 1) * w ∈ S ⊔ span {u a} := fun g => (a2 _).1 (by
    convert neg_mem (S.mul_mem_left (χ g - 1) hw) using 1
    linear_combination v * nrm_mul_sub_one χ g)
  obtain ⟨v', hv'⟩ := mem_sup.1 (mem_of_fixed hr.prime pg (mem_sup_left pS) HQ fix')
  obtain ⟨c, hc⟩ := mem_sup.1 hv'
  have hv'' : v - γ * v' ∈ Z := (hZ _).2 (by
    convert add_mem (add_mem hw (S.mul_mem_left γ hc)) (S.mul_mem_left c (mul_mem_of_ann a1)) using 1; ring)
  rw [show z = (b - v * u a) + i + (v' * (u a * γ) + u a * (v - γ * v')) by rw [← ez]; ring]
  refine add_mem (Submodule.mem_sup_left (add_mem (mem_sup_left hv) (mem_sup_right hi))) (add_mem
    (Submodule.mem_sup_left (mem_sup_left (S.mul_mem_left _ (mul_mem_of_ann a1)))) (Submodule.mem_sup_right (Submodule.smul_mem_smul tm hv'')))

include h hr in
theorem triv_P (HS : Triv χ (𝔞 ⊔ span {(p : A)} ⊔ span {u σ})) :
    Triv χ (𝔞 ⊔ span {(p : A)}) := by
  have pP : (p : A) ∈ 𝔞 ⊔ span {(p : A)} := mem_sup_right (mem_span_singleton_self _)
  have hq := (geom_mem hr pP).2
  have hA := h.free
  revert HS pP hq hA
  generalize 𝔞 ⊔ span {(p : A)} = P
  intro HS pP hq hA
  have q1 : q - 1 + 1 = q := Nat.sub_add_cancel (one_lt_q hr).le
  intro z hz
  have key : ∀ j ≤ q, z ∈ P ⊔ aug χ ⊔ span {u σ ^ j} := by
    intro j
    induction j with
    | zero => exact fun _ => mem_sup.2 ⟨z, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, hv⟩ := mem_sup.1 (ih (by omega))
      have hv0 : u σ ^ j * (nrm χ * v) ∈ P := by
        convert sub_mem hz (nrm_mul_mem hv) using 1; ring
      have hv1 : nrm χ * v ∈ P ⊔ span {u σ} := by
        refine sup_le_sup_left (span_singleton_le_span_singleton.2 (dvd_pow_self _ ?_)) P
          (chain hA j (by omega) _ hv0)
        omega
      obtain ⟨b, hb, i, hi, e⟩ := Submodule.mem_sup.1 (HS v hv1)
      obtain ⟨w, hw⟩ := mem_sup.1 hb
      refine mem_sup.2 ⟨w, ?_⟩
      convert add_mem hv ((P ⊔ aug χ).mul_mem_left (u σ ^ j) (add_mem (mem_sup_left hw) (mem_sup_right hi))) using 1
      linear_combination -(u σ ^ j) * e
  exact (sup_le le_rfl ((span_singleton_le_iff_mem _).2 (mem_sup_left hq))) (key q le_rfl)

include h hr in
theorem triv_prod [NeZero q] {χ : G × Multiplicative (ZMod q) →* A} (hχ : χ (1, .ofAdd 1) = 1 + u σ)
    (HS : Triv (χ.comp (.inl _ _)) (𝔞 ⊔ span {(p : A)} ⊔ span {u σ})) : Triv χ (𝔞 ⊔ span {(p : A)}) := fun z hz => by
  have hN : nrm χ = nrm (χ.comp (.inl _ _)) * ∑ i ∈ Finset.range q, (1 + u σ) ^ i := by
    have hc : (∑ c : Multiplicative (ZMod q), χ (1, c)) = ∑ i ∈ Finset.range q, (1 + u σ) ^ i := by
      refine Finset.sum_bij' (fun c _ => (Multiplicative.toAdd c).val) (fun i _ => Multiplicative.ofAdd (i : ZMod q))
        (fun c _ => Finset.mem_range.2 (ZMod.val_lt _)) (fun i _ => Finset.mem_univ _) (fun c _ => by simp)
        (fun i hi => by simpa using ZMod.val_cast_of_lt (Finset.mem_range.1 hi)) (fun c _ => ?_)
      rw [← hχ, ← map_pow, Prod.pow_mk, one_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_rightInverse, ofAdd_toAdd]
    rw [nrm, nrm, ← hc, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ => ?_
    simp [← map_mul]
  have pP : (p : A) ∈ 𝔞 ⊔ span {(p : A)} := mem_sup_right (mem_span_singleton_self _)
  have h1 : u σ ^ (q - 1) * (nrm (χ.comp (.inl _ _)) * z) ∈ 𝔞 ⊔ span {(p : A)} := by
    convert sub_mem hz ((𝔞 ⊔ span {(p : A)}).mul_mem_left (nrm (χ.comp (.inl _ _)) * z) (geom_mem hr pP).1) using 1
    rw [hN]; ring
  have hq := one_lt_q hr
  have h2 := chain h.free (q - 1) (by omega) _ h1
  rw [show q - 1 + 1 - (q - 1) = 1 by omega, pow_one] at h2
  refine (sup_le (sup_le le_sup_left ((span_singleton_le_iff_mem _).2 (mem_sup_right ?_))) (le_trans ?_ le_sup_right)) (HS _ h2)
  · exact subset_span ⟨(1, .ofAdd 1), by simp [hχ]⟩
  · exact span_le.2 fun _ ⟨g, e⟩ => e ▸ subset_span ⟨(g, 1), rfl⟩

end group

end ArtinAllFieldsProofs.AugmentedRing
