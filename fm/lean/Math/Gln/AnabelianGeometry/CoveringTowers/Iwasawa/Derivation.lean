import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Regular

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Iwasawa

variable {p : ℕ} [Fact p.Prime] {T T' : Type} [CommGroup T] [TopologicalSpace T] [IsFree p T]
  [CommGroup T'] [TopologicalSpace T'] [IsFree p T'] (φ : T →ₜ* Multiplicative ℤ_[p])

theorem exists_derivation : ∃ D : Derivation ℤ_[p] (Iwasawa p T) (Iwasawa p T),
    Continuous D ∧ ∀ x, D (of p x) = (φ x).toAdd • of p x := by
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  obtain ⟨F, hF⟩ := exists_integral p
    ⟨fun x => (φ x).toAdd • of p x, (continuous_toAdd.comp φ.continuous).smul continuous_of⟩
  refine ⟨.mk' F.toLinearMap fun a c => ?_, F.continuous, hF⟩
  change F (a * c) = a * F c + c * F a
  have hc {u v : Iwasawa p T → Iwasawa p T} (hu : Continuous u) (hv : Continuous v) :
      IsClosed {a | F (u a * v a) = u a * F (v a) + v a * F (u a)} :=
    isClosed_eq (F.continuous.comp (hu.mul hv))
      ((hu.mul (F.continuous.comp hv)).add (hv.mul (F.continuous.comp hu)))
  refine induction_on a (hc continuous_id continuous_const) (fun x => ?_) fun _ _ h h' => by
    simp only [add_mul, map_add, h, h']; ring
  refine induction_on c (hc continuous_const continuous_id) (fun y => ?_) fun _ _ h h' => by
    simp only [mul_add, map_add, h, h']; ring
  rw [← map_mul, hF, hF, hF]
  simp [add_smul, add_comm, mul_comm]

def derivation : Derivation ℤ_[p] (Iwasawa p T) (Iwasawa p T) := (exists_derivation φ).choose

@[fun_prop]
theorem continuous_derivation : Continuous (derivation φ) := (exists_derivation φ).choose_spec.1

@[simp]
theorem derivation_of (x : T) : derivation φ (of p x) = (φ x).toAdd • of p x :=
  (exists_derivation φ).choose_spec.2 x

theorem derivation_eq_sum {ι : Type*} (s : Finset ι) (c : ι → ℤ_[p])
    (ψ : ι → T →ₜ* Multiplicative ℤ_[p]) (h : ∀ x, (φ x).toAdd = ∑ i ∈ s, c i * (ψ i x).toAdd)
    (a : Iwasawa p T) : derivation φ a = ∑ i ∈ s, c i • derivation (ψ i) a :=
  induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [h, Finset.sum_smul, mul_smul])
    (by simp +contextual [Finset.sum_add_distrib])

theorem derivation_map (f : T' →ₜ* T) (a : Iwasawa p T') :
    derivation φ (map p f a) = map p f (derivation (φ.comp f) a) := by
  obtain ⟨_, _, _⟩ := IsFree.profinite p T'
  exact induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) (by simp) (by simp +contextual)

private theorem isClosed_exists_dvd {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → Iwasawa p T} (hf : Continuous f) : IsClosed {a | ∃ c, (p : Iwasawa p T) ∣ a - f c} := by
  convert isClosedMap_fst_of_compactSpace _
    ((isClosed_ideal (.span {(p : Iwasawa p T)})).preimage (continuous_fst.sub hf.snd')) using 1
  ext
  simp [Ideal.mem_span_singleton]

section Basis

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → T}

theorem exists_dvd_sub_sum_pow_mul (hx : IsBasis p x) (a : Iwasawa p T) :
    ∃ c : (ι → Fin p) → Iwasawa p T,
      (p : Iwasawa p T) ∣ a - ∑ n, c n ^ p * of p (∏ i, x i ^ (n i : ℕ)) := by
  have := IsFree.isTopologicalGroup p T
  have hS := isClosed_exists_dvd
    (f := fun c : (ι → Fin p) → Iwasawa p T => ∑ n, c n ^ p * of p (∏ i, x i ^ (n i : ℕ)))
    (continuous_finsetSum _ fun n _ => ((continuous_apply n).pow p).mul continuous_const)
  refine induction_on a hS (fun t => ?_) ?_
  · refine hx.denseRange_prod_pow.induction_on t (hS.preimage continuous_of) fun m => ?_
    refine ⟨Pi.single (fun i => Fin.ofNat p (m i)) (of p (∏ i, x i ^ (m i / p))), ?_⟩
    rw [Fintype.sum_eq_single (fun i => Fin.ofNat p (m i)) fun n hn => by
      rw [Pi.single_eq_of_ne hn, zero_pow (NeZero.ne p), zero_mul]]
    simp [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add, Nat.div_add_mod']
  · rintro a a' ⟨c, hc⟩ ⟨c', hc'⟩
    refine ⟨c + c', ?_⟩
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at hc hc' ⊢
    simp only [map_add, map_pow, map_sum, map_mul, hc, hc', Pi.add_apply, add_pow_char, add_mul,
      Finset.sum_add_distrib]

theorem derivation_apply_eq_zero (hx : IsBasis p x) {M : Type*} [AddCommGroup M]
    [Module (Iwasawa p T) M] (hM : ∀ v : M, p • v = 0) (D : Derivation ℤ (Iwasawa p T) M)
    (h : ∀ i, D (of p (x i)) = 0) (a : Iwasawa p T) : D a = 0 := by
  obtain ⟨c, w, hw⟩ := exists_dvd_sub_sum_pow_mul hx a
  have hn (n : ι → Fin p) : D (∏ i, of p (x i) ^ (n i : ℕ)) = 0 :=
    Finset.prod_induction _ (D · = 0) (by simp +contextual) (by simp) (by simp [h])
  simp [eq_add_of_sub_eq hw, hn, hM, Nat.cast_smul_eq_nsmul]

theorem apply_eq_sum_derivation_smul (hx : IsBasis p x) {ξ : ι → T →ₜ* Multiplicative ℤ_[p]}
    (hξ : ∀ i j, (ξ i (x j)).toAdd = if i = j then 1 else 0) {M : Type*} [AddCommGroup M]
    [Module (Iwasawa p T) M] (hM : ∀ v : M, p • v = 0) (D : Iwasawa p T →+ M)
    (hD : ∀ a c, D (a * c) = a • D c + c • D a) (a : Iwasawa p T) :
    D a = ∑ i, derivation (ξ i) a • of p (x i)⁻¹ • D (of p (x i)) := by
  let F : Iwasawa p T →+ M :=
    .mk' (fun a => ∑ i, derivation (ξ i) a • of p (x i)⁻¹ • D (of p (x i)))
      (by simp [add_smul, Finset.sum_add_distrib])
  have hF (a c) : F (a * c) = a • F c + c • F a := by
    simp [F, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  refine sub_eq_zero.1 (derivation_apply_eq_zero hx hM (.mk' (D - F).toIntLinearMap fun a c => ?_)
    (fun i => ?_) a)
  · change D _ - F _ = a • (D c - F c) + c • (D a - F a)
    rw [hD, hF, smul_sub, smul_sub, add_sub_add_comm]
  · change D _ - F _ = 0
    simp [F, hξ, smul_smul, ← map_mul]

end Basis

end MainClauses.AnabelianReciprocity.Tower.Iwasawa
