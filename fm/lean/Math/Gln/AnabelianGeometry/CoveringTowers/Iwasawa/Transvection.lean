import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Regular

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Iwasawa.Rigidity

open Filter Topology IsFree IsLocalRing

variable {p : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T]
  {q : Ideal (Iwasawa p T)}

def character (q : Ideal (Iwasawa p T)) : T →* Iwasawa p T ⧸ q :=
  (Ideal.Quotient.mk q).toMonoidHom.comp (of p)

theorem mem_ker_character {t : T} : t ∈ (character q).ker ↔ of p t - 1 ∈ q :=
  Ideal.Quotient.mk_eq_one_iff_sub_mem _

theorem eq_zero_of_algebraMap_mem [hq : q.IsPrime] (hp : (p : Iwasawa p T) ∉ q) {c : ℤ_[p]}
    (hc : algebraMap _ _ c ∈ q) : c = 0 := by
  by_contra h
  rw [PadicInt.unitCoeff_spec h, map_mul, q.unit_mul_mem_iff_mem ((Units.isUnit _).map _), map_pow,
    map_natCast] at hc
  exact hp (hq.mem_of_pow_mem _ hc)

variable [IsFree p T]

theorem isClosed_dvd {X : Type*} [TopologicalSpace X] {d : Iwasawa p T} {f : X → Iwasawa p T}
    (hf : Continuous f) : IsClosed {x | d ∣ f x} := by
  simp only [← Ideal.mem_span_singleton]
  exact (isClosed_ideal _).preimage hf

theorem mem_of_tendsto {a : Iwasawa p T} {z : ℕ → Iwasawa p T} (hz : Tendsto z atTop (𝓝 0))
    (h : ∀ j, ∃ w, a + w * z j ∈ q) : a ∈ q := by
  choose w hw using h
  simpa using (isClosed_ideal q).mem_of_tendsto
    ((IsLinearTopology.tendsto_mul_zero_of_right w z hz).const_add a) (.of_forall hw)

theorem powerMap_mem_ker_character (m : ℤ_[p]) {t : T} (ht : t ∈ (character q).ker) :
    powerMap m t ∈ (character q).ker := by
  have := isTopologicalGroup p T
  refine powerMap_mem ?_ m ht
  rw [show ((character q).ker : Set T) = (of p · - 1) ⁻¹' q from Set.ext fun _ => mem_ker_character]
  exact (isClosed_ideal q).preimage (by fun_prop)

theorem pow_dvd_of_powerMap_sub (m : ℤ_[p]) (u : T) (n : ℕ) :
    (of p u - 1) ^ n ∣ of p (powerMap m u) - ∑ k ∈ .range n, Ring.choose m k • (of p u - 1) ^ k := by
  have := isTopologicalGroup p T
  have := PadicInt.continuous_choose (p := p)
  refine PadicInt.denseRange_natCast.induction_on m (isClosed_dvd (by fun_prop)) fun m => ?_
  have h : (.X : Polynomial ℤ_[p]) ^ n ∣
      (.X + 1) ^ m - ∑ k ∈ .range n, (m.choose k : ℤ_[p]) • .X ^ k :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => by simp [Polynomial.coeff_X_add_one_pow, hd]
  simpa [Ring.choose_natCast] using map_dvd (Polynomial.aeval (of p u - 1)) h

def shear (φ : T →ₜ* Multiplicative ℤ_[p]) (u : T) : T →ₜ* T where
  toFun t := t * powerMap (φ t).toAdd u
  map_one' := by simp
  map_mul' s t := by rw [map_mul, toAdd_mul, powerMap_add, mul_mul_mul_comm]
  continuous_toFun :=
    have := isTopologicalGroup p T
    continuous_id.mul (continuous_powerMap (continuous_toAdd.comp φ.continuous) continuous_const)

@[simp]
theorem shear_apply (φ : T →ₜ* Multiplicative ℤ_[p]) (u t : T) :
    shear φ u t = t * powerMap (φ t).toAdd u := rfl

theorem exists_expansion (φ : T →ₜ* Multiplicative ℤ_[p]) (a : Iwasawa p T) :
    ∃ c : ℕ → Iwasawa p T, ∀ u n,
      (of p u - 1) ^ n ∣ map p (shear φ u) a - ∑ k ∈ .range n, c k * (of p u - 1) ^ k := by
  obtain ⟨_, _, _⟩ := profinite p T
  refine induction_on a ?_ (fun t => ⟨fun k => Ring.choose (φ t).toAdd k • of p t, fun u n => ?_⟩) ?_
  · have h : IsClosed (⋂ (u : T) (n : ℕ), {y : Iwasawa p T × (ℕ → Iwasawa p T) |
        (of p u - 1) ^ n ∣ map p (shear φ u) y.1 - ∑ k ∈ .range n, y.2 k * (of p u - 1) ^ k}) :=
      isClosed_iInter fun u => isClosed_iInter fun n => isClosed_dvd <|
        (continuous_map _).fst'.sub <| continuous_finsetSum _ fun k _ =>
          (continuous_apply k).snd'.mul continuous_const
    convert isClosedMap_fst_of_compactSpace _ h using 1
    ext
    simp
  · simpa [mul_sub, Finset.mul_sum] using (pow_dvd_of_powerMap_sub (φ t).toAdd u n).mul_left (of p t)
  · rintro a a' ⟨c, hc⟩ ⟨c', hc'⟩
    refine ⟨c + c', fun u n => ?_⟩
    simpa only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_sub_add_comm]
      using (hc u n).add (hc' u n)

theorem dvd_sub_map_shear (φ : T →ₜ* Multiplicative ℤ_[p]) (u : T) (a : Iwasawa p T) :
    of p u - 1 ∣ a - map p (shear φ u) a := by
  obtain ⟨c, hc⟩ := exists_expansion φ a
  have h : a = c 0 := by
    simpa [map_eq_self (f := shear φ 1) (by simp), sub_eq_zero] using hc 1 1
  simpa [← h, dvd_sub_comm] using hc u 1

theorem map_shear_mem [hq : q.IsPrime] (hT : ∀ t, of p t - 1 ∈ q → t = 1)
    {φ : T →ₜ* Multiplicative ℤ_[p]} {e : T} (he : e ≠ 1) {a : Iwasawa p T}
    (h : ∀ n : ℕ, map p (shear φ (e ^ n)) a ∈ q) (u : T) : map p (shear φ u) a ∈ q := by
  obtain ⟨_, _, _⟩ := profinite p T
  have := isMulTorsionFree p T
  obtain ⟨c, hc⟩ := exists_expansion φ a
  have hz : Tendsto (fun j => of p (e ^ p ^ j) - 1) atTop (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 ((continuous_of.tendsto' 1 1 (map_one _)).comp (IsProP.tendsto_pow e))
  have hcq (k : ℕ) : c k ∈ q := by
    induction k using Nat.strong_induction_on with | _ k ih
    refine mem_of_tendsto hz fun j => ?_
    obtain ⟨w, hw⟩ := hc (e ^ p ^ j) (k + 1)
    have hn : (of p (e ^ p ^ j) - 1) ^ k ∉ q := fun hm =>
      he ((pow_eq_one_iff_left (NeZero.ne (p ^ j))).1 (hT _ (hq.mem_of_pow_mem _ hm)))
    refine ⟨w, (hq.mem_or_mem ?_).resolve_left hn⟩
    rw [Finset.sum_range_succ] at hw
    convert q.sub_mem (h (p ^ j)) (q.sum_mem fun i hi =>
      q.mul_mem_right ((of p (e ^ p ^ j) - 1) ^ i) (ih i (Finset.mem_range.1 hi))) using 1
    linear_combination -hw
  refine mem_of_tendsto (tendsto_pow_of_dvd_augmentation (a := of p u - 1) (by simp)) fun n => ?_
  obtain ⟨w, hw⟩ := hc u n
  refine ⟨-w, ?_⟩
  convert q.sum_mem (t := .range n) fun i _ => q.mul_mem_right ((of p u - 1) ^ i) (hcq i) using 1
  linear_combination hw

theorem le_of_map_shear_mem [hq : q.IsPrime] (hT : ∀ t, of p t - 1 ∈ q → t = 1)
    (h : ∀ φ : T →ₜ* Multiplicative ℤ_[p], φ ≠ 1 → ∀ u, ∀ a ∈ q, map p (shear φ u) a ∈ q)
    {I : Ideal (Iwasawa p T)} (hI : ∀ c : ℤ_[p], algebraMap _ _ c ∈ q → algebraMap _ _ c ∈ I) :
    q ≤ I := by
  obtain ⟨_, _, _⟩ := profinite p T
  obtain ⟨d, x, hx⟩ := exists_basis (p := p) (T := T)
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian q)
    (maximalIdeal_le_jacobson _) fun a ha => ?_
  have key (s : Finset (Fin d)) : ∃ f : T →ₜ* T, (∀ t, ∀ i ∈ s, (hx.coord i (f t)).toAdd = 0) ∧
      map p f a ∈ q ∧ a - map p f a ∈ maximalIdeal (Iwasawa p T) • q := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.id T, by simp [ha]⟩
    | insert i s hi ih =>
      obtain ⟨f, hf, hfq, hfm⟩ := ih
      have hs := h (hx.coord i) (fun h1 => by simpa [h1] using hx.coord_basis i i) (x i)⁻¹ _ hfq
      obtain ⟨w, hw⟩ := dvd_sub_map_shear (hx.coord i) (x i)⁻¹ (map p f a)
      have hwq : w ∈ q := (hq.mem_or_mem (hw ▸ q.sub_mem hfq hs)).resolve_left fun hm =>
        hx.ne_one i (inv_eq_one.1 (hT _ hm))
      refine ⟨(shear (hx.coord i) (x i)⁻¹).comp f, fun t j hj => ?_, by rwa [← map_map], ?_⟩
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · simp
        · simp [hf t j hj, ne_of_mem_of_not_mem hj hi]
      · rw [← map_map, ← sub_add_sub_cancel a (map p f a), hw]
        exact add_mem hfm (Submodule.smul_mem_smul (mem_maximalIdeal_iff_dvd.2 (by simp)) hwq)
  obtain ⟨f, hf, hfq, hfm⟩ := key .univ
  have hc : map p f a = algebraMap _ _ (augmentation p T a) := by
    refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) (fun t => ?_) (by simp +contextual)
    simp [show f t = 1 from hx.ext_coord fun i => by simp [hf]]
  rw [hc] at hfq hfm
  exact Submodule.mem_sup.2 ⟨_, hI _ hfq, _, hfm, add_sub_cancel _ _⟩

theorem isOpen_ker_character (h : ∀ t : T, ∃ c : ℤ_[p], c ≠ 0 ∧ powerMap c t ∈ (character q).ker) :
    IsOpen ((character q).ker : Set T) := by
  have := isTopologicalGroup p T
  obtain ⟨d, x, hx⟩ := exists_basis (p := p) (T := T)
  choose c hc hcq using h
  have h (i : Fin d) : ∀ᶠ t in 𝓝 1, (hx.coord i t).toAdd ∈ Ideal.span {c (x i)} :=
    ((IsDedekindDomain.isOpen_of_ne_bot (I := Ideal.span {c (x i)}) (by simp [hc])).preimage
      (continuous_toAdd.comp (hx.coord i).continuous)).mem_nhds (by simp)
  refine Subgroup.isOpen_of_mem_nhds _ ((eventually_all.2 h).mono fun t ht => ?_)
  rw [← hx.prod_powerMap_coord t]
  refine (character q).ker.prod_mem fun i _ => ?_
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.1 (ht i)
  rw [← hm, powerMap_mul]
  exact powerMap_mem_ker_character m (hcq _)

theorem trichotomy [hq : q.IsPrime] {ω : T →* T →ₜ* Multiplicative ℤ_[p]} (hω : Function.Surjective ω)
    (h : ∀ s, ∃ n : ℕ, n ≠ 0 ∧ ∀ k : ℕ, ∀ a ∈ q, map p (shear (ω s) ((s ^ n) ^ k)) a ∈ q) :
    q = ⊥ ∨ q = Ideal.span {(p : Iwasawa p T)} ∨ IsOpen ((character q).ker : Set T) := by
  have := isMulTorsionFree p T
  by_cases! hT : ∀ t, of p t - 1 ∈ q → t = 1
  · have hs (φ : T →ₜ* Multiplicative ℤ_[p]) (hφ : φ ≠ 1) (u a) (ha : a ∈ q) :
        map p (shear φ u) a ∈ q := by
      obtain ⟨s, rfl⟩ := hω φ
      obtain ⟨n, hn, h⟩ := h s
      exact map_shear_mem hT (fun h1 => hφ (by rw [(pow_eq_one_iff_left hn).1 h1, map_one]))
        (h · a ha) u
    by_cases hp : (p : Iwasawa p T) ∈ q
    · refine .inr (.inl (le_antisymm (le_of_map_shear_mem hT hs fun c hc => ?_) (by simpa)))
      simpa [Ideal.mem_span_singleton] using map_dvd (algebraMap _ (Iwasawa p T))
        (mem_maximalIdeal_iff_dvd.1 (le_maximalIdeal hq.ne_top hc))
    · exact .inl (le_bot_iff.1 (le_of_map_shear_mem hT hs fun c hc => by
        simp [eq_zero_of_algebraMap_mem hp hc]))
  obtain ⟨t, ht, ht1⟩ := hT
  have key (s : T) (hs : ω s t ≠ 1) : ∃ c : ℤ_[p], c ≠ 0 ∧ powerMap c s ∈ (character q).ker := by
    obtain ⟨n, hn, h⟩ := h s
    refine ⟨(ω s t).toAdd * n, mul_ne_zero hs (Nat.cast_ne_zero.2 hn), ?_⟩
    rw [← Subgroup.mul_mem_cancel_left _ (mem_ker_character.2 ht), mem_ker_character]
    simpa [powerMap_mul] using h 1 _ ht
  obtain ⟨s₀, hs₀⟩ : ∃ s, ω s t ≠ 1 := by
    contrapose! ht1
    exact ext_dual p (hω.forall.2 fun s => by rw [ht1, map_one (ω s)])
  refine .inr (.inr (isOpen_ker_character fun s => ?_))
  by_cases hs : ω s t = 1
  · obtain ⟨c₀, hc₀, h₀⟩ := key s₀ hs₀
    obtain ⟨c, hc, h⟩ := key (s * s₀) (by simpa [hs] using hs₀)
    refine ⟨c₀ * c, mul_ne_zero hc₀ hc, ?_⟩
    rw [← Subgroup.mul_mem_cancel_right _ (powerMap_mem_ker_character c h₀), ← powerMap_mul,
      mul_comm c, ← map_mul, powerMap_mul]
    exact powerMap_mem_ker_character c₀ h
  · exact key s hs

variable (h : IsOpen ((character q).ker : Set T))
include h

theorem eval_character (a : Iwasawa p T) : eval p _ h a = Ideal.Quotient.mk q a := by
  obtain ⟨_, _, _⟩ := profinite p T
  have := isClosed_ideal q
  have : ContinuousSMul ℤ_[p] (Iwasawa p T ⧸ q) := (q.restrictScalars ℤ_[p]).continuousSMul_quotient
  exact induction_on a (isClosed_eq (continuous_eval _ h) continuous_quot_mk) (eval_of _ h)
    (by simp +contextual)

theorem finite_quotient : Module.Finite ℤ_[p] (Iwasawa p T ⧸ q) := by
  obtain ⟨_, _, _⟩ := profinite p T
  have := Subgroup.quotient_finite_of_isOpen _ h
  exact .of_surjective
    (MonoidAlgebra.lift ℤ_[p] _ _ (QuotientGroup.lift _ (character q) le_rfl)).toLinearMap
    (Ideal.Quotient.mk_surjective.forall.2 fun a => ⟨_, eval_character h a⟩)

theorem isMaximal_of_isOpen [q.IsPrime] (hp : (p : Iwasawa p T) ∈ q) : q.IsMaximal := by
  have := finite_quotient h
  rw [← Ideal.bot_quotient_isMaximal_iff]
  refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := ℤ_[p]) ⊥
    (Ideal.IsPrime.isMaximal inferInstance ((Submodule.ne_bot_iff _).2 ⟨(p : ℤ_[p]), ?_, NeZero.ne _⟩))
  simpa using Ideal.Quotient.eq_zero_iff_mem.2 hp

theorem exists_eq_ker_eval_of_isOpen [q.IsPrime] (hp : (p : Iwasawa p T) ∉ q) :
    ∃ (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)), q = RingHom.ker (eval p χ hχ) := by
  have := isTopologicalGroup p T
  have := finite_quotient h
  have : FaithfulSMul ℤ_[p] (Iwasawa p T ⧸ q) := (faithfulSMul_iff_algebraMap_injective _ _).2 <|
    (injective_iff_map_eq_zero _).2 fun c hc =>
      eq_zero_of_algebraMap_mem hp (Ideal.Quotient.eq_zero_iff_mem.1 hc)
  have : FaithfulSMul ℤ_[p] (PadicAlgCl p) := .trans _ ℚ_[p] _
  have i : Iwasawa p T ⧸ q →ₐ[ℤ_[p]] PadicAlgCl p := IsAlgClosed.lift
  have hi : RingHom.ker i = ⊥ := Ideal.eq_bot_of_under_eq_bot (R := ℤ_[p]) (by ext; simp)
  have hχ : IsOpen ((i.toMonoidHom.comp (character q)).ker : Set T) :=
    Subgroup.isOpen_mono (fun t (ht : character q t = 1) => by simp [ht]) h
  refine ⟨_, hχ, Ideal.ext fun a => ?_⟩
  rw [RingHom.mem_ker, ← algHom_eval i h hχ fun _ => rfl, ← RingHom.mem_ker, hi, eval_character,
    Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]

end MainClauses.AnabelianReciprocity.Tower.Iwasawa.Rigidity
