import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.BaseChange₃.ZetaIdealMembership
open ArtinSoluble Iwasawa MvPowerSeries

section series
variable {ι k : Type} [CommRing k] {w : ι → ℕ} {n : ℕ} {f s : MvPowerSeries ι k}

variable (k) in
def wI (w : ι → ℕ) (n : ℕ) : Ideal (MvPowerSeries ι k) where
  carrier := {f | n ≤ f.weightedOrder w}
  zero_mem' := by simp
  add_mem' a b := (le_min a b).trans (min_weightedOrder_le_add w)
  smul_mem' _ _ a := (le_add_left a).trans (le_weightedOrder_mul w)

theorem mem_wI_iff_le_weightedOrder : f ∈ wI k w n ↔ n ≤ f.weightedOrder w := .rfl

theorem mem_wI_iff_coeff_eq_zero : f ∈ wI k w n ↔ ∀ d : ι →₀ ℕ, d.weight w < n → coeff d f = 0 :=
  ⟨fun h _ l => coeff_eq_zero_of_lt_weightedOrder w ((Nat.cast_lt.2 l).trans_le h), nat_le_weightedOrder w⟩

theorem wI_one_pow_le : wI k w 1 ^ n ≤ wI k w n := by
  induction n with
  | zero => exact fun _ _ => by simp [mem_wI_iff_le_weightedOrder]
  | succ n ih => exact Ideal.mul_le.2 fun a ha b hb =>
      (Nat.cast_add n 1).le.trans ((add_le_add (ih ha) hb).trans (le_weightedOrder_mul w))

theorem mem_of_mul [IsDomain k] (hs : s ∉ wI k w 1) (h : s * f ∈ wI k w n) : f ∈ wI k w n := by
  have : s.weightedOrder w = 0 := by simpa [mem_wI_iff_le_weightedOrder] using hs
  rwa [mem_wI_iff_le_weightedOrder, weightedOrder_mul, this, zero_add] at h

instance [IsDomain k] : (wI k w 1).IsPrime :=
  ⟨by simp [Ideal.eq_top_iff_one, mem_wI_iff_le_weightedOrder], fun h => or_iff_not_imp_left.2 (mem_of_mul · h)⟩

theorem X_mem {i : ι} (h : w i ≠ 0) : X i ∈ wI k w 1 := by
  classical
  refine mem_wI_iff_coeff_eq_zero.2 fun d hd => (coeff_X _ _).trans (if_neg ?_)
  rintro rfl
  simp [Finsupp.weight_single, h] at hd

theorem mem_weightedIdeal_add {w' : ι → ℕ} {m : ℕ} (h : f ∈ wI k w n) (h' : f ∈ wI k w' m) : f ∈ wI k (w + w') (n + m) := by
  rw [mem_wI_iff_coeff_eq_zero] at *
  intro d hd
  have : d.weight (w + w') = d.weight w + d.weight w' := by simp [Finsupp.weight_apply, mul_add]
  exact (by omega : _ ∨ _).elim (h d) (h' d)

theorem mem_pow [Fintype ι] {I : Ideal (MvPowerSeries ι k)} (hI : ∀ i, X i ∈ I) (h : f ∈ wI k 1 n) : f ∈ I ^ n := by
  classical
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [mem_wI_iff_coeff_eq_zero] at h
    choose c hc using fun (d : ι →₀ ℕ) (h : d ≠ 0) => Finsupp.ne_iff.1 h
    obtain ⟨g, hg⟩ : ∃ g : ι → MvPowerSeries ι k, ∀ i d, coeff d (g i) =
      if ∃ h, c (d + .single i 1) h = i then coeff (d + .single i 1) f else 0 :=
      ⟨fun i d => if ∃ h, c (d + .single i 1) h = i then coeff (d + .single i 1) f else 0, fun _ _ => rfl⟩
    have e (i d) : coeff d (g i * X i) = if ∃ h, c d h = i then coeff d f else 0 := by
      rw [X_def, coeff_mul_monomial]
      by_cases l : Finsupp.single i 1 ≤ d
      · rw [if_pos l, hg, tsub_add_cancel_of_le l, mul_one]
      · rw [if_neg l, if_neg]
        rintro ⟨h, rfl⟩
        exact l (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero (hc d h)))
    have : f = ∑ i, g i * X i := by
      ext d
      simp only [map_sum, e]
      by_cases z : d = 0
      · simp [h d (by simp [z])]
      · simp [z]
    rw [this, pow_succ]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (ih (mem_wI_iff_coeff_eq_zero.2 fun d hd => ?_)) (hI i)
    rw [hg, h _ (by simpa [Finsupp.weight_single] using hd), ite_self]

end series

variable {p : ℕ} [Fact p.Prime] {Γ Δ ι : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
  [CommGroup Δ] [TopologicalSpace Δ] [Fintype ι]

theorem aug_le {s : Set Δ} {I : Ideal (Iwasawa ℤ_[p] Δ)} : augIdeal ℤ_[p] s ≤ I ↔ ∀ g ∈ s, of ℤ_[p] g - 1 ∈ I := by
  simp [augIdeal, Ideal.span_le, Set.subset_def]

theorem mem_aug {s : Set Δ} {g : Δ} (h : g ∈ s) : of ℤ_[p] g - 1 ∈ augIdeal ℤ_[p] s := aug_le.1 le_rfl g h

variable (p Δ) in
abbrev gen : Ideal (Iwasawa ℤ_[p] Δ) := Ideal.span {(p : Iwasawa ℤ_[p] Δ)} ⊔ tors ℤ_[p] Δ

theorem p_mem_gen : (p : Iwasawa ℤ_[p] Δ) ∈ gen p Δ := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
theorem mem_gen {g : Δ} (h : IsOfFinOrder g) : of ℤ_[p] g - 1 ∈ gen p Δ := Ideal.mem_sup_right (mem_aug h)

theorem push_mem (f : Γ →ₜ* Δ) {I : Ideal (Iwasawa ℤ_[p] Γ)} {J : Ideal (Iwasawa ℤ_[p] Δ)} {x}
    (h : x ∈ gen p Γ ⊔ I) (le : I.map (push ℤ_[p] f) ≤ J) : push ℤ_[p] f x ∈ gen p Δ ⊔ J := by
  refine SetLike.le_def.1 ?_ (Ideal.mem_map_of_mem (push ℤ_[p] f) h)
  rw [Ideal.map_sup]
  refine sup_le_sup (Ideal.map_le_iff_le_comap.2 (sup_le ?_ (aug_le.2 fun g hg => ?_))) le
  · simpa [Ideal.span_singleton_le_iff_mem] using p_mem_gen
  · simpa using mem_gen (p := p) (f.toMonoidHom.isOfFinOrder hg)

structure IsCoords {Γ : Type} [CommGroup Γ] (κ : Γ → ι → ℤ_[p]) : Prop where
  mul : ∀ a b, κ (a * b) = κ a + κ b
  onto : Function.Surjective κ
  ker : ∀ a, κ a = 0 → IsOfFinOrder a

def IsCoords.hom {Γ : Type} [CommGroup Γ] {κ : Γ → ι → ℤ_[p]} (h : IsCoords κ) : Γ →* Multiplicative (ι → ℤ_[p]) :=
  .mk' (fun g => .ofAdd (κ g)) h.mul

variable (Γ) in
theorem exists_isCoords : ∃ (n : ℕ) (κ : Γ → Fin n → ℤ_[p]) (s : Multiplicative (Fin n → ℤ_[p]) →* Γ),
    IsCoords κ ∧ ∀ z, κ (s (.ofAdd z)) = z := by
  obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv Γ
  refine ⟨n, fun g => (e g).2.toAdd, (MonoidHomClass.toMonoidHom e.symm).comp (.inr _ _),
    ⟨by simp, fun z => ⟨e.symm (1, .ofAdd z), by simp⟩, fun a (h : (e a).2 = 1) => ?_⟩, by simp⟩
  have : a = (e a).1 := by rw [← he, ← h]; simp
  rw [this]; exact (e a).1.2

theorem exists_split (A B : Subgroup Γ) (cA : IsClosed (A : Set Γ)) (cB : IsClosed (B : Set Γ))
    (top : ∀ g, ∃ a ∈ A, ∃ b ∈ B, a * b = g) (bot : ∀ g ∈ A, g ∈ B → IsOfFinOrder g) :
    ∃ (n m : ℕ) (κ : Γ → Fin n ⊕ Fin m → ℤ_[p]), IsCoords κ ∧ (∀ g ∈ A, ∀ i, κ g (.inl i) = 0) ∧
      ∀ g ∈ B, ∀ i, κ g (.inr i) = 0 := by
  obtain ⟨n, α, -, hα, -⟩ := exists_isCoords (p := p) (Γ ⧸ A)
  obtain ⟨m, β, -, hβ, -⟩ := exists_isCoords (p := p) (Γ ⧸ B)
  have zα (g : Γ) (h : g ∈ A) : α g = 0 := by rw [(QuotientGroup.eq_one_iff g).2 h]; exact hα.hom.map_one
  have zβ (g : Γ) (h : g ∈ B) : β g = 0 := by rw [(QuotientGroup.eq_one_iff g).2 h]; exact hβ.hom.map_one
  refine ⟨n, m, fun g => Sum.elim (α g) (β g), ⟨fun a b => ?_, fun z => ?_, fun g h => ?_⟩,
    fun g h => congrFun (zα g h), fun g h => congrFun (zβ g h)⟩
  · funext i; cases i <;> simp [hα.mul, hβ.mul]
  · obtain ⟨x, hx⟩ := (hα.onto.comp QuotientGroup.mk_surjective) (z ∘ .inl)
    obtain ⟨y, hy⟩ := (hβ.onto.comp QuotientGroup.mk_surjective) (z ∘ .inr)
    obtain ⟨a, ha, b, hb, rfl⟩ := top x
    obtain ⟨a', ha', b', hb', rfl⟩ := top y
    refine ⟨a' * b, .trans ?_ (Sum.elim_comp_inl_inr z)⟩
    rw [← hx, ← hy]
    simp [hα.mul, hβ.mul, zα _ ha, zα _ ha', zβ _ hb, zβ _ hb']
  · obtain ⟨i, hi, e⟩ := (hα.ker g (congrArg (· ∘ Sum.inl) h)).exists_pow_eq_one
    obtain ⟨j, hj, e'⟩ := (hβ.ker g (congrArg (· ∘ Sum.inr) h)).exists_pow_eq_one
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at e e'
    exact (bot (g ^ (i * j)) (by rw [pow_mul]; exact A.pow_mem e j) (by rw [pow_mul']; exact B.pow_mem e' i)).of_pow
      (Nat.mul_pos hi hj).ne'

theorem IsCoords.bar_eq {κ : Γ → ι → ℤ_[p]} (h : IsCoords κ) (f : Γ →* Multiplicative ℤ_[p]) {a b : Γ}
    (e : ∀ i, PadicInt.toZMod (κ a i) = PadicInt.toZMod (κ b i)) :
    PadicInt.toZMod (f a).toAdd = PadicInt.toZMod (f b).toAdd := by
  choose z hz using fun i => Fld.Lev.Sd.p_dvd (a := κ a i - κ b i) (by simp [e])
  obtain ⟨c, rfl⟩ := h.onto z
  have : h.hom (a / b / c ^ p) = 1 := by
    rw [map_div, div_eq_one, map_div, map_pow]
    exact (funext fun i => by simpa using hz i : κ a - κ b = p • κ c)
  simpa [sub_eq_zero] using congrArg (fun x => PadicInt.toZMod x.toAdd) (f.isOfFinOrder (h.ker _ this)).eq_one'

theorem mem_closed [DecidableEq ι] (K : Subgroup (Multiplicative (ι → ℤ_[p]))) (c : IsClosed (K : Set (Multiplicative (ι → ℤ_[p]))))
    (z : ι → ℤ_[p]) (h : ∀ i, z i ≠ 0 → .ofAdd (Pi.single i 1) ∈ K) : .ofAdd z ∈ K := by
  rw [← Finset.univ_sum_single z, ofAdd_sum]
  refine K.prod_mem fun i _ => ?_
  by_cases e : z i = 0
  · simp [e]
  refine PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => Multiplicative.ofAdd (Pi.single i a : ι → ℤ_[p]) ∈ K) (z i)
    (c.preimage (continuous_ofAdd.comp (continuous_single (A := fun _ => ℤ_[p]) i))) fun n => ?_
  have := K.pow_mem (h i e) n
  rwa [← ofAdd_nsmul, ← Pi.single_smul, nsmul_one] at this

structure IsSeries (κ : Γ → ι → ℤ_[p]) (Φ : Iwasawa ℤ_[p] Γ →+* MvPowerSeries ι (ZMod p)) : Prop where
  ker : RingHom.ker Φ = gen p Γ
  order : ∀ (n : ℕ) x, x ∈ gen p Γ ⊔ augIdeal ℤ_[p] Set.univ ^ n ↔ n ≤ (Φ x).order
  mem : ∀ (I : Ideal (MvPowerSeries ι (ZMod p))) g, (∀ i, κ g i ≠ 0 → X i ∈ I) → Φ (of ℤ_[p] g - 1) ∈ I
  lin : ∀ g i, coeff (.single i 1) (Φ (of ℤ_[p] g - 1)) = PadicInt.toZMod (κ g i)

open Fld.Lev.Sd in
theorem IsCoords.exists_series {κ : Γ → ι → ℤ_[p]} (h : IsCoords κ) : ∃ Φ, IsSeries κ Φ := by
  classical
  let M := Multiplicative (ι → ℤ_[p])
  let π : Γ →ₜ* M := ⟨h.hom, IsFiniteZpModule.continuous _⟩
  obtain ⟨c, hc : ∀ i, c (of (ZMod p) (.ofAdd (Pi.single i 1))) = _⟩ := exists_coords (ZMod p) (ContinuousMulEquiv.refl M)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Iwasawa ℤ_[p] Γ →+* MvPowerSeries ι (ZMod p), ⇑Φ = c ∘ mapCoeff M PadicInt.toZMod ∘ push ℤ_[p] π :=
    ⟨c.toAlgHom.toRingHom.comp ((mapCoeff M PadicInt.toZMod).comp (push ℤ_[p] π).toRingHom), rfl⟩
  have sπ : Function.Surjective (push ℤ_[p] π) := push_surjective h.onto
  have onto : Function.Surjective Φ := hΦ ▸ c.surjective.comp ((mapCoeff_surjective (ZMod.ringHom_surjective _)).comp sπ)
  have eΦ (g) : Φ (of ℤ_[p] g - 1) = c (of _ (.ofAdd (κ g))) - 1 := by simp [hΦ]; rfl
  have ker : RingHom.ker Φ = gen p Γ := by
    have : tors ℤ_[p] Γ = RingHom.ker (push ℤ_[p] π) := by
      rw [ker_push]
      exact congrArg _ (Set.ext fun g => ⟨fun k => (h.hom.isOfFinOrder k).eq_one', h.ker g⟩)
    ext x
    rw [gen, this, ← Ideal.comap_map_of_surjective' _ sπ, RingHom.mem_ker, hΦ, Function.comp, map_eq_zero_iff _ c.injective,
      Function.comp, ← RingHom.mem_ker, ker_mapCoeff _ (IsNoetherian.noetherian _), PadicInt.ker_toZMod,
      PadicInt.maximalIdeal_eq_span_p]
    simp [Ideal.map_span]
  have mem (I : Ideal (MvPowerSeries ι (ZMod p))) (z : ι → ℤ_[p]) (k : ∀ i, z i ≠ 0 → X i ∈ I) : c (of _ (.ofAdd z)) - 1 ∈ I := by
    simpa using character_eq_one_iff_sub_one_mem.1 (mem_closed _ (isClosed_ker (I.comap c)) z fun i hi => character_eq_one_iff_sub_one_mem.2 (by simpa [hc] using k i hi))
  have one (z : M) : c (of _ z) - 1 ∈ wI (ZMod p) 1 1 := mem _ z.toAdd fun _ _ => X_mem one_ne_zero
  refine ⟨Φ, ker, fun n x => ?_, fun I g k => eΦ g ▸ mem I _ k, fun g i => ?_⟩
  · rw [← ker, sup_comm, ← Ideal.comap_map_of_surjective' _ onto, Ideal.mem_comap, Ideal.map_pow]
    refine ⟨fun k => wI_one_pow_le (w := 1) (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 (aug_le.2 fun g _ => ?_)) n k),
      mem_pow fun i => ?_⟩
    · rw [Ideal.mem_comap, eΦ]; exact one _
    · obtain ⟨g, e⟩ := h.onto (Pi.single i 1)
      have := Ideal.mem_map_of_mem Φ (mem_aug (Set.mem_univ g))
      rwa [eΦ, e, hc, add_sub_cancel_left] at this
  · have := Fld.zpFinite_zmod (p := p)
    let l : M →* Multiplicative (ZMod p) :=
      .mk' (fun z => .ofAdd (coeff (.single i 1) (c (of _ z) - 1) - PadicInt.toZMod (z.toAdd i))) fun a b => by
        have := mem_wI_iff_coeff_eq_zero.1 (wI_one_pow_le (n := 2) ((sq (wI (ZMod p) (1 : ι → ℕ) 1)).ge (Ideal.mul_mem_mul (one a) (one b)))) (.single i 1)
          (by simp [Finsupp.weight_single])
        rw [← ofAdd_add, Multiplicative.ofAdd.apply_eq_iff_eq, toAdd_mul]
        simp only [mul_sub, sub_mul, one_mul, mul_one, map_sub, map_mul, Pi.add_apply, map_add] at this ⊢
        linear_combination this
    rw [eΦ, ← sub_eq_zero]
    refine mem_closed l.ker (isClosed_singleton.preimage (IsFiniteZpModule.continuous l)) (κ g) fun j _ => ?_
    change coeff _ (c _ - 1) - PadicInt.toZMod ((Pi.single j 1 : ι → ℤ_[p]) i) = 0
    simp [hc, coeff_index_single_X, Pi.single_apply]

instance : (gen p Γ).IsPrime :=
  let ⟨_, _, _, h, _⟩ := exists_isCoords Γ; let ⟨Φ, k⟩ := h.exists_series; k.ker ▸ RingHom.ker_isPrime Φ

theorem mem_prod {ι : Type} (V : Finset ι) (A : ι → Set Γ) {x : Iwasawa ℤ_[p] Γ}
    (h : ∀ v ∈ V, ∃ e : Γ →ₜ* Γ, (∀ g, g / e g ∈ A v) ∧ push ℤ_[p] e x ∈ gen p Γ ∧ ∀ u ∈ V, u ≠ v → ∀ g ∈ A u, e g = g) :
    x ∈ gen p Γ ⊔ ∏ v ∈ V, augIdeal ℤ_[p] (A v) := by
  classical
  induction V using Finset.induction with
  | empty => simp
  | insert v V hv ih =>
    have ih := ih fun u hu => (h u (by simp [hu])).imp fun e k => ⟨k.1, k.2.1, fun u hu => k.2.2 u (by simp [hu])⟩
    obtain ⟨e, near, ex, fix⟩ := h v (by simp)
    have sub (c) : c - push ℤ_[p] e c ∈ augIdeal ℤ_[p] (A v) := by
      have := (Pt.univ ℤ_[p] Γ).pull_sub_mem (φ := .id Γ) (ψ := e) (J := augIdeal ℤ_[p] (A v)) (fun g => ?_) c
      · rwa [Pt.pull_id] at this
      have := Ideal.mul_mem_right (of ℤ_[p] (e g)) _ (mem_aug (near g))
      rwa [sub_mul, ← map_mul, div_mul_cancel, one_mul] at this
    obtain ⟨s, es, hs⟩ : ∃ s, ∏ v ∈ V, augIdeal ℤ_[p] (A v) = Ideal.span s ∧ ∀ y ∈ s, push ℤ_[p] e y = y := by
      refine Finset.prod_induction _ (fun I => ∃ s, I = Ideal.span s ∧ ∀ y ∈ s, push ℤ_[p] e y = y) ?_ ⟨{1}, by simp⟩
        fun u hu => ⟨_, rfl, ?_⟩
      · rintro _ _ ⟨s, rfl, hs⟩ ⟨t, rfl, ht⟩
        exact ⟨_, Ideal.span_mul_span s t, by rintro _ ⟨a, ha, b, hb, rfl⟩; simp [hs a ha, ht b hb]⟩
      · rintro _ ⟨g, hg, rfl⟩
        simp [fix u (by simp [hu]) (fun k => hv (k ▸ hu)) g hg]
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 ih
    have ha' := push_mem e (I := ⊥) (J := ⊥) (Ideal.mem_sup_left ha) Ideal.map_bot.le
    rw [sup_bot_eq] at ha'
    refine Submodule.mem_sup.2 ⟨_, add_mem ha (sub_mem ex ha'), b - push ℤ_[p] e b, ?_, by rw [map_add]; ring⟩
    obtain ⟨n, c, z, rfl⟩ := Submodule.mem_span_set'.1 (es.le hb)
    rw [Finset.prod_insert hv, es, map_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [smul_eq_mul, map_mul, hs _ (z i).2, ← sub_mul]
    exact Ideal.mul_mem_mul (sub _) (Ideal.subset_span (z i).2)

end ArtinAllFields.BaseChange₃.ZetaIdealMembership
