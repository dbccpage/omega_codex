import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Cosets
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Regular

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.CyclicCover

open Iwasawa

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {T T₀ : Type} [CommGroup T] [TopologicalSpace T]
  [CommGroup T₀] [TopologicalSpace T₀] {j : T →ₜ* T₀} {σ : T →ₜ* T} (c : CyclicCover p r j σ)

theorem algHom_ext_of_basis [IsFree p T₀] {ι : Type} [DecidableEq ι] [Finite ι] {x : ι → T}
    (hx : IsBasis p x) {f g : Iwasawa p T →ₐ[ℤ_[p]] Iwasawa p T₀}
    (h : ∀ i, f (of p (x i)) = g (of p (x i))) : f = g :=
  have := hx.isFree
  hx.algHom_ext (continuous_ringHom f.toRingHom) (continuous_ringHom g.toRingHom) h

theorem sub_mem_of_basis {ι : Type} [DecidableEq ι] [Finite ι] {x : ι → T} (hx : IsBasis p x)
    (f : Iwasawa p T →ₐ[ℤ_[p]] Iwasawa p T) {I : Ideal (Iwasawa p T)}
    (h : ∀ i, of p (x i) - f (of p (x i)) ∈ I) (a : Iwasawa p T) : a - f a ∈ I := by
  have := hx.isFree
  refine hx.denseRange_aeval.induction_on (p := fun a => a - f a ∈ I) a
    ((isClosed_ideal I).preimage (continuous_id.sub (continuous_ringHom f.toRingHom))) fun F => ?_
  simp only [← Ideal.Quotient.eq] at h ⊢
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F i hF => simp only [map_mul, hF, MvPolynomial.aeval_X, map_sub, _root_.map_one, h]

include c

theorem isFree_up : IsFree p T := c.isBasis_up.isFree

theorem isFree_down : IsFree p T₀ := c.isBasis_down.isFree

abbrev root : Iwasawa p T₀ := of p (c.down (.inl 0))

abbrev radicand : Iwasawa p T := of p (c.up (.inl 0))

def restrict : T →ₜ* T₀ :=
  have := c.isFree_down
  c.isBasis_up.constr fun i => c.down (i.map id Prod.fst)

def sect : T₀ →ₜ* T :=
  have := c.isFree_up
  c.isBasis_down.constr fun i => c.up (i.map id (·, 0))

variable (p r) in
abbrev NormalIndex := Fin r × {i : ZMod p // i ≠ 0}

def normal (a : NormalIndex p r) : Iwasawa p T :=
  of p (c.up (.inr (a.1, a.2))) - of p (c.up (.inr (a.1, 0)))

def tangent (i : Fin 2 ⊕ Fin r) : Iwasawa p T := of p (c.up (i.map id (·, 0))) - 1

theorem restrict_up (i) : c.restrict (c.up i) = c.down (i.map id Prod.fst) :=
  have := c.isFree_down
  c.isBasis_up.constr_basis _ i

theorem sect_down (i) : c.sect (c.down i) = c.up (i.map id (·, 0)) :=
  have := c.isFree_up
  c.isBasis_down.constr_basis _ i

omit c in
theorem map_pow_succ_apply (n : ℕ) (a : Iwasawa p T) :
    (map p σ ^ (n + 1)) a = map p σ ((map p σ ^ n) a) := by
  rw [pow_succ', AlgHom.mul_apply]

theorem map_deck_pow_inl (n : ℕ) (i : Fin 2) :
    (map p σ ^ n) (of p (c.up (.inl i))) = of p (c.up (.inl i)) := by
  induction n with
  | zero => rfl
  | succ n h => rw [map_pow_succ_apply, h, map_of, c.deck_inl]

theorem map_deck_pow_inr (n : ℕ) (l : Fin r) (i : ZMod p) :
    (map p σ ^ n) (of p (c.up (.inr (l, i)))) = of p (c.up (.inr (l, i + n))) := by
  induction n with
  | zero => simp
  | succ n h => rw [map_pow_succ_apply, h, map_of, c.deck_inr, Nat.cast_succ, add_assoc]

theorem map_deck_pow : map p σ ^ p = 1 := by
  have := c.isFree_up
  refine algHom_ext_of_basis c.isBasis_up ?_
  rintro (i | ⟨l, i⟩)
  · exact c.map_deck_pow_inl p i
  · rw [map_deck_pow_inr, ZMod.natCast_self, add_zero, AlgHom.one_apply]

theorem map_deck_bijective : Function.Bijective (map p σ) := by
  obtain ⟨u, hu⟩ := IsUnit.of_pow_eq_one c.map_deck_pow (NeZero.ne p)
  exact hu ▸ (AlgEquiv.algHomUnitsEquiv _ _ u).bijective

theorem map_map_deck (a : Iwasawa p T) : map p j (map p σ a) = map p j a := by
  have := c.isFree_down
  refine DFunLike.congr_fun (algHom_ext_of_basis c.isBasis_up (f := (map p j).comp (map p σ)) ?_) a
  rintro (i | ⟨l, i⟩) <;> simp [map_of, c.deck_inl, c.deck_inr, c.map_inr]

theorem map_map_deck_pow (n : ℕ) (a : Iwasawa p T) : map p j ((map p σ ^ n) a) = map p j a := by
  induction n with
  | zero => rfl
  | succ n h => rw [map_pow_succ_apply, c.map_map_deck, h]

theorem map_deck_sum (a : Iwasawa p T) :
    map p σ (∑ i ∈ .range p, (map p σ ^ i) a) = ∑ i ∈ .range p, (map p σ ^ i) a := by
  have h := Finset.sum_range_sub (fun i => (map p σ ^ i) a) p
  simpa only [c.map_deck_pow, pow_zero, sub_self, Finset.sum_sub_distrib, sub_eq_zero, map_sum,
    map_pow_succ_apply] using h

theorem exists_norm (a : Iwasawa p T) : ∃ z, map p σ z = z ∧ a ∣ z ∧ map p j z = map p j a ^ p := by
  have hp : p - 1 + 1 = p := Nat.sub_add_cancel NeZero.one_le
  refine ⟨∏ i ∈ .range (p - 1 + 1), (map p σ ^ i) a, ?_,
    Finset.dvd_prod_of_mem (fun i => (map p σ ^ i) a) (a := 0) (by simp), ?_⟩
  · simp only [map_prod, ← map_pow_succ_apply]
    rw [Finset.prod_range_succ, Finset.prod_range_succ', hp, c.map_deck_pow, pow_zero]
  · simp only [map_prod, c.map_map_deck_pow, hp, Finset.prod_const, Finset.card_range]

theorem map_radicand : map p j c.radicand = c.root ^ p := by rw [map_of, c.map_zero, map_pow]

theorem map_restrict_sect (a : Iwasawa p T₀) : map p c.restrict (map p c.sect a) = a := by
  have := c.isFree_down
  refine DFunLike.congr_fun (algHom_ext_of_basis c.isBasis_down
    (f := (map p c.restrict).comp (map p c.sect)) (g := .id _ _) ?_) a
  rintro (i | l) <;> simp [map_of, restrict_up, sect_down]

theorem apply_sect_restrict (t : T) : j (c.sect (c.restrict t)) = j t := by
  have := c.isFree_down
  have := IsFree.t2Space p T₀
  refine DFunLike.congr_fun (c.isBasis_up.hom_ext (f := j.comp (c.sect.comp c.restrict)) ?_) t
  rintro (i | ⟨l, i⟩) <;> simp [restrict_up, sect_down, c.map_inr]

theorem coord_apply_sect (i) (t : T₀) : (c.isBasis_down.coord i (j (c.sect t))).toAdd =
    (if i = .inl 0 then (p : ℤ_[p]) else 1) * (c.isBasis_down.coord i t).toAdd := by
  have h (k) : j (c.sect (c.down k)) = c.down k ^ (if k = .inl 0 then p else 1) := by
    rcases k with k | l
    · fin_cases k <;> simp [sect_down, c.map_zero, c.map_one]
    · simp [sect_down, c.map_inr]
  refine (c.isBasis_down.toAdd_map_eq_sum ((c.isBasis_down.coord i).comp (j.comp c.sect)) t).trans ?_
  simp only [ContinuousMonoidHom.comp_toFun, h, map_pow, toAdd_pow, IsBasis.coord_basis]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (by simp)]
  split_ifs <;> simp_all [mul_comm]

theorem map_sect_restrict (a : Iwasawa p T) :
    map p j (map p c.sect (map p c.restrict a)) = map p j a := by
  rw [map_map, map_map]
  congr 2
  exact ContinuousMonoidHom.ext c.apply_sect_restrict

theorem ker_restrict : RingHom.ker (map p c.restrict) = RingHom.ker (map p j) := by
  have := c.isFree_down
  obtain ⟨_, _, _⟩ := IsFree.profinite p T₀
  have h : Function.Injective (j.comp c.sect) := fun s t h => c.isBasis_down.ext_coord fun i => by
    have e := c.coord_apply_sect i s
    rw [show j (c.sect s) = j (c.sect t) from h, coord_apply_sect] at e
    exact (mul_left_cancel₀ (by split_ifs <;> simp [NeZero.ne p]) e).symm
  ext a
  rw [RingHom.mem_ker, RingHom.mem_ker, ← c.map_sect_restrict a, map_map j,
    map_eq_zero_iff _ (map_injective h)]

theorem map_normal (a) : map p j (c.normal a) = 0 := by simp [normal, map_of, c.map_inr]

theorem sub_mem_span_normal (i) :
    of p (c.up i) - of p (c.up (i.map id fun a => (a.1, 0))) ∈ Ideal.span (Set.range c.normal) := by
  rcases i with i | ⟨l, i⟩
  · simp
  by_cases hi : i = 0
  · simp [hi]
  · exact Ideal.subset_span ⟨(l, ⟨i, hi⟩), rfl⟩

theorem span_normal : Ideal.span (Set.range c.normal) = RingHom.ker (map p j) := by
  refine le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 c.map_normal)) fun a ha => ?_
  rw [← c.ker_restrict, RingHom.mem_ker] at ha
  have h := sub_mem_of_basis c.isBasis_up ((map p c.sect).comp (map p c.restrict))
    (I := Ideal.span (Set.range c.normal)) (fun i => by
      simpa [map_of, restrict_up, sect_down, Function.comp_def] using! c.sub_mem_span_normal i) a
  rwa [AlgHom.comp_apply, ha, _root_.map_zero, sub_zero] at h

theorem normal_eq (a) : c.normal a = (map p σ ^ a.2.1.val) (of p (c.up (.inr (a.1, 0)))) -
    of p (c.up (.inr (a.1, 0))) := by
  rw [map_deck_pow_inr, zero_add, ZMod.natCast_zmod_val, normal]

theorem span_deck_sub : Ideal.span (Set.range fun a => map p σ a - a) = RingHom.ker (map p j) := by
  refine le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 fun a => by simp [c.map_map_deck])) ?_
  have h (n : ℕ) (b : Iwasawa p T) :
      (map p σ ^ n) b - b ∈ Ideal.span (Set.range fun a => map p σ a - a) := by
    induction n with
    | zero => simp
    | succ n h =>
      rw [map_pow_succ_apply, ← sub_add_sub_cancel _ ((map p σ ^ n) b)]
      exact add_mem (Ideal.subset_span ⟨_, rfl⟩) h
  rw [← c.span_normal, Ideal.span_le, Set.range_subset_iff]
  exact fun a => c.normal_eq a ▸ h _ _

theorem span_normal_tangent :
    Ideal.span (Set.range (Sum.elim c.normal c.tangent)) = augmentationIdeal p T := by
  refine le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 ?_)) ?_
  · rintro (a | i) <;> simp [normal, tangent, mem_augmentationIdeal, augmentation_of]
  rw [← c.isBasis_up.span_of_sub_one, Ideal.span_le, Set.range_subset_iff, Set.Sum.elim_range,
    Ideal.span_union]
  intro i
  rw [← sub_add_sub_cancel _ (of p (c.up (i.map id fun a => (a.1, 0))))]
  exact Submodule.add_mem_sup (c.sub_mem_span_normal i)
    (Ideal.subset_span ⟨i.map id Prod.fst, by cases i <;> rfl⟩)

theorem ker_le_augmentationIdeal : RingHom.ker (map p j) ≤ augmentationIdeal p T := by
  rw [← c.span_normal, ← c.span_normal_tangent, Set.Sum.elim_range]
  exact Ideal.span_mono Set.subset_union_left

omit c in
theorem card_normalIndex : Fintype.card (NormalIndex p r) = r * (p - 1) := by simp

theorem isRegularSystem [IsFree p T] : IsRegularSystem fun o : Option _ =>
    o.elim (p : Iwasawa p T) (Sum.elim c.normal c.tangent) := by
  constructor
  · rw [Option.range_eq, Ideal.span_insert, maximalIdeal_eq_span_sup, ← c.span_normal_tangent]
    rfl
  · rw [c.isBasis_up.ringKrullDim_eq, Fintype.card_option, Fintype.card_sum, card_normalIndex]
    congr 2
    have : r * p = r * (p - 1) + r := by rw [← Nat.mul_add_one, Nat.sub_add_cancel NeZero.one_le]
    simp
    omega

theorem isRegularFamily_option :
    IsRegularFamily (Iwasawa p T) fun o : Option _ => o.elim (p : Iwasawa p T) c.normal := by
  have := c.isFree_up
  convert c.isRegularSystem.isRegularFamily.comp (Option.map_injective Sum.inl_injective) with o
  cases o <;> rfl

theorem isRegularFamily_normal : IsRegularFamily (Iwasawa p T) c.normal := by
  simpa only [Function.comp_def, Option.elim_some] using
    c.isRegularFamily_option.comp (Option.some_injective (NormalIndex p r))

theorem nonempty_quotientEquiv : Nonempty (Iwasawa p T ⧸ RingHom.ker (map p j) ≃+* Iwasawa p T₀) :=
  ⟨(Ideal.quotEquivOfEq c.ker_restrict.symm).trans (Ideal.quotientKerAlgEquivOfSurjective
    (f := map p c.restrict) fun a => ⟨_, c.map_restrict_sect a⟩).toRingEquiv⟩

theorem isPrime_ker : (RingHom.ker (map p j)).IsPrime :=
  have := c.isFree_down
  RingHom.ker_isPrime _

theorem isRegularLocalRing_quotient : IsRegularLocalRing (Iwasawa p T ⧸ RingHom.ker (map p j)) :=
  have := c.isFree_down
  .of_ringEquiv c.nonempty_quotientEquiv.some.symm

theorem sum_deck_normal (a) : ∑ i ∈ .range p, (map p σ ^ i) (c.normal a) = 0 := by
  have h (n : ℕ) (b : Iwasawa p T) :
      ∑ i ∈ .range p, (map p σ ^ i) ((map p σ ^ n) b) = ∑ i ∈ .range p, (map p σ ^ i) b := by
    simp only [← AlgHom.mul_apply, pow_mul_comm _ _ n]
    simp only [AlgHom.mul_apply, ← map_sum]
    rw [AlgHom.coe_pow]
    exact Function.iterate_fixed (c.map_deck_sum b) n
  simp only [normal_eq, map_sub, Finset.sum_sub_distrib, h, sub_self]

theorem sum_deck_mem_sq {a : Iwasawa p T} (h : map p j a = 0) :
    ∑ i ∈ .range p, (map p σ ^ i) a ∈ RingHom.ker (map p j) ^ 2 := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 (c.span_normal.ge h)
  simp only [map_sum, map_mul]
  rw [Finset.sum_comm]
  refine sum_mem fun k _ => ?_
  have e : ∑ i ∈ .range p, (map p σ ^ i) (b k) * (map p σ ^ i) (c.normal k) =
      ∑ i ∈ .range p, ((map p σ ^ i) (b k) - b k) * (map p σ ^ i) (c.normal k) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_deck_normal, mul_zero, sub_zero]
  rw [e, pow_two]
  refine sum_mem fun i _ => Ideal.mul_mem_mul ?_ ?_ <;>
    simp only [RingHom.mem_ker, map_sub, c.map_map_deck_pow, sub_self, map_normal]

theorem eq_augmentationIdeal {I : Ideal (Iwasawa p T)} (hσ : ∀ a ∈ I, map p σ a ∈ I)
    (h : I ⊔ RingHom.ker (map p j) = augmentationIdeal p T) : I = augmentationIdeal p T := by
  have := c.isFree_up
  refine le_antisymm (le_sup_left.trans h.le) (Submodule.le_of_le_smul_of_le_jacobson_bot
    (IsNoetherian.noetherian _) (IsLocalRing.maximalIdeal_le_jacobson ⊥) ?_)
  set W := I ⊔ IsLocalRing.maximalIdeal (Iwasawa p T) • augmentationIdeal p T
  have hmul {x y} (hx : x ∈ IsLocalRing.maximalIdeal _) (hy : y ∈ augmentationIdeal p T) : x * y ∈ W :=
    Ideal.mem_sup_right (Ideal.mul_mem_mul hx hy)
  have hW : W ≤ W.comap (map p σ) := sup_le (fun a ha => Ideal.mem_sup_left (hσ a ha))
    (Ideal.mul_le.2 fun x hx y hy => by
      rw [Ideal.mem_comap, map_mul]
      exact hmul (by rwa [mem_maximalIdeal_iff_dvd, augmentation_map, ← mem_maximalIdeal_iff_dvd])
        (by rwa [mem_augmentationIdeal, augmentation_map]))
  let D : Module.End ℤ_[p] (Iwasawa p T) := (map p σ).toLinearMap - 1
  have hD (a) : D a = map p σ a - a := rfl
  have hJ (a) (ha : a ∈ Ideal.span (Set.range fun a => map p σ a - a)) : ∃ b, a - D b ∈ W := by
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨b, rfl⟩ := ha; exact ⟨b, by simp [hD]⟩
    | zero => exact ⟨0, by simp⟩
    | add a a' _ _ ha ha' =>
      obtain ⟨b, hb⟩ := ha
      obtain ⟨b', hb'⟩ := ha'
      exact ⟨b + b', by rw [map_add, add_sub_add_comm]; exact add_mem hb hb'⟩
    | smul x a hm ha =>
      obtain ⟨b, hb⟩ := ha
      refine ⟨augmentation p T x • b, ?_⟩
      convert add_mem (hmul ((augmentationIdeal_lt_maximalIdeal p T).le (sub_augmentation_mem x))
        (c.ker_le_augmentationIdeal (c.span_deck_sub.le hm)))
        (W.mul_mem_left (algebraMap _ _ (augmentation p T x)) hb) using 1
      rw [map_smul, smul_eq_mul, Algebra.smul_def]
      ring
  have key (n : ℕ) : ∀ a ∈ augmentationIdeal p T, ∃ b, a - (D ^ n) b ∈ W := by
    induction n with
    | zero => exact fun a _ => ⟨a, by simp⟩
    | succ n ih =>
      intro a ha
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (h.ge ha)
      obtain ⟨b, hb⟩ := hJ y (c.span_deck_sub.ge hy)
      obtain ⟨d, hd⟩ := ih _ (sub_augmentation_mem b)
      refine ⟨d, ?_⟩
      convert add_mem (add_mem (Ideal.mem_sup_left hx) hb) (sub_mem (Ideal.mem_comap.1 (hW hd)) hd)
        using 1
      simp only [pow_succ', Module.End.mul_apply, hD, map_sub, AlgHom.commutes]
      ring
  intro a ha
  obtain ⟨b, hb⟩ := key p a ha
  obtain ⟨E, hE⟩ := (Commute.one_right D).exists_add_pow_prime_eq (Fact.out : p.Prime)
  have e : ((D + 1) ^ p) b = b := by
    rw [sub_add_cancel, Module.End.pow_apply]
    exact (congrFun (AlgHom.coe_pow (map p σ) p) b).symm.trans (by rw [c.map_deck_pow]; rfl)
  simp only [hE, one_pow, mul_one, LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply,
    Module.End.natCast_apply, nsmul_eq_mul] at e
  convert sub_mem hb (hmul (p_mem_maximalIdeal p T) (y := D (E b))
    (by simp [hD, mem_augmentationIdeal, augmentation_map])) using 1
  linear_combination e

theorem exists_sum_root (b : Iwasawa p T₀) :
    ∃ a : Fin p → Iwasawa p T, ∑ i, map p j (a i) * c.root ^ (i : ℕ) = b := by
  have := c.isFree_up
  have := c.isFree_down
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  obtain ⟨_, _, _⟩ := IsFree.profinite p T₀
  simp only [← map_pow]
  refine exists_sum_map_mul_of j (fun x => ?_) b
  obtain ⟨n, hn, h⟩ := PadicInt.exists_mem_range (c.isBasis_down.coord (.inl 0) x).toAdd
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  obtain ⟨m, hm⟩ := h
  refine ⟨⟨n, hn⟩, c.sect (c.isBasis_down.equiv.symm (.ofAdd fun i =>
    if i = .inl 0 then m else (c.isBasis_down.coord i x).toAdd)), c.isBasis_down.ext_coord fun i => ?_⟩
  rw [map_mul, toAdd_mul, coord_apply_sect, map_pow, toAdd_pow, IsBasis.coord_basis,
    IsBasis.toAdd_coord, ContinuousMulEquiv.apply_symm_apply]
  by_cases hi : i = .inl 0 <;> simp [hi, ← hm]

theorem map_eq_zero_of_sum_root {a : Fin p → Iwasawa p T}
    (h : ∑ i, map p j (a i) * c.root ^ (i : ℕ) = 0) (i : Fin p) : map p j (a i) = 0 := by
  have := c.isFree_up
  have := c.isFree_down
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  obtain ⟨_, _, _⟩ := IsFree.profinite p T₀
  simp only [← map_pow] at h
  refine map_eq_zero_of_sum_map_mul_of j (fun k k' y e => ?_) h i
  rw [← c.apply_sect_restrict] at e
  have e := congrArg (fun t => PadicInt.toZMod (c.isBasis_down.coord (.inl 0) t).toAdd) e
  simp only [map_mul, toAdd_mul, coord_apply_sect, map_pow, toAdd_pow, IsBasis.coord_basis] at e
  have e : ((k : ℕ) : ZMod p) = (k' : ℕ) := by simpa using e
  exact Fin.ext (CharP.natCast_injOn_Iio (ZMod p) p k.2 k'.2 e)

theorem exists_basis {Y : Type*} [CommRing Y] [Algebra Y (Iwasawa p T₀)]
    (hi : Function.Injective (algebraMap Y (Iwasawa p T₀)))
    (hr : Set.range (algebraMap Y (Iwasawa p T₀)) = Set.range (map p j)) :
    ∃ b : Module.Basis (Fin p) Y (Iwasawa p T₀), ∀ i, b i = c.root ^ (i : ℕ) := by
  refine ⟨.mk (v := fun i : Fin p => c.root ^ (i : ℕ)) (Fintype.linearIndependent_iff.2 fun y hy i => ?_)
    fun b _ => ?_, by simp⟩
  · choose a ha using fun i => hr.le ⟨y i, rfl⟩
    rw [← map_eq_zero_iff _ hi, ← ha]
    exact c.map_eq_zero_of_sum_root (by simpa only [ha, Algebra.smul_def] using hy) i
  · obtain ⟨a, rfl⟩ := c.exists_sum_root b
    choose y hy using fun i => hr.ge ⟨a i, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨y, by simp only [Algebra.smul_def, hy]⟩

theorem finite : (map p j).toRingHom.Finite :=
  let := (map p j).toRingHom.toAlgebra
  Module.Finite.of_surjective (Fintype.linearCombination (Iwasawa p T) fun i : Fin p => c.root ^ (i : ℕ))
    c.exists_sum_root

theorem exists_dvd_pow_sub (b : Iwasawa p T₀) : ∃ a, (p : Iwasawa p T₀) ∣ b ^ p - map p j a := by
  obtain ⟨a, rfl⟩ := c.exists_sum_root b
  refine Finset.sum_induction _ (fun b => ∃ a, (p : Iwasawa p T₀) ∣ b ^ p - map p j a) ?_
    ⟨0, by simp [NeZero.ne p]⟩ fun i _ => ⟨a i ^ p * c.radicand ^ (i : ℕ), 0, ?_⟩
  · rintro x y ⟨a, u, hu⟩ ⟨b, v, hv⟩
    obtain ⟨w, hw⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) x y
    exact ⟨a + b, u + v + x * y * w, by rw [map_add]; linear_combination hu + hv + hw⟩
  · rw [map_mul, map_pow, map_pow, map_radicand]
    ring

theorem exists_invariant_dvd_pow_sub (b : Iwasawa p T₀) :
    ∃ z, map p σ z = z ∧ (p : Iwasawa p T₀) ∣ b ^ p ^ 2 - map p j z := by
  obtain ⟨a, ha⟩ := c.exists_dvd_pow_sub b
  obtain ⟨z, hz, -, e⟩ := c.exists_norm a
  exact ⟨z, hz, by rw [e, pow_two, pow_mul]; exact ha.trans (sub_dvd_pow_sub_pow _ _ _)⟩

theorem le_of_comap_le {q q' : Ideal (Iwasawa p T₀)} [q'.IsPrime] (hp : (p : Iwasawa p T₀) ∈ q')
    (h : q.comap (map p j) ≤ q'.comap (map p j)) : q ≤ q' := by
  let := (map p j).toRingHom.toAlgebra
  have : Module.Finite (Iwasawa p T) (Iwasawa p T₀) := c.finite
  obtain ⟨Q, hQ, -, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (q'.comap (map p j)) q h
  have e (a) : map p j a ∈ Q ↔ map p j a ∈ q' := SetLike.ext_iff.1 e a
  have hpQ : (p : Iwasawa p T₀) ∈ Q := by simpa [hp] using e p
  intro b hb
  obtain ⟨a, ha⟩ := c.exists_dvd_pow_sub b
  have ha' := (Q.sub_mem_iff_right (Q.pow_mem_of_mem (hQ hb) p (NeZero.pos p))).1 (Q.mem_of_dvd ha hpQ)
  exact ‹q'.IsPrime›.mem_of_pow_mem p ((q'.sub_mem_iff_left ((e a).1 ha')).1 (q'.mem_of_dvd ha hp))

theorem exists_dvd_map {q : Ideal (Iwasawa p T₀)} [q.IsPrime] (hp : (p : Iwasawa p T₀) ∈ q)
    {b : Iwasawa p T₀} (hb : b ∉ q) : ∃ s, map p σ s = s ∧ map p j s ∉ q ∧ b ∣ map p j s := by
  obtain ⟨a, ha, hq⟩ := Set.not_subset.1 fun h : (Ideal.span {b}).comap (map p j) ≤ q.comap (map p j) =>
    hb (c.le_of_comap_le hp h (Ideal.mem_span_singleton_self b))
  obtain ⟨z, hz, hd, e⟩ := c.exists_norm a
  exact ⟨z, hz, fun h => hq (‹q.IsPrime›.mem_of_pow_mem p (e ▸ h)),
    (Ideal.mem_span_singleton.1 ha).trans (map_dvd _ hd)⟩

end MainClauses.AnabelianReciprocity.Tower.CyclicCover
