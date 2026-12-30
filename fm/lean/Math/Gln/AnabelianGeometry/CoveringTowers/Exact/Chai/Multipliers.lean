import Gln.AnabelianGeometry.CoveringTowers.Exact.Chai.Identity
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Transvection

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.ChaiPart1

open Filter Topology Iwasawa Iwasawa.Rigidity IsLocalRing

variable {p : ℕ} [Fact p.Prime]

theorem mem_of_separates {X : Type} [TopologicalSpace X] [CompactSpace X] {B : Subsemiring C(X, ZMod p)}
    {g : C(X, ZMod p)} (h : ∀ x y, g x ≠ g y → ∃ f ∈ B, f x ≠ f y) : g ∈ B := by
  have hc (f : C(X, ZMod p)) : IsClopen {z : X × X | f z.1 ≠ f z.2} :=
    (isClopen_discrete {z : ZMod p × ZMod p | z.1 ≠ z.2}).preimage (f.prodMap f).continuous
  obtain ⟨s, hs⟩ := (hc g).1.isCompact.elim_finite_subcover _ (fun f : B => (hc f).2)
    fun z hz => by simpa using h _ _ hz
  have hg : (⇑g).FactorsThrough fun x (f : s) => f.1.1 x := fun x y hxy => by_contra fun hne => by
    obtain ⟨f, hf, h⟩ := Set.mem_iUnion₂.1 (@hs (x, y) hne)
    exact h (congrFun hxy ⟨f, hf⟩)
  obtain ⟨G, hG⟩ := (Function.factorsThrough_iff _).1 hg
  obtain ⟨F, -, rfl⟩ := (MvPolynomial.map_restrict_dom_evalₗ (ZMod p) s).ge (Submodule.mem_top (x := G))
  have key (F : MvPolynomial s (ZMod p)) : ∃ f ∈ B, ∀ x, f x = F.eval fun f => f.1.1 x := by
    induction F using MvPolynomial.induction_on with
    | C c => exact ⟨_, natCast_mem B c.val, fun _ => c.natCast_zmod_val.trans (by simp)⟩
    | add _ _ h h' =>
      obtain ⟨⟨f, hf, h⟩, f', hf', h'⟩ := And.intro h h'
      exact ⟨_, add_mem hf hf', by simp [h, h']⟩
    | mul_X _ i h =>
      obtain ⟨f, hf, h⟩ := h
      exact ⟨_, mul_mem hf i.1.2, by simp [h]⟩
  obtain ⟨f, hf, h⟩ := key F
  rwa [show g = f from ContinuousMap.ext fun x => (congrFun hG x).trans (h x).symm]

variable {T : Type} [CommGroup T] [TopologicalSpace T] {P : Ideal (Iwasawa p T)}

variable (P) in
def multipliers : Subsemiring C(T, ZMod p) where
  carrier := {f | ∃ (W : Iwasawa p T →L[ℤ_[p]] Iwasawa p T) (c : T → ℕ), (∀ a ∈ P, W a ∈ P) ∧
    ∀ t, W (of p t) = c t • of p t ∧ f t = c t}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 1, by simp⟩
  add_mem' := fun ⟨W, c, hW, h⟩ ⟨W', c', hW', h'⟩ =>
    ⟨W + W', c + c', fun a ha => add_mem (hW a ha) (hW' a ha), by simp [h, h', add_mul]⟩
  mul_mem' := fun ⟨W, c, hW, h⟩ ⟨W', c', hW', h'⟩ =>
    ⟨W'.comp W, c * c', fun a ha => hW' _ (hW a ha), by simp [h, h', mul_smul, -nsmul_eq_mul]⟩

variable [IsFree p T]

theorem dvd_coeff_proj (hP : P ≠ ⊤) {N : OpenNormalSubgroup T}
    (h : ∀ x y : T, (x : T ⧸ N.toSubgroup) ≠ y → ∃ f ∈ multipliers P, f x ≠ f y) {a : Iwasawa p T}
    (ha : a ∈ P) (z : T ⧸ N.toSubgroup) : (p : ℤ_[p]) ∣ (proj p N a).coeff z := by
  classical
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  obtain ⟨W, c, hW, hc⟩ := mem_of_separates (B := multipliers P)
    (g := .comp ⟨Pi.single z 1, continuous_of_discreteTopology⟩ ⟨_, QuotientGroup.continuous_mk⟩)
    fun x y hxy => h x y fun he => hxy (by simp [he])
  refine (dvd_sub_left (mem_maximalIdeal_iff_dvd.1 (le_maximalIdeal hP (hW a ha)))).1 ?_
  rw [← Ideal.mem_span_singleton]
  refine induction_on a ((IsNoetherianRing.isClosed_ideal _).preimage
    ((continuous_coeff N z).sub (continuous_augmentation.comp W.continuous))) (fun t => ?_)
    fun a b ha hb => by simpa [add_sub_add_comm] using add_mem ha hb
  rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
  simp [(hc t).1, ← (hc t).2, Finsupp.single_apply, Pi.single_apply]

theorem le_of_separates (hP : P ≠ ⊤) {J : Ideal (Iwasawa p T)} (hp : (p : Iwasawa p T) ∈ J)
    (h : ∀ x y, of p (x / y) - 1 ∉ J → ∃ f ∈ multipliers P, f x ≠ f y) : P ≤ J := fun a ha => by
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  have key (I : Ideal (Iwasawa p T)) (hI : J ≤ I) (ho : IsOpen (I : Set (Iwasawa p T))) : a ∈ I := by
    have hN : IsOpen ((character I).ker : Set T) := by
      rw [show ((character I).ker : Set T) = (of p · - 1) ⁻¹' I from Set.ext fun _ => mem_ker_character]
      exact ho.preimage (by fun_prop)
    obtain ⟨b, hb⟩ := exists_proj_eq_smul (dvd_coeff_proj hP (N := ⟨⟨_, hN⟩, inferInstance⟩)
      (fun x y hxy => h x y fun hm => hxy (QuotientGroup.eq_iff_div_mem.2 (mem_ker_character.2 (hI hm)))) ha)
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_character hN, eval, AlgHom.comp_apply, hb,
      ← AlgHom.comp_apply, ← eval, eval_character, Ideal.Quotient.eq_zero_iff_mem, Algebra.smul_def,
      map_natCast]
    exact I.mul_mem_right _ (hI hp)
  refine (isClosed_ideal J).closure_subset
    ((mem_closure_iff_nhds_basis ((isAdic p T).hasBasis_nhds a)).2 fun n _ => ?_)
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1
    (key _ le_sup_left (Submodule.isOpen_mono le_sup_right (isOpen_maximalIdeal_pow p T n)))
  exact ⟨b, hb, -c, neg_mem hc, by simp⟩

omit [IsFree p T] in
theorem charP_quotient_of_mem [P.IsPrime] (hp : (p : Iwasawa p T) ∈ P) : CharP (Iwasawa p T ⧸ P) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 hp)

theorem exists_multiplier [hP : P.IsPrime] (hp : (p : Iwasawa p T) ∈ P) {X : T →ₜ* T}
    (hX : ∀ l : ℕ, ∀ᶠ k : ℕ in atTop, ∃ f : T →ₜ* T, (∀ a ∈ P, Iwasawa.map p f a ∈ P) ∧
      ∀ t, ∃ u, f t = t * (X t * u ^ p ^ l) ^ p ^ k)
    {x y : T} (hxy : character P (X x) ≠ character P (X y)) : ∃ f ∈ multipliers P, f x ≠ f y := by
  classical
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  have := charP_quotient_of_mem hp
  let π := Ideal.Quotient.mk P
  let m := (maximalIdeal (Iwasawa p T)).map π
  have hm : m.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime (le_maximalIdeal hP.ne_top)
  obtain ⟨n, φ, h₀, hφ, h⟩ := exists_form p hm.ne_top (sub_ne_zero.2 hxy)
  have hπ {a} (ha : a ∈ maximalIdeal (Iwasawa p T) ^ n) : π a ∈ m ^ n :=
    Ideal.map_pow π _ n ▸ Ideal.mem_map_of_mem π ha
  obtain ⟨N, hN⟩ := exists_forall_sub_mem ⟨fun t => of p (X t), by fun_prop⟩
    ⟨(maximalIdeal (Iwasawa p T) ^ n).toAddSubgroup, isOpen_maximalIdeal_pow p T n⟩
  have := Fintype.ofFinite (T ⧸ N.toSubgroup)
  let b (z : T ⧸ N.toSubgroup) := of p (X z.out)
  have hb (t : T) : π (b t) - π (of p (X t)) ∈ m ^ n := hπ (hN t)
  have hφb (t : T) : φ (π (b t)) = φ (character P (X t)) := sub_eq_zero.1 (map_sub φ .. ▸ hφ _ (hb t))
  choose W hW using fun z : T ⧸ N.toSubgroup => exists_integral p
    (.comp ⟨Pi.single z 1, continuous_of_discreteTopology⟩ ⟨_, QuotientGroup.continuous_mk⟩ *
      ⟨of p, continuous_of⟩ : C(T, Iwasawa p T))
  replace hW (z) (t : T) : W z (of p t) = if t = z then of p t else 0 := by simp [hW, Pi.single_apply]
  refine ⟨.comp ⟨fun z => φ (π (b z)), continuous_of_discreteTopology⟩ ⟨_, QuotientGroup.continuous_mk⟩,
    ⟨∑ z, (φ (π (b z))).val • W z, fun t => (φ (π (b t))).val, fun a ha => ?_,
      by simp [hW, -nsmul_eq_mul]⟩,
    by simpa [hφb, sub_eq_zero] using h₀⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine Eq.trans (by simp [π, -ZMod.natCast_val]) (h _ (fun z => π (W z a)) (fun z => π (b z)) ?_)
  obtain ⟨l, hl⟩ := (IsFree.eventually_pow_mem (p := p) (((isOpen_maximalIdeal_pow p T n).preimage
    (by fun_prop : Continuous fun t : T => of p t - 1)).mem_nhds (by simp))).exists
  refine (hX l).mono fun k ⟨f, hf, hfX⟩ => ?_
  suffices hs : ∑ z, W z a * b z ^ p ^ k - Iwasawa.map p f a ∈ ((m ^ n) ^ p ^ k).comap π by
    simpa [π, Ideal.Quotient.eq_zero_iff_mem.2 (hf a ha)] using hs
  refine induction_on a ((isClosed_ideal _).preimage
    ((continuous_finsetSum _ fun z _ => (W z).continuous.mul_const _).sub (continuous_map f))) (fun t => ?_)
    fun a b ha hb => by
      simpa only [map_add, add_mul, Finset.sum_add_distrib, add_sub_add_comm] using add_mem ha hb
  obtain ⟨u, hu⟩ := hfX t
  have hbu : π (b t) - π (of p (X t * u ^ p ^ l)) ∈ m ^ n := by
    simpa [mul_sub] using sub_mem (hb t) (Ideal.mul_mem_left _ (π (of p (X t))) (hπ (hl u)))
  simpa [hW, hu, sub_pow_char_pow, mul_sub] using
    Ideal.mul_mem_left _ (π (of p t)) (Ideal.pow_mem_pow hbu (p ^ k))

end MainClauses.AnabelianReciprocity.Tower.Exact.ChaiPart1
