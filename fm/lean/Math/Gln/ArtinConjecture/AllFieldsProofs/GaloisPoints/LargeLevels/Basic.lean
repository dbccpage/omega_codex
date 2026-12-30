import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.YLevel2
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime} {S T : F.Lev} {𝒮 : Set F.Prime} {U : Set F.G} {Φ : F.Lev → Prop}

theorem frob_spec (v : F.Prime) : v.place.IsFrob F.G (frob v) := by
  obtain ⟨φ, h⟩ := Place.exists_isFrob F.K v.place
  exact Classical.epsilon_spec (p := fun g : F.G => v.place.IsFrob F.G g) ⟨⟨φ, h.mem⟩, h⟩

theorem frob_eps (h : Deep v) : F.ε (frob v) = 1 :=
  ((frob_spec v).isDeep_iff h.1.not_mem_pPlaces).1 h

theorem off_anti (h : S ≤ T) {g : F.G} (hg : g ∈ inertiaOff F.G T.set) : g ∈ inertiaOff F.G S.set := by
  obtain ⟨w, hw, hg⟩ := hg
  exact ⟨w, fun a => hw (h a), hg⟩

theorem mul_ramKer (t : IsTest S U) {g y : F.G} (hg : g ∈ U) (hy : (y : 𝔾 p) ∈ ramKer F.G S.set) : g * y ∈ U := by
  have key : ∀ x ∈ Subgroup.closure {y : 𝔾 p | ∃ w ∉ S.set, ∃ g ∈ F.G, ∃ x ∈ w.I ⊓ F.G, y = g * x * g⁻¹},
      ∃ h : x ∈ F.G, ∀ u ∈ U, u * ⟨x, h⟩ ∈ U ∧ u * ⟨x, h⟩⁻¹ ∈ U := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨w, hw, a, ha, i, hi, rfl⟩ := hx
      have hm : a • w ∉ S.set := fun e => hw ((S.isLevel.stable.smul_mem_iff ha).1 e)
      have hI : a * i * a⁻¹ ∈ (a • w).I := Place.conj_mem_I_smul.2 hi.1
      refine ⟨mul_mem (mul_mem ha hi.2) (inv_mem ha), fun u hu =>
        ⟨t.level u hu _ ⟨_, hm, hI⟩, t.level u hu _ ⟨_, hm, ?_⟩⟩⟩
      exact inv_mem hI
    | one =>
      refine ⟨one_mem _, fun u hu => ?_⟩
      have e : (⟨1, one_mem _⟩ : F.G) = 1 := rfl
      rw [e, inv_one, mul_one]
      exact ⟨hu, hu⟩
    | mul x z _ _ ihx ihz =>
      obtain ⟨hx, a⟩ := ihx
      obtain ⟨hz, b⟩ := ihz
      refine ⟨mul_mem hx hz, fun u hu => ?_⟩
      have e : (⟨x * z, mul_mem hx hz⟩ : F.G) = ⟨x, hx⟩ * ⟨z, hz⟩ := rfl
      rw [e, mul_inv_rev, ← mul_assoc, ← mul_assoc]
      exact ⟨(b _ (a u hu).1).1, (a _ (b u hu).2).2⟩
    | inv x _ ih =>
      obtain ⟨hx, a⟩ := ih
      refine ⟨inv_mem hx, fun u hu => ?_⟩
      have e : (⟨x⁻¹, inv_mem hx⟩ : F.G) = ⟨x, hx⟩⁻¹ := rfl
      rw [e, inv_inv]
      exact ⟨(a u hu).2, (a u hu).1⟩
  obtain ⟨V, hV, hU⟩ := isOpen_induced_iff.1 t.isOpen
  have hgV : (g : 𝔾 p) ∈ V := by rw [← hU] at hg; exact hg
  have hO : IsOpen {x : 𝔾 p | (g : 𝔾 p) * y * x⁻¹ ∈ V} := hV.preimage (by fun_prop)
  obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 hy _ hO (by simpa using hgV)
  obtain ⟨hx, a⟩ := key x hx2
  have h1 : g * y * (⟨x, hx⟩ : F.G)⁻¹ ∈ U := by rw [← hU]; exact hx1
  simpa using (a _ h1).1

theorem rich_univ (F : Fld E) : IsFrobeniusDense (Set.univ : Set F.Prime) := by
  intro S U t
  obtain ⟨g, hg, hε⟩ := t.meets
  obtain ⟨q, hq, hD, -, hS, hr, he, -, -⟩ := chebotarev (K := F.K) S.isLevel.toIsPrimeSet g.2 (𝓜 := ∅) Set.countable_empty
  have hm : F.mover q.w ∈ F.G := F.mover_mem q.w
  have hp : (F.prime q.w).place = F.mover q.w • q.w := (F.mover_smul q.w).symm
  have hdeep0 : q.w.IsDeep F.G := (hq.isFrob.isDeep_iff hq.moving.not_mem_pPlaces).2 (he.trans hε)
  have hdeep : (F.prime q.w).place.IsDeep F.G := hp ▸ hdeep0.smul hm
  have hnot : (F.prime q.w).place ∉ S.set := hp ▸ hS _
  refine ⟨F.prime q.w, Set.mem_univ _, ⟨fun h => hnot (S.mem_primes.1 h), hdeep, ?_⟩, ?_⟩
  · intro x hx
    rw [hp, Place.mem_D_smul] at hx
    have := mul_mem (mul_mem hm (hD hx)) (inv_mem hm)
    simpa [mul_assoc] using this
  · have hf : (F.prime q.w).place.IsFrob F.G (F.mover q.w * q.φ * (F.mover q.w)⁻¹) := hp ▸ hq.isFrob.smul hm
    let m : F.G := ⟨F.mover q.w, hm⟩
    let φ : F.G := ⟨q.φ, hq.isFrob.mem⟩
    have h1 : φ ∈ U := by
      have := mul_ramKer t hg (y := g⁻¹ * φ) hr
      simpa using this
    have h2 := t.conj φ h1 m
    have h3 := hf.isFrob_iff.1 (frob_spec (F.prime q.w))
    have h4 := t.level _ h2 ((m * φ * m⁻¹)⁻¹ * frob (F.prime q.w)) ⟨_, hnot, h3.1⟩
    rwa [mul_inv_cancel_left] at h4

theorem test_level (t : IsTest S U) (h : S ≤ T) : IsTest T U :=
  ⟨t.isOpen, t.conj, fun g hg x hx => t.level g hg x (off_anti h hx), t.meets⟩

theorem fresh_of_le (h : Fresh v T) (l : S ≤ T) : Fresh v S :=
  ⟨fun a => h.notMem (T.mem_primes.2 (l (S.mem_primes.1 a))), h.deep, h.split⟩

theorem rich_sep_fresh (h : IsFrobeniusDense 𝒮) (S : F.Lev) : IsFrobeniusDense {w ∈ 𝒮 | Fresh w S} := by
  intro S' U t
  obtain ⟨w, hw, f, hU⟩ := h (S ⊔ S') U (test_level t le_sup_right)
  exact ⟨w, ⟨hw, fresh_of_le f le_sup_left⟩, fresh_of_le f le_sup_right, hU⟩

theorem rich_sep_frob_mem_of_dense (h : IsFrobeniusDense 𝒮) (t : IsTest S U) (hd : {g | F.ε g = 1} ⊆ closure {g ∈ U | F.ε g = 1}) :
    IsFrobeniusDense {w ∈ 𝒮 | frob w ∈ U} := by
  intro S' U' t'
  have a := test_level (T := S ⊔ S') t le_sup_left
  have a' := test_level (T := S ⊔ S') t' le_sup_right
  obtain ⟨g, hg, he⟩ := t'.meets
  obtain ⟨x, hx', hx, hxe⟩ := mem_closure_iff.1 (hd he) U' t'.isOpen hg
  have tt : IsTest (S ⊔ S') (U ∩ U') := ⟨t.isOpen.inter t'.isOpen, fun g hg k => ⟨t.conj g hg.1 k, t'.conj g hg.2 k⟩,
    fun g hg k hk => ⟨a.level g hg.1 k hk, a'.level g hg.2 k hk⟩, x, ⟨hx, hx'⟩, hxe⟩
  obtain ⟨w, hw, f, hU⟩ := h _ _ tt
  exact ⟨w, ⟨hw, hU.1⟩, fresh_of_le f le_sup_right, hU.2⟩

theorem exists_pow_mem_nhds {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (g : G) {N : Set G} (hN : N ∈ nhds (1 : G)) : ∃ n : ℕ, 0 < n ∧ g ^ n ∈ N := by
  obtain ⟨c, hc⟩ := exists_clusterPt_of_compactSpace (Filter.map (fun n : ℕ => g ^ n) Filter.atTop)
  have hm : Filter.Tendsto (fun q : G × G => q.1⁻¹ * q.2) (nhds (c, c)) (nhds 1) := by
    have hc : Continuous (fun q : G × G => q.1⁻¹ * q.2) := by fun_prop
    simpa using hc.tendsto (c, c)
  obtain ⟨W, hW, W', hW', hWW⟩ := mem_nhds_prod_iff.1 (hm hN)
  have hfr : ∀ n₀ : ℕ, ∃ n, n₀ ≤ n ∧ g ^ n ∈ W ∩ W' := Filter.frequently_atTop.1
    ((mapClusterPt_iff_frequently (u := fun n : ℕ => g ^ n)).1 hc _ (Filter.inter_mem hW hW'))
  obtain ⟨a, -, ha⟩ := hfr 0
  obtain ⟨b, hab, hb⟩ := hfr (a + 1)
  refine ⟨b - a, by omega, ?_⟩
  have := hWW (Set.mk_mem_prod ha.1 hb.2)
  rw [Set.mem_preimage] at this
  convert this using 1
  rw [eq_inv_mul_iff_mul_eq, ← pow_add, Nat.add_sub_cancel' (by omega)]

theorem rich_sep_char_frob_ne_one (h : IsFrobeniusDense 𝒮) {M : Type} [CommMonoid M] (χ : F.G →* M) (hc : IsClosed {g | χ g = 1})
    (hu : ∀ g ∈ inertiaOff F.G S.set, χ g = 1) (hΓ : ∃ g, F.ε g = 1 ∧ ¬ IsOfFinOrder (χ g)) :
    IsFrobeniusDense {w ∈ 𝒮 | χ (frob w) ≠ 1} := by
  intro S' U' t'
  have a' := test_level (T := S ⊔ S') t' le_sup_right
  obtain ⟨g', hg', he'⟩ := t'.meets
  obtain ⟨g₀, he₀, h₀⟩ := hΓ
  have meet : ∃ g ∈ U' ∩ {g | χ g ≠ 1}, F.ε g = 1 := by
    by_cases hχ : χ g' = 1
    · have hN : {x : F.G | g' * x ∈ U'} ∈ nhds (1 : F.G) :=
        (t'.isOpen.preimage (continuous_const_mul g')).mem_nhds (by simpa using hg')
      obtain ⟨n, hn, hmem⟩ := exists_pow_mem_nhds g₀ hN
      refine ⟨g' * g₀ ^ n, ⟨hmem, fun e => h₀ (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩)⟩, by simp [he', he₀]⟩
      simpa [hχ] using e
    · exact ⟨g', ⟨hg', hχ⟩, he'⟩
  have tt : IsTest (S ⊔ S') (U' ∩ {g | χ g ≠ 1}) := by
    refine ⟨t'.isOpen.inter hc.isOpen_compl, fun g hg k => ⟨t'.conj g hg.1 k, ?_⟩,
      fun g hg k hk => ⟨a'.level g hg.1 k hk, ?_⟩, meet⟩
    · show χ (k * g * k⁻¹) ≠ 1
      rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
      exact hg.2
    · show χ (g * k) ≠ 1
      rw [map_mul, hu k (off_anti le_sup_left hk), mul_one]
      exact hg.2
  obtain ⟨w, hw, f, hU⟩ := h _ _ tt
  exact ⟨w, ⟨hw, hU.2⟩, fresh_of_le f le_sup_right, hU.1⟩

theorem exists_add (S : F.Lev) (hS : S.IsDeep) (Q : Finset F.Prime) (hQ : ∀ w ∈ Q, Deep w) :
    ∃ T : F.Lev, S ≤ T ∧ T.IsDeep ∧ ∀ w, w ∈ T.primes ↔ w ∈ S.primes ∨ w ∈ Q := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨S, le_rfl, hS, by simp⟩
  | insert a Q _ ih =>
    obtain ⟨T, h1, h2, h3⟩ := ih fun w hw => hQ w (Finset.mem_insert_of_mem hw)
    refine ⟨T.add a.place, h1.trans (T.le_add _), h2.of_deepLE (T.deepLE_add (hQ a (Finset.mem_insert_self _ _))), fun w => ?_⟩
    rw [Fld.Lev.primes_add, Fld.prime_place, Finset.mem_insert, h3, Finset.mem_insert]
    tauto

theorem le_of_primes (h : S.primes ⊆ T.primes) : S ≤ T := fun _ hu =>
  T.prime_mem_primes.1 (h (S.prime_mem_primes.2 hu))

theorem primes_of_le (h : S ≤ T) : S.primes ⊆ T.primes := fun _ hu => T.mem_primes.2 (h (S.mem_primes.1 hu))

theorem exists_level (h : IsFrobeniusDense 𝒮) (hS : S.IsDeep) (H : ∀ᶠ T in big F, Φ T) :
    ∃ T, S ≤ T ∧ T.IsDeep ∧ (∀ w ∈ T.primes, w ∉ S.primes → w ∈ 𝒮) ∧ ∀ T', T ≤ T' → T'.IsDeep → Φ T' := by
  obtain ⟨Q, hQ, H'⟩ := H 𝒮 h
  obtain ⟨T, h1, h2, h3⟩ := exists_add S hS Q fun w hw => (hQ w hw).2
  exact ⟨T, h1, h2, fun w hw hn => (hQ w (((h3 w).1 hw).resolve_left hn)).1,
    fun T' l d => H' T' d fun w hw => primes_of_le l ((h3 w).2 (.inr hw))⟩

theorem big_bind (H : ∀ᶠ T in big F, S ≤ T → ∀ᶠ T' in big F, T ≤ T' → Φ T') : ∀ᶠ T in big F, S ≤ T → Φ T := by
  classical
  intro 𝒮 r
  obtain ⟨Q, hQ, H'⟩ := H 𝒮 r
  by_cases hS : S.IsDeep
  · obtain ⟨T₀, h1, h2, h3⟩ := exists_add S hS Q fun w hw => (hQ w hw).2
    obtain ⟨Q', hQ', H''⟩ := H' T₀ h2 (fun w hw => (h3 w).2 (.inr hw)) h1 𝒮 r
    refine ⟨Q ∪ Q', Finset.forall_mem_union.2 ⟨hQ, hQ'⟩, fun T d l hST => ?_⟩
    refine H'' T d (Finset.union_subset_right l) (le_of_primes fun w hw => ?_)
    exact ((h3 w).1 hw).elim (fun a => primes_of_le hST a) fun a => Finset.union_subset_left l a
  · exact ⟨∅, by simp, fun T d _ hST => (hS fun w hw => d w (hST hw)).elim⟩

theorem neBot (F : Fld E) : (big F).NeBot := by
  refine Filter.neBot_iff.2 fun e => ?_
  have h : (∅ : Set F.Lev) ∈ big F := Filter.empty_mem_iff_bot.2 e
  obtain ⟨Q, hQ, H⟩ := h Set.univ (rich_univ F)
  obtain ⟨T, -, h2, h3⟩ := exists_add (wildLev F) (fun _ => .inl) Q fun w hw => (hQ w hw).2
  exact (H T h2 fun w hw => (h3 w).2 (.inr hw)).elim

theorem eventually_detects {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (K : F.G → Submodule k V) (h : ∀ y : V, y ≠ 0 → ∃ U, IsTest S U ∧ ∀ g ∈ U, F.ε g = 1 → y ∉ K g) :
    ∀ᶠ T in big F, ∀ y, (∀ w ∈ T.primes, Fresh w S → y ∈ K (frob w)) → y = 0 := by
  classical
  intro 𝒮 r
  suffices key : ∀ n, ∀ P : Submodule k V, Module.finrank k P ≤ n → ∃ Q : Finset F.Prime,
      (∀ w ∈ Q, w ∈ 𝒮 ∧ Fresh w S) ∧ ∀ y ∈ P, (∀ w ∈ Q, y ∈ K (frob w)) → y = 0 by
    obtain ⟨Q, hQ, H⟩ := key _ ⊤ le_rfl
    exact ⟨Q, fun w hw => ⟨(hQ w hw).1, (hQ w hw).2.deep⟩,
      fun T _ l y hy => H y trivial fun w hw => hy w (l hw) (hQ w hw).2⟩
  intro n
  induction n with
  | zero =>
    intro P hP
    refine ⟨∅, by simp, fun y hy _ => ?_⟩
    rw [Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hP)] at hy
    simpa using hy
  | succ n ih =>
    intro P hP
    by_cases hb : P = ⊥
    · exact ⟨∅, by simp, fun y hy _ => by simpa [hb] using hy⟩
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    obtain ⟨U, t, hU⟩ := h y hy0
    obtain ⟨w, hw, f, hwU⟩ := r S U t
    have hlt : P ⊓ K (frob w) < P :=
      lt_of_le_of_ne inf_le_left fun e => hU _ hwU (frob_eps f.deep) ((inf_eq_left.1 e) hy)
    obtain ⟨Q, hQ, H⟩ := ih (P ⊓ K (frob w)) (by have := Submodule.finrank_lt_finrank_of_lt hlt; omega)
    exact ⟨insert w Q, Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨hw, f⟩, hQ⟩, fun z hz hK =>
      H z ⟨hz, hK w (Finset.mem_insert_self _ _)⟩ fun u hu => hK u (Finset.mem_insert_of_mem hu)⟩

theorem eq_smul_σ {η : F.G → ZMod p} (hm : ∀ g h, η (g * h) = η g + η h) (h0 : ∀ g, F.ε g = 1 → η g = 0) :
    ∃ c : ZMod p, η = c • F.σ := by
  obtain ⟨c, hc, hs, hr, hz, -⟩ := F.exists_cyc
  have cm := (hc (wildLev F)).1
  let f : F.G →* Multiplicative (ZMod p) := .mk' (fun g => .ofAdd (η g)) hm
  have hf : ∀ g, f g = .ofAdd (η g) := fun g => rfl
  let d : F.G →* Multiplicative ℤ_[p] := .mk' (fun g => .ofAdd (c g)) cm
  have same : ∀ g h, c g = c h → η g = η h := fun g h e => by
    have : c (g * h⁻¹) = 0 := by
      have := cm (g * h⁻¹) h
      rw [inv_mul_cancel_right, e] at this
      linear_combination -this
    have e' := hm (g * h⁻¹) h
    rwa [inv_mul_cancel_right, h0 _ ((hz _).1 this), zero_add] at e'
  obtain ⟨g₀, hg₀⟩ := hs 1
  refine ⟨η g₀, funext fun g => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, c g - (ZMod.val (F.σ g) : ℤ_[p]) = p * y := by
    refine Ideal.mem_span_singleton.1 ?_
    rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, hr, map_natCast,
      ZMod.natCast_val, ZMod.cast_id, sub_self]
  obtain ⟨k, rfl⟩ := hs y
  have e : c g = c (g₀ ^ ZMod.val (F.σ g) * k ^ p) := by
    have a : c (g₀ ^ ZMod.val (F.σ g)) = ZMod.val (F.σ g) • c g₀ := congrArg Multiplicative.toAdd (map_pow d g₀ _)
    have b : c (k ^ p) = p • c k := congrArg Multiplicative.toAdd (map_pow d k p)
    rw [cm, a, b, hg₀, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    linear_combination hy
  have a : η (g₀ ^ ZMod.val (F.σ g)) = ZMod.val (F.σ g) • η g₀ := congrArg Multiplicative.toAdd (map_pow f g₀ _)
  have b : η (k ^ p) = p • η k := congrArg Multiplicative.toAdd (map_pow f k p)
  rw [same _ _ e, hm, a, b, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_val, ZMod.cast_id, smul_eq_mul, mul_comm]

theorem finite_homs (S : F.Lev) : Finite (S.homs (ZMod p)) := by
  have := Fld.zpFinite_zmod (p := p)
  obtain ⟨s, hs⟩ := Cl.fg (K := F.K) S.isLevel.toIsPrimeSet
  refine Finite.of_injective (β := s → ZMod p) (fun η x => η.1 (S.out x.1)) fun η η' e => ?_
  have kill : ∀ η : S.homs (ZMod p), ∀ g, ∀ h, S.toCl g = S.toCl h → η.1 g = η.1 h := fun η g h e => by
    have := η.2.2 _ (QuotientGroup.eq.1 e)
    have e' := η.2.1 g (g⁻¹ * h)
    rw [mul_inv_cancel_left, this, add_zero] at e'
    exact e'.symm
  let f : F.G →* Multiplicative (ZMod p) := .mk' (fun g => .ofAdd (η.1 g - η'.1 g)) fun a b => by
    rw [η.2.1, η'.2.1, ← ofAdd_add, add_sub_add_comm]
  have hf : S.Has f := fun g hg => by
    show Multiplicative.ofAdd (η.1 g - η'.1 g) = 1
    rw [η.2.2 g hg, η'.2.2 g hg, sub_zero, ofAdd_zero]
  let f' : S.LevelClassGroup →* Multiplicative (ZMod p) := QuotientGroup.lift (clKer F.G S.set) f hf
  have fc : Continuous f' := IsFiniteZpModule.continuous (G := S.LevelClassGroup) f'
  have hle : Subgroup.closure (s : Set S.LevelClassGroup) ≤ f'.ker := (Subgroup.closure_le _).2 fun x hx => by
    obtain ⟨g, rfl⟩ := toCl_surjective F.G S.set x
    show Multiplicative.ofAdd (η.1 g - η'.1 g) = 1
    have hg : S.toCl (S.out (S.toCl g)) = S.toCl g := Function.surjInv_eq (toCl_surjective _ _) _
    have ex : η.1 (S.out (S.toCl g)) = η'.1 (S.out (S.toCl g)) := congrFun e ⟨_, hx⟩
    rw [kill η _ _ hg.symm, kill η' _ _ hg.symm, ex, sub_self, ofAdd_zero]
  have hcl : IsClosed (f'.ker : Set S.LevelClassGroup) := isClosed_singleton.preimage fc
  have htop : ⊤ ≤ f'.ker := hs ▸ Subgroup.topologicalClosure_minimal _ hle hcl
  refine Subtype.ext (funext fun g => sub_eq_zero.1 ?_)
  exact Multiplicative.ofAdd.injective ((htop (Subgroup.mem_top (S.toCl g))).trans ofAdd_zero.symm)

theorem eventually_L1 (F : Fld E) : ∀ᶠ T in big F, T.L1 := by
  have := finite_homs (wildLev F)
  let W := (wildLev F).homs (ZMod p)
  let N : Submodule (ZMod p) W := (Submodule.span (ZMod p) {F.σ}).comap W.subtype
  let ev : F.G → W →ₗ[ZMod p] ZMod p := fun g => (LinearMap.proj (φ := fun _ : F.G => ZMod p) g).comp W.subtype
  have : Finite (W ⧸ N) := Finite.of_surjective _ N.mkQ_surjective
  have hσ : ∀ g, F.ε g = 1 → F.σ g = 0 := fun g hg => by
    rw [F.σ_eq_zero_iff, show eps p g = 1 from hg]
    simp
  have det := eventually_detects (S := wildLev F) (k := ZMod p) (V := W ⧸ N) (fun g => (LinearMap.ker (ev g)).map N.mkQ) ?_
  · filter_upwards [det, fun _ _ => ⟨∅, by simp, fun _ d _ => d⟩] with T hT (hd : T.IsDeep)
    intro η hη hvan
    obtain ⟨hm, hc, hu⟩ := (T.mem_homs_iff_continuous Fld.zpFinite_zmod).1 hη
    have hW : η ∈ W := ((wildLev F).mem_homs_iff_continuous Fld.zpFinite_zmod).2 ⟨hm, hc, fun w hw g hg => by
      by_cases hwT : w ∈ T
      · exact hvan w hwT ((hd w hwT).resolve_left hw) g (Place.I_le_D _ hg)
      · exact hu w hwT g hg⟩
    have := hT (N.mkQ ⟨η, hW⟩) fun w hw f =>
      Submodule.mem_map_of_mem (LinearMap.mem_ker.2 (hvan _ (T.mem_primes.1 hw) f.deep _ (frob_spec w).mem_D))
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨c, hc.symm⟩
  intro y hy
  obtain ⟨⟨η, hη⟩, rfl⟩ := N.mkQ_surjective y
  obtain ⟨hm, hc, hu⟩ := ((wildLev F).mem_homs_iff_continuous Fld.zpFinite_zmod).1 hη
  have h1 : η 1 = 0 := by simpa using hm 1 1
  refine ⟨{g | η g ≠ 0}, ⟨(isOpen_discrete {x : ZMod p | x ≠ 0}).preimage hc, fun g hg k => ?_, fun g hg k hk => ?_, ?_⟩, fun g hg he hmem => ?_⟩
  · show η (k * g * k⁻¹) ≠ 0
    have := hm k k⁻¹
    rw [mul_inv_cancel, h1] at this
    rw [hm, hm, add_right_comm, ← this, zero_add]
    exact hg
  · obtain ⟨w, hw, hk⟩ := hk
    show η (g * k) ≠ 0
    rw [hm, hu w hw k hk, add_zero]
    exact hg
  · by_contra hne
    obtain ⟨c, hc⟩ := eq_smul_σ hm fun g hg => by_contra fun a => hne ⟨g, a, hg⟩
    exact hy ((Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩))
  · obtain ⟨x, hx, hxy⟩ := hmem
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hxy
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hxy
    have e := congrFun hc g
    have hx0 : x.1 g = 0 := hx
    simp [hσ g he, hx0] at e
    exact hg e

end ArtinAllFieldsProofs.YLevel2
