import Gln.ArtinConjecture.SolubleLayers.Lagrangians.Heisenberg
noncomputable section
namespace ArtinSoluble.T.Weil
open Finset TensorProduct
open scoped Classical
variable {R G Ω Ω' : Type} [CommRing R] [Group G] [AddCommGroup Ω] [Module R Ω] [AddCommGroup Ω'] [Module R Ω']
  {S : Representation R G Ω} {S' : Representation R G Ω'} {a : G → Ω} {b : G → Ω'}

def Cocycle (S : Representation R G Ω) (a : G → Ω) : Prop := ∀ s t, a (s * t) = a s + S s (a t)
lemma Cocycle.one (h : Cocycle S a) : a 1 = 0 := by simpa using h 1 1
lemma Cocycle.act (h : Cocycle S a) (s t : G) : S s (a t) = a (s * t) - a s := by simp [h s t]
lemma Cocycle.pow (h : Cocycle S a) (t : G) (j : ℕ) : ∑ i ∈ range j, S (t ^ i) (a t) = a (t ^ j) := by
  induction j with
  | zero => simp [h.one]
  | succ j ih => rw [sum_range_succ, ih, pow_succ, h]
lemma Cocycle.norm [Fintype G] (h : Cocycle S a) (t : G) : ∑ s, S s (a t) = 0 := by
  simp only [h.act, sum_sub_distrib, sub_eq_zero]; exact Equiv.sum_comp (Equiv.mulRight t) a

def cupTwo (S : Representation R G Ω) (S' : Representation R G Ω') (ζ : G) (x : Ω) (y : Ω') : Ω ⊗[R] Ω' :=
  ∑ j ∈ range (orderOf ζ), ∑ i ∈ range j, S (ζ ^ i) x ⊗ₜ S' (ζ ^ j) y

lemma cupTwo_pow (ha : Cocycle S a) (hb : Cocycle S' b) {M : Type} [AddCommGroup M] [Module R M] (π : Ω ⊗[R] Ω' →ₗ[R] M)
    (hπ : ∀ t x y, π (S t x ⊗ₜ S' t y) = π (x ⊗ₜ y)) (g : G) (k : ℕ) (hk : k * orderOf (g ^ k) = orderOf g) :
    π (cupTwo S S' (g ^ k) (a (g ^ k)) (b (g ^ k))) + orderOf (g ^ k) • ∑ i ∈ range k, π (a (g ^ i) ⊗ₜ S' (g ^ i) (b g)) =
      π (cupTwo S S' g (a g) (b g)) := by
  simp only [cupTwo, ← sum_tmul, ha.pow, map_sum, ← hk]
  induction orderOf (g ^ k) with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, succ_nsmul, add_add_add_comm, ih, mul_add_one, sum_range_add, ← hb.pow g k, map_sum, tmul_sum, map_sum,
      ← sum_add_distrib, ← pow_mul]
    simp only [pow_add, ha _ _, add_tmul, map_add, map_mul, Module.End.mul_apply, hπ]

lemma exists_gen_pow [Finite G] [IsCyclic G] (ζ : G) : ∃ (g : G) (k : ℕ), (∀ x, x ∈ Subgroup.zpowers g) ∧ g ^ k = ζ ∧ k * orderOf ζ = orderOf g := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨j, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 (hg ζ))
  have : NeZero (orderOf g) := ⟨(orderOf_pos g).ne'⟩
  obtain ⟨k, hk, u, hu, e⟩ := ZMod.eq_unit_mul_divisor (j : ZMod (orderOf g))
  have hc : u.val.Coprime (orderOf g) := ZMod.val_coe_unit_coprime hu.unit
  have h1 : (g ^ u.val) ^ k = g ^ j := by
    rw [← pow_mul, pow_eq_pow_iff_modEq, ← ZMod.natCast_eq_natCast_iff]; simp [e]
  rw [← hc.symm.orderOf_pow] at hk
  refine ⟨g ^ u.val, k, fun x => ?_, h1, ?_⟩
  · obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hc
    exact Subgroup.zpowers_le.2 (⟨m, by simpa using hm⟩ : g ∈ Subgroup.zpowers (g ^ u.val)) (hg x)
  · rw [← h1, orderOf_pow_of_dvd (ne_zero_of_dvd_ne_zero (orderOf_pos _).ne' hk) hk, Nat.mul_div_cancel' hk]

def IsReps {X ι : Type} [MulAction G X] (γ : G) (r : ι → X) : Prop := ∀ x, ∃! i, ∃ j : ℤ, γ ^ j • r i = x
lemma IsReps.sum_eq {X ι κ M : Type} [MulAction G X] [Fintype ι] [Fintype κ] [AddCommGroup M] {γ : G} {r : ι → X} {s : κ → X}
    (hr : IsReps γ r) (hs : IsReps γ s) (f : X → M) (hf : ∀ (j : ℤ) x, f (γ ^ j • x) = f x) : ∑ i, f (r i) = ∑ i, f (s i) := by
  choose e j he using fun i => (hs (r i)).exists
  refine Fintype.sum_bijective e ⟨fun i i' h => (hr (s (e i))).unique ⟨-j i, by simp [← he i]⟩ ⟨-j i', by simp [← he i', h]⟩, fun x => ?_⟩ _ _
    fun i => by rw [← he, hf]
  obtain ⟨i, l, h⟩ := (hr (s x)).exists
  exact ⟨i, (hs (r i)).unique ⟨_, he i⟩ ⟨-l, by simp [← h]⟩⟩
lemma invariant_zpow {M : Type} {π : Ω → M} {g : G} (h : ∀ x, π (S g x) = π x) (j : ℤ) (x : Ω) : π (S (g ^ j) x) = π x :=
  zpow_induction_left (P := fun t => π (S t x) = π x) (by simp) (fun t ht => by simpa [h] using ht)
    (fun t ht => by rw [← h]; simpa using ht) j

lemma exists_cores [Finite G] {P : Type} [Group P] (S : Representation R G Ω) (i : P →* G) (hi : Function.Injective i) (c : P → Ω)
    (hc : Cocycle (S.comp i) c) : ∃ κ : G → Ω, Cocycle S κ ∧
    (∀ (w : Module.End R Ω) (y : Ω), (∀ g x, w (S g x) = S g (w x)) → (∀ u, w (c u) = c u + (S (i u) y - y)) →
      ∃ Y, ∀ g, w (κ g) = κ g + (S g Y - Y)) ∧
    ∀ γ : P, (∀ s ∉ i.range, ∀ j : ℤ, i γ ^ j ≠ 1 → s⁻¹ * (i γ ^ j * s) ∈ i.range → ∃ u, c u = 0 ∧ i γ * s = s * i u) →
      ∀ (M : Type) [AddCommGroup M] [Module R M] (π : Ω →ₗ[R] M), (∀ x, π (S (i γ) x) = π x) → π (κ (i γ)) = π (c γ) := by
  have := Fintype.ofFinite G
  have hu : ∀ g : G, ∃ u, g = (g : G ⧸ i.range).out * i u := fun g => by
    obtain ⟨⟨_, u, rfl⟩, h⟩ := QuotientGroup.mk_out_eq_mul i.range g; exact ⟨u⁻¹, by simp [h]⟩
  choose u hu using hu
  have hm : ∀ (g : G) v, ((g * i v : G) : G ⧸ i.range) = g := fun g v => QuotientGroup.mk_mul_of_mem _ ⟨v, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : G → Ω, ∀ g v, f (g * i v) = f g + S g (c v) := by
    refine ⟨fun g => S (g : G ⧸ i.range).out (c (u g)), fun g v => ?_⟩
    have e : u (g * i v) = u g * v := hi (mul_left_cancel ((hu _).symm.trans (by rw [hm, map_mul, ← mul_assoc, ← hu])))
    dsimp only; rw [e, hm, hc, map_add, MonoidHom.comp_apply, ← Module.End.mul_apply, ← map_mul, ← hu]
  have desc : ∀ φ : G → Ω, (∀ g v, φ (g * i v) = φ g) → ∃ d : G ⧸ i.range → Ω, ∀ s : G, d s = φ s :=
    fun φ h => ⟨fun x => φ x.out, fun s => (h _ (u s)).symm.trans (by rw [← hu])⟩
  choose d hd using fun g => desc (fun s => f (g * s) - S g (f s)) fun s v => by simp [← mul_assoc, hf]
  have sh : ∀ (g : G) (e : G ⧸ i.range → Ω), ∑ x, e x = ∑ x, e (g • x) := fun g e => (Equiv.sum_comp (MulAction.toPerm g) e).symm
  refine ⟨fun g => ∑ x, d g x, fun g h => ?_, fun w y hw hy => ?_, fun γ hγ M _ _ π hπ => ?_⟩
  · dsimp only; rw [sh h (d g), map_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => QuotientGroup.induction_on x fun s => by simp [hd, mul_assoc]
  · obtain ⟨e, he⟩ := desc (fun s => f s + S s y - w (f s)) fun s v => by simp [hf, hw, hy]; abel
    refine ⟨∑ x, e x, fun g => ?_⟩
    rw [map_sum, map_sum, sh g e, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => QuotientGroup.induction_on x fun s => by simp [hd, he, hw]; abel
  · by_cases h1 : i γ = 1
    · obtain rfl : γ = 1 := hi (by simpa using h1)
      rw [hc.one]; exact congrArg π (sum_eq_zero fun x _ => QuotientGroup.induction_on x fun s => by simp [hd])
    let C := Subgroup.zpowers (i γ)
    let z : C := ⟨i γ, Subgroup.mem_zpowers _⟩
    have h0 : ∑ x : G ⧸ i.range with ∀ t : C, t • x = x → t = 1, π (d (i γ) x) = 0 := by
      refine sum_mem_of_free C ⊥ _ _ (fun x hx g => mem_filter.2 ⟨mem_univ _, fun t ht => (mem_filter.1 hx).2 t ?_⟩)
        (fun x hx => (mem_filter.1 hx).2) fun x _ => QuotientGroup.induction_on x fun s => ?_
      · rwa [smul_smul, (Subgroup.zpowers_isMulCommutative (i γ)).1.1 t g, mul_smul, smul_left_cancel_iff] at ht
      · have e : ∀ t : C, t • (s : G ⧸ i.range) = (t.1 * s : G) := fun _ => rfl
        simp only [e, hd, map_sub, hπ, sum_sub_distrib, AddSubgroup.mem_bot, sub_eq_zero, ← mul_assoc]
        exact Fintype.sum_equiv (Equiv.mulLeft z) _ _ fun _ => rfl
    rw [map_sum, ← sum_filter_add_sum_filter_not _ fun x : G ⧸ i.range => ∀ t : C, t • x = x → t = 1, h0, zero_add,
      sum_eq_single_of_mem ((1 : G) : G ⧸ i.range)]
    · have e := hf 1 γ
      simp at e; simp [hd, hπ, e]
    · exact mem_filter.2 ⟨mem_univ _, fun h => h1 (congrArg Subtype.val (h z (QuotientGroup.eq.2 ⟨γ⁻¹, by simp [z]⟩)))⟩
    · intro x hx hne
      induction x using QuotientGroup.induction_on with | H s =>
      obtain ⟨⟨_, j, rfl⟩, ht, t1⟩ : ∃ t : C, t • (s : G ⧸ i.range) = s ∧ t ≠ 1 := by by_contra! h; exact (mem_filter.1 hx).2 h
      obtain ⟨v, hv, e⟩ := hγ s (fun h => hne (QuotientGroup.eq.2 (by simpa only [mul_one, inv_mem_iff] using h))) j
        (fun h => t1 (Subtype.ext h)) (QuotientGroup.eq.1 ht.symm)
      simp [hd, e, hf, hv, hπ]

lemma exists_extend {G' : Type} [Group G'] (S : Representation R (G' × G) Ω) (κ : G → Ω) (hκ : ∀ s t, κ (s * t) = κ s + S (1, s) (κ t))
    (h0 : ∀ x, (∀ g, S (1, g) x = x) → x = 0) (h : ∀ w, ∃ Y, ∀ g, S (w, 1) (κ g) = κ g + (S (1, g) Y - Y)) :
    ∃ k : G' × G → Ω, Cocycle S k ∧ ∀ g, k (1, g) = κ g := by
  choose Y hY using h
  have m : ∀ s t x, S s (S t x) = S (s * t) x := fun s t x => by rw [map_mul]; rfl
  have e : ∀ w g, S (1, g) (Y w) = Y w + S (w, 1) (κ g) - κ g := fun w g => by rw [hY]; abel
  have e' : ∀ v w g, S (v, g) (Y w) = S (v, 1) (Y w) + S (v * w, 1) (κ g) - S (v, 1) (κ g) := fun v w g => by
    simpa [m] using congrArg (S (v, 1)) (e w g)
  have h1 : Y 1 = 0 := h0 _ fun g => by simp [e, Prod.mk_one_one]
  have hm : ∀ v w, Y (v * w) = Y v + S (v, 1) (Y w) := fun v w => sub_eq_zero.1 (h0 _ fun g => by simp [m, e, e' v w g]; abel)
  refine ⟨fun g => Y g.1 + S (g.1, 1) (κ g.2), fun ⟨v, s⟩ ⟨w, t⟩ => ?_, fun g => by simp [h1, Prod.mk_one_one]⟩
  simp [hm, hκ, m, e' v w s]; abel
end ArtinSoluble.T.Weil
