import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.CocycleCount
noncomputable section
namespace ArtinSoluble.LocEuler
open Filter Topology Function
variable {G M X Ω : Type} [Group G] [AddCommGroup M] [AddCommGroup X] [AddCommGroup Ω] {S N I : Subgroup G}
  {p ℓ : ℕ} [hp : Fact p.Prime] {ρ : Act G M} {α : Act G Ω} {φ τ : G}

theorem exists_inv {n : ℕ} (h : ¬ p ∣ n) (hM : ∀ m : M, p • m = 0) : ∃ k : ℤ, ∀ m : M, k • n • m = m := by
  obtain ⟨a, k, e⟩ := Nat.isCoprime_iff_coprime.2 (hp.1.coprime_iff_not_dvd.2 h)
  exact ⟨k, fun m => by simpa [add_smul, mul_smul, hM] using congrArg (· • m) e⟩

theorem not_dvd_relIndex [N.Normal] [N.FiniteIndex] (h : ∀ s ∈ S, ∃ e, ¬ p ∣ e ∧ s ^ e ∈ N) : ¬ p ∣ N.relIndex S := by
  intro k
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := S ⧸ N.subgroupOf S) p k
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨e, a, b⟩ := h s s.2
  exact a (hx ▸ orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (s ^ e)).2 b))

theorem exists_bd (hN : ¬ p ∣ N.index) (hM : ∀ m : M, p • m = 0) (c : G → M) (hc : ∀ a b, c (a * b) = c a + ρ a (c b))
    (h : ∀ n ∈ N, c n = 0) : ∃ m, ∀ g, c g = ρ g m - m := by
  have : N.FiniteIndex := ⟨fun e => hN (by simp [e])⟩
  have := Fintype.ofFinite (G ⧸ N)
  obtain ⟨k, hk⟩ := exists_inv hN hM
  refine ⟨-(k • ∑ q : G ⧸ N, c q.out), fun g => ?_⟩
  have := congrArg (k • ·) (sum_out (H := N) c (fun g n hn => by simp [hc, h n hn]) g)
  simp only [hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_add, ← map_sum] at this
  rw [← Nat.card_eq_fintype_card, ← Subgroup.index, hk] at this
  rw [map_neg, map_zsmul, ← this]; abel

def Act.fix (ρ : Act G M) (N : Subgroup G) : AddSubgroup M where
  carrier := {m | ∀ n ∈ N, ρ n m = m}
  zero_mem' := by simp
  add_mem' a b g m := by simp [a g m, b g m]
  neg_mem' a g m := by simp [a g m]

theorem Act.stable_fix (ρ : Act G M) (hN : N.Normal) : ρ.Stable (ρ.fix N) := fun g m h n hn => by
  simpa using congrArg (ρ g) (h _ (hN.conj_mem' n hn g))

def Act.Simple (ρ : Act G M) : Prop := ∀ V, ρ.Stable V → V = ⊥ ∨ V = ⊤

variable [TopologicalSpace G]

structure Act.Ok (p : ℕ) (ρ : Act G M) : Prop where
  finite : Finite M
  tors : IsTorsionKilledByPow p M
  sm : ρ.IsSmoothAction

theorem Act.Ok.of_inj (h : ρ.Ok p) {τ : Act G X} {i} (hi : i ∈ eqv τ ρ) (j : Injective i) : τ.Ok p :=
  have := h.finite
  ⟨.of_injective _ j, h.tors.of_injective _ j, h.sm.mono fun g k m => j (by rw [hi, k])⟩

theorem Act.Ok.sub (h : ρ.Ok p) {V} (s : ρ.Stable V) : (ρ.sub s).Ok p :=
  h.of_inj (i := V.subtype) (fun _ _ => rfl) V.subtype_injective

theorem Act.Ok.quot (h : ρ.Ok p) {V} (s : ρ.Stable V) : (ρ.quot s).Ok p :=
  have := h.finite
  ⟨inferInstance, h.tors.of_surjective _ (QuotientAddGroup.mk'_surjective V),
    h.sm.mono fun g k => QuotientAddGroup.mk_surjective.forall.2 fun m => congrArg QuotientAddGroup.mk (k m)⟩

def IsMult (p : ℕ) (α : Act G Ω) : Prop :=
  ∀ {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] {ρ₁ : Act G M₁} {ρ₂ : Act G M₂} {ρ₃ : Act G M₃},
    ρ₁.Ok p → ρ₂.Ok p → ρ₃.Ok p → ∀ i ∈ eqv ρ₁ ρ₂, ∀ π ∈ eqv ρ₂ ρ₃, Injective i → Surjective π →
    (∀ x, π x = 0 ↔ ∃ m, i m = x) → psi α ρ₂ = psi α ρ₁ * psi α ρ₃

theorem psi_zero [Subsingleton M] : psi α ρ = 1 := by
  have : Subsingleton (M →+ Ω) := ⟨fun f g => by ext m; simp [Subsingleton.elim m 0]⟩
  simp [psi, Nat.card_unique]

theorem IsMult.sub (h : IsMult p α) (o : ρ.Ok p) {V} (s : ρ.Stable V) : psi α ρ = psi α (ρ.sub s) * psi α (ρ.quot s) :=
  h (o.sub s) o (o.quot s) V.subtype (fun _ _ => rfl) (QuotientAddGroup.mk' V) (fun _ _ => rfl) V.subtype_injective
    (QuotientAddGroup.mk'_surjective V) (by simp)

theorem IsMult.of_inj (h : IsMult p α) (o : ρ.Ok p) (s : ρ.Simple) {τ : Act G X} {i} (hi : i ∈ eqv τ ρ) (j : Injective i) :
    ∃ k, Nat.card X = Nat.card M ^ k ∧ psi α τ = psi α ρ ^ k := by
  rcases s i.range (by rintro g _ ⟨x, rfl⟩; exact ⟨_, hi g x⟩) with e | e
  · have : Subsingleton X := ⟨fun a b => j (by simp [AddMonoidHom.range_eq_bot_iff.1 e])⟩
    exact ⟨0, by simp [Nat.card_unique], by simp [psi_zero]⟩
  · have e := AddMonoidHom.range_eq_top.1 e
    refine ⟨1, by simpa using Nat.card_eq_of_bijective _ ⟨j, e⟩, ?_⟩
    rw [h (ρ₃ := .triv G PUnit) (o.of_inj hi j) o ⟨inferInstance, ⟨0, fun _ => rfl⟩, .of_forall fun _ _ => rfl⟩ i hi 0
      (zero_mem _) j (fun _ => ⟨0, rfl⟩) (fun x => by simpa using e x)]
    simp [psi_zero]

theorem IsMult.nilpotent (h : IsMult p α) (o : ρ.Ok p) (s : ρ.Simple) {ξ : Act G X} (oX : ξ.Ok p) {T} (hT : T ∈ eqv ξ ξ)
    (ev : X →+ M) (h1 : ∀ x, T x = 0 → ∀ g, ev (ξ g x) = ρ g (ev x)) (h2 : ∀ x, T x = 0 → ev x = 0 → x = 0) (n : ℕ) :
    ∀ {Y : Type} [AddCommGroup Y] (τ : Act G Y), ∀ i ∈ eqv τ ξ, Injective i → (∀ y, T^[n] (i y) = 0) →
      ∃ k, Nat.card Y = Nat.card M ^ k ∧ psi α τ = psi α ρ ^ k := by
  induction n with
  | zero => exact fun τ i _ j k => h.of_inj o s (zero_mem _) fun a b _ => j ((k a).trans (k b).symm)
  | succ n ih =>
    intro Y _ τ i hi j k
    have st : τ.Stable (T.comp i).ker := fun g y (e : T (i y) = 0) => by simp [hi _ _, hT _ _, e]
    obtain ⟨a, a1, a2⟩ := h.of_inj o s (τ := τ.sub st) (i := (ev.comp i).comp (AddSubgroup.subtype _))
      (fun g y => (congrArg ev (hi g y)).trans (h1 _ y.2 g))
      ((injective_iff_map_eq_zero _).2 fun y e => Subtype.ext (j ((h2 _ y.2 e).trans i.map_zero.symm)))
    obtain ⟨b, b1, b2⟩ := ih (τ.quot st) (QuotientAddGroup.kerLift (T.comp i))
      (fun g => QuotientAddGroup.mk_surjective.forall.2 fun y => (congrArg T (hi g y)).trans (hT _ _))
      (QuotientAddGroup.kerLift_injective _) (QuotientAddGroup.mk_surjective.forall.2 k)
    exact ⟨a + b, by rw [pow_add, ← a1, ← b1]; exact (AddSubgroup.card_mul_index _).symm,
      by rw [h.sub (oX.of_inj hi j) st, a2, b2, pow_add]⟩

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

omit hp in
theorem Act.Ok.ind {τ : Act S M} (o : τ.Ok p) (hS : IsOpen (S : Set G)) : τ.ind.Ok p :=
  have := o.finite
  have := finiteIndex hS
  ⟨.of_equiv _ (coindEquiv τ).symm, o.tors.imp fun _ h f => Subtype.ext (funext fun g => h (f.1 g)), o.sm.ind hS⟩

theorem IsMult.descend (h : IsMult p α) (o : ρ.Ok p) (s : ρ.Simple) [Nontrivial M] (hM : ∀ m : M, p • m = 0)
    (hS : IsOpen (S : Set G)) (hn : ∀ s ∈ S, φ * s * φ⁻¹ ∈ S) {a : ℕ} (ha : φ ^ p ^ a ∈ S)
    (hg : ∀ g, ∃ j : ℕ, (φ ^ j)⁻¹ * g ∈ S) : psi (α.res S) (ρ.res S) = psi α ρ ^ S.index := by
  have := o.finite
  have := finiteIndex hS
  have oS : (ρ.res S).Ok p := ⟨o.finite, o.tors, (continuous_subtype_val.tendsto (1 : S)).eventually o.sm⟩
  have e (f : coind (ρ.res S).ρ) {s} (hs : s ∈ S) (g) : f.1 (s * g) = ρ s (f.1 g) := f.2 ⟨s, hs⟩ g
  obtain ⟨σ, hσ⟩ : ∃ σ : Module.End ℤ (coind (ρ.res S).ρ), ∀ f g, (σ f).1 g = ρ φ⁻¹ (f.1 (φ * g)) :=
    ⟨AddMonoidHom.toIntLinearMap (.mk' (fun f => ⟨fun g => ρ φ⁻¹ (f.1 (φ * g)), fun s g => by
      simpa [mul_assoc] using congrArg (ρ φ⁻¹) (e f (hn s s.2) (φ * g))⟩) fun _ _ => by ext; simp), fun _ _ => rfl⟩
  have hpow (n : ℕ) (f g) : ((σ ^ n) f).1 g = ρ (φ ^ n)⁻¹ (f.1 (φ ^ n * g)) := by
    induction n generalizing f with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ' φ]; simp [ih, hσ, mul_assoc]
  have h1 : σ ^ p ^ a = 1 := by ext f g; simp [hpow, e f ha]
  have h0 : (p : Module.End ℤ (coind (ρ.res S).ρ)) = 0 := by ext f g; simp [hM]
  have nil : (σ - 1) ^ p ^ a = 0 := by
    obtain ⟨r, hr⟩ := (Commute.one_right (σ - 1)).exists_add_pow_prime_pow_eq hp.1 a
    simpa [h0, h1] using hr
  have ker (f) (hf : (σ - 1).toAddMonoidHom f = 0) (g) : f.1 g = ρ g (f.1 1) := by
    obtain ⟨j, hj⟩ := hg g
    have := congrArg (ρ (φ ^ j)) (hpow j f ((φ ^ j)⁻¹ * g * 1))
    rw [Module.End.pow_apply, iterate_fixed (sub_eq_zero.1 hf), e f hj] at this
    simpa using this.symm
  obtain ⟨k, k1, k2⟩ := h.nilpotent o s (oS.ind hS) (T := (σ - 1).toAddMonoidHom)
    (fun g f => by ext; simp [hσ, mul_assoc]) (.mk' (fun f => f.1 1) fun _ _ => rfl)
    (fun f hf g => by simpa using ker f hf g) (fun f hf (z : f.1 1 = 0) => by ext g; simp [ker f hf g, z]) (p ^ a)
    (ρ.res S).ind (.id _) (fun _ _ => rfl) injective_id fun f => (Module.End.pow_apply (σ - 1) _ f).symm.trans (by rw [nil]; rfl)
  rw [card_coind] at k1
  rw [← psi_ind oS.sm hS, k2, Nat.pow_right_injective Finite.one_lt_card k1]

structure Ram (ℓ : ℕ) (I : Subgroup G) (τ φ : G) : Prop where
  prime : ℓ.Prime
  normal : I.Normal
  gen : ∀ (N : OpenNormalSubgroup G) g, ∃ j : ℕ, (φ ^ j)⁻¹ * g ∈ I ⊔ N.toSubgroup
  wild : ∀ N : OpenNormalSubgroup G, ∃ W : Subgroup G, W.Normal ∧ (∀ w ∈ W, ∃ b, w ^ ℓ ^ b ∈ N.toSubgroup) ∧
    (∃ e, ¬ ℓ ∣ e ∧ ∀ i ∈ I, i ^ e ∈ W) ∧ ∀ i ∈ I, ∃ k : ℕ, ∃ w ∈ W, i = τ ^ k * w

theorem Ram.psi_eq_one (r : Ram ℓ I τ φ) (ne : ℓ ≠ p) (o : ρ.Ok p) (hM : ∀ m : M, p • m = 0) (h : ρ.fix I = ⊥)
    (ht : eqv ρ α = ⊥) : psi α ρ = 1 := by
  have := o.finite
  have h0 := (AddSubgroup.eq_bot_iff_forall _).1 h
  have val (c : Z ρ) {W : Subgroup G} (n : W.Normal) (k : ∀ w ∈ W, c.1 w = 0) (g) : c.1 g ∈ ρ.fix W := fun w hw => by
    have := congrArg c.1 (show w * g = g * (g⁻¹ * w * g) by group)
    rw [Z.mul, Z.mul c g, k w hw, k _ (n.conj_mem' w hw g)] at this
    simpa using this
  suffices Bijective o.sm.d by simp [psi, ht, ← Nat.card_eq_of_bijective _ this, Nat.card_pos.ne']
  refine ⟨(injective_iff_map_eq_zero _).2 fun m e => h0 m fun g _ => sub_eq_zero.1 congr($e.1 g), fun c => ?_⟩
  obtain ⟨N, hN⟩ := exists_normal c.2.2
  have := finiteIndex N.isOpen
  obtain ⟨W, n, w1, -, w3⟩ := r.wild N
  obtain ⟨m, hm⟩ := exists_bd (ρ := ρ.res W) (not_dvd_relIndex (N := N.toSubgroup) fun w hw => (w1 w hw).elim fun b hb =>
    ⟨_, fun k => ne ((Nat.prime_dvd_prime_iff_eq hp.1 r.prime).1 (hp.1.dvd_of_dvd_pow k)).symm, hb⟩) hM (fun w => c.1 w)
    (fun a b => Z.mul c a b) fun n hn => hN n hn
  have c1 : ∀ w ∈ W, (c - o.sm.d m).1 w = 0 := fun w hw => sub_eq_zero.2 (hm ⟨w, hw⟩)
  have inj : Injective (ρ.sub (ρ.stable_fix n) τ - AddMonoidHom.id _ : ρ.fix W →+ ρ.fix W) := by
    refine (injective_iff_map_eq_zero _).2 fun x e => Subtype.ext (h0 _ fun i hi => ?_)
    have e : ρ τ x = x := sub_eq_zero.1 congr($e.1)
    obtain ⟨k, w, hw, rfl⟩ := w3 i hi
    rw [ρ.mul, x.2 w hw]; clear hi
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ, e, ih]
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective inj ⟨_, val _ n c1 τ⟩
  have c2 : ∀ w ∈ W, (c - o.sm.d m - o.sm.d x).1 w = 0 := fun w hw =>
    sub_eq_zero.2 ((c1 w hw).trans (sub_eq_zero.2 (x.2 w hw)).symm)
  have c3 : (c - o.sm.d m - o.sm.d x).1 τ = 0 := sub_eq_zero.2 (congrArg Subtype.val hx).symm
  refine ⟨m + x, (sub_eq_zero.1 ?_).symm⟩
  rw [map_add, ← sub_sub]
  generalize c - o.sm.d m - o.sm.d x = c' at c2 c3
  refine Subtype.ext (funext fun g => h0 _ (val c' r.normal (fun i hi => ?_) g))
  obtain ⟨k, w, hw, rfl⟩ := w3 i hi
  clear hi
  induction k with
  | zero => simpa using c2 w hw
  | succ k ih => rw [pow_succ', mul_assoc, Z.mul, ih, c3]; simp

theorem Ram.exists_subgroup (r : Ram ℓ I τ φ) (N : OpenNormalSubgroup G) {e : ℕ} (he : ¬ p ∣ e)
    (hI : ∀ i ∈ I, i ^ e ∈ N.toSubgroup) : ∃ (S : Subgroup G) (a : ℕ), N.toSubgroup ≤ S ∧ ¬ p ∣ N.toSubgroup.relIndex S ∧
      (∀ s ∈ S, φ * s * φ⁻¹ ∈ S) ∧ φ ^ p ^ a ∈ S ∧ ∀ g, ∃ j : ℕ, (φ ^ j)⁻¹ * g ∈ S := by
  have := r.normal
  have := finiteIndex N.isOpen
  let J := I ⊔ N.toSubgroup
  have fi : J.FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  obtain ⟨a, m, hm, k⟩ := Nat.exists_eq_pow_mul_and_not_dvd fi.1 p hp.1.ne_one
  let S := (Subgroup.zpowers ((φ : G ⧸ J) ^ p ^ a)).comap (QuotientGroup.mk' J)
  have le : J ≤ S := QuotientGroup.le_comap_mk' _ _
  refine ⟨S, a, le_sup_right.trans le, not_dvd_relIndex ?_, ?_, Subgroup.mem_zpowers _, fun g => (r.gen N g).imp fun _ h => le h⟩
  · rintro s ⟨z, hz : _ ^ z = (s : G ⧸ J)⟩
    have : s ^ m ∈ J := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hz, ← zpow_natCast _ m, zpow_comm, zpow_natCast, ← pow_mul, ← k,
        Subgroup.index, pow_card_eq_one', one_zpow]
    obtain ⟨i, hi, n, hn, h⟩ := Subgroup.mem_sup_of_normal_right.1 this
    refine ⟨m * e, hp.1.not_dvd_mul hm he, ?_⟩
    rw [pow_mul, ← h, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul_of_mem _ hn]
    exact (QuotientGroup.eq_one_iff _).2 (hI i hi)
  · rintro s ⟨z, hz : _ ^ z = (s : G ⧸ J)⟩
    refine ⟨z, show _ ^ z = (φ : G ⧸ J) * s * (φ : G ⧸ J)⁻¹ from ?_⟩
    rw [← hz]; group

def Base (p d : ℕ) (α : Act G Ω) : Prop :=
  ∀ (N : OpenNormalSubgroup G) (S : Subgroup G), N.toSubgroup ≤ S → ¬ p ∣ N.toSubgroup.relIndex S →
    (∀ n ∈ N.toSubgroup, ∀ x, p • x = 0 → α n x = x) → ∀ (M : Type) [AddCommGroup M] [Finite M] (ρ : Act S M),
    (∀ m : M, p • m = 0) → (∀ n : S, ↑n ∈ N.toSubgroup → ∀ m, ρ n m = m) → psi (α.res S) ρ = (Nat.card M ^ d) ^ S.index

variable (r : Ram ℓ I τ φ) (h : IsMult p α) (b : Base p (if ℓ = p then 1 else 0) α) (N₁ : OpenNormalSubgroup G)
  (n1 : ∀ n ∈ N₁.toSubgroup, ∀ x, p • x = 0 → α n x = x) (n2 : ∀ g, g ^ (p - 1) ∈ N₁.toSubgroup)
  (n3 : ℓ ≠ p → ∀ n ∈ I, ∀ x, p • x = 0 → α n x = x)
include r h b n1 n2 n3

theorem psi_simple (o : ρ.Ok p) (s : ρ.Simple) : psi α ρ = Nat.card M ^ (if ℓ = p then 1 else 0) := by
  rcases subsingleton_or_nontrivial M with _ | _
  · simp [psi_zero, Nat.card_unique]
  have := o.finite
  have top (V) (hV : ρ.Stable V) (x) (hx : x ∈ V) (x0 : x ≠ 0) (m) : m ∈ V := by
    rcases s V hV with rfl | rfl
    exacts [(x0 hx).elim, trivial]
  have dv : p ∣ Nat.card M := (IsPGroup.card_eq_or_dvd (G := Multiplicative M) fun g =>
    o.tors.imp fun _ h => h g.toAdd).resolve_left Finite.one_lt_card.ne'
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p dv
  have x0 : x ≠ 0 := fun e => hp.1.ne_one (by simp [← hx, e])
  have hM : ∀ m : M, p • m = 0 := top (nsmulAddMonoidHom (α := M) p).ker (fun g m (e : p • m = 0) =>
    show p • ρ g m = 0 by rw [← map_nsmul, e, map_zero]) x (hx ▸ addOrderOf_nsmul_eq_zero x) x0
  let N₂ : OpenNormalSubgroup G :=
    ⟨⟨ρ.ker, Subgroup.isOpen_of_mem_nhds _ (o.sm.mono fun _ => ρ.mem_ker.2)⟩, inferInstanceAs ρ.ker.Normal⟩
  have tame (e) (he : ¬ p ∣ e) (hI : ∀ i ∈ I, i ^ e ∈ ρ.ker) : psi α ρ = Nat.card M ^ (if ℓ = p then 1 else 0) := by
    have := hp.1.two_le
    obtain ⟨S, a, s1, s2, s3, s4, s5⟩ := r.exists_subgroup (N₁ ⊓ N₂) (e := e * (p - 1))
      (hp.1.not_dvd_mul he (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))) fun i hi => by
        rw [pow_mul]; exact ⟨n2 _, ρ.ker.pow_mem (hI i hi) _⟩
    have hS := Subgroup.isOpen_mono s1 (N₁ ⊓ N₂).isOpen
    refine (pow_left_inj₀ (by unfold psi; positivity) (by positivity) (finiteIndex hS).1).1 ?_
    rw [← h.descend o s hM hS s3 s4 s5]
    exact b _ S s1 s2 (fun n hn => n1 n hn.1) M _ hM fun n hn => ρ.mem_ker.1 hn.2
  by_cases e : ℓ = p
  · subst e
    obtain ⟨W, n, w1, ⟨e, he, w2⟩, -⟩ := r.wild N₂
    let f := ρ.toEnd.toHomUnits
    have : IsPGroup ℓ (W.map f) := by
      rintro ⟨_, w, hw, rfl⟩
      exact (w1 w hw).imp fun b hb => Subtype.ext ((map_pow f _ _).symm.trans (Units.ext hb))
    obtain ⟨y, hy, y0⟩ := this.exists_fixed_point_of_prime_dvd_card_of_fixed_point M dv (a := 0) fun g => smul_zero g
    exact tame e he fun i hi => ρ.mem_ker.2 fun m =>
      top _ (ρ.stable_fix n) y (fun w hw => hy ⟨_, w, hw, rfl⟩) y0.symm m _ (w2 i hi)
  rcases s _ (ρ.stable_fix r.normal) with k | k
  · rw [if_neg e, pow_zero]
    refine r.psi_eq_one e o hM k ((AddSubgroup.eq_bot_iff_forall _).2 fun f hf => ?_)
    obtain ⟨i, hi, ne⟩ : ∃ i ∈ I, ρ i x ≠ x := by by_contra! c; exact x0 (k.le c)
    exact AddMonoidHom.ext (top f.ker (fun g m (z : f m = 0) => by simp [hf g m, z]) _
      (by simp [hf i x, n3 e i hi (f x) (by rw [← map_nsmul, hM, map_zero])]) (sub_ne_zero.2 ne))
  · exact tame 1 hp.1.not_dvd_one fun i hi => ρ.mem_ker.2 fun m => k.ge (AddSubgroup.mem_top m) _ (by simpa)

theorem psi_eq (o : ρ.Ok p) : psi α ρ = Nat.card M ^ (if ℓ = p then 1 else 0) := by
  induction' hn : Nat.card M using Nat.strong_induction_on with n ih generalizing M
  subst hn
  by_cases s : ρ.Simple
  · exact psi_simple r h b N₁ n1 n2 n3 o s
  have := o.finite
  obtain ⟨V, st, v0, v1⟩ : ∃ V, ρ.Stable V ∧ V ≠ ⊥ ∧ V ≠ ⊤ := by simpa [Act.Simple] using s
  have a1 := V.one_lt_card_iff_ne_bot.2 v0
  have a2 := V.one_lt_index_of_ne_top v1
  have a3 := V.card_mul_index
  rw [h.sub o st, ih (Nat.card V) (by nlinarith) (o.sub st) rfl, ih V.index (by nlinarith) (o.quot st) rfl, ← a3,
    Nat.cast_mul, mul_pow]

end ArtinSoluble.LocEuler
