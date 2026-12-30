import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.LocalGroups
noncomputable section
namespace ArtinSoluble.Cheb
open Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {K : LimitField p} {w : Place p} {g φ : 𝔾 p}

theorem exists_inert_seq {v : ℕ → QPlace} {s : ℕ → GQ} (hs : ∀ m, (v m).IsFrob (s m)) (n : ℕ) :
    ∃ W : LimitField p, W.toSubgroup.Normal ∧ (Place.ofSeq p v).I ≤ W ∧
      ∀ k : ℕ, ofSeq p (s ^ k) ∈ W → p ^ n ∣ k := by
  rw [Place.I_ofSeq]
  rcases NatHyperfilter.em fun m => (v m).char = p with h | h
  · obtain ⟨u, hu⟩ := QPlace.exists_char_eq hp.out
    obtain ⟨U, hn, ho, hI, hF⟩ := exists_unram_fixed u (pow_ne_zero n hp.out.ne_zero)
    refine ⟨fixed p U ho, hn.comap _, fun x => toAbsoluteGalois_mem_of_isClosed (U.isClosed_of_isOpen ho) (h.mono fun m hm y hy => ?_),
      fun k hk => ?_⟩
    · obtain ⟨g, hg⟩ := QPlace.exists_smul_eq (hu.trans hm.symm)
      rw [← hg, QPlace.mem_I_smul] at hy
      simpa [mul_assoc] using hn.conj_mem _ (hI hy) g
    · obtain ⟨m, hm, h1⟩ := (h.and (ofSeq_mem_fixed.1 hk)).exists
      obtain ⟨g, rfl⟩ := QPlace.exists_smul_eq (hm.trans hu.symm)
      exact hF _ ((hs m).smul g) k (by rw [conj_pow]; exact hn.conj_mem _ h1 g)
  · choose U hn ho hi hpow hq hI hF using fun m => exists_inert (p := p) (v m) n
    let M : GaloisSeq p := ⟨U, hn, ho, ⟨_, hi⟩, ⟨1, fun m => (hq m).elim fun q h => ⟨{q}, by simpa using h⟩⟩,
      ⊤, isOpen_univ, fun m g _ => ⟨_, hpow m g⟩⟩
    refine ⟨M.field, inferInstance, limSub_le (.of_forall hI), fun k hk => ?_⟩
    obtain ⟨m, hm, h1⟩ := (h.and ((M.ofSeq_mem_field _).1 hk)).exists
    exact (pow_dvd_pow p n.le_succ).trans (hF m hm _ (hs m) k h1)

theorem exists_inert_field (h : w.IsFrob K φ) (n : ℕ) : ∃ W : LimitField p, W.toSubgroup.Normal ∧ w.I ≤ W ∧
    ∀ k : ℤ, φ ^ k ∈ W → (p : ℤ) ^ n ∣ w.resDeg K * k := by
  obtain ⟨-, f, ⟨a, v, s, rfl, hs, h1⟩, h2⟩ := h
  obtain ⟨W, hn, hI, H⟩ := exists_inert_seq (p := p) hs n
  have hI' : (a • Place.ofSeq p v).I ≤ W := fun x hx => by
    simpa [mul_assoc] using hn.conj_mem _ (hI (Place.mem_I_smul.1 hx)) a
  refine ⟨W, hn, hI', fun k (hk : _ ∈ W.toSubgroup) => ?_⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_zpow, ← QuotientGroup.eq.2 (hI' h2), QuotientGroup.mk_pow,
    ← QuotientGroup.eq.2 (hI' h1), ← zpow_natCast, ← zpow_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    QuotientGroup.mk_inv, conj_zpow, conj_eq_one_iff, ← orderOf_dvd_iff_zpow_eq_one] at hk
  refine dvd_trans ?_ hk
  exact_mod_cast H (orderOf (ofSeq p s : 𝔾 p ⧸ W.toSubgroup)) ((QuotientGroup.eq_one_iff (N := W.toSubgroup) _).1
    (by rw [map_pow, QuotientGroup.mk_pow, pow_orderOf_eq_one]))

theorem continuous_of_isClosed_graph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {f : X → Y} (h : IsClosed f.graph) : Continuous f := continuous_iff_isClosed.2 fun C hC => by
  convert isClosedMap_fst_of_compactSpace _ (h.inter (hC.preimage continuous_snd)) using 1
  ext x; simp

theorem exists_hom_of_graph {G A : Type*} [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]
    [CompactSpace A] (H : Subgroup G) (Γ : Subgroup (G × A)) (hΓ : IsClosed (Γ : Set (G × A)))
    (hs : H ≤ Γ.map (MonoidHom.fst G A)) (hi : ∀ a, (1, a) ∈ Γ → a = 1) :
    ∃ f : H →ₜ* A, ∀ (x : H) a, (x.1, a) ∈ Γ → f x = a := by
  have : ∀ x : H, ∃ a, (x.1, a) ∈ Γ := fun x => (hs x.2).elim fun y hy => ⟨y.2, hy.2 ▸ hy.1⟩
  choose f hf using this
  have key : ∀ (x : H) a, (x.1, a) ∈ Γ → f x = a := fun x a h =>
    inv_mul_eq_one.1 (hi _ (by simpa using mul_mem (inv_mem (hf x)) h))
  refine ⟨⟨MonoidHom.mk' f fun x y => key _ _ (mul_mem (hf x) (hf y)), continuous_of_isClosed_graph (f := f) ?_⟩, key⟩
  convert hΓ.preimage (f := fun y : H × A => (y.1.1, y.2)) (by fun_prop) using 1
  ext ⟨x, a⟩
  exact ⟨fun (h : f x = a) => h ▸ hf x, key x a⟩

theorem exists_unramChar (K : LimitField p) (w : Place p) : ∃ f : ↥(w.D ⊓ K) →ₜ* Multiplicative ℤ_[p],
    (∀ x : ↥(w.D ⊓ K), ↑x ∈ w.I → f x = 1) ∧ ∀ x : ↥(w.D ⊓ K), w.IsFrob K x → f x = .ofAdd 1 := by
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  choose W hn hI H using exists_inert_field hφ
  let A : ℕ → Subgroup (Multiplicative ℤ_[p]) := fun n =>
    { carrier := {a | (p : ℤ_[p]) ^ n ∣ a.toAdd}
      mul_mem' := fun ha hb => dvd_add ha hb
      one_mem' := dvd_zero ((p : ℤ_[p]) ^ n)
      inv_mem' := fun h => (dvd_neg (α := ℤ_[p])).2 h }
  let Γ := ⨅ n, Subgroup.zpowers (φ, Multiplicative.ofAdd (1 : ℤ_[p])) ⊔ (W n).toSubgroup.prod (A n)
  have hΓ : IsClosed (Γ : Set (𝔾 p × Multiplicative ℤ_[p])) := by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun n => Subgroup.isClosed_of_isOpen _
      (Subgroup.isOpen_mono le_sup_right ((W n).isOpen.prod (isOpen_dvd n)))
  have h1 : (φ, .ofAdd 1) ∈ Γ := Subgroup.mem_iInf.2 fun n => Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have h2 : ∀ x ∈ w.I, (x, 1) ∈ Γ := fun x hx =>
    Subgroup.mem_iInf.2 fun n => Subgroup.mem_sup_right ⟨hI n hx, (A n).one_mem⟩
  obtain ⟨f, hf⟩ := exists_hom_of_graph (w.D ⊓ K) Γ hΓ
    (hφ.D_le (hΓ.isCompact.image continuous_fst).isClosed (fun x hx => ⟨_, h2 x hx.1, rfl⟩) ⟨_, h1, rfl⟩)
    fun a ha => by
      suffices (w.resDeg K : ℤ_[p]) * a.toAdd = 0 by simpa [(w.resDeg_pos K).ne'] using this
      refine PadicInt.ext_of_toZModPow.1 fun n => ?_
      rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      obtain ⟨_, ⟨k, rfl⟩, ⟨x, b⟩, ⟨hx, hb⟩, e⟩ := Subgroup.mem_sup_of_normal_right.1 (Subgroup.mem_iInf.1 ha n)
      simp only [Prod.pow_mk, Prod.mk_mul_mk, Prod.mk.injEq] at e
      have := map_dvd (Int.castRingHom ℤ_[p]) (H n k (by rw [eq_inv_of_mul_eq_one_left e.1]; exact (W n).inv_mem hx))
      rw [← e.2, toAdd_mul, mul_add]
      exact dvd_add (by simpa using this) (Dvd.dvd.mul_left hb _)
  exact ⟨f, fun x hx => hf _ _ (h2 x hx), fun x hx => hf _ _ (by
    simpa using mul_mem h1 (h2 _ (hφ.isFrob_iff.1 hx).1))⟩

variable {q : Marked p}

theorem isOver_conj {K L : Subgroup (𝔾 p)} (h : q.IsOver K) (hg : ∀ x, g * x * g⁻¹ ∈ L ↔ x ∈ K) :
    (g • q).IsOver L := by
  refine ⟨Place.isMoving_smul.2 h.moving, ⟨⟨Place.conj_mem_I_smul.2 h.isTau.1.1, (hg _).2 h.isTau.1.2⟩,
    fun σ hσ => ?_⟩, h.isFrob.conj hg⟩
  obtain ⟨σ, rfl⟩ : ∃ x, g * x * g⁻¹ = σ := ⟨g⁻¹ * σ * g, by group⟩
  have h1 : σ ∈ q.w.I := Place.conj_mem_I_smul.1 hσ.1
  rw [Marked.smul_w, Marked.smul_τ, Place.tame_smul, q.w.tame_conj _ (eps_I h.moving.not_mem_pPlaces h1),
    q.w.tame_conj _ (eps_I h.moving.not_mem_pPlaces h.isTau.1.1)]
  exact mul_dvd_mul_left _ (h.isTau.2 σ ⟨h1, (hg σ).1 hσ.2⟩)

theorem exists_coords (h : q.IsDeep K) : ∃ f : ↥(q.w.D ⊓ K) →ₜ* Multiplicative (ℤ_[p] × ℤ_[p]),
    (∀ x : ↥(q.w.D ⊓ K), ↑x = q.τ → f x = .ofAdd (1, 0)) ∧ (∀ x : ↥(q.w.D ⊓ K), ↑x = q.φ → f x = .ofAdd (0, 1)) ∧
    ∀ x, f x = 1 → ∀ M : LimitField p, ∃ n : ℕ, ¬ p ∣ n ∧ (x : 𝔾 p) ^ n ∈ M := by
  obtain ⟨u, hu, hu'⟩ := exists_unramChar K q.w
  let τ : ↥(q.w.D ⊓ K) := ⟨q.τ, q.w.I_le_D h.isTau.1.1, h.isTau.1.2⟩
  let φ : ↥(q.w.D ⊓ K) := ⟨q.φ, h.isFrob.mem_D, h.isFrob.mem⟩
  have uτ : u τ = 1 := hu τ h.isTau.1.1
  have uφ : u φ = .ofAdd 1 := hu' φ h.isFrob
  have hd : DenseRange fun k : ℤ × ℤ => τ ^ k.1 * φ ^ k.2 := fun x => by
    let _ : CommGroup ↥(q.w.D ⊓ K) := { mul_comm := fun a b => Subtype.ext (commute h.deep a.2 b.2) }
    let H := (Subgroup.closure {τ, φ}).map (q.w.D ⊓ K).subtype
    have := h.isFrob.D_le H.isClosed_topologicalClosure (I_le h.moving h.isTau H.isClosed_topologicalClosure
      (H.le_topologicalClosure ⟨τ, Subgroup.subset_closure (.inl rfl), rfl⟩))
      (H.le_topologicalClosure ⟨φ, Subgroup.subset_closure (.inr rfl), rfl⟩) x.2
    refine closure_mono (fun y hy => ?_) (closure_subtype.2 this)
    obtain ⟨i, j, e⟩ := Subgroup.mem_closure_pair.1 hy
    exact ⟨(i, j), e⟩
  obtain ⟨f, fτ, fφ⟩ : ∃ f : ↥(q.w.D ⊓ K) →ₜ* Multiplicative (ℤ_[p] × ℤ_[p]),
      f τ = .ofAdd (1, 0) ∧ f φ = .ofAdd (0, 1) := by
    have uc : Continuous fun x => (u x).toAdd := u.continuous
    obtain ⟨t, tc, tτ, tφ⟩ : ∃ t : ↥(q.w.D ⊓ K) →* Multiplicative ℤ_[p], (Continuous fun x => (t x).toAdd) ∧
        t τ = .ofAdd (q.w.tame q.τ) ∧ t φ = 1 := by
      refine ⟨MonoidHom.mk' (fun x => .ofAdd (q.w.tame x - (u x).toAdd * q.w.tame φ)) fun x y => ?_,
        (q.w.continuous_tame.comp continuous_subtype_val).sub (uc.mul continuous_const), by simp [uτ]; rfl, by simp [uφ]⟩
      rw [← ofAdd_add, Subgroup.coe_mul, Place.tame_mul, mem_epsKer.1 (h.deep.2 x.2), map_mul, toAdd_mul, Units.val_one]
      congr 1; ring
    have : ∀ x, (t x).toAdd ∈ Set.range fun a => a * q.w.tame q.τ := fun x => hd.induction_on x
      ((isCompact_range (continuous_mul_const _)).isClosed.preimage tc) fun k => ⟨k.1, by simp [tτ, tφ]⟩
    choose s hs using this
    simp only at hs
    have key : ∀ x a, s x = a ↔ (t x).toAdd = a * q.w.tame q.τ := fun x a => by
      rw [← hs, mul_left_inj' (tame_ne_zero h.moving.not_mem_pPlaces h.isTau)]
    have sc : Continuous s := continuous_of_isClosed_graph (by
      simp only [Function.graph, key]; exact isClosed_eq (tc.comp continuous_fst) (by fun_prop))
    refine ⟨⟨MonoidHom.mk' (fun x => .ofAdd (s x, (u x).toAdd)) fun x y => ?_, sc.prodMk uc⟩, ?_, ?_⟩
    · rw [(key (x * y) (s x + s y)).2 (by simp [add_mul, hs]), map_mul]; rfl
    · change Multiplicative.ofAdd (s τ, (u τ).toAdd) = _
      rw [(key τ 1).2 (by simp [tτ]), uτ]; rfl
    · change Multiplicative.ofAdd (s φ, (u φ).toAdd) = _
      rw [(key φ 0).2 (by simp [tφ]), uφ]; rfl
  refine ⟨f, fun x e => (Subtype.ext e : x = τ) ▸ fτ, fun x e => (Subtype.ext e : x = φ) ▸ fφ, fun x hx M => ?_⟩
  obtain ⟨L, hL, hn⟩ := M.exists_normal_le
  obtain ⟨a, n, hpn, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd L.finiteIndex.index_ne_zero p hp.out.ne_one
  have fc : Continuous fun x => (f x).toAdd := f.continuous
  obtain ⟨⟨i, j⟩, h1, h2, h3⟩ := hd.exists_mem_open
    (s := {y | (y.1 ^ n)⁻¹ * x.1 ^ n ∈ L ∧ (p : ℤ_[p]) ^ a ∣ (f y).toAdd.1 ∧ (p : ℤ_[p]) ^ a ∣ (f y).toAdd.2})
    ((L.isOpen.preimage (f := fun y : ↥(q.w.D ⊓ K) => (y.1 ^ n)⁻¹ * x.1 ^ n) (by fun_prop)).inter
      (((isOpen_dvd a).prod (isOpen_dvd a)).preimage fc)) ⟨x, by simp [hx]⟩
  have key : ∀ (y : 𝔾 p) (k : ℤ), (p : ℤ) ^ a ∣ k → (y ^ k) ^ n ∈ L := by
    rintro y _ ⟨k, rfl⟩
    rw [zpow_mul', ← Nat.cast_pow, zpow_natCast, ← pow_mul, ← e]
    exact L.toSubgroup.pow_index_mem _
  refine ⟨n, hpn, hL ((mem_iff_of_near h1).1 ?_)⟩
  rw [Subgroup.coe_mul, (commute h.deep (τ ^ i).2 (φ ^ j).2).mul_pow]
  exact mul_mem (key q.τ i (by simpa [fτ, fφ] using h2)) (key q.φ j (by simpa [fτ, fφ] using h3))

end ArtinSoluble.Cheb
