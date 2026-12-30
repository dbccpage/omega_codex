import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
noncomputable section
namespace ArtinSoluble.Aux.AuxiliaryPrimeExistence₃
open DiscreteCohomology Dual Filter Topology

variable {p : ℕ} {K : LimitField p} {S T Q : Set (Place p)} {𝒜 : Set (𝔾 p)} {N H : Subgroup (𝔾 p)}

theorem exists_open {t : Set H} (ht : t ∈ 𝓝 1) : ∃ U : OpenNormalSubgroup (𝔾 p), ∀ x : H, ↑x ∈ U → x ∈ t := by
  obtain ⟨s, hs, hst⟩ := (mem_nhds_subtype _ _ _).1 ht
  obtain ⟨o, hos, ho, h1⟩ := mem_nhds_iff.1 hs
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  exact ⟨U, fun x hx => hst (hos (hU hx))⟩

theorem exists_open_mul (ho : IsOpen 𝒜) {a : 𝔾 p} (ha : a ∈ 𝒜) :
    ∃ U : OpenNormalSubgroup (𝔾 p), ∀ x ∈ U, a * x ∈ 𝒜 :=
  ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (ho.preimage (continuous_const_mul a))
    (show a * 1 ∈ 𝒜 by simpa)

theorem locConst {X : Type} {f : H → X} (hf : SmoothOn ⊤ f) : IsLocallyConstant f := by
  obtain ⟨U, hU⟩ := hf
  refine (IsLocallyConstant.iff_exists_open _).2 fun a => ⟨(fun b : H => ((a⁻¹ * b : H) : 𝔾 p)) ⁻¹' U,
    U.isOpen.preimage (by fun_prop), by simp [one_mem], fun b hb => ?_⟩
  simpa using hU a (a⁻¹ * b) trivial trivial hb

section
variable {M : Type} [AddCommGroup M] {ρ : Representation ℤ K.toSubgroup M} {h : K.toSubgroup → M}

theorem exists_zeros (hh : h ∈ Z1 ρ H) : ∃ N : Subgroup (𝔾 p), IsClosed (N : Set (𝔾 p)) ∧
    ∀ g : K.toSubgroup, ↑g ∈ H → (↑g ∈ N ↔ h g = 0) := by
  let Z : Subgroup K.toSubgroup :=
    { carrier := {g | ↑g ∈ H ∧ h g = 0}
      one_mem' := ⟨H.one_mem, Z1.map_one hh⟩
      mul_mem' := fun ha hb => ⟨H.mul_mem ha.1 hb.1, by simp [hh.2 _ _ ha.1 hb.1, ha.2, hb.2]⟩
      inv_mem' := fun {a} ha => ⟨H.inv_mem ha.1, by
        simpa [ha.2, Z1.map_one hh] using (hh.2 a⁻¹ a (H.inv_mem ha.1) ha.1).symm⟩ }
  obtain ⟨U, hU⟩ := hh.1
  refine ⟨Z.map K.toSubgroup.subtype ⊔ U.toSubgroup,
    Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right U.isOpen),
    fun g hg => ⟨fun e => ?_, fun e => Subgroup.mem_sup_left ⟨g, ⟨hg, e⟩, rfl⟩⟩⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, u, hu, e⟩ := Subgroup.mem_sup_of_normal_right.1 e
  simpa [ha.2] using hU a (a⁻¹ * g) ha.1 (H.mul_mem (H.inv_mem ha.1) hg) (by simp [← e]; exact hu)

theorem finite_detect [Fact p.Prime] (hρ : IsFin p ρ) (hT : IsPrimeSet K T)
    (h𝒜 : Generates (K.toSubgroup ⊓ N) 𝒜) :
    ∃ s : Set K.toSubgroup, s.Finite ∧ (∀ a ∈ s, ↑a ∈ 𝒜 ∧ ↑a ∈ N) ∧
      ∀ h ∈ Z1S ρ T, (∀ a ∈ s, h a = 0) → ∀ g : K.toSubgroup, ↑g ∈ N → h g = 0 := by
  have := finite_Z1S hρ hT
  choose a ha hne using fun h : {h : Z1S ρ T // ∃ a : K.toSubgroup, (↑a ∈ 𝒜 ∧ ↑a ∈ N) ∧ h.1 a ≠ 0} => h.2
  refine ⟨Set.range a, Set.finite_range a, Set.forall_mem_range.2 ha, fun h hh h0 g hg => ?_⟩
  obtain ⟨Z, hc, hZ⟩ := exists_zeros hh.1
  refine (hZ g trivial).1 (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) hc
    (h𝒜 ⟨g.2, hg⟩))
  intro x hx
  refine (hZ ⟨x, hx.2.1⟩ trivial).2 (by_contra fun e => ?_)
  exact hne ⟨⟨h, hh⟩, ⟨x, hx.2.1⟩, ⟨hx.1, hx.2.2⟩, e⟩ (h0 _ ⟨_, rfl⟩)
end

variable [hp : Fact p.Prime] {n : ℕ}

variable (K n) in
def mu : Representation ℤ K.toSubgroup (ZMod (p ^ n)) := twist K.toSubgroup (IsTorsionKilledByPow.zmod n)

@[simp] theorem mu_apply (g : K.toSubgroup) (x : ZMod (p ^ n)) : mu K n g x = epsMod p n g * x :=
  pmul_zmod _ _

theorem epsMod_apply (g : 𝔾 p) : epsMod p n g = PadicInt.toZModPow n (eps p g : ℤ_[p]) := rfl

theorem continuous_eps : Continuous fun g : K.toSubgroup => (eps p g : ℤ_[p]) :=
  Units.continuous_val.comp ((eps p).continuous.comp continuous_subtype_val)

theorem locConst_epsMod (n : ℕ) : IsLocallyConstant fun g : K.toSubgroup => epsMod p n g :=
  (IsLocallyConstant.iff_continuous _).2 ((continuous_red n).comp continuous_eps)

theorem isFin_mu : IsFin p (mu K n) := by
  obtain ⟨U, hU⟩ := exists_open ((locConst_epsMod (K := K) n).eventually_eq 1)
  refine ⟨inferInstance, fun m => ⟨U, fun g hg => ?_⟩, n, fun a => by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  have : epsMod p n g = 1 := (hU g hg).trans (map_one _)
  simp [this]

theorem mu_cocycle {h} (hh : h ∈ Z1 (mu K n) ⊤) (a b : K.toSubgroup) :
    h (a * b) = h a + epsMod p n a * h b := by rw [hh.2 a b trivial trivial, mu_apply]

variable (K) in
theorem exists_eps_ne_one : ∃ z : K.toSubgroup, (eps p z : ℤ_[p]) - 1 ≠ 0 := by
  have hu : IsUnit ((p + 1 : ℕ) : ℤ_[p]) :=
    PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
  obtain ⟨g, hg⟩ := eps_surjective hu.unit
  obtain ⟨k, hk, -, hm⟩ := K.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
  refine ⟨⟨_, hm⟩, ?_⟩
  rw [sub_ne_zero, map_pow, hg, Units.val_pow_eq_pow_val, hu.unit_spec]
  exact_mod_cast (Nat.one_lt_pow hk.ne' (Nat.succ_lt_succ hp.out.pos)).ne'

structure Coc (T : Set (Place p)) (s : Set K.toSubgroup) (d : ℤ_[p]) (h : K.toSubgroup → ℤ_[p]) : Prop where
  cont : Continuous h
  cyc : ∀ a b : K.toSubgroup, d ∣ h (a * b) - (h a + eps p a * h b)
  zero : ∀ a : K.toSubgroup, (a ∈ s ∨ ∃ w ∉ T, ↑a ∈ Place.I w) → d ∣ h a

theorem uniform_detect (hT : IsLevel K T) (h𝒜 : Rich K 𝒜) :
    ∃ s : Set K.toSubgroup, s.Finite ∧ (∀ a ∈ s, ↑a ∈ 𝒜 ∧ eps p a = 1) ∧
      ∀ n, ∀ h ∈ Z1S (mu K n) T, (∀ a ∈ s, h a = 0) → ∀ g : K.toSubgroup, eps p g = 1 → h g = 0 := by
  obtain ⟨z, hz⟩ := exists_eps_ne_one K
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible (mul_ne_zero hz p0) PadicInt.irreducible_p
  obtain ⟨s, hs, hsA, hdet⟩ := finite_detect (isFin_mu (n := k)) hT.toIsPrimeSet h𝒜
  have base (h) (c : Coc T s ((eps p z - 1) * p) h) (g : K.toSubgroup) (hg : eps p g = 1) :
      ((eps p z : ℤ_[p]) - 1) * p ∣ h g := by
    obtain ⟨c0, c1, c2⟩ := c
    simp only [hk.dvd_iff_dvd_left, ← toZModPow_eq_zero, map_sub, map_add, map_mul, sub_eq_zero] at c1 c2 ⊢
    obtain ⟨U, hU⟩ := exists_open
      (((IsLocallyConstant.iff_continuous _).2 ((continuous_red k).comp c0)).eventually_eq 1)
    refine hdet (fun g => PadicInt.toZModPow k (h g)) ⟨⟨⟨U, fun a u _ _ hu => ?_⟩,
      fun a b _ _ => by simp [c1, epsMod_apply]⟩, fun w hw a ha => c2 a (.inr ⟨w, hw, ha⟩)⟩
      (fun a ha => c2 a (.inl ha)) g hg
    have : PadicInt.toZModPow k (h u) = PadicInt.toZModPow k (h 1) := hU u hu
    beta_reduce
    rw [c1, this, ← c1, mul_one]
  have key (n : ℕ) (h) (c : Coc T s (p ^ n) h) : ∀ g : K.toSubgroup, eps p g = 1 → (p : ℤ_[p]) ^ n ∣ h g := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hd := pow_dvd_pow (p : ℤ_[p]) n.le_succ
      have pn := pow_ne_zero n p0
      have c1 (a b) := hd.trans (c.cyc a b)
      replace ih := ih ⟨c.cont, c1, fun a ha => hd.trans (c.zero a ha)⟩
      have sah (g : K.toSubgroup) : ∃ t : ℤ_[p], (eps p z - 1) * h g - (eps p g - 1) * h z = p ^ n * t := by
        have e : eps p (z * g * z⁻¹ * g⁻¹ : K.toSubgroup) = 1 := by simp
        obtain ⟨t0, e0⟩ := ih _ e
        obtain ⟨t1, e1⟩ := c1 (z * g * z⁻¹ * g⁻¹) (g * z)
        obtain ⟨t2, e2⟩ := c1 z g
        obtain ⟨t3, e3⟩ := c1 g z
        rw [e, show z * g * z⁻¹ * g⁻¹ * (g * z) = z * g by group, Units.val_one] at e1
        exact ⟨t0 + t1 - t2 + t3, by linear_combination e0 + e1 - e2 + e3⟩
      choose f hf using sah
      have hf1 (g : K.toSubgroup) (hg : eps p g = 1) : (eps p z - 1) * h g = p ^ n * f g := by
        simpa [hg] using hf g
      have cf : Coc T s ((eps p z - 1) * p) f := by
        refine ⟨?_, fun a b => ?_, fun a ha => ?_⟩
        · refine ((continuous_const_mul ((p : ℤ_[p]) ^ n)).isClosedEmbedding
            (mul_right_injective₀ pn)).isInducing.continuous_iff.2 (Continuous.congr ?_ hf)
          exact (continuous_const.mul c.cont).sub ((continuous_eps.sub continuous_const).mul continuous_const)
        · obtain ⟨t, ht⟩ := c.cyc a b
          have e := hf (a * b)
          rw [Subgroup.coe_mul, map_mul, Units.val_mul] at e
          exact ⟨t, mul_left_cancel₀ pn (by
            linear_combination ((eps p z : ℤ_[p]) - 1) * ht - e + hf a + (eps p a : ℤ_[p]) * hf b)⟩
        · obtain ⟨t, ht⟩ := c.zero a ha
          have e := hf1 a (ha.elim (fun h => (hsA a h).2) fun ⟨w, hw, h⟩ =>
            Place.eps_eq_one_of_mem_I (fun e => hw (hT.pPlaces_subset e)) h)
          exact ⟨t, mul_left_cancel₀ pn (by linear_combination ((eps p z : ℤ_[p]) - 1) * ht - e)⟩
      intro g hg
      obtain ⟨t, ht⟩ := base f cf g hg
      exact ⟨t, mul_left_cancel₀ hz (by linear_combination hf1 g hg + (p : ℤ_[p]) ^ n * ht)⟩
  refine ⟨s, hs, hsA, fun n h hh h0 g hg => ?_⟩
  choose l hl using ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) n)
  rw [← hl (h g), toZModPow_eq_zero]
  refine key n (l ∘ h) ⟨((locConst hh.1.1).comp l).continuous, fun a b => ?_, fun a ha => ?_⟩ g hg
  · simp [← toZModPow_eq_zero, hl, mu_cocycle hh.1, epsMod_apply]
  · rw [← toZModPow_eq_zero, Function.comp, hl]
    exact ha.elim (h0 a) fun ⟨w, hw, e⟩ => hh.2 w hw a e

theorem exists_primes (hT : IsLevel K T) {s : Set K.toSubgroup} (hs : s.Finite) (hA : ∀ a ∈ s, ↑a ∈ 𝒜) :
    ∃ Q, IsAux K T 𝒜 Q ∧ ((∀ a ∈ s, eps p a = 1) → ∀ w ∈ Q, w.IsDeep K) ∧ ∀ n, ∀ h ∈ Z1S (mu K n) T,
      (∀ w ∈ Q, h ∈ B1 (mu K n) w.D) → ∀ a ∈ s, epsMod p n a = 1 → h a = 0 := by
  have hU (a : s) : ∃ U : LimitField p, IsOpen 𝒜 → ∀ x ∈ U, a.1.1 * x ∈ 𝒜 := by
    by_cases ho : IsOpen 𝒜
    · obtain ⟨U, hU⟩ := exists_open_mul ho (hA a a.2); exact ⟨U.toOpenSubgroup, fun _ => hU⟩
    · exact ⟨⊤, fun h => (ho h).elim⟩
  choose U hU using hU
  choose q hq hD _ hav hram heps _ hM using fun a : s =>
    chebotarev hT.toIsPrimeSet (g := a.1.1) a.1.2 (Set.countable_singleton (U a))
  have hmem (a) : (q a).w ∈ primesOf K (Set.range fun a => (q a).w) := ⟨_, ⟨a, rfl⟩, Place.mem_prime_self _ _⟩
  refine ⟨primesOf K (Set.range fun a => (q a).w),
    ⟨isPrimeSet_primesOf _ (have := hs.to_subtype; (Set.finite_range _).image _), ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨_, ⟨a, rfl⟩, k, -, rfl⟩ g
    rw [smul_smul]; exact hav a _
  · rintro w ⟨_, ⟨a, rfl⟩, hw⟩
    exact ⟨q a, hmem a, hw, hq a, hD a, ⟨_, hA a a.2, a.1.2, hram a⟩,
      fun ho => by simpa using hU a ho _ (hM a _ rfl).2⟩
  · rintro h _ ⟨_, ⟨a, rfl⟩, k, hk, rfl⟩
    exact (((hq a).isFrob.isDeep_iff (hq a).moving.not_mem_pPlaces).2 ((heps a).trans (h a a.2))).smul hk
  · intro n h hh hQ a ha e
    let φ : K.toSubgroup := ⟨_, (hq ⟨a, ha⟩).isFrob.mem⟩
    obtain ⟨m, hm⟩ := hQ _ (hmem ⟨a, ha⟩)
    have e1 : epsMod p n φ = 1 := by rw [← e, epsMod_apply, epsMod_apply, heps]
    obtain ⟨Z, hc, hZ⟩ := exists_zeros hh.1
    have e2 := (hZ (a⁻¹ * φ) trivial).1 ((ramKer_le_iff hT.stable hc).2
      (fun w hw x hx => (hZ ⟨x, hx.2⟩ trivial).2 (hh.2 w hw _ hx.1)) (hram ⟨a, ha⟩))
    simpa [e1, e2, hm φ (hq _).isFrob.mem_D] using (mu_cocycle hh.1 a (a⁻¹ * φ)).symm

variable (K) in
def Kills (T Q : Set (Place p)) (c : ℕ) : Prop :=
  ∀ n, ∀ h ∈ Z1S (mu K n) T, (∀ w ∈ Q, h ∈ B1 (mu K n) w.D) → ∀ g : K.toSubgroup, eps p g = 1 → c • h g = 0

theorem exists_kills (hT : IsLevel K T) (h𝒜 : Rich K 𝒜) :
    ∃ Q, IsAux K T 𝒜 Q ∧ (∀ w ∈ Q, w.IsDeep K) ∧ Kills K T Q 1 := by
  obtain ⟨s, hs, hA, hdet⟩ := uniform_detect hT h𝒜
  obtain ⟨Q, hQ, hd, h0⟩ := exists_primes hT hs fun a ha => (hA a ha).1
  refine ⟨Q, hQ, hd fun a ha => (hA a ha).2, fun n h hh hB g hg => ?_⟩
  rw [hdet n h hh (fun a ha => h0 n h hh hB a ha (by simp [epsMod_apply, (hA a ha).2])) g hg, smul_zero]

theorem exists_kills_open (hT : IsLevel K T) (h𝒜 : IsOpen 𝒜) (a : K.toSubgroup) (ha : ↑a ∈ 𝒜)
    (he : eps p a = 1) : ∃ Q, IsAux K T 𝒜 Q ∧ (∀ w ∈ Q, w.IsDeep K) ∧ ∃ c ≠ 0, Kills K T Q c := by
  obtain ⟨s, hs, hA, hdet⟩ := uniform_detect (𝒜 := .univ) hT (.of_mul fun g hg => ⟨g, hg, trivial, trivial⟩)
  obtain ⟨U, hU⟩ := exists_open_mul h𝒜 ha
  let c := U.toSubgroup.index
  have hB : ∀ b ∈ insert a ((fun x => a * x ^ c) '' s), ↑b ∈ 𝒜 ∧ eps p b = 1 := by
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    exacts [⟨ha, he⟩, ⟨hU _ (U.toSubgroup.pow_index_mem x), by simp [he, (hA x hx).2]⟩]
  obtain ⟨Q, hQ, hd, h0⟩ := exists_primes hT ((hs.image _).insert a) fun b hb => (hB b hb).1
  refine ⟨Q, hQ, hd fun b hb => (hB b hb).2, c, (LimitField.finiteIndex U.toOpenSubgroup).1,
    fun n h hh hQ => hdet n (c • h) (nsmul_mem hh c) fun x hx => ?_⟩
  have h1 (b hb) := h0 n h hh hQ b hb (by simp [epsMod_apply, (hB b hb).2])
  have hk (k : ℕ) : h (a * x ^ k) = k • h x := by
    induction k with
    | zero => simpa using h1 a (.inl rfl)
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, mu_cocycle hh.1, ih, succ_nsmul]
      simp [epsMod_apply, he, (hA x hx).2]
  exact (hk c).symm.trans (h1 _ (.inr ⟨x, hx, rfl⟩))

end ArtinSoluble.Aux.AuxiliaryPrimeExistence₃
