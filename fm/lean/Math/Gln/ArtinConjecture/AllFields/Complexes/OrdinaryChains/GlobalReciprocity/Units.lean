import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GlobalReciprocity.ArtinSymbol
noncomputable section
open scoped Classical
namespace ArtinAllFields.Cx.GlobalReciprocity
open ArtinSoluble Function Lc Filter

section
variable {K G : Type} [Field K] [NumberField K] {T : Set (Pl K)} {x : (Af K)ˣ} {n r : ℕ} [CommGroup G]

theorem exists_div_princ_mem_sUnits (h : x ∈ PrincipalSupSUnits T) : ∃ a, x / princ a ∈ SU T := by
  obtain ⟨_, ⟨a, rfl⟩, u, hu, rfl⟩ := Subgroup.mem_sup.1 h
  exact ⟨a, by rwa [mul_div_cancel_left]⟩

theorem mem_sUnits_of_pow (hn : n ≠ 0) (h : x ^ n ∈ SU T) : x ∈ SU T := fun v o =>
  (pow_eq_one_iff_left hn).1 ((map_pow _ _ _).symm.trans (h v o))

theorem pow_eq_one [Finite G] (h : ∀ x : G, ∃ y, y ^ (n * r) = x ^ n) {x : G} (e : x ^ (n * r) = 1) : x ^ n = 1 := by
  simp only [pow_mul] at h e
  have : Injective fun a : (powMonoidHom n : G →* G).range => a ^ r := Finite.injective_iff_surjective.2 <| by
    rintro ⟨_, x, rfl⟩
    obtain ⟨y, e⟩ := h x
    exact ⟨⟨_, y, rfl⟩, Subtype.ext e⟩
  exact congrArg Subtype.val (@this ⟨_, x, rfl⟩ 1 (Subtype.ext (e.trans (one_pow r).symm)))

theorem pow_mem_of {W : Subgroup G} (f : W.FiniteIndex) (h : ∀ x : G, ∃ y, x ^ n / y ^ (n * r) ∈ W) {x : G} (e : x ^ (n * r) ∈ W) : x ^ n ∈ W :=
  (QuotientGroup.eq_one_iff _).1 <| pow_eq_one (G := G ⧸ W) (r := r) (x := x) (QuotientGroup.forall_mk.2 fun x =>
    let ⟨y, e⟩ := h x; ⟨y, (QuotientGroup.eq_iff_div_mem.2 e).symm⟩) ((QuotientGroup.eq_one_iff _).2 e)

theorem near_unit {y u : (Af K)ˣ} {a} (hu : u ∈ SU T) (e : part T x = y ^ (n * r) * princ a * part Tᶜ u) (h : y ^ (n * r) ∈ PrincipalSupSUnits T → y ^ n ∈ PrincipalSupSUnits T) :
    ∃ c, princ c ∈ SU T ∧ ∃ z, z ^ r = part T (x / princ c) := by
  have m := (mul_mem_cancel_right (part_mem Tᶜ hu)).1 (e ▸ part_mem_sUnits T x)
  obtain ⟨b, hb⟩ := exists_div_princ_mem_sUnits (h (((PrincipalSupSUnits T).mul_mem_cancel_right (Subgroup.mem_sup_left ⟨a, rfl⟩)).1 (Subgroup.mem_sup_right m)))
  rw [show y ^ (n * r) * princ a = (y ^ n / princ b) ^ r * princ (b ^ r * a) by
    rw [MonoidHom.map_mul, MonoidHom.map_pow, div_pow, ← mul_assoc, div_mul_cancel, pow_mul]] at e m
  refine ⟨_, (mul_mem_cancel_left (pow_mem hb r)).1 m, part T (y ^ n / princ b), ?_⟩
  replace e := congrArg (part T) e
  rw [MonoidHom.map_mul, part_part, part_part, Set.inter_self, Set.inter_compl_self, part_empty, mul_one, MonoidHom.map_mul] at e
  rw [MonoidHom.map_div _ x, e, mul_div_cancel_right, MonoidHom.map_pow]

theorem mem_zpowers {p : ℕ} [hp : Fact p.Prime] [Finite G] [IsCyclic G] {a z : G} (ha : a ^ p = 1) (hz : z ^ p = 1) (ne : z ≠ 1) : a ∈ Subgroup.zpowers z :=
  (Subgroup.eq_of_le_of_card_ge (K := (powMonoidHom p : G →* G).ker) (Subgroup.zpowers_le.2 hz) (by
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_zpowers, orderOf_eq_prime hz ne]; exact Nat.gcd_le_right _ hp.out.pos)).ge ha

theorem local_root {p : ℕ} [hp : Fact p.Prime] {ζ : Kˣ} (h : IsPrimitiveRoot ζ.1 p) (e : x ^ p ^ n = part T (princ ζ)) {v} (hv : v ∈ T) :
    IsPrimitiveRoot (ev v x.1) (p ^ (n + 1)) := by
  have k : IsPrimitiveRoot (ev v x.1 ^ p ^ n) p := by
    rw [← RingHom.map_pow, ← Units.val_pow_eq_pow_val, e, ev_part, if_pos hv]
    exact h.map_of_injective ((ev v).comp (algebraMap K (Af K))).injective
  exact orderOf_eq_prime_pow (k.ne_one hp.out.one_lt) (by rw [pow_succ, pow_mul, k.1]) ▸ IsPrimitiveRoot.orderOf _
end

variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} (S : F.Lev)

theorem pic_pow {n : ℕ} (h : ∀ c, ∃ a, S.art a = c ^ n) (j : ℕ) : ∀ᶠ m in NatHyperfilter, ∀ x : (Af (F.StageField m))ˣ, ∃ y, x ^ n / y ^ p ^ j ∈ PrincipalSupSUnits (S.st m) := Fld.eventually_forall fun x => by
  obtain ⟨z, e⟩ := S.localArtinSymbol_surjective.exists.1 (h (rc S x))
  filter_upwards [(rc_pow S j (x ^ n / fun m => part (S.st m) (z m))).1 ⟨1, by rw [MonoidHom.map_div, rc_part, e, MonoidHom.map_pow, div_self', one_pow]⟩]
    with m ⟨y, u, a, hu, e⟩
  rw [Pi.div_apply, Pi.pow_apply, div_eq_iff_eq_mul] at e
  exact ⟨y, by rw [e, mul_assoc, mul_assoc, mul_div_cancel_left]; exact Subgroup.mul_mem_sup ⟨a, rfl⟩ (mul_mem (part_mem _ hu) (part_mem_sUnits _ _))⟩

theorem pic_div (h : Surjective S.art) : ∀ᶠ m in NatHyperfilter, ∀ x, ∃ y : (Af (F.StageField m))ˣ, x / y ^ p ∈ PrincipalSupSUnits (S.st m) := by
  simpa only [pow_one] using pic_pow S (n := 1) (fun _ => h _) 1

theorem pic_st (h : Surjective S.art) : ∀ᶠ m in NatHyperfilter, ∃ n, ¬ p ∣ n ∧ ∀ x : (Af (F.StageField m))ˣ, ∃ a : (F.StageField m)ˣ, IsSUnit (S.st m) (x ^ n / princ a) := by
  have key {G : Type} [CommGroup G] {W : Subgroup G} (f : W.FiniteIndex) (h : ∀ x : G, ∃ y, x / y ^ p ∈ W) : ∃ n, ¬ p ∣ n ∧ ∀ x, x ^ n ∈ W := by
    refine ⟨W.index, fun d => ?_, W.pow_index_mem⟩
    obtain ⟨x, e⟩ := QuotientGroup.exists_mk.1 (exists_prime_orderOf_dvd_card' (G := G ⧸ W) p d)
    rw [orderOf_eq_prime_iff, ← QuotientGroup.mk_pow, Ne, QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff] at e
    exact e.2 (by simpa using pow_mem_of (n := 1) (r := p) (x := x) f (by simpa) (by simpa using e.1))
  exact (pic_div S h).mono fun m h => (key ((isRec F m).finite _) h).imp fun n k => ⟨k.1, fun x => exists_div_princ_mem_sUnits (k.2 x)⟩

def rho : (∀ m, (F.StageField m)ˣ) →* S.H := S.localArtinSymbol.comp (MonoidHom.piMap fun _ => princ)

theorem rho_apply (u) : rho S u = S.localArtinSymbol fun m => princ (u m) := rfl

theorem rho_mem {u : ∀ m, (F.StageField m)ˣ} (h : ∀ᶠ m in NatHyperfilter, princ (u m) ∈ SU (S.st m)) : rho S u ∈ S.U :=
  S.mem_U.2 ((rc_unram S (fun m => princ (u m)) h).symm.trans ((isRecCl_rc S).princ u))

theorem mem_U_iff_st (h : S.art.toMonoidHom.range.FiniteIndex) (a : S.H) :
    a ∈ S.U ↔ ∃ u : ∀ m, (F.StageField m)ˣ, (∀ m, princ (u m) ∈ SU (S.st m)) ∧ rho S u = a := by
  refine ⟨fun ha => ?_, fun ⟨u, hu, e⟩ => e ▸ rho_mem S (.of_forall hu)⟩
  obtain ⟨x, rfl⟩ := S.localArtinSymbol_surjective a
  obtain ⟨e, he⟩ := IsFiniteZpModule.exists_pow_mem (p := p)
    ⟨_, S.art.toMonoidHom.range.isOpen_of_isClosed_of_finiteIndex (isCompact_range S.art.continuous).isClosed⟩
  let P (m j : ℕ) := ∃ c, princ c ∈ SU (S.st m) ∧ ∃ z, z ^ p ^ j = part (S.st m) (x m / princ c)
  have ae (j) : ∀ᶠ m in NatHyperfilter, P m j := by
    filter_upwards [pic_pow S he (e + j), (rc_pow S (e + j) fun m => part (S.st m) (x m)).1 ⟨1, by rw [rc_part, S.mem_U.1 ha, one_pow]⟩]
      with m pic ⟨y, u, a, hu, k⟩
    rw [pow_add] at pic k
    exact near_unit hu k (pow_mem_of ((isRec F m).finite _) pic)
  choose u hu z hz using fun m => Nat.findGreatest_spec (P := P m) m.zero_le ⟨1, ((SU _).comap princ).one_mem, _, pow_one _⟩
  refine ⟨u, hu, (div_eq_one.1 (eq_one_of_pows fun j => ?_)).symm⟩
  rw [rho_apply, ← MonoidHom.map_div, S.exists_pow_eq_localArtinSymbol_iff]
  filter_upwards [ae j, Nat.hyperfilter_le_atTop (eventually_ge_atTop j)] with m a b
  obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_findGreatest (P := P m) b a)
  exact ⟨z m ^ p ^ r, by rw [← pow_mul, ← pow_add, ← e]; exact hz m⟩

theorem rho_root (h : Surjective S.art) {ζ : ∀ m, (F.StageField m)ˣ} (hζ : ∀ m, IsPrimitiveRoot (ζ m).1 p) : rho S ζ ≠ 1 := fun o => by
  obtain ⟨n, -, k⟩ := F.q_spec'
  refine n.not_succ_le_self ((k _).1 fun g hg => ?_)
  obtain ⟨x, e⟩ := S.localArtinSymbol_surjective.exists.1 (h (S.toCl ⟨g, hg⟩))
  rw [← rc_part, rc_apply] at e
  have t := tendsto_eps fun m => part (S.st m) (x m)
  rw [← S.desc_toCl S.has_ε, e, S.desc_toCl S.has_ε] at t
  refine (IsFiniteZpModule.isClopen_dvd _).isClosed.mem_of_tendsto (((Units.continuous_val.tendsto _).comp t).sub_const 1) ?_
  filter_upwards [(S.exists_pow_eq_localArtinSymbol_iff n fun m => princ (ζ m)).1 ⟨1, (one_pow _).trans o.symm⟩] with m ⟨y, e⟩
  have := (F.side m).dvd_eps (R := ℤ_[p]) (S.st m) (fun v hv => ⟨_, local_root (hζ m) e hv⟩) (x m)
  simpa only [Set.mem_setOf_eq, comp_apply, Cx.eps, MonoidHom.comp_apply, part_univ] using this

theorem units_st (h : S.HasSplitArtinAndInjectiveUnits) (j : ℕ) : ∀ᶠ m in NatHyperfilter, ∀ u : (F.StageField m)ˣ, princ u ∈ SU (S.st m) →
    (∃ y, y ^ p ^ j = part (S.st m) (princ u)) → ∃ a, a ^ p ^ j = u := by
  obtain ⟨⟨s, hs⟩, cyc⟩ := h
  have sj : Surjective S.art := fun c => ⟨_, hs c⟩
  have mu (m) : ∃ ζ : (F.StageField m)ˣ, IsPrimitiveRoot ζ.1 p := let ⟨ζ, h⟩ := (F.side m).mu; ⟨.mk0 ζ (h.ne_zero hp.out.ne_zero), h⟩
  choose ζ hζ using mu
  have ζp (m) : ζ m ^ p = 1 := Units.ext (hζ m).1
  let W (m) := (SU (S.st m)).comap princ
  have root {m b} (h : b ^ p ∈ W m) : b ∈ W m := mem_sUnits_of_pow hp.out.ne_zero (by rwa [← MonoidHom.map_pow])
  have ζW (m) : ζ m ∈ W m := root (ζp m ▸ one_mem _)
  have cy {a z : S.H} (ma : a ∈ S.U) (mz : z ∈ S.U) (ha : a ^ p = 1) (hz : z ^ p = 1) (ne : z ≠ 1) : ∃ i : ℤ, z ^ i = a :=
    (mem_zpowers (p := p) (G := CommGroup.torsion S.U) (a := ⟨⟨a, ma⟩, isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.out.pos, Subtype.ext ha⟩⟩)
      (z := ⟨⟨z, mz⟩, isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.out.pos, Subtype.ext hz⟩⟩) (Subtype.ext (Subtype.ext ha)) (Subtype.ext (Subtype.ext hz))
      fun e => ne congr($(e).1.1)).imp fun _ e => congrArg (fun x : CommGroup.torsion S.U => x.1.1) e
  have ker (u : ∀ m, (F.StageField m)ˣ) (hu : ∀ᶠ m in NatHyperfilter, u m ∈ W m) (o : rho S u = 1) : ∀ᶠ m in NatHyperfilter, ∃ a, a ^ p ^ j = u m := by
    induction j generalizing u with
    | zero => exact .of_forall fun m => ⟨_, pow_one _⟩
    | succ j ih =>
    have one : ∀ᶠ m in NatHyperfilter, ∃ b, b ^ p = u m := by
      filter_upwards [hu, pic_div S sj, (S.exists_pow_eq_localArtinSymbol_iff 1 fun m => princ (u m)).1 ⟨1, (one_pow _).trans o.symm⟩] with m a b c
      exact (isRec F m).kummer (F.side m).mu _ (S.isLev_st m).wild b _ a (by rwa [pow_one] at c)
    obtain ⟨b, e⟩ := choose_ae one
    have hb : ∀ᶠ m in NatHyperfilter, b m ∈ W m := (hu.and e).mono fun m k => root (k.2 ▸ k.1)
    obtain ⟨i, hi⟩ := cy (rho_mem S hb) (rho_mem S (.of_forall ζW))
      (by rw [← MonoidHom.map_pow, ← o, rho_apply, rho_apply]; exact localArtinSymbol_congr_part S (e.mono fun m k => by rw [Pi.pow_apply, k]))
      (by rw [← MonoidHom.map_pow, show ζ ^ p = 1 from funext ζp, MonoidHom.map_one]) (rho_root S sj hζ)
    filter_upwards [e, ih (b / ζ ^ i) (hb.mono fun m k => div_mem k (zpow_mem (ζW m) i)) (by rw [MonoidHom.map_div, MonoidHom.map_zpow, hi, div_self'])]
      with m e ⟨a, k⟩
    exact ⟨a, by rw [pow_succ, pow_mul, k, Pi.div_apply, div_pow, e, Pi.pow_apply, ← zpow_natCast, zpow_comm, zpow_natCast, ζp, one_zpow, div_one]⟩
  refine Fld.eventually_forall fun u => Z.los_eventually_imp fun hu => Z.los_eventually_imp fun l => ?_
  obtain ⟨a, e : _ = rho S u⟩ := (S.exists_pow_eq_localArtinSymbol_iff j fun m => princ (u m)).2 l
  obtain ⟨b, hb, k⟩ := (mem_U_iff_st S (by rw [MonoidHom.range_eq_top.2 sj]; infer_instance) (a / s (S.art a))).1 (S.mem_U.2 (by rw [map_div, hs, div_self']))
  filter_upwards [ker (u / b ^ p ^ j) (hu.mono fun m k => (W m).div_mem k ((W m).pow_mem (hb m) _)) (by
    rw [MonoidHom.map_div, MonoidHom.map_pow, k, div_pow, ← map_pow s, ← map_pow S.art, e, S.mem_U.1 (rho_mem S hu), map_one, div_one, div_self'])] with m ⟨c, k⟩
  exact ⟨c * b m, by rw [mul_pow, k]; exact div_mul_cancel (u m) _⟩

end ArtinAllFields.Cx.GlobalReciprocity
