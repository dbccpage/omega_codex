import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.Transport
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.FixedFieldPlaces
open _root_.ArtinAllFields.Cx Function Filter
open ArtinSoluble hiding eps
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [CommGroup G]

section
variable {K : Type} [Field K] [NumberField K] (v : Pl K) {T : Set (Pl K)} (a b : (Af K)ˣ)

def lg : ℤ := WithZero.log (Z.K.Ad.val v a.val)
theorem logValuation_mul₃ : lg v (a * b) = lg v a + lg v b := by rw [lg, Units.val_mul, map_mul, WithZero.log_mul (EpsilonCharacter.val_ne v a) (EpsilonCharacter.val_ne v b)]; rfl
def valuationLogHom : (Af K)ˣ →* Multiplicative ℤ := .mk' (fun a => .ofAdd (lg v a)) (logValuation_mul₃ v)
theorem logValuation_div : lg v (a / b) = lg v a - lg v b := (valuationLogHom v).map_div a b
theorem logValuation_zpow₂ (n : ℤ) : lg v (a ^ n) = n * lg v a := (valuationLogHom v).map_zpow a n
theorem logValuation_pow₂ (n : ℕ) : lg v (a ^ n) = n * lg v a := (valuationLogHom v).map_pow a n
theorem logValuation_prod (s : Finset (Pl K)) (f : _ → (Af K)ˣ) : lg v (∏ i ∈ s, f i) = ∑ i ∈ s, lg v (f i) := map_prod (valuationLogHom v) f s
theorem lg_part_eq_ite : lg v (part T a) = if v ∈ T then lg v a else 0 := by rw [lg, Lc.valuation_part]; split_ifs <;> rfl
theorem logValuation_uniformizer (w) : lg v (unif w) = if v = w then -1 else 0 := by rw [lg, Lc.valuation_unif]; split_ifs <;> rfl

theorem sunit_iff : IsSUnit T a ↔ ∀ v ∉ T, lg v a = 0 := forall₂_congr fun v _ => by
  rw [← WithZero.exp_log (EpsilonCharacter.val_ne v a), WithZero.exp_eq_one]; rfl

theorem near_unit {V : Set (Pl K)} (fin : V.Finite) (fi : (GlobalReciprocity.PrincipalSupSUnits (K := K) ∅).FiniteIndex) (j : ℕ) : ∃ e : ℕ, ∀ T (u : Kˣ), IsSUnit T (princ u) →
    (∀ w ∈ V, (p : ℤ) ^ e ∣ lg w (princ u)) → ∃ z, IsSUnit (T \ V) (princ (u * z ^ p ^ j)) := by
  obtain ⟨e, h, nd, ix⟩ := Nat.exists_eq_pow_mul_and_not_dvd fi.index_ne_zero p hp.out.ne_one
  obtain ⟨β, α, bz⟩ := Nat.isCoprime_iff_coprime.2 ((hp.out.coprime_iff_not_dvd.2 nd).pow_left j)
  refine ⟨e + j, fun T u hu d => ?_⟩
  choose! n d using d
  obtain ⟨c, hc : IsSUnit ∅ _⟩ := GlobalReciprocity.exists_div_princ_mem_sUnits ((GlobalReciprocity.PrincipalSupSUnits ∅).pow_index_mem (∏ w ∈ fin.toFinset, unif w ^ n w))
  refine ⟨c ^ α / u ^ β, (sunit_iff _).2 fun v o => ?_⟩
  have k := (sunit_iff _).1 hc v id
  simp only [logValuation_div, logValuation_pow₂, logValuation_prod, logValuation_zpow₂, logValuation_uniformizer, ix, mul_ite, mul_zero, Finset.sum_ite_eq, Set.Finite.mem_toFinset, sub_eq_zero] at k
  simp only [MonoidHom.map_mul, MonoidHom.map_pow, MonoidHom.map_div, MonoidHom.map_zpow, logValuation_mul₃, logValuation_pow₂, logValuation_div, logValuation_zpow₂, ← k]
  split_ifs with m
  · rw [d v m]; push_cast at bz ⊢; linear_combination -(p : ℤ) ^ (e + j) * n v * bz
  · simp [(sunit_iff _).1 hu v fun t => o ⟨t, m⟩]

omit hp in
theorem kills_part {g : Gen K} (h : g.Valid p) {ψ : (Af K)ˣ →* G} {k : ℕ} (o : ∀ a, ψ (part {g.w} a) ^ p ^ k = 1) (ϖ : ψ g.ϖ = 1) (τ : ψ g.τ = 1) : ψ (part {g.w} a) = 1 := by
  induction k with
  | zero => simpa using o a
  | succ k ih =>
  refine ih fun a => ?_
  obtain ⟨n, y, e⟩ := h.τ_gen (part {g.w} a * g.ϖ ^ lg g.w a) ((sunit_iff _).2 fun v _ => by
    have := (sunit_iff _).1 h.ϖ_unif v id
    rw [logValuation_div, sub_eq_zero] at this
    rw [logValuation_mul₃, lg_part_eq_ite, logValuation_zpow₂, this, logValuation_uniformizer]
    by_cases e : v = g.w <;> simp [e])
  have := congrArg (fun x => ψ (part {g.w} x)) e
  simp only [MonoidHom.map_mul, MonoidHom.map_pow, MonoidHom.map_zpow, part_part, Set.inter_self, h.ϖ_at, h.τ_at, ϖ, τ, one_pow, one_zpow, one_mul, mul_one] at this
  rw [this, ← pow_mul, ← pow_succ', o]

theorem prod_part (fin : T.Finite) : ∏ v ∈ fin.toFinset, part {v} a = part T a := GlobalReciprocity.prod_part (f := id) (by simpa using Set.bijOn_id T) a

theorem pows_nhds (fin : T.Finite) (n : ℕ) [NeZero n] : ∀ᶠ x : (Af K)ˣ in nhds 1, ∃ y, y ^ n = part T x := by
  have (v : Pl K) : ∀ᶠ x : (Af K)ˣ in nhds 1, ∃ y, y ^ n = Lc.evU v x :=
    (Lc.continuous_evalUnits v).tendsto' 1 1 (map_one _) ((PolarisedDeformation.GreenbergWilesCohomology.IsPerfectModEll.pow_open v (NeZero.pos n)).mem_nhds (Subgroup.one_mem _))
  filter_upwards [fin.eventually_all.2 fun v _ => this v] with x h
  choose! z k using fun v hv => (StageFunctoriality.evalUnits_surjective v).exists.1 (h v hv)
  exact ⟨∏ u ∈ fin.toFinset, part {u} (z u), Lc.idele_ext fun u => by simp +contextual [k]⟩

theorem smooth_part (fin : T.Finite) {n : ℕ} [NeZero n] {χ : (Af K)ˣ →* G} (o : ∀ a, χ a ^ n = 1) : IsLocallyConstant (χ ∘ part T) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun a => (((continuous_const_mul a⁻¹).tendsto' a 1 (inv_mul_cancel a)).eventually (pows_nhds fin n)).mono fun b ⟨y, e⟩ => by
    have := congrArg χ e.symm
    simp only [MonoidHom.map_pow, o, MonoidHom.map_mul, MonoidHom.map_inv, inv_mul_eq_one] at this
    exact this.symm
end

section
variable {R : Type} [CommRing R] (st : IsSt p R)
include st

omit hp in
theorem nil_iff (x : R) : IsNilpotent x ↔ ¬ IsUnit x := by
  obtain ⟨_, _, -⟩ := st
  exact Ring.KrullDimLE.isNilpotent_iff_mem_nonunits

omit hp in
theorem exists_exponent : ∃ k : ℕ, ∀ x : R, IsNilpotent (x - 1) → x ^ p ^ k = 1 := by
  have := st.artinian
  obtain ⟨k, e⟩ := IsArtinianRing.isNilpotent_nilradical (R := R)
  refine ⟨k, fun x h => ?_⟩
  simpa [pow_succ, e] using SModEq.pow_pow_add_one (I := nilradical R) (p := p) st.nil (SModEq.sub_mem.2 h) k

theorem nil_of_pow {x : R} {k : ℕ} (h : x ^ p ^ k = 1) : IsNilpotent (x - 1) := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.out (x - 1) 1 k
  rw [sub_add_cancel, h, one_pow] at e
  refine .of_pow (m := p ^ k) ?_
  rw [show (x - 1) ^ p ^ k = p * ((1 - x) * r) by linear_combination -e]
  exact (nilradical R).mul_mem_right _ st.nil
end

variable {E : ImagQuad p} {F : Fld E} (D : Num F) (S : F.Lev)

theorem back (C : ∀ (L : Type) [Field L] [NumberField L], Prop) (h : ∀ᶠ m in NatHyperfilter, C (F.StageField m)) : C D.K :=
  let ⟨_, s, c⟩ := ((ae_same D).and h).exists; s.back C c

theorem eventually_stagePlace_mem_iff (v) : ∀ᶠ m in NatHyperfilter, ∀ V, v.st m ∈ placeToStage F D.fld m '' V ↔ D.pl v m ∈ V := by
  filter_upwards [ae_same D, eventually_placeToStage_pl_eq_st D v] with m s e V
  rw [← e, s.bij.1.mem_set_image]

theorem existsUnique_prime (u : ℕ → Pl D.K) : ∃! v, ∀ᶠ m in NatHyperfilter, D.pl v m = u m :=
  (existsUnique_congr fun v => eventually_congr ((eventually_stagePlace_mem_iff D v).mono fun m h => by have := h {u m}; rwa [Set.image_singleton] at this)).1
    (Fld.existsUnique_prime fun m => placeToStage F D.fld m (u m))

theorem stagePlace_mem_wild_iff (v m) : (D.pl v m ∈ wild p _ ↔ Gal.Wild v) ∧ (D.pl v m ∈ D.X.P ↔ v.place ∈ E.P) ∧ (Gal.Wild v → D.pl v m = D.pl v 0) := by
  by_cases h : Gal.Wild v; swap
  · have t := (D.valid v h m).tame
    exact ⟨iff_of_false t h, iff_of_false (fun k => t (D.X.nonempty.2.1 k)) fun k => h (E.P_subset k), h.elim⟩
  obtain ⟨w, hw, e⟩ := (Ultrafilter.eventually_exists_mem_iff (f := NatHyperfilter) (P := fun w m => D.pl v m = w) (Lc.finite_wild p D.K)).1 (by
    filter_upwards [ae_same D, eventually_placeToStage_pl_eq_st D v, v.st_spec] with m s e k
    exact ⟨_, (s.mem_wild _).1 (e ▸ k.1.2 h), rfl⟩)
  obtain ⟨P, rfl⟩ := FieldType₂.under_surjective _ w
  obtain rfl := (existsUnique_prime D _).unique e (.of_forall (D.gen_const P))
  simp only [Num.pl, D.gen_const, D.mem_P, hw, h, true_and, imp_self, and_true, ← F.mover_smul]
  exact ((E.isPrimeSet_P F.le).stable.smul_mem_iff (F.mover_mem _)).symm

theorem exists_wild {w} (h : w ∈ wild p D.K) : ∃ v ∈ S.primes, ∀ m, D.pl v m = w := by
  obtain ⟨P, rfl⟩ := FieldType₂.under_surjective _ w
  exact ⟨_, S.mem_primes.2 (S.isLevel.pPlaces_subset ((stagePlace_mem_wild_iff D _ 0).1.1 (by rwa [Num.pl, D.gen_const]))), D.gen_const P⟩

theorem isLev (m) : IsLev p (D.lev S m) := ⟨S.primes.finite_toSet.image _, fun _ h => let ⟨v, a, b⟩ := exists_wild D S h; ⟨v, a, b m⟩⟩

theorem lev_diff (m) : D.lev S m \ wild p _ = Set.range fun v : Tame S => D.pl v m :=
  Set.ext fun _ => ⟨by rintro ⟨⟨v, h, rfl⟩, n⟩; exact ⟨⟨⟨v, h⟩, mt (stagePlace_mem_wild_iff D v m).1.2 n⟩, rfl⟩, by rintro ⟨v, rfl⟩; exact ⟨⟨v, v.1.2, rfl⟩, (D.valid v v.2 m).tame⟩⟩

theorem wildPartLimit_apply (a) : D.toH S a = D.lim S fun _ => part (wild p D.K) a := rfl
theorem wildPartLimit_part (a) : D.toH S (part (wild p D.K) a) = D.toH S a := by rw [wildPartLimit_apply, part_part, Set.inter_self, wildPartLimit_apply]

theorem wildPartLimit_continuous : Continuous (D.toH S) := continuous_of_continuousAt_one _ fun s h => by
  rw [map_one] at h
  obtain ⟨U, l⟩ := IsFiniteZpModule.exists_openSubgroup h
  obtain ⟨n, o⟩ := IsFiniteZpModule.exists_pow_mem U
  exact (pows_nhds (Lc.finite_wild p D.K) (p ^ n)).mono fun a ⟨y, e⟩ => l (by rw [← wildPartLimit_part, ← e, MonoidHom.map_pow]; exact o _)

theorem lim_part (V : ℕ → Set (Pl D.K)) (a) : D.lim S (fun m => part (V m) (a m)) = S.part {v | ∀ᶠ m in NatHyperfilter, D.pl v m ∈ V m} (D.lim S a) := by
  rw [lim_eq_of D S ((ae_same D).mono fun m s => s.map_part (V m) (a m)), S.localArtinSymbol_part, ← lim_eq]
  simp only [fun v => eventually_congr ((eventually_stagePlace_mem_iff D v).mono fun m h => h (V m))]

theorem up_lev : ∀ᶠ m in NatHyperfilter, ∀ a, up F D.fld m (part (D.lev S m) a) = part (S.st m) (up F D.fld m a) := by
  filter_upwards [ae_same D, placeToStage_lev D S] with m s e a
  rw [s.map_part, e]

theorem lim_pow (j : ℕ) (a) : (∃ h, h ^ p ^ j = D.lim S a) ↔ ∀ᶠ m in NatHyperfilter, ∃ y, y ^ p ^ j = part (D.lev S m) (a m) := by
  rw [lim_eq, S.exists_pow_eq_localArtinSymbol_iff]
  exact eventually_congr (by filter_upwards [ae_same D, up_lev D S] with m s e; rw [← e, s.pow])

theorem exists_chrCl {f : S.LevelClassGroup →* G} (h : IsLocallyConstant f) : ∃ χ : ℕ → (Af D.K)ˣ →* G, (∀ m, IsClassFn (D.lev S m) (χ m)) ∧
    ∀ a : ℕ → (Af D.K)ˣ, ∀ᶠ m in NatHyperfilter, χ m (a m) = f (S.recCl fun m => up F D.fld m (a m)) := by
  let χ (m) := (S.chrCl f m).comp (up F D.fld m)
  refine ⟨fun m => if IsClassFn (D.lev S m) (χ m) then χ m else 1, fun m => ?_, fun a => ?_⟩
  · dsimp only; split_ifs with k
    exacts [k, ⟨.const 1, fun _ _ => rfl, fun _ _ _ => rfl⟩]
  filter_upwards [ae_same D, placeToStage_lev D S, (S.isChrCl h).lim fun m => up F D.fld m (a m)] with m s e k
  rw [if_pos]
  exacts [k, (s.classFn _ (S.chrCl f m)).1 (e ▸ (S.isChrCl h).cls m)]

theorem exists_units (sj : Surjective S.art) {V} (le : V ⊆ wild p D.K) {a} (h : a ∈ S.U)
    (un : ∀ v : S.primes, D.pl v 0 ∈ V → S.part {v} a ∈ S.loc v.1.place '' (v.1.place.I ⊓ F.G : Subgroup _)) :
    ∃ u : ℕ → D.Kˣ, (∀ m, IsSUnit (D.lev S m \ V) (princ (u m))) ∧ D.lim S (fun m => princ (u m)) = a := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℕ → D.Kˣ, (∀ᶠ m in NatHyperfilter, IsSUnit (D.lev S m) (princ (u m))) ∧ D.lim S (fun m => princ (u m)) = a := by
    obtain ⟨u, hu, rfl⟩ := (S.mem_U_iff_st (by rw [MonoidHom.range_eq_top.2 sj]; infer_instance) a).1 h
    obtain ⟨u', e⟩ := ((ae_same D).mono fun m s => s.map_princ' (u m)).choice
    refine ⟨u', ?_, lim_eq_of D S ?_⟩ <;> filter_upwards [e, ae_same D, placeToStage_lev D S] with m e s l
    · rw [← e, ← s.isSUnit_image_iff, s.right, l]; exact hu m
    · rw [← e, s.right]
  have dv (j : ℕ) (w) (hw : w ∈ V) : ∀ᶠ m in NatHyperfilter, (p : ℤ) ^ j ∣ lg w (princ (u m)) := by
    obtain ⟨v, hv, pl⟩ := exists_wild D S (le hw)
    obtain ⟨x, ux, e⟩ := (S.image_inertia _).le (un ⟨v, hv⟩ (pl 0 ▸ hw))
    have : {t : S.primes | ∀ᶠ m in NatHyperfilter, D.pl t m ∈ ({w} : Set _)} = {⟨v, hv⟩} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨.of_forall pl, fun t h => Subtype.ext ((existsUnique_prime D fun _ => w).unique h (.of_forall pl))⟩
    dsimp only at e
    rw [← this, ← lim_part, ← lim_down D, eq_comm, ← div_eq_one, ← MonoidHom.map_div] at e
    filter_upwards [(lim_pow D S j _).1 ⟨1, (one_pow _).trans e.symm⟩, ae_same D] with m ⟨y, e⟩ s
    replace e := congrArg (lg w) e.symm
    rw [logValuation_pow₂, lg_part_eq_ite, if_pos ⟨v, hv, pl m⟩, Pi.div_apply, logValuation_div, lg_part_eq_ite, if_pos (Set.mem_singleton _), (sunit_iff (T := ∅) (down F D.fld m _)).1
      (by rw [← s.isSUnit_image_iff, s.right, Set.image_empty]; exact GlobalReciprocity.part_mem _ (ux m)) w id, sub_zero, Nat.cast_pow] at e
    exact ⟨_, e⟩
  have fin := (Lc.finite_wild p D.K).subset le
  let P (m j : ℕ) := ∃ z, IsSUnit (D.lev S m \ V) (princ (u m * z ^ p ^ j))
  have ae (j) : ∀ᶠ m in NatHyperfilter, P m j := by
    obtain ⟨e, k⟩ := near_unit (p := p) fin (back D (fun L _ _ => (GlobalReciprocity.PrincipalSupSUnits (K := L) ∅).FiniteIndex) (.of_forall fun m => (GlobalReciprocity.isRec F m).finite _)) j
    filter_upwards [hu, fin.eventually_all.2 (dv e)] with m using k _ _
  choose z hz using fun m => Nat.findGreatest_spec (P := P m) m.zero_le ⟨(u m)⁻¹, by rw [pow_zero, pow_one, mul_inv_cancel, MonoidHom.map_one]; exact (GlobalReciprocity.SU _).one_mem⟩
  refine ⟨_, hz, div_eq_one.1 (GlobalReciprocity.eq_one_of_pows fun j => ?_)⟩
  rw [← MonoidHom.map_div, lim_pow]
  filter_upwards [ae j, Nat.hyperfilter_le_atTop (eventually_ge_atTop j)] with m a b
  obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_findGreatest (P := P m) b a)
  rw [Pi.div_apply, e, MonoidHom.map_mul, mul_div_cancel_left, pow_add, pow_mul, MonoidHom.map_pow, MonoidHom.map_pow]
  exact ⟨_, rfl⟩

theorem le_depth {v : F.Prime} (h : v.place.IsDeep F.G) (j : ℕ) : ∀ᶠ m in NatHyperfilter, j ≤ depth p (D.pl v m) := by
  have tr {L : Type} [Field L] [NumberField L] {f f'} {g : Pl D.K → Pl L} (s : Same f f' g) (w) : depth p w = depth p (g w) := by cases s; rfl
  filter_upwards [ae_same D, eventually_placeToStage_pl_eq_st D v, v.deep_st h (j * 2)] with m s e d
  have := NumberField.HeightOneSpectrum.one_lt_absNorm (v.st m)
  rw [tr s, e, depth, Nat.le_div_iff_mul_le two_pos, ← padicValNat_dvd_iff_le (by omega)]
  exact (Nat.modEq_iff_dvd' this.le).1 d.symm

variable {Λ : Type} [CommRing Λ]

variable {D S} in
theorem chr_unique {δ : S.H →* Λˣ} {m χ χ'} (h : D.IsChr δ m χ) (h' : D.IsChr δ m χ') : χ = χ' := MonoidHom.ext fun a => by
  rw [← h.at_, ← h'.at_, ← prod_part a (isLev D S m).finite, map_prod, map_prod]
  refine Finset.prod_congr rfl fun w hw => ?_
  by_cases n : w ∈ wild p D.K
  · rw [← Set.inter_eq_right.2 (Set.singleton_subset_iff.2 n), ← part_part, h.wild, h'.wild]
  obtain ⟨v, rfl⟩ := (lev_diff D S m).le ⟨by simpa using hw, n⟩
  obtain ⟨k, o⟩ := h.order
  obtain ⟨k', o'⟩ := h'.order
  refine div_eq_one.1 (kills_part a (D.valid v v.2 m) (ψ := χ / χ') (k := k + k') (fun a => ?_) (div_eq_one.2 ((h.ϖ v).trans (h'.ϖ v).symm))
    (div_eq_one.2 ((h.τ v).trans (h'.τ v).symm)))
  rw [MonoidHom.div_apply, div_pow, pow_add, pow_mul, pow_mul', ← χ.pow_apply, ← χ'.pow_apply, o, o']; simp

variable {D S} in
theorem chr_eq {δ : S.H →* Λˣ} {m χ} (h : D.IsChr δ m χ) : D.chr δ m = χ :=
  have e : ∃ χ, D.IsChr δ m χ := ⟨χ, h⟩; (dif_pos e).trans (chr_unique e.choose_spec h)

theorem chr_spec (j : ℕ) (a : ℕ → (Af D.K)ˣ) : ∀ᶠ m in NatHyperfilter, ∀ δ : S.H →* Λˣ, (∀ h, δ h ^ p ^ j = 1) → D.IsChr δ m (D.chr δ m) ∧ D.chr δ m (a m) = δ (D.lim S a) := by
  let U := (powMonoidHom (p ^ j) : S.H →* S.H).range
  have op := IsFiniteZpModule.isOpen_range_pow S.H j
  have := U.quotient_finite_of_isOpen op
  obtain ⟨χ, l⟩ : ∃ χ : ℕ → (Af D.K)ˣ →* S.H ⧸ U, ∀ a, ∀ᶠ m in NatHyperfilter, χ m (a m) = D.lim S a :=
    ⟨fun m => (S.stageCharacter (QuotientGroup.mk' U) m).comp (up F D.fld m), fun a => by rw [lim_eq]; exact (S.isChrH (GlobalReciprocity.smooth_mk op)).lim fun m => up F D.fld m (a m)⟩
  have at_ : ∀ᶠ m in NatHyperfilter, ∀ a, χ m (part (D.lev S m) a) = χ m a := Fld.eventually_forall fun a => by
    filter_upwards [l a, l fun m => part (D.lev S m) (a m)] with m e e'
    rw [e, e', lim_congr D S (b := a) (.of_forall fun m => by rw [part_part, Set.inter_self])]
  have wl : ∀ᶠ m in NatHyperfilter, ∀ a, χ m (part (wild p D.K) a) = D.toH S a := Fld.eventually_forall fun a => by
    have k (a b : ℕ → (Af D.K)ˣ) : (D.lim S (fun m => part (wild p D.K) (a m)) : S.H ⧸ U) = D.lim S (fun m => part (wild p D.K) (b m)) ↔
        ∀ᶠ m in NatHyperfilter, ∃ y, y ^ p ^ j = part (wild p D.K) (a m / b m) := by
      rw [QuotientGroup.eq_iff_div_mem, ← MonoidHom.map_div]
      exact (lim_pow D S j _).trans (by simp only [Pi.div_apply, MonoidHom.map_div, part_part, fun m => Set.inter_eq_right.2 (isLev D S m).wild])
    obtain ⟨c, e⟩ := (Ultrafilter.eventually_exists_iff (f := NatHyperfilter) (P := fun c m => (D.toH S (a m) : S.H ⧸ U) = c)).1 (.of_forall fun _ => ⟨_, rfl⟩)
    obtain ⟨n, rfl⟩ := e.exists
    have := (k a fun _ => a n).2 (e.mono fun m e => eventually_const.1 ((k (fun _ => a m) fun _ => a n).1 e))
    filter_upwards [e, l fun m => part (wild p D.K) (a m)] with m e l
    rw [l, e, this, wildPartLimit_apply]
  filter_upwards [at_, wl, l a, eventually_all.2 fun v : Tame S => l fun m => (D.gen v m).ϖ, eventually_all.2 fun v : Tame S => l fun m => (D.gen v m).τ]
    with m at_ wl l ϖ τ δ o
  let f := QuotientGroup.lift U δ (by rintro _ ⟨h, rfl⟩; exact (δ.map_pow _ _).trans (o h))
  have o : ∀ c, f c ^ p ^ j = 1 := QuotientGroup.forall_mk.2 o
  simp only [D.lim_ϖ, D.lim_τ] at ϖ τ
  have h : D.IsChr δ m (f.comp (χ m)) := ⟨fun a => congrArg f (at_ a), ⟨j, MonoidHom.ext fun a => o (χ m a)⟩, fun a => congrArg f (wl a), fun v => congrArg f (ϖ v), fun v => congrArg f (τ v)⟩
  rw [chr_eq h]
  exact ⟨h, congrArg f l⟩

variable {S} {N : ℕ} {R : ℕ → Type} [∀ j, CommRing (R j)] {y : Datum N (StageRingProduct R) S} (h : y.Ok)
include h

theorem exists_order (j) : ∃ n : ℕ, ∀ m k a, (y.at_ (j, m)).δ k a ^ p ^ n = 1 :=
  (exists_exponent (h.ring j)).imp fun _ o m k a => Units.ext (o _ ((nil_iff (h.ring j) _).2 ((h.small (j, m)).δ k a)))

theorem exists_chrs_pow_prime_pow_eq_one (i k) : ∃ n : ℕ, ∀ a, D.stageCharacter₂ y i k a ^ p ^ n = 1 := by
  unfold Num.stageCharacter₂ Num.chr; split_ifs with e
  · exact e.choose_spec.order.imp fun _ o a => DFunLike.congr_fun o a
  · exact (exists_order h i.1).imp fun _ o a => o i.2 k _

theorem eventually_isChr_and_chrs_eq_delta_lim (a : StageIndex₂ → (Af D.K)ˣ) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ k, D.IsChr ((y.at_ i).δ k) i.2 (D.stageCharacter₂ y i k) ∧
    D.stageCharacter₂ y i k (a i) = (y.at_ i).δ k (D.lim S fun m => a (i.1, m)) := Pat.eventually_stageUltrafilter_iff.2 <| .of_forall fun j =>
  let ⟨n, o⟩ := exists_order h j; (chr_spec (Λ := R j) D S n fun m => a (j, m)).mono fun m s k => s _ (o m k)

theorem isChart : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, IsChart p (fun v : Tame S => D.gen v i.2) (y.at_ i).poly (nilradical _) := Pat.eventually_stageUltrafilter_iff.2 <| .of_forall fun j => by
  have := (h.ring j).artinian
  obtain ⟨n, e⟩ := IsArtinianRing.isNilpotent_nilradical (R := R j)
  filter_upwards [injOn D S, eventually_all.2 fun v : Tame S => le_depth D ((h.deep _ (S.mem_primes.1 v.1.2)).resolve_left v.2) n] with m inj d
  refine ⟨fun u v e => Subtype.ext (Subtype.ext (inj u.1.2 v.1.2 e)), fun v => D.valid v v.2 m, (h.ring j).nil, fun v k => ?_, fun v => pow_eq_zero_of_le (d v) e⟩
  simp only [Datum.poly, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
  exact sum_mem fun i _ => Ideal.mul_mem_right _ _ ((nil_iff (h.ring j) _).2 ((h.small (j, m)).η v i))

end ArtinAllFields.EF.Sh.FixedFieldPlaces
