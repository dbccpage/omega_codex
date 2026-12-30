import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
noncomputable section
open scoped Classical Pointwise
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
open Matrix ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.BorelIwasawa
open ArtinSoluble.Z.K.Ad (val val_eq)
variable {p N q : ℕ} {K : Type} [Field K] [NumberField K] {T : Set (Pl K)} {a : GA K N}

def Low (l : GA K N) : Prop := ∀ i j, i ≤ j → l.val i j = (1 : Mat K N N) i j

theorem ev_part_apply (v i j) : ev v ((part T a).val i j) = if v ∈ T then ev v (a.val i j) else ev v ((1 : Mat K N N) i j) := by
  refine (congrFun₂ (map_part T v a) i j).trans ?_
  split_ifs <;> simp [one_apply]

theorem part_idem : part T (part T a) = part T a := by rw [part_part, Set.inter_self]
theorem compl_part : part Tᶜ (part T a) = 1 := by rw [part_part, Set.compl_inter_self, part_empty]
theorem part_compl : part T (part Tᶜ a) = 1 := by rw [part_part, Set.inter_compl_self, part_empty]
theorem val_one_le (v : Pl K) (i j) : val v ((1 : Mat K N N) i j) ≤ 1 := by rw [one_apply]; split_ifs <;> simp

theorem part_entry_mem_ints (h : ∀ v ∈ T, ∀ i j, val v (a.val i j) ≤ 1) (i j) : (part T a).val i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := fun v => show val v _ ≤ 1 by
  rw [val_eq, ev_part_apply]; split_ifs with m
  exacts [h v m i j, val_one_le v i j]

theorem part_mem (lt : ∀ v ∈ T, v.valuation K q < 1) : part T a ∈ cong q K N ↔ ∀ v ∈ T, ∀ i j, val v ((a.val - 1) i j) ≤ v.valuation K q := by
  have e (v i j) : val v (((part T a).val - 1) i j) = if v ∈ T then val v ((a.val - 1) i j) else 0 := by
    simp only [val_eq, Matrix.sub_apply, map_sub, ev_part_apply]; split_ifs <;> simp
  simp only [mem_cong, e, ← map_inv]
  refine ⟨fun h v m i j => by simpa only [if_pos m] using h.2 i j v, fun h => ⟨part_entry_mem_ints fun v m i j => ?_, fun i j v => by split_ifs with m; exacts [h v m i j, zero_le]⟩⟩
  have : Nonempty (Fin N) := ⟨i⟩
  obtain ⟨k, mx⟩ := Finite.exists_max fun i => val v (a⁻¹.val i j)
  refine (mx i).trans (not_lt.1 fun l => ?_)
  have e : (1 - (a.val - 1) * a⁻¹.val) k j = a⁻¹.val k j := by rw [sub_mul, a.mul_inv, one_mul, sub_sub_cancel]
  refine (congrArg (val v) e).not_lt (Valuation.map_sub_lt _ ((val_one_le ..).trans_lt l) ?_)
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_lt _ (zero_lt_one.trans l).ne' fun x _ => ?_
  rw [map_mul]
  exact (mul_le_mul' (h v m k x) (mx x)).trans_lt (mul_lt_of_lt_one_left (zero_lt_one.trans l) (lt v m))

theorem iwahori (fin : T.Finite) (lt : ∀ v ∈ T, v.valuation K q < 1) (h : part T a ∈ cong q K N) :
    ∃ l, Low l ∧ part T l ∈ cong q K N ∧ part T (l⁻¹ * a) ∈ borel₂ N K := by
  suffices ∀ k ≤ N, ∃ l, Low l ∧ part T l ∈ cong q K N ∧ ∀ v ∈ T, ∀ i j : Fin N, j.1 < k → j < i → ev v ((l⁻¹ * a).val i j) = 0 from
    (this N le_rfl).imp fun l ⟨x, y, z⟩ => ⟨x, y, fun i j (c : j < i) => ArtinSoluble.Z.K.Ad.ev_ext fun v => by
      rw [ev_part_apply, one_apply_ne c.ne', map_zero]; exact ite_eq_right_iff.2 fun m => z v m i j j.2 c⟩
  intro k le
  induction k with
  | zero => exact ⟨1, fun _ _ _ => rfl, by simp, by simp⟩
  | succ k ih =>
  obtain ⟨l, lo, ml, z⟩ := ih (by omega)
  obtain ⟨k, rfl⟩ : ∃ i : Fin N, i.1 = k := ⟨⟨k, le⟩, rfl⟩
  have mb := (part_mem (a := l⁻¹ * a) lt).1 (by rw [map_mul, map_inv]; exact mul_mem (inv_mem ml) h)
  generalize hb : l⁻¹ * a = b at mb z
  have this (i) : ∃ x : Af K, (i ≤ k → x = 0) ∧ (k < i → ∀ v ∈ T, ev v x = ev v (b.val i k) / ev v (b.val k k)) := by
    rcases le_or_gt i k with c | c
    · exact ⟨0, fun _ => rfl, fun x => (x.not_ge c).elim⟩
    · exact ⟨⟨fun v => if v ∈ T then ev v (b.val i k) / ev v (b.val k k) else 0, fin.eventually_cofinite_notMem.mono fun v m => by simp [m]⟩,
        fun x => (c.not_ge x).elim, fun _ v m => if_pos m⟩
  choose x x0 hx using this
  have one (v) (m : v ∈ T) : Valued.v (ev v (b.val k k)) = 1 := by
    simpa [val_eq] using Valuation.map_one_add_of_lt _ ((mb v m k k).trans_lt (lt v m))
  obtain ⟨E, hE⟩ : ∃ E : Mat K N N, ∀ i j, E i j = if j = k then x i else 0 := ⟨.of _, fun _ _ => rfl⟩
  have mu (M : Mat K N N) (i j) : (E * M) i j = x i * M k j := by simp [Matrix.mul_apply, hE]
  have sq : E * E = 0 := Matrix.ext (by simp [mu, hE, x0])
  obtain ⟨e, e1, e2⟩ : ∃ e : GA K N, e.val = 1 + E ∧ e⁻¹.val = 1 - E := ⟨⟨1 + E, 1 - E, by simp [mul_sub, add_mul, sq], by simp [sub_mul, mul_add, sq]⟩, rfl, rfl⟩
  refine ⟨l * e, fun i j c => ?_, ?_, fun v m i j c c' => ?_⟩
  · rw [Units.val_mul, e1, mul_add, mul_one, Matrix.add_apply, lo i j c, add_eq_left, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    rcases le_or_gt y j with u | u
    · rw [hE, ite_eq_right_iff.2 fun e : j = k => x0 y (e ▸ u), mul_zero]
    · rw [lo i y (c.trans u.le), one_apply_ne (c.trans_lt u).ne, zero_mul]
  · rw [map_mul]
    refine mul_mem ml ((part_mem lt).2 fun v m i j => ?_)
    rw [e1, add_sub_cancel_left, hE]
    rcases le_or_gt i k with c | c
    · simp [x0 i c]
    split_ifs
    · simpa [val_eq, hx i c v m, one v m, c.ne'] using mb v m i k
    · simp
  · rw [_root_.mul_inv_rev, mul_assoc, hb, Units.val_mul, e2, sub_mul, one_mul, Matrix.sub_apply, mu, map_sub, map_mul]
    rcases (show j ≤ k from Nat.le_of_lt_succ c).eq_or_lt with rfl | c
    · rw [hx i c' v m, div_mul_cancel₀ _ fun e => by simpa [e] using one v m, sub_self]
    · rw [z v m i j c c', z v m k j c c]; simp

theorem diag_mem_bor (t : Fin N → (Af K)ˣ) : Cx.diag t ∈ borel₂ N K := blockTriangular_diagonal _

variable (p T) in
def diagonalIdeleHom : (Fin N → (Af K)ˣ) →* standardFlagStabilizer p N T := ((part T).comp Cx.diag).codRestrict _ fun t => part_mem_stb_of_mem_borel (diag_mem_bor t)

def ent : standardFlagStabilizer p N T →* Fin N → (Af K)ˣ := .pi fun i => (dg i).comp (((part T).comp (standardFlagStabilizer p N T).subtype).codRestrict _ fun h => h.2.1)
theorem val_ent (b : standardFlagStabilizer p N T) (i) : (ent b i).val = (part T b.1).val i i := rfl

theorem ent_dia_ent_eq_ent (b : standardFlagStabilizer p N T) : ent (diagonalIdeleHom p T (ent b)) = ent b := funext fun i => Units.ext (ArtinSoluble.Z.K.Ad.ev_ext fun v => by
  change ev v ((part T (part T (Cx.diag (ent b)))).val i i) = _
  by_cases m : v ∈ T <;> simp [ev_part_apply, val_diag, val_ent, m])

theorem conj_diag (t : Fin N → (Af K)ˣ) (a : GA K N) (i j) : ((Cx.diag t * a * (Cx.diag t)⁻¹).val - 1) i j = (t i / t j).val * (a.val - 1) i j := by
  have e (g : GA K N) : (g * a * g⁻¹).val - 1 = g.val * (a.val - 1) * g⁻¹.val := by rw [mul_sub, sub_mul, mul_one, g.mul_inv]; rfl
  rw [e, ← map_inv, val_diag, val_diag, mul_diagonal, diagonal_mul, mul_right_comm]; rfl

variable [Fact p.Prime]

theorem fg_quot (fin : T.Finite) {Λ : Type} [CommGroup Λ] (κ : standardFlagStabilizer p N T →* Λ) (lc : IsLocallyConstant κ) (su : ∀ x, ∃ t, κ (diagonalIdeleHom p T t) = x) : Group.FG Λ := by
  have c : IsCompact {b : standardFlagStabilizer p N T | b.1 ∈ cong 1 K N} := isClosed_stb_coe.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_cong
  let : TopologicalSpace Λ := ⊥
  have : DiscreteTopology Λ := ⟨rfl⟩
  refine Group.fg_iff.2 ⟨_, eq_top_iff.2 fun x _ => ?_, (c.image lc.continuous).finite_of_discrete.union
    (Set.finite_iUnion fun i => fin.image fun v => κ (diagonalIdeleHom p T (Pi.mulSingle i (unif v))))⟩
  obtain ⟨t, rfl⟩ := su x
  let u : Fin N → (Af K)ˣ := ∏ i, MonoidHom.mulSingle (fun _ => (Af K)ˣ) i (∏ v ∈ fin.toFinset, unif v ^ WithZero.log (val v (t i).val))
  have o (v) (m : v ∈ T) (i) : (val v).toMonoidHom.comp (Units.coeHom _) ((t * u) i) = 1 := by
    simp only [u, MonoidHom.mulSingle_apply, Finset.univ_prod_mulSingle, Pi.mul_apply]
    have z : val v (t i).val ≠ 0 := ((t i).isUnit.map _).ne_zero
    rw [map_mul, map_prod, Finset.prod_eq_single v (fun w _ n => by rw [map_zpow]; simp [valuation_unif, n.symm]) (by simp [m]), map_zpow]
    change val v _ * val v (unif v).val ^ _ = 1
    rw [valuation_unif, if_pos rfl, ← WithZero.exp_zsmul]; simp [z, WithZero.exp_neg, -WithZero.inv_exp]
  have k (s : Fin N → (Af K)ˣ) (h : ∀ v ∈ T, ∀ i, (val v).toMonoidHom.comp (Units.coeHom _) (s i) = 1) := part_entry_mem_ints (T := T) (a := Cx.diag s) fun v m i j => by
    rw [val_diag, diagonal_apply]; split_ifs; exacts [(h v m i).le, by simp]
  refine (Subgroup.mul_mem_cancel_right _ (x := κ (diagonalIdeleHom p T u)) ?_).1 (Subgroup.subset_closure (.inl ⟨diagonalIdeleHom p T (t * u), mem_cong_one.2 ⟨k _ o, ?_⟩, by rw [map_mul, map_mul]⟩))
  · rw [← κ.comp_apply]; simp only [u, map_prod, map_zpow]
    exact prod_mem fun i _ => prod_mem fun v m => zpow_mem (Subgroup.subset_closure (.inr (Set.mem_iUnion.2 ⟨i, v, by simpa using m, rfl⟩))) _
  · rw [← Subgroup.coe_inv, ← map_inv]; exact k _ fun v m i => by rw [Pi.inv_apply, map_inv, o v m, inv_one]

structure Contr (J : Subgroup (GA K N)) (L : Set (GA K N)) (τ : standardFlagStabilizer p N T) : Prop where
  isOpen : IsOpen (J : Set (GA K N))
  le : J ≤ cong p K N
  low : ∀ l ∈ L, Low l
  dec : ∀ j ∈ J, ∃ l ∈ L, l ∈ J ∧ l⁻¹ * j ∈ standardFlagStabilizer p N T
  up : ∀ (r : ℕ) (b : standardFlagStabilizer p N T), b.1 ∈ J → τ.1 ^ r * b * (τ.1 ^ r)⁻¹ ∈ J
  down : ∀ l ∈ L, l ∈ J → τ.1⁻¹ * l * τ ∈ J
  small : ∀ V ∈ 𝓝 (1 : GA K N), ∃ r : ℕ, ∀ l ∈ L, τ.1 ^ r * l * (τ.1 ^ r)⁻¹ ∈ J → l ∈ V
  unip : ∀ b : standardFlagStabilizer p N T, ent b = 1 → ∃ r : ℕ, τ.1 ^ r * b * (τ.1 ^ r)⁻¹ ∈ J
  height : ∃ h : standardFlagStabilizer p N T →* WithZero (Multiplicative ℤ), h τ < 1 ∧ ∀ b, b.1 ∈ J → h b = 1

theorem Contr.exists_quot {J L} {τ : standardFlagStabilizer p N T} (c : Contr J L τ) (fin : T.Finite) : ∃ (Λ : Type) (_ : CommGroup Λ) (_ : Group.FG Λ) (κ : standardFlagStabilizer p N T →* Λ),
    Surjective κ ∧ κ.ker = .closure (insert τ {b | b.1 ∈ J}) := by
  have sub := Subgroup.subset_closure (k := insert τ {b | b.1 ∈ J})
  generalize Subgroup.closure (insert τ {b | b.1 ∈ J}) = H at *
  have le : ent.ker ≤ H := fun b m => by
    obtain ⟨r, m⟩ := c.unip b m
    have t : τ ^ r ∈ H := pow_mem (sub (.inl rfl)) r
    exact (H.mul_mem_cancel_left t).1 ((H.mul_mem_cancel_right (inv_mem t)).1 (sub (.inr m)))
  have : H.Normal := ⟨fun b m g => (H.mul_mem_cancel_right (inv_mem m)).1 (le (by simp))⟩
  let I : CommGroup (standardFlagStabilizer p N T ⧸ H) := { mul_comm := QuotientGroup.mk_surjective.forall₂.2 fun a b => QuotientGroup.eq.2 (le (by
    change ent ((a * b)⁻¹ * (b * a)) = 1
    rw [map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, mul_comm])) }
  have := QuotientGroup.discreteTopology (Subgroup.isOpen_mono (H₁ := J.subgroupOf _) (H₂ := H) (fun _ m => sub (.inr m)) (c.isOpen.preimage continuous_subtype_val))
  exact ⟨_, I, fg_quot fin (QuotientGroup.mk' H) ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk)
    (QuotientGroup.mk_surjective.forall.2 fun b => ⟨ent b, QuotientGroup.eq.2 (le (by simp [ent_dia_ent_eq_ent]))⟩), _, QuotientGroup.mk'_surjective H, QuotientGroup.ker_mk' H⟩

theorem exists_deep (fin : T.Finite) {V} (h : V ∈ 𝓝 (1 : GA K N)) : ∃ q : ℕ, q ≠ 0 ∧ (∀ v ∈ T, v.valuation K q < 1) ∧ ∀ a ∈ cong q K N, a ∈ V := by
  obtain ⟨q, z, k⟩ := hasBasis_cong.mem_iff.1 h
  refine ⟨q * ∏ v ∈ fin.toFinset, Ideal.absNorm v.asIdeal, mul_ne_zero z (Finset.prod_ne_zero_iff.2 fun v _ => EpsilonCharacter.absNorm_ne v), fun v m => mem_wild.1 ?_,
    fun a m => k (cong_anti (dvd_mul_right ..) m)⟩
  exact v.asIdeal.mem_of_dvd (Nat.cast_dvd_cast ((Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 m)).mul_left _)) (Ideal.absNorm_mem _)

theorem exists_contr [NeZero N] (lev : IsLev p T) {V} (h : V ∈ 𝓝 (1 : GA K N)) : ∃ (J L : _) (τ : standardFlagStabilizer p N T), Contr J L τ ∧ ∀ j ∈ J, part T j ∈ V := by
  obtain ⟨q, z, lt, sub⟩ := exists_deep lev.finite (inter_mem h ((isOpen_cong (p := p)).mem_nhds (one_mem _)))
  have : NeZero q := ⟨z⟩
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : (Af K)ˣ, ∀ v, val v ϖ.val = v.valuation K q := ⟨princ (.mk0 q (by simpa)), fun v => IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (q : K)⟩
  let t (i : Fin N) := ϖ ^ (1 - i : ℤ)
  let J := (cong q K N).comap (part T) ⊓ (cong p K N).comap (part Tᶜ)
  let cj (r : ℤ) (a : GA K N) := Cx.diag t ^ r * a * (Cx.diag t ^ r)⁻¹
  have est {v} (m : v ∈ T) (n : ℕ) (r : ℤ) (a) {i j : Fin N} (le : n ≤ r * (j - i)) : val v (((cj r a).val - 1) i j) ≤ v.valuation K q ^ n * val v ((a.val - 1) i j) := by
    obtain ⟨k, e⟩ := Int.eq_ofNat_of_zero_le (n.cast_nonneg.trans le)
    have : (t ^ r) i / (t ^ r) j = ϖ ^ k := by
      simp only [t, Pi.pow_apply, ← _root_.zpow_mul, div_eq_mul_inv, ← _root_.zpow_sub, ← zpow_natCast, ← e]; congr 1; ring
    simp only [cj]
    rw [← map_zpow, conj_diag, this, map_mul, Units.val_pow_eq_pow_val, map_pow, hϖ]
    exact mul_le_mul' (pow_le_pow_right_of_le_one' (lt v m).le (by omega)) le_rfl
  have zero {v r} {a : GA K N} {i j x} (e : ev v (a.val i j) = ev v ((1 : Mat K N N) i j)) : val v (((cj r (a : GA K N)).val - 1) i j) ≤ x := by
    simp only [cj]
    rw [← map_zpow, conj_diag, val_eq, map_mul, Matrix.sub_apply, map_sub, e]; simp
  have mem (r : ℤ) {a} (o : part Tᶜ a ∈ cong p K N) (h : ∀ v ∈ T, ∀ i j, val v (((cj r a).val - 1) i j) ≤ v.valuation K q) :
      part T (Cx.diag t) ^ r * a * (part T (Cx.diag t) ^ r)⁻¹ ∈ J := by
    have := (part_mem lt).2 h
    simpa [J, cj, part_idem, compl_part, o] using this
  have tri (b : standardFlagStabilizer p N T) {v} (m : v ∈ T) {i j} (c : j < i) : ev v (b.1.val i j) = ev v ((1 : Mat K N N) i j) := by
    rw [one_apply_ne c.ne', ← (mem_stb_iff_part_mem.1 b.2).1 c, ev_part_apply, if_pos m]
  have far {n : ℕ} (z : n ≠ 0) (x : Pl K → Fin N → Fin N → _) : ∃ r : ℕ, ∀ v ∈ T, ∀ i j, v.valuation K q ^ r * x v i j ≤ v.valuation K n := by
    refine Eventually.exists (f := atTop) (lev.finite.eventually_all.2 fun v m => eventually_all.2 fun i => eventually_all.2 fun j => ?_)
    by_cases o : x v i j = 0
    · simp [o]
    obtain ⟨r, e⟩ := exists_pow_lt₀ (lt v m) (.mk0 (v.valuation K n / x v i j) (by simp [o, z]))
    exact (eventually_ge_atTop r).mono fun s le => (le_div_iff₀ (zero_lt_iff.2 o)).1 ((pow_le_pow_right_of_le_one' (lt v m).le le).trans e.le)
  have gap (r : ℕ) {i j : Fin N} (c : i < j) : (r : ℤ) ≤ r * (j - i) := le_mul_of_one_le_right r.cast_nonneg (by omega)
  refine ⟨J, {l | Low l ∧ part T l = l}, diagonalIdeleHom p T t, ⟨(isOpen_cong.preimage (continuous_part _)).inter (isOpen_cong.preimage (continuous_part _)), ?_, fun _ => And.left, fun j m => ?_,
    fun r b m => ?_, fun l lo m => ?_, fun V h => ?_, fun b e => ?_, ?_⟩, fun j m => (sub _ m.1).1⟩
  · exact fun j m => part_mul_compl T j ▸ mul_mem (sub _ m.1).2 m.2
  · obtain ⟨l, lo, ml, b⟩ := iwahori lev.finite lt m.1
    exact ⟨part T l, ⟨fun i j c => ArtinSoluble.Z.K.Ad.ev_ext fun v => by rw [ev_part_apply, lo i j c, ite_self], part_idem⟩, by simpa [J, part_idem, compl_part],
      mem_stb_iff_part_mem.2 ⟨by simpa [part_idem] using b, by simpa [compl_part] using m.2⟩⟩
  · rw [← zpow_natCast]
    exact mem r m.2 fun v k i j => (lt_or_ge j i).elim (fun c => zero (tri b k c)) fun c =>
      (est k 0 _ _ (mul_nonneg r.cast_nonneg (by omega))).trans (by rw [pow_zero, one_mul]; exact (part_mem lt).1 m.1 v k i j)
  · have := mem (-1) m.2 fun v k i j => (le_or_gt i j).elim (fun c => zero (by rw [lo.1 i j c])) fun c =>
      (est k 0 _ _ (by omega)).trans (by rw [pow_zero, one_mul]; exact (part_mem lt).1 m.1 v k i j)
    rwa [_root_.zpow_neg_one, inv_inv] at this
  · obtain ⟨n, z, lt', sub⟩ := exists_deep lev.finite h
    refine (far z fun v _ _ => v.valuation K q).imp fun r le l lo m => sub _ (lo.2 ▸ (part_mem lt').2 fun v k i j => ?_)
    rcases le_or_gt i j with c | c
    · simp [lo.1 i j c]
    rw [show l = cj (-r) (cj r l) by simp only [cj]; group]
    exact (est k r _ _ ((gap r c).trans_eq (by ring))).trans ((mul_le_mul' le_rfl ((part_mem lt).1 (by simpa [cj, diagonalIdeleHom, part_idem] using m.1) v k i j)).trans (le v k i j))
  · refine (far z fun v i j => val v ((b.1.val - 1) i j)).imp fun r le => ?_
    rw [← zpow_natCast]
    refine mem r b.2.2 fun v k i j => ?_
    rcases lt_trichotomy j i with c | rfl | c
    exacts [zero (tri b k c), zero (by simpa [val_ent, ev_part_apply, k] using congr(ev v ($e j).val)), (est k r _ _ (gap r c)).trans (le v k i j)]
  · obtain ⟨v, k⟩ := (EpsilonCharacter.wild_nonempty p K).mono lev.wild
    refine ⟨(val v).toMonoidHom.comp ((Units.coeHom _).comp ((Pi.evalMonoidHom _ 0).comp ent)), ?_, fun b m => ?_⟩
    · change val v ((part T (part T (Cx.diag t))).val 0 0) < 1
      simpa [val_eq, ev_part_apply, k, val_diag, t] using (hϖ v).trans_lt (lt v k)
    · change val v ((part T b.1).val 0 0) = 1
      simpa using Valuation.map_one_add_of_lt _ (((mem_cong.1 m.1).2 0 0 v).trans_lt (lt v k))

end ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
