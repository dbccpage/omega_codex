import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Brauer.CyclicClasses
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.CyclotomicFields
noncomputable section
namespace ArtinSoluble.Brauer
open PoitouTate₃ Filter

def ofOrder {A : Type} [AddCommGroup A] (n : ℕ) (a : A) (h : n • a = 0) : ZMod n →+ A :=
  ZMod.lift n ⟨zmultiplesHom A a, by simpa⟩

theorem ofOrder_nat {A : Type} [AddCommGroup A] {n : ℕ} {a : A} (h : n • a = 0) (j : ℕ) : ofOrder n a h j = j • a := by
  rw [← Int.cast_natCast, ofOrder, ZMod.lift_coe]; simp

theorem kill_unit (n : ℕ) : n • unit n = 0 :=
  n.eq_zero_or_pos.elim (fun h => by simp [h]) fun h => addOrderOf_dvd_iff_nsmul_eq_zero.1 (order_unit h).dvd

def frac (n : ℕ) : ZMod n →+ T := ofOrder n _ (kill_unit n)
theorem frac_nat (n j : ℕ) : frac n j = j • unit n := ofOrder_nat _ j
theorem frac_inj (n : ℕ) [NeZero n] : Function.Injective (frac n) := ZMod.natCast_zmod_surjective.forall₂.2 fun i j h => by
  rwa [frac_nat, frac_nat, unit_inj (NeZero.pos n), ← ZMod.natCast_eq_natCast_iff'] at h

theorem exists_multiple {x t : T} (hx : 0 < addOrderOf x) (h : addOrderOf x • t = 0) : ∃ j : ℕ, j • x = t := by
  obtain ⟨j, -, rfl⟩ := exists_unit hx h
  obtain ⟨i, -, e⟩ := exists_unit hx (addOrderOf_nsmul_eq_zero x)
  have := (addOrderOf_pos_iff.1 ((order_unit hx).symm ▸ hx : 0 < addOrderOf (unit (addOrderOf x)))).addOrderOf_nsmul _ i
  rw [e, order_unit hx, eq_comm, Nat.div_eq_self] at this
  obtain ⟨m, hm⟩ := exists_nsmul_eq_self_of_coprime (x := unit (addOrderOf x)) (n := i)
    (by rw [order_unit hx]; exact Nat.Coprime.symm (this.resolve_left hx.ne'))
  exact ⟨j * m, by rw [← hm, e, mul_smul]⟩

structure Tower (p : ℕ) where
  χ : ℕ → GQ → T
  char H m : IsChar H (χ m)
  zero g : χ 0 g = 0
  succ m g : p • χ (m + 1) g = χ m g
  ne (v : QPlace) : ∃ g ∈ v.D, ∃ m, χ m g ≠ 0
  unr (v : QPlace) : v.char ≠ p → ∀ m, ∀ g ∈ v.I, χ m g = 0

variable {p : ℕ} [hp : Fact p.Prime] {H U : Subgroup GQ} {c : GQ → GQ → Gm} {a : Gm} {χ : GQ → T} {k : ℕ}

open PadicInt in
theorem nonempty_tower : Nonempty (Tower p) := by
  have p0 : (p : ℤ_[p]) ≠ 0 := NeZero.ne _
  have dvd : ∀ m (x : ℤ_[p]), toZModPow m x = 0 ↔ (p : ℤ_[p]) ^ m ∣ x := fun m x => by
    rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]
  have eq : ∀ m (x y : ℤ_[p]), toZModPow m x = toZModPow m y ↔ (p : ℤ_[p]) ^ m ∣ x - y := by simp [← dvd, sub_eq_zero]
  have un : ∀ t : ℤ_[p], IsUnit (1 + p * t) := fun t => by
    simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (mul_mem_nonunits_left (b := -t) p_nonunit)
  have step : ∀ m (x : ℤ_[p]), ∃ t, (1 + p ^ (m + 2) * x) ^ p = 1 + p ^ (m + 1 + 2) * (x * (1 + p * (p ^ m * t))) := fun m x => by
    obtain ⟨t, ht⟩ := sq_dvd_add_pow_sub_sub (p ^ (m + 2) * x) 1 p
    exact ⟨x * t, by linear_combination ht⟩
  obtain ⟨e, e0, he⟩ : ∃ e > 0, ∀ u : ℤ_[p]ˣ, toZModPow 2 (u.1 ^ e) = toZModPow 2 1 :=
    ⟨Nat.card (ZMod (p ^ 2))ˣ, Nat.card_pos, fun u => by
      rw [map_pow, map_one]; exact congrArg Units.val (pow_card_eq_one' (x := Units.map (toZModPow 2).toMonoidHom u))⟩
  have : ∀ m g, ∃ q, ((ratCyclotomicCharacter p g).1 ^ e) ^ p ^ m = 1 + p ^ (m + 2) * q := fun m g => by
    induction m with
    | zero => exact ((eq _ _ _).1 (he (ratCyclotomicCharacter p g))).imp fun q h => by linear_combination h
    | succ m ih => obtain ⟨q, h⟩ := ih; exact (step m q).elim fun t ht => ⟨_, by rw [pow_succ, pow_mul, h, ht]⟩
  choose q hq using this
  have uniq : ∀ m g x, ((ratCyclotomicCharacter p g).1 ^ e) ^ p ^ m = 1 + p ^ (m + 2) * x → q m g = x := fun m g x h =>
    mul_left_cancel₀ (pow_ne_zero _ p0) (add_left_cancel ((hq m g).symm.trans h))
  have qs : ∀ m g, ∃ t, q (m + 1) g = q m g * (1 + p * (p ^ m * t)) := fun m g =>
    (step m (q m g)).imp fun t ht => uniq _ _ _ (by rw [pow_succ, pow_mul, hq, ht])
  refine ⟨fun m g => frac _ (toZModPow m (q m g)), fun H m => ⟨?_, fun g _ h _ => ?_⟩, fun g => ?_, fun m g => ?_, fun v => ?_,
    fun v hv m g hg => ?_⟩
  · have : Continuous fun g => (ratCyclotomicCharacter p g).1 := Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ Qb)
    refine (isContinuousCochain1_of_isLocallyConstant ((Qb.isLocallyConstant_toZModPow (m + 2 + m)).comp_continuous this)).imp
      fun W h g j hj => congrArg (frac _) ?_
    rw [eq, ← mul_dvd_mul_iff_left (pow_ne_zero (m + 2) p0), ← pow_add, mul_sub, ← add_sub_add_left_eq_sub _ _ 1, ← hq, ← hq, ← eq]
    simp only [map_pow]
    exact congrArg (fun x => (x ^ e) ^ p ^ m) (h g j hj)
  · rw [← map_add, ← map_add, uniq m (g * h) (q m g + q m h + p ^ m * (p ^ 2 * q m g * q m h))
      (by rw [map_mul, Units.val_mul, mul_pow, mul_pow, hq, hq]; ring)]
    exact congrArg _ ((eq _ _ _).2 (by simp))
  · rw [(dvd 0 _).2 (by simp), map_zero]
  · obtain ⟨t, ht⟩ := qs m g
    obtain ⟨j, hj⟩ := ZMod.natCast_zmod_surjective (toZModPow (m + 1) (q (m + 1) g))
    rw [← (eq m (q (m + 1) g) (q m g)).2 ⟨p * q m g * t, by rw [ht]; ring⟩, ← zmod_cast_comp_toZModPow m (m + 1) m.le_succ,
      RingHom.comp_apply, ← hj, frac_nat, map_natCast, frac_nat, ← mul_smul, nsmul_unit, nsmul_unit, pow_succ',
      Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (NeZero.ne (p : ℚ))]
  · obtain ⟨g, hg, n, hn, en⟩ : ∃ g ∈ v.D, ∃ n : ℕ, 1 < n ∧ (ratCyclotomicCharacter p g).1 = n := by
      by_cases hv : v.char = p
      · obtain ⟨g, hg, e⟩ := Cheb.padicCyclotomicCharacter_surjOn_inertia hv (un 1).unit
        exact ⟨g, v.I_le_D hg, 1 + p, by simp [hp.out.pos], (congrArg Units.val e).trans (by simp)⟩
      obtain ⟨φ, hφ⟩ := v.exists_isFrob
      exact ⟨φ⁻¹, inv_mem hφ.mem_D, _, v.char_prime.one_lt, by
        rw [map_inv]; exact Units.inv_eq_of_mul_eq_one_right (Cheb.padicCyclotomicCharacter_frobenius hv hφ)⟩
    refine ⟨g, hg, ?_⟩
    by_contra! h
    have d : ∀ m, q m g ∣ q 0 g := Nat.rec dvd_rfl fun m ih => (qs m g).elim fun t ht => ht ▸ (un _).mul_right_dvd.2 ih
    have : q 0 g = 0 := ext_of_toZModPow.1 fun m => by
      rw [map_zero, dvd]; exact ((dvd _ _).1 ((map_eq_zero_iff _ (frac_inj _)).1 (h m))).trans (d m)
    exact (Nat.one_lt_pow e0.ne' hn).ne' (Nat.cast_injective (R := ℤ_[p]) (by simpa [this, en] using hq 0 g))
  · simp [uniq m g 0 (by simp [show ratCyclotomicCharacter p g = 1 from Cheb.padicCyclotomicCharacter_inertia hv hg])]

namespace Tower
variable (Y : Tower p)

theorem add (m k : ℕ) (g) : p ^ k • Y.χ (m + k) g = Y.χ m g := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, ← add_assoc, Y.succ, ih]

theorem kill (m g) : p ^ m • Y.χ m g = 0 := by simpa [Y.zero] using Y.add 0 m g

theorem order_pos (m g) : 0 < addOrderOf (Y.χ m g) :=
  Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero (Y.kill m g)) (NeZero.pos _)

def layer (m : ℕ) : Subgroup GQ := (Y.char ⊤ m).ker

theorem isOpen (m) : IsOpen (Y.layer m : Set GQ) :=
  let ⟨W, h⟩ := (Y.char ⊤ m).le_ker; Subgroup.isOpen_mono (H₁ := W.toSubgroup) (fun _ hg => h ⟨trivial, hg⟩) W.isOpen

theorem big (hU : IsOpen (U : Set GQ)) (k ℓ : ℕ) :
    ∀ᶠ m in atTop, ∀ v : QPlace, v.char = ℓ → ∀ t : T, p ^ k • t = 0 → ∃ g ∈ v.D ⊓ U, Y.χ m g = t := by
  by_cases h : ∃ w : QPlace, w.char = ℓ
  swap; exact .of_forall fun _ v hv => (h ⟨v, hv⟩).elim
  obtain ⟨w, rfl⟩ := h
  obtain ⟨g, hg, m₀, h0⟩ := Y.ne w
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU U.one_mem
  obtain ⟨a, N, hN, eN⟩ := Nat.exists_eq_pow_mul_and_not_dvd (W.toSubgroup.index_ne_zero_of_finite) p hp.out.ne_one
  filter_upwards [eventually_ge_atTop (m₀ + (k + a))] with m hm v hv t ht
  obtain ⟨s, rfl⟩ := QPlace.exists_smul_eq hv.symm
  have x := Y.char ⊤ m
  obtain ⟨d, hd, e⟩ : ∃ d ∈ (s • w).D ⊓ U, Y.χ m d = (p ^ a * N) • Y.χ m g :=
    ⟨(s * g * s⁻¹) ^ W.toSubgroup.index, Subgroup.mem_inf.2 ⟨pow_mem (by simpa [QPlace.mem_D_smul, mul_assoc]) _,
      hW (W.toSubgroup.pow_index_mem _)⟩, by simp [x.mul, x.inv, x.pow, eN]⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).1 (addOrderOf_dvd_of_nsmul_eq_zero (Y.kill m g))
  have h1 : k + a ≤ j := by
    by_contra! h
    rw [← Y.add m₀ (m - m₀), Nat.add_sub_cancel' (by omega)] at h0
    exact h0 (addOrderOf_dvd_iff_nsmul_eq_zero.1 (hj ▸ pow_dvd_pow p (by omega)))
  have h2 : p ^ (k + a) ∣ addOrderOf (Y.χ m d) * p ^ a * N := (pow_dvd_pow p h1).trans <| by
    rw [← hj, addOrderOf_dvd_iff_nsmul_eq_zero, mul_assoc, mul_smul, ← e, addOrderOf_nsmul_eq_zero]
  replace h2 := ((hp.out.coprime_iff_not_dvd.2 hN).pow_left _).dvd_of_dvd_mul_right h2
  rw [pow_add, mul_dvd_mul_iff_right (NeZero.ne _)] at h2
  obtain ⟨i, hi⟩ := exists_multiple (Y.order_pos m d)
    (addOrderOf_dvd_iff_nsmul_eq_zero.1 ((addOrderOf_dvd_of_nsmul_eq_zero ht).trans h2))
  exact ⟨d ^ i, pow_mem hd i, by rwa [x.pow trivial]⟩

variable (S : Symbols) (hU : IsOpen (U : Set GQ)) (cx : Cx U)
include S hU cx

theorem bd_sym (hH : H ≤ U) (hY : ∀ m, H ≤ Y.layer m) (x : IsChar H χ) (hk : ∀ g, p ^ k • χ g = 0) (f : Fix H a) :
    IsContinuousCoboundary2 act H (sym χ a) := by
  obtain ⟨W, l, x, f⟩ := ((spread_le hU hH).and (x.spread.and f.spread)).exists
  have o : Ok _ χ a := ⟨isOpen_sup H W, x, f⟩
  obtain ⟨n, hn⟩ := S.finite o
  obtain ⟨m, hm⟩ := ((Set.finite_Iic n).eventually_all.2 fun ℓ _ => Y.big o.isOpen k ℓ).exists
  have o' := o.mono (N := (H ⊔ W.toSubgroup) ⊓ Y.layer m) (o.isOpen.inter (Y.isOpen m)) inf_le_left
  obtain ⟨_, σ, y⟩ := o'.char.exists_gen
  refine ((y.bd_iff o'.fix).2 (S.hasse o' (cx.mono (inf_le_left.trans l)) y fun v => ?_)).mono (le_inf le_sup_left (hY m))
  rw [S.res o o'.isOpen inf_le_left]
  obtain hv | hv := lt_or_ge n v.char
  · rw [hn v hv, smul_zero]
  obtain ⟨g, -, e⟩ := (S.range o.isOpen x v _).1 ⟨a, f, rfl⟩
  obtain ⟨d, hd, e'⟩ := hm _ hv v rfl _ (hk g)
  have z := Y.char (v.D ⊓ (H ⊔ W.toSubgroup)) m
  rw [← e, ← e', ← z.pow hd, Subgroup.relIndex, show ((H ⊔ W.toSubgroup) ⊓ Y.layer m).subgroupOf _ = z.hom.ker from
    Subgroup.ext fun g => ⟨fun h => h.2.2, fun h => ⟨g.2.2, trivial, h⟩⟩]
  exact z.hom.ker.pow_index_mem ⟨d, hd⟩

theorem bd (hH : H ≤ U) (hY : ∀ m, H ≤ Y.layer m) (z : Z2 act H c) (hk : p ^ k • c = 0) : IsContinuousCoboundary2 act H c := by
  classical
  obtain ⟨W, hW⟩ := z.sm
  let π := QuotientGroup.mk' W.toSubgroup
  have key : ∀ Q : Subgroup (GQ ⧸ W.toSubgroup), IsPGroup p Q → ∀ N ≤ H, (∀ g ∈ N, π g ∈ Q) → IsContinuousCoboundary2 act N c := fun Q => by
    induction Q using WellFoundedLT.induction with | _ Q ih
    intro hQ N hN hπ
    obtain rfl | _ := Q.bot_or_nontrivial
    · have e : ∀ g ∈ N, ∀ h ∈ N, c g h = c 1 1 := fun g hg h hh => hW.eq (hπ g hg) (hπ h hh)
      exact ⟨fun _ => c 1 1, .const _, fun g hg h hh => by
        simpa [d1, e g hg h hh, e g hg 1] using (cyc z (hN hg) H.one_mem H.one_mem).symm⟩
    have := hQ.isNilpotent
    obtain ⟨q, -, hq⟩ := SetLike.exists_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial Q)
    obtain ⟨f, hf⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (a := Additive.ofMul (Abelianization.of q))
      fun h => hq ((QuotientGroup.eq_one_iff q).1 h)
    let ψ : GQ ⧸ W.toSubgroup → T := fun g => if h : g ∈ Q then f (.ofMul (Abelianization.of ⟨g, h⟩)) else 0
    have x : IsChar N fun g => ψ (π g) := ⟨⟨W, rightInvariantOneCochain_of_quotient fun _ _ => congrArg ψ⟩, fun g hg h hh => by
      simp only [ψ, dif_pos (hπ _ hg), dif_pos (hπ _ hh), dif_pos (hπ _ (mul_mem hg hh)), ← map_add]; rfl⟩
    have lt : x.ker.map π < Q := SetLike.lt_iff_le_and_exists.2 ⟨fun _ ⟨g, hg, e⟩ => e ▸ hπ g hg.1, q, q.2,
      fun ⟨g, hg, e⟩ => hf (by simpa [e, ψ] using hg.2)⟩
    obtain ⟨a, fa, e⟩ := x.exists_sym (z.mono hN) (ih _ lt (hQ.to_le lt.le) _ (x.ker_le.trans hN) fun g hg => ⟨g, hg, rfl⟩)
    obtain ⟨j, hj⟩ := hQ.exists_card_eq
    refine e.bd (Y.bd_sym (k := j) S hU cx (hN.trans hH) (fun m => hN.trans (hY m)) x (fun g => ?_) fa)
    simp only [ψ]; split
    · rw [← map_nsmul, ← ofMul_pow, ← map_pow, ← hj, pow_card_eq_one']; simp
    · simp
  obtain ⟨P⟩ : Nonempty (Sylow p (H.map π)) := inferInstance
  have := cores (N := H ⊓ (P.1.map (H.map π).subtype).comap π) z inf_le_left
    (inf_le_inf_left _ ((QuotientGroup.ker_mk' W.toSubgroup).ge.trans (Subgroup.ker_le_comap _ _)))
    (key _ (P.2.map (H.map π).subtype) _ inf_le_left fun _ h => h.2)
  rw [Subgroup.inf_relIndex_left, Subgroup.relIndex_comap, Subgroup.relIndex, Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)] at this
  obtain ⟨m, hm⟩ := exists_nsmul_eq_self_of_coprime
    (((hp.out.coprime_iff_not_dvd.2 P.not_dvd_index).pow_left k).symm.of_dvd_right (addOrderOf_dvd_of_nsmul_eq_zero hk))
  exact hm ▸ bd_nsmul this m

theorem exists_sym (hH : H ≤ U) (cl : IsClosed (H : Set GQ)) (z : Z2 act H c) (hk : p ^ k • c = 0) :
    ∃ m a, Fix H a ∧ Coh H c (sym (Y.χ m) a) := by
  obtain ⟨W, b⟩ := (spread_bd z.sm (Y.bd (H := H ⊓ ⨅ m, Y.layer m) S hU cx (inf_le_left.trans hH)
    (fun m => inf_le_right.trans (iInf_le _ m)) (z.mono inf_le_left) hk)).exists
  obtain ⟨m, hm⟩ := exists_subset_nhds_of_compactSpace (V := fun m => (H : Set GQ) ∩ Y.layer m)
    (Antitone.directed_ge (antitone_nat_of_succ_le fun m g h => ⟨h.1, trivial, by rw [← Y.succ, h.2.2, smul_zero]⟩))
    (fun m => cl.inter (Subgroup.isClosed_of_isOpen _ (Y.isOpen m))) <| mem_nhdsSet_iff_forall.2 fun g hg =>
      (isOpen_sup (H ⊓ ⨅ m, Y.layer m) W).mem_nhds (Subgroup.mem_sup_left
        ⟨(Set.mem_iInter.1 hg 0).1, Subgroup.mem_iInf.2 fun m => (Set.mem_iInter.1 hg m).2⟩)
  exact ⟨m, (Y.char H m).exists_sym z (b.mono fun g h => hm ⟨h.1, trivial, h.2⟩)⟩

end Tower

open Polynomial in
theorem exists_open_complex_decomposition_le (v : QPlace) : ∃ U : Subgroup GQ, IsOpen (U : Set GQ) ∧ Cx U ∧ v.D ≤ U := by
  obtain ⟨y, hy, e⟩ : ∃ y ∈ v.ideal, y * (1 - y) = v.char := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero Qb (X ^ 2 - X + C (v.char : ℤ))
      (ne_of_eq_of_ne (b := 2) (by compute_degree!) (by decide))
    obtain ⟨z, rfl⟩ : ∃ z : AlgebraicIntegers₃, (z : Qb) = y := ⟨⟨y, _, by monicity!, hy⟩, rfl⟩
    have e : z * (1 - z) = v.char := by ext; simp at hy ⊢; linear_combination -hy
    exact (v.isMaximal.isPrime.mem_or_mem (e ▸ v.char_mem)).elim (⟨_, ·, e⟩) (⟨_, ·, by linear_combination e⟩)
  have e' : ∀ g : GQ, g y * (1 - g y) = v.char := fun g => by simpa using congrArg (fun z : AlgebraicIntegers₃ => g z) e
  refine ⟨MulAction.stabilizer GQ (y : Qb), (GQ.isLocallyConstant_apply _).isOpen_fiber _, fun g h => ?_, fun g hg => ?_⟩
  · have h1 : (Qb.toC (g.symm y)).im = 0 :=
      Complex.conj_eq_iff_im.1 ((Qb.toComplex_conj _).symm.trans (congrArg Qb.toC (g.eq_symm_apply.2 h)))
    have h2 := congrArg (fun z => (Qb.toC z).re) (e' g.symm)
    have h3 : (1 : ℝ) ≤ v.char := Nat.one_le_cast.2 v.char_prime.pos
    simp [h1] at h2
    nlinarith [sq_nonneg ((Qb.toC (g.symm y)).re - 1 / 2)]
  have h1 : g • y * (1 - g • y) = v.char := NumberField.RingOfIntegers.ext (e' g)
  have h2 : g • y ∈ (g • v).ideal := Ideal.smul_mem_pointwise_smul _ _ _ hy
  rw [QPlace.mem_D.1 hg] at h2
  obtain h | h := mul_eq_zero.1 (show (g • y - y) * (g • y + y - 1) = 0 by linear_combination e - h1)
  · exact congrArg (fun z : AlgebraicIntegers₃ => (z : Qb)) (sub_eq_zero.1 h)
  · exact (v.ideal.one_notMem (sub_eq_zero.1 h ▸ add_mem h2 hy)).elim

end ArtinSoluble.Brauer
