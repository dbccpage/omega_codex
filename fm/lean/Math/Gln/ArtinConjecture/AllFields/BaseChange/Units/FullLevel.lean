import Gln.ArtinConjecture.AllFields.BaseChange.Units.KummerClasses
noncomputable section
namespace ArtinAllFields.BaseChange₃.UnitsAndCharacters
open ArtinSoluble Function Module Subgroup
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {w : Place p} {a t : S.H}

theorem witness_place (h : F.IsWitness w) : F.IsWitness (F.prime w).place := F.mover_smul w ▸ h.smul (F.mover_mem w)

theorem proj_deep (ht : t ∈ zpowers (root S)) {v : S.primes} (d : v.1.place.IsDeep F.G) : S.proj v t = 1 := by
  obtain ⟨k, rfl⟩ := ht; simp [rt_eq_one_of_isDeep d]

theorem finrank_eq_rk (A : Type) [CommRing A] : finrank A (S.homs A) = rk S.LevelClassGroup A :=
  (LinearEquiv.ofBijective (⟨⟨fun ξ => ⟨_, comp_mem_homs ξ.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Ch S.LevelClassGroup A →ₗ[A] S.homs A)
    ⟨fun _ _ e => Subtype.ext ((toCl_surjective _ _).injective_comp_right (congrArg Subtype.val e)),
      fun η => let ⟨ξ, c, e⟩ := exists_additiveCharacter_comp_toCl η.2; ⟨⟨ξ, c⟩, Subtype.ext e.symm⟩⟩).finrank_eq.symm

theorem sum_pDeg (S : F.Lev) : ∑ v : S.primes, Dual.pDeg F.G v.1.place = 2 * F.d := by
  refine (Selmer.sum_pDeg_level S.isLevel (isReps S chosenPlaceAbove₃)).trans ?_
  rw [← relIndex_mul_index (H := F.G) (K := E.E) F.le, E.index_eq, mul_comm]; rfl

theorem two_le_d (F : Fld E) : 2 ≤ F.d := by
  refine (Nat.two_le_iff _).2 ⟨FiniteIndex.index_ne_zero, fun e => F.odd ?_⟩
  obtain ⟨g, hg, a⟩ := exists_mem_I_eps_eq E.v_mem (-1)
  have := (rd_eq_zero_iff_dvd (N := p)).2 (F.mu g (relIndex_eq_one.1 e (E.split (E.v.I_le_D hg))))
  simp only [a, Units.val_neg, Units.val_one, map_sub, map_neg, map_one] at this
  exact (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 (by linear_combination -this))

theorem rk_U (s : Surjective S.art) : rk S.U (ZMod p) = finrank (ZMod p) (S.homs (ZMod p)) := by
  let k : Additive S.U →+ S.homs (ZMod p) :=
    .mk' (fun a => ⟨_, (isKummer_kummerClass s a.toMul.2).1⟩) fun a b => Subtype.ext (kummerClass_mul s a.toMul.2 b.toMul.2)
  have sk : Surjective k := fun η => let ⟨a, ha, e⟩ := kummerClass_surjective s η.2; ⟨.ofMul ⟨a, ha⟩, Subtype.ext e⟩
  let f : Module.Dual (ZMod p) (S.homs (ZMod p)) →ₗ[ZMod p] Ch S.U (ZMod p) :=
    ⟨⟨fun l => ⟨fun a => l (k (.ofMul a)), fun a b => by simp only [ofMul_mul, map_add]⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (LinearEquiv.ofBijective f ⟨fun a b e => LinearMap.ext (sk.forall.2 fun x => congr(($e).1 x.toMul)),
    fun χ => ?_⟩).finrank_eq.symm.trans Subspace.dual_finrank_eq
  let c : Additive S.U →+ ZMod p := .mk' (fun a => χ.1 a.toMul) fun _ _ => χ.2 _ _
  have le : k.ker ≤ c.ker := fun a e => by
    obtain ⟨b, hb, e⟩ := (kummerClass_eq_zero_iff s a.toMul.2).1 (congrArg Subtype.val e)
    exact (exists_pow_iff (N := p) (x := a.toMul)).1 ⟨⟨b, hb⟩, Subtype.ext e⟩ _ χ.2
  exact ⟨(k.liftOfSurjective sk ⟨c, le⟩).toZModLinearMap p, Subtype.ext (funext fun a =>
    k.liftOfRightInverse_comp_apply _ (rightInverse_surjInv sk) ⟨c, le⟩ (.ofMul a))⟩

theorem surjective_art_of_hypU (h : S.HasSplitArtinAndInjectiveUnits) : Surjective S.art := fun c => h.split.elim fun s e => ⟨s c, e c⟩

theorem rk_split (h : S.HasSplitArtinAndInjectiveUnits) (A : Type) [CommRing A] [TopologicalSpace A] [IsFiniteZpModule p (Multiplicative A)] [IsDomain A]
    [IsPrincipalIdealRing A] : rk S.U A + finrank A (S.homs A) = ∑ v : S.primes, rk v.1.H A := by
  obtain ⟨s, hs⟩ := h.split
  obtain ⟨e, -⟩ := IsFiniteZpModule.exists_split S.art s hs S.U fun _ => S.mem_U
  rw [finrank_eq_rk, ← rk_prod, ← rk_congr e.toMulEquiv]
  exact rk_pi fun v : S.primes => v.1.H

theorem finrank_classes (h : S.HasSplitArtinAndInjectiveUnits) : finrank (ZMod p) (S.homs (ZMod p)) = F.d + S.primes.card := by
  have := rk_split h (ZMod p)
  simp only [rk_U (surjective_art_of_hypU h), rk_local, Finset.sum_add_distrib, sum_pDeg, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul] at this
  omega

variable (hS : S.Full)
include hS

theorem full_mono (h : S.DeepLE T) : T.Full :=
  ⟨hS.1, hS.2, fun η m z => hS.l1 η (homs_iff_mu.2 (lower (homs_iff_mu.1 m) fun w a b =>
    ⟨w, rfl, fun g hg => z w a (h.deep w a b) g (w.I_le_D hg)⟩)) fun w a => z w (h.le a)⟩

theorem exists_witness : ∃ v : S.primes, F.IsWitness v.1.place :=
  let ⟨_, a, b⟩ := hS.witness; ⟨⟨_, S.prime_mem_primes.2 (S.isLevel.pPlaces_subset (E.P_subset a))⟩, witness_place b⟩

theorem surj_of_full : Surjective S.art := art_surjective_iff_homs_eq_zero.2 fun η m z => by
  obtain ⟨c, rfl⟩ := hS.l1 η m fun w a _ => z w a
  obtain ⟨v, g, hg, ne⟩ := exists_witness hS
  rw [show c = 0 from (mul_eq_zero.1 (z _ (S.mem_primes.1 v.2) g hg)).resolve_right ne, zero_smul]

theorem orderOf_root : orderOf (root S) = F.q := by
  obtain ⟨v, hv⟩ := exists_witness hS
  exact (orderOf_dvd_of_pow_eq_one (S.ext_proj fun v => rt_pow_q_eq_one v.1)).antisymm
    ((orderOf_rootOfUnity (not_deep hv)).symm.dvd.trans (orderOf_map_dvd (S.proj v).toMonoidHom (root S)))

theorem fin_root : IsOfFinOrder (root S) := orderOf_pos_iff.1 (by rw [orderOf_root hS]; exact (one_lt_q F).le)

theorem exists_pow_deep (n : ℕ) (ha : a ∈ S.U) (d : ∀ v : S.primes, v.1.place.IsDeep F.G → ∃ y, y ^ p ^ n = S.proj v a) :
    ∃ t ∈ zpowers (root S), ∃ b ∈ S.U, a = t * b ^ p ^ n := by
  have s := surj_of_full hS
  induction n generalizing a with
  | zero => exact ⟨1, one_mem _, a, ha, by simp⟩
  | succ n ih =>
    simp only [pow_succ, pow_mul] at d ⊢
    obtain ⟨t, ht, b, hb, rfl⟩ : ∃ t ∈ zpowers (root S), ∃ b ∈ S.U, a = t * b ^ p := by
      have m := (isKummer_kummerClass s ha).1
      obtain ⟨c, e⟩ := hS.l1 _ m fun w hw k => van_of_prime m.1 (F.prime_place _) ((van_kummerClass_iff_exists_pow_eq s ha ⟨_, S.prime_mem_primes.2 hw⟩).2
        (let ⟨_, e⟩ := d ⟨_, S.prime_mem_primes.2 hw⟩ (F.mover_smul w ▸ k.smul (F.mover_mem w)); ⟨_, e⟩))
      have r := pow_mem (root_mem (S := S)) (-c).val
      obtain ⟨b, hb, k⟩ := (kummerClass_eq_zero_iff s (mul_mem r ha)).1 (by
        rw [kummerClass_mul s r ha, kummerClass_pow₂ s root_mem, rel_root.kum_eq_of_rel s root_mem, e]; ext; simp [-nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod p)])
      exact ⟨_, inv_mem (npow_mem_zpowers _ (-c).val), b, hb, by rw [k, inv_mul_cancel_left]⟩
    obtain ⟨u, hu, c, hc, rfl⟩ := ih hb fun v k => (d v k).imp fun y e => div_eq_one.1 (free_deep k _
      (isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.out.pos, by simp [div_pow, e, proj_deep ht k]⟩))
    exact ⟨_, mul_mem ht (pow_mem hu p), c, hc, by rw [mul_pow, mul_assoc]⟩

theorem mem_zpowers_of_deep (ha : a ∈ S.U) (d : ∀ v : S.primes, v.1.place.IsDeep F.G → S.proj v a = 1) : a ∈ zpowers (root S) :=
  mem_zpowers_of_chars (fin_root hS) fun n χ c z => by
    obtain ⟨_, ⟨k, rfl⟩, b, -, rfl⟩ := exists_pow_deep hS n ha fun v k => ⟨1, by rw [d v k, one_pow]⟩
    rw [additiveCharacter_mul c, additiveCharacter_zpow c, additiveCharacter_pow c, z, ZMod.natCast_self]; simp

theorem torsion_U (ha : a ∈ S.U) (o : IsOfFinOrder a) : a ∈ zpowers (root S) :=
  mem_zpowers_of_deep hS ha fun v k => free_deep k _ ((S.proj v).toMonoidHom.isOfFinOrder o)

theorem fin_root' : IsOfFinOrder (⟨_, root_mem⟩ : S.U) := (S.U.subtype_injective.isOfFinOrder_iff (x := ⟨_, root_mem⟩)).1 (fin_root hS)

theorem hypU : S.HasSplitArtinAndInjectiveUnits := by
  refine ⟨exists_section S.art (surj_of_full hS) fun n x hx => ?_, ⟨_, fin_root' hS⟩, fun a => ?_⟩
  · obtain ⟨_, ⟨k, rfl⟩, b, hb, e⟩ := exists_pow_deep hS n (S.mem_U.2 hx) fun v _ => ⟨S.proj v x, (map_pow _ _ _).symm⟩
    obtain ⟨v, hv⟩ := exists_witness hS
    have e' : S.proj v (x / b) ^ p ^ n = rt v.1 ^ k := by rw [← map_pow, div_pow, e]; simp
    obtain ⟨j, hj : rt v.1 ^ j = _⟩ := (torsion_witness hv).le (x := S.proj v (x / b))
      (IsOfFinOrder.of_pow (e' ▸ (isOfFinOrder_rt v.1).zpow) (pow_ne_zero n hp.out.ne_zero))
    refine ⟨root S ^ j * b, S.mem_U.1 (mul_mem (zpow_mem root_mem j) hb), ?_⟩
    rw [← hj, ← zpow_natCast, ← zpow_mul, zpow_eq_zpow_iff_modEq, orderOf_rootOfUnity (not_deep hv), ← orderOf_root hS,
      ← zpow_eq_zpow_iff_modEq, zpow_mul, zpow_natCast] at e'
    rw [mul_pow, e', e]
  · obtain ⟨k, e⟩ := torsion_U hS a.1.2 (S.U.subtype.isOfFinOrder a.2)
    exact ⟨k, Subtype.ext (Subtype.ext e)⟩

theorem exists_root : ∃ s ∈ S.U, orderOf s = F.q ∧ (∀ a ∈ S.U, IsOfFinOrder a → a ∈ zpowers s) ∧ S.kummerClass s = F.σ ∧
    (∀ v : S.primes, ¬ v.1.place.IsDeep F.G → orderOf (S.proj v s) = F.q) ∧
    ∀ v : S.primes, F.IsWitness v.1.place → CommGroup.torsion v.1.H = zpowers (S.proj v s) :=
  ⟨_, root_mem, orderOf_root hS, fun _ => torsion_U hS, rel_root.kum_eq_of_rel (surj_of_full hS) root_mem, fun _ => orderOf_rootOfUnity,
    fun _ => torsion_witness⟩

theorem rank_U : rk S.U ℤ_[p] + 1 = F.d + S.primes.card := by
  rw [← finrank_classes (hypU hS), ← rk_U (surj_of_full hS), rk_of_cyclic (hypU hS).cyclic (fin_root' hS)]
  exact fun e => (one_lt_q F).ne (by rw [← orderOf_root hS, show root S = 1 from congrArg Subtype.val e, orderOf_one])

open Classical in
theorem finrank_homs : finrank ℤ_[p] (S.homs ℤ_[p]) = F.d + {v ∈ S.primes | v.place.IsDeep F.G}.card + 1 := by
  have := rk_split (hypU hS) ℤ_[p]
  have u := rank_U hS
  simp only [rk_local_padic, Finset.sum_add_distrib, sum_pDeg, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at this
  rw [Finset.card_filter, ← Finset.sum_coe_sort]
  omega

open Classical in
theorem d_lt_card : F.d < {v ∈ S.primes | v.place.IsDeep F.G}.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := S.primes) fun v => v.place.IsDeep F.G
  have h2 : 1 < {v ∈ S.primes | ¬ v.place.IsDeep F.G}.card := by
    obtain ⟨⟨w, a, b⟩, ⟨w', a', b'⟩, -⟩ := hS
    have m {w} (a : w ∈ pPlaces p) (b : F.IsWitness w) : F.prime w ∈ {v ∈ S.primes | ¬ v.place.IsDeep F.G} :=
      Finset.mem_filter.2 ⟨S.prime_mem_primes.2 (S.isLevel.pPlaces_subset a), not_deep (witness_place b)⟩
    refine Finset.one_lt_card.2 ⟨_, m a'.1 b', _, m (E.P_subset a) b, fun e => ?_⟩
    obtain ⟨g, hg, rfl⟩ := F.prime_eq_iff.1 e
    exact a'.2 ((E.isPrimeSet_P (K := F.G) F.le).stable g hg w a)
  let D : Finset F.Prime := {v ∈ S.primes | v.place.IsDeep F.G}
  let f : Ch S.LevelClassGroup (ZMod p) →ₗ[ZMod p] ∀ v : D, Ch v.1.H (ZMod p) := .pi fun v => chMap _ (S.art.comp (S.incl v.1)).toMonoidHom
  obtain ⟨ξ, c, e⟩ := exists_additiveCharacter_comp_toCl S.σ_mem
  have le : LinearMap.ker f ≤ ZMod p ∙ ⟨ξ, c⟩ := fun χ (z : f χ = 0) => by
    obtain ⟨k, hk⟩ := hS.l1 _ (comp_mem_homs χ.2) fun w a d g hg => (congrArg χ.1 (S.artin_loc a g hg).symm).trans
      (congrFun (congrArg Subtype.val (congrFun z ⟨F.prime w, Finset.mem_filter.2
        ⟨S.prime_mem_primes.2 a, F.mover_smul w ▸ d.smul (F.mover_mem w)⟩⟩)) _)
    rw [e] at hk
    exact Submodule.mem_span_singleton.2 ⟨k, Subtype.ext ((toCl_surjective _ _).injective_comp_right hk.symm)⟩
  have h3 : finrank (ZMod p) (LinearMap.ker f) ≤ 1 := (Submodule.finrank_mono le).trans ((finrank_span_le_card _).trans (by simp))
  have h4 : finrank (ZMod p) (LinearMap.range f) ≤ D.card * 2 := (Submodule.finrank_le _).trans_eq ((finrank_pi_fintype _).trans
    ((Finset.sum_congr rfl fun v _ => rk_tame (Finset.mem_filter.1 v.2).2.1.not_mem_pPlaces).trans (by simp)))
  have h5 := f.finrank_range_add_finrank_ker.trans ((finrank_eq_rk _).symm.trans (finrank_classes (hypU hS)))
  change D.card + _ = _ at h1
  change _ < D.card
  omega

theorem exists_lift {ψ : F.G → ZMod p} (hψ : ψ ∈ S.homs (ZMod p))
    (h : ∀ w ∈ S, ¬ w.IsDeep F.G → ∀ g : F.G, ↑g ∈ w.D → IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g) → ψ g = 0) :
    ∃ η ∈ S.homs ℤ_[p], bar η = ψ := by
  obtain ⟨ξ, c, rfl⟩ := exists_additiveCharacter_comp_toCl hψ
  have loc (v : S.primes) (x : v.1.H) (o : IsOfFinOrder x) : ξ (S.art (S.incl v x)) = 0 := by
    by_cases d : v.1.place.IsDeep F.G
    · simp [free_deep d x o, additiveCharacter_one c]
    obtain ⟨g, rfl⟩ := toCl_surjective _ _ x
    rw [← lc_ov_eq_toCl, ← Ov.loc_eq, S.artin_loc (chosenPlaceAbove₃ v.1).mem_lev _ g.2.1]
    exact h _ (S.mem_primes.1 v.2) d _ g.2.1 (by rwa [← cl_coe] at o)
  have tor (x) (o : IsOfFinOrder x) : ξ x = 0 := by
    obtain ⟨s, hs⟩ := (hypU hS).split
    rw [← hs x, additiveCharacter_eq_sum_incl_proj (comp_mem_additiveCharacters c S.art) (s x)]
    exact Finset.sum_eq_zero fun v _ => loc v _ (((S.proj v).comp s).toMonoidHom.isOfFinOrder o)
  obtain ⟨n, q, s, e, k⟩ := IsFiniteZpModule.exists_torus (p := p) S.LevelClassGroup
  choose l hl using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) (ξ (s (.ofAdd (Pi.single i 1))))
  let L (x : Multiplicative (Fin n → ℤ_[p])) := x.toAdd ⬝ᵥ l
  have m : L ∈ Ch _ ℤ_[p] := fun x y => add_dotProduct x.toAdd y.toAdd l
  have m' : (fun x => PadicInt.toZMod (L x)) ∈ Ch _ (ZMod p) := fun x y => by simp [additiveCharacter_mul m]
  have key (x) : PadicInt.toZMod (L x) = ξ (s x) := DFunLike.congr_fun (IsFiniteZpModule.pi_ext (f := ⟨additiveCharacterHom m', IsFiniteZpModule.continuous _⟩)
    (f' := ⟨additiveCharacterHom (comp_mem_additiveCharacters c s), IsFiniteZpModule.continuous _⟩) fun i => (congrArg PadicInt.toZMod (single_one_dotProduct i l)).trans (hl i)) x
  refine ⟨_, comp_mem_homs (comp_mem_additiveCharacters m q), funext fun g => (key _).trans (sub_eq_zero.1 ((additiveCharacter_div c _ _).symm.trans (tor _ ?_)))⟩
  simp [k, e]

end ArtinAllFields.BaseChange₃.UnitsAndCharacters
