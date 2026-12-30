import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.Units.KummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.Torus
import Gln.ArtinConjecture.AllFields.Monodromy.Conjugation
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.SU
open ArtinSoluble Function BaseChange₃.UnitsAndCharacters
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {S' : F'.Lev} {w : Place p} {a b : S.H}
  {η η' : F.G → ZMod p} {χ χ' : S.H → ZMod p}

structure IsRestrictionToH (η : F.G → ZMod p) (χ : S.H → ZMod p) : Prop where
  hom : η ∈ Ch F.G (ZMod p)
  cont : Continuous η
  ch : χ ∈ Ch S.H (ZMod p)
  loc : ∀ w ∈ S, ∀ x : F.G, ↑x ∈ w.D → χ (S.loc w x) = η x

theorem character_ext_of_local {A : Type} [CommRing A] {χ χ' : S.H → A} (c : χ ∈ Ch S.H A) (c' : χ' ∈ Ch S.H A)
    (h : ∀ (v : S.primes) (x : F.G), ↑x ∈ v.1.place.D → χ (S.loc v.1.place x) = χ' (S.loc v.1.place x)) (a) : χ a = χ' a := by
  obtain ⟨x, m, rfl⟩ := S.exists_prod_loc a
  rw [additiveCharacter_prod c, additiveCharacter_prod c']
  exact Finset.sum_congr rfl fun v _ => h v ⟨x v, (m v).2⟩ (m v).1

theorem IsRestrictionToH.eq (h : IsRestrictionToH η χ) (h' : IsRestrictionToH η' χ') (e : ∀ w ∉ S, ∀ x : F.G, ↑x ∈ w.I → η x = η' x) (ha : a ∈ S.U) : χ a = χ' a := by
  obtain ⟨ξ, c, e⟩ := exists_additiveCharacter_comp_toCl (S := S) (η := fun x => η x - η' x) (S.mem_homs_zmod.2
    ⟨fun _ _ => by rw [additiveCharacter_mul h.hom, additiveCharacter_mul h'.hom]; ring, h.cont.sub h'.cont, fun w n x i => sub_eq_zero.2 (e w n x i)⟩)
  have := character_ext_of_local (χ := fun a => χ a - χ' a) (sub_mem h.ch h'.ch) (comp_mem_additiveCharacters c S.art) (fun v x m => by
    have s := S.mem_primes.1 v.2
    rw [h.loc _ s x m, h'.loc _ s x m, S.artin_loc s x m]; exact congrFun e x) a
  rwa [S.mem_U.1 ha, additiveCharacter_one c, sub_eq_zero] at this

theorem IsRestrictionToH.conj (h : IsRestrictionToH η χ) {g} (c : S'.ConjBy S g) : IsRestrictionToH (fun x => η (c.onG x)) fun a => χ (c.onH a) :=
  ⟨comp_mem_additiveCharacters h.hom _, h.cont.comp (continuous_induced_rng.2 ((continuous_const.mul continuous_subtype_val).mul continuous_const)), comp_mem_additiveCharacters h.ch _,
    fun w s x m => by rw [S'.levelConjugationHom_loc S _ s x.2]; exact h.loc _ ((c.lev w).2 s) (c.onG x) (Place.conj_mem_D_smul.2 m)⟩

variable (S) in
def Ram (η : F.G → ZMod p) (w : Place p) : Prop :=
  ∀ u ∉ S, ∀ x : F.G, ↑x ∈ u.I → η x = if F.prime u = F.prime w then PadicInt.toZMod (w.tame x) else 0

theorem tame_conj (g : F'.G) {u} (n : u ∉ S) {x : F.G} (i : ↑x ∈ u.I) :
    PadicInt.toZMod (w.tame (g * x * g.1⁻¹)) = PadicInt.toZMod (w.tame x) := by
  obtain ⟨c, e⟩ := F'.mu g g.2
  rw [w.tame_conj _ (show eps p x = 1 from ε_of_I n i), eq_add_of_sub_eq e]; simp

theorem exists_symbol (s : Surjective S.art) (n : w ∉ S) (mv : w.IsMoving) (u : w.I ≤ F.G) {φ : F.G} (hφ : w.IsFrob F.G φ) :
    ∃ η χ, IsRestrictionToH η χ ∧ Ram S η w ∧ ∀ a ∈ S.U, S.kummerClass a φ = χ a := by
  obtain ⟨ξ, c, t⟩ := exists_ramified s n
  simp only [← ringHom_apply_eq_rd PadicInt.toZMod] at t
  obtain ⟨m, ct, un⟩ := (S.add w).mem_homs_zmod.1 (comp_mem_homs c)
  refine ⟨_, fun a => ξ ((S.add w).art (S.mapH _ le_rfl a)), ⟨m, ct, comp_mem_additiveCharacters (comp_mem_additiveCharacters c _) _, fun v s x d => ?_⟩, fun v n x i => ?_, fun a ha => ?_⟩
  · rw [S.levelNormHom_loc _ le_rfl s x.2, (S.add w).artin_loc (S.le_add w s) x d]; rfl
  · split_ifs with e
    · obtain ⟨g, hg, e⟩ := F.prime_eq_iff.1 e.symm
      have := t (⟨g, hg⟩ * x * ⟨g, hg⟩⁻¹) (e ▸ Place.conj_mem_I_smul.2 i)
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at this
      exact this.trans (tame_conj (F' := F) ⟨g, hg⟩ n i)
    · exact un v (fun o => Or.elim o n fun h => e (F.prime_eq_iff.2 h)) x i
  · obtain ⟨τ, i, e, k⟩ := (isKummer_kummerClass s ha).2 w n mv u φ hφ
    rw [← k, ← t ⟨τ, u i⟩ i]; exact congrArg ξ (e.trans (cl_of_mem (u i))).symm

theorem homs_ext (m : η ∈ S.homs (ZMod p)) (m' : η' ∈ S.homs (ZMod p))
    (h : ∀ w ∉ S, w.IsMoving → w.D ≤ F.G → ∀ φ : F.G, w.IsFrob F.G φ → η φ = η' φ) : η = η' := by
  funext g
  obtain ⟨q, o, d, -, n, e, -⟩ := chebotarev S.isLevel.1 g.2 Set.countable_empty
  let φ : F.G := ⟨_, o.isFrob.mem⟩
  have k {η} (m : η ∈ S.homs (ZMod p)) : η g = η φ := by
    obtain ⟨ξ, -, rfl⟩ := exists_additiveCharacter_comp_toCl m
    have := (cl_coe (g⁻¹ * φ)).symm.trans (cl_eq_one_of_mem_ramKer e)
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact congrArg ξ this
  rw [k m, k m']; exact h q.w (by simpa using n 1) o.moving d φ o.isFrob

theorem kummer_onH_comp_onG (s : Surjective S.art) {g : F'.G} (c : S.ConjBy S g) (ha : a ∈ S.U) : S.kummerClass (c.onH a) ∘ c.onG = S.kummerClass a := by
  refine homs_ext (c.comp_mem_homs (isKummer_kummerClass s (c.onH_mem_U ha)).1) (isKummer_kummerClass s ha).1 fun w n mv d φ hφ => ?_
  obtain ⟨η, χ, o, r, e⟩ := exists_symbol s n mv (w.I_le_D.trans d) hφ
  obtain ⟨η', χ', o', r', e'⟩ := exists_symbol s (mt (c.lev w).1 n) (Place.isMoving_smul.2 mv)
    (fun x i => by simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using (c.fld _).2 (d (w.I_le_D (Place.mem_I_smul.1 i))))
    (φ := c.onG φ) (hφ.conj c.fld)
  rw [comp_apply, e a ha, e' _ (c.onH_mem_U ha)]
  refine (o'.conj c).eq o (fun u n x i => ?_) ha
  have k {g} (c : S.ConjBy S g) {u w} (e : F.prime u = F.prime w) : F.prime (g • u) = F.prime (g • w) := by
    rw [← c.prime_smul_place u, e, c.prime_smul_place]
  rw [r u n x i, r' _ (mt (c.lev u).1 n) (c.onG x) (Place.conj_mem_I_smul.2 i), Place.tame_smul, c.coe_onG, tame_conj g n i]
  exact if_congr ⟨fun e => by simpa only [inv_smul_smul] using k c.inv e, k c⟩ rfl rfl

theorem comp_mem_characters₂ (m : η ∈ S.homs (ZMod p)) (v) : BaseChange₃.comp S η v ∈ Ch S.H (ZMod p) := BaseChange₃.comp_mul m v

theorem proj_loc (v : S.primes) (x : F.G) : S.proj v (S.loc v.1.place x) = (chosenPlaceAbove₃ v.1).lc x := by
  rw [(chosenPlaceAbove₃ v.1).loc_eq S x, S.proj_incl]

theorem comp_toCl_eq_art_incl_proj {ξ} (c : ξ ∈ Ch S.LevelClassGroup (ZMod p)) (v : S.primes) (a) : BaseChange₃.comp S (ξ ∘ S.toCl) v a = ξ (S.art (S.incl v (S.proj v a))) := by
  refine character_ext_of_local (comp_mem_characters₂ (comp_mem_homs c) v) (comp_mem_additiveCharacters (comp_mem_additiveCharacters (comp_mem_additiveCharacters c S.art) (S.incl v)) (S.proj v)) (fun u x d => ?_) a
  rw [BaseChange₃.comp_loc (comp_mem_homs c) v d, F.prime_place]
  split_ifs with e
  · obtain rfl := Subtype.ext e
    rw [proj_loc, ← (chosenPlaceAbove₃ v.1).loc_eq, S.artin_loc (S.mem_primes.1 v.2) x d]; rfl
  · rw [S.loc_place, S.proj_incl_of_ne e, map_one, map_one, additiveCharacter_one c]

theorem comp_eq (m : η ∈ S.homs (ZMod p)) {v : S.primes} {x : F.G} (d : ↑x ∈ v.1.place.D) (e : (chosenPlaceAbove₃ v.1).lc x = S.proj v a) :
    BaseChange₃.comp S η v a = η x := by
  obtain ⟨ξ, c, rfl⟩ := exists_additiveCharacter_comp_toCl m
  rw [comp_toCl_eq_art_incl_proj c, ← e, ← (chosenPlaceAbove₃ v.1).loc_eq, S.artin_loc (S.mem_primes.1 v.2) x d]; rfl

theorem comp_pr (s : Surjective S.art) (m : η ∈ S.homs (ZMod p)) (ha : a ∈ S.U) (v) : BaseChange₃.comp S η v a = -pr v.1.place η (S.kummerClass a) := by
  obtain ⟨ξ, c, rfl⟩ := exists_additiveCharacter_comp_toCl m
  rw [comp_toCl_eq_art_incl_proj c]
  refine (((rel_kummer_of_mem_U chosenPlaceAbove₃ s ha).2 v).eq _ (comp_mem_additiveCharacters (comp_mem_additiveCharacters c S.art) (S.incl v))).trans (congrArg _ (localPairing_congr (fun x d => ?_) _))
  rw [comp_apply, ← (chosenPlaceAbove₃ v.1).loc_eq, S.artin_loc (S.mem_primes.1 v.2) x d]; rfl

theorem skew (s : Surjective S.art) (ha : a ∈ S.U) (hb : b ∈ S.U) (v) : BaseChange₃.comp S (S.kummerClass b) v a = -BaseChange₃.comp S (S.kummerClass a) v b := by
  have x := (isKummer_kummerClass s ha).1; have y := (isKummer_kummerClass s hb).1
  rw [comp_pr s y ha, comp_pr s x hb, pr_flip (DiscreteCohomology.Z1_anti le_top (homs_iff.1 x).1) (DiscreteCohomology.Z1_anti le_top (homs_iff_mu.1 y).1)]

theorem comp_self (s : Surjective S.art) (ha : a ∈ S.U) (v) : BaseChange₃.comp S (S.kummerClass a) v a = 0 :=
  (Ring.eq_self_iff_eq_zero_of_char_ne_two (by rw [ZMod.ringChar_zmod_n]; exact F.odd)).1 (skew s ha ha v).symm

theorem kummerClass_root (s : Surjective S.art) : S.kummerClass (root S) = F.σ := rel_root.kum_eq_of_rel s root_mem
theorem onto (h : S.Full) : Surjective S.art := (BaseChange₃.hypU_of_full h).split.elim fun s e c => ⟨s c, e c⟩

theorem mem_U₀ (h : S.Full) (d : S.IsDeep) (f : F.F1) (ha : a ∈ S.U) : a ∈ S.U₀ ↔ ∀ v, BaseChange₃.comp S F.σ v a = 0 := by
  obtain ⟨ξ, c, e⟩ := exists_additiveCharacter_comp_toCl (isKummer_kummerClass (onto h) ha).1
  refine (and_iff_right ha).trans ?_
  simp only [← kummerClass_root (onto h), skew (onto h) ha root_mem, neg_eq_zero, e, comp_toCl_eq_art_incl_proj c, proj_root]
  refine ((toCl_surjective F.G S.set).forall (p := fun x => IsOfFinOrder x → ξ x = 0)).symm.trans
    ⟨fun H v => H _ ((S.art.comp (S.incl v)).toMonoidHom.isOfFinOrder (isOfFinOrder_rt _)), fun H x t => ?_⟩
  obtain ⟨s, hs⟩ := (BaseChange₃.hypU_of_full h).split
  rw [← hs x]
  refine (additiveCharacter_eq_sum_incl_proj (comp_mem_additiveCharacters c S.art) (s x)).trans (Finset.sum_eq_zero fun v _ => ?_)
  have t : IsOfFinOrder (S.proj v (s x)) := ((S.proj v).comp s).toMonoidHom.isOfFinOrder t
  rcases d _ (S.mem_primes.1 v.2) with w | w
  · obtain ⟨n, e⟩ := Subgroup.mem_zpowers_iff.1 ((torsion_witness (f _ w)).le t)
    rw [← e, map_zpow, map_zpow, additiveCharacter_zpow c, H, mul_zero]
  · rw [free_deep w _ t, map_one, map_one, additiveCharacter_one c]

theorem mu_gen (h : S.Full) {m : ℕ} (hm : F.q = m * p) (z : S.U) (hz : z ^ F.q = 1) (k : S.kummerClass z = F.σ) :
    z ^ m ≠ 1 ∧ ∀ y : S.U, y ^ p = 1 → ∃ k : ℕ, y = (z ^ m) ^ k := by
  obtain ⟨s, ms, o, t, ks, -⟩ := BaseChange₃.exists_root h
  lift s to S.U using ms
  rw [Subgroup.orderOf_coe, hm] at o
  have q := one_lt_q F
  have pw {y : S.U} {n} (pos : 0 < n) (e : y ^ n = 1) : ∃ k : ℕ, s ^ k = y :=
    ((orderOf_pos_iff.1 (by rw [Subgroup.orderOf_coe]; omega)).mem_powers_iff_mem_zpowers.2
      (t y y.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, pos, congrArg Subtype.val e⟩))).imp fun _ e => Subtype.ext e
  have : z ^ m = s ^ m := by
    obtain ⟨n, rfl⟩ := pw (by omega) hz
    rw [Subgroup.coe_pow, kummerClass_pow₂ (onto h) s.2, ks] at k
    obtain ⟨g, ne⟩ := ne_iff.1 F.σ_ne_zero
    have : (n : ZMod p) = (1 : ℕ) := mul_right_cancel₀ ne (by simpa using congrFun k g)
    rw [← pow_mul', pow_eq_pow_iff_modEq, o]
    simpa using ((ZMod.natCast_eq_natCast_iff _ _ _).1 this).mul_left' m
  have m0 : m ≠ 0 := by rintro rfl; omega
  rw [this]
  refine ⟨pow_ne_one_of_lt_orderOf m0 (o ▸ lt_mul_of_one_lt_right (by omega) hp.out.one_lt), fun y e => ?_⟩
  obtain ⟨n, rfl⟩ := pw hp.out.pos e
  rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, o, Nat.mul_dvd_mul_iff_right hp.out.pos] at e
  exact e.imp fun k e => by rw [e, pow_mul]

end ArtinAllFields.EisensteinContinuation₃.SU
