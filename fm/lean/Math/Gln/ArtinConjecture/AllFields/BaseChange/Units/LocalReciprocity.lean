import Gln.ArtinConjecture.AllFields.BaseChange.Units.LocalPairing
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.BaseChange₃.UnitsAndCharacters
open ArtinSoluble Function DiscreteCohomology Dual
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {N M : ℕ} [hN : PP p N] [PP p M] {v : F.Prime}

structure Ov (v : F.Prime) where
  w : Place p
  eq : F.prime w = v

abbrev chosenPlaceAbove₃ (v : F.Prime) : Ov v := ⟨v.place, F.prime_place v⟩

namespace Ov
variable (o : Ov v) {χ : v.H → ZMod N}

def lc (g : F.G) : v.H := cl _ _ (F.mover o.w * g * (F.mover o.w)⁻¹)

theorem loc_eq (S : F.Lev) (g : F.G) : S.loc o.w g = S.incl v (o.lc g) := by obtain ⟨w, rfl⟩ := o; rfl

theorem exists_equiv : ∃ e : ↥(o.w.D ⊓ F.G) ≃ₜ* v.D, ∀ (g : F.G) (hg : ↑g ∈ o.w.D), o.lc g = toCl _ _ (e ⟨g, hg, g.2⟩) := by
  obtain ⟨w, rfl⟩ := o
  exact ⟨{
    toFun g := ⟨_, Fld.Lev.mover_conj_mem.2 g.2⟩
    invFun g := ⟨(F.mover w)⁻¹ * g * F.mover w, Fld.Lev.mover_conj_mem.1 (by simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using g.2)⟩
    left_inv g := by simp [mul_assoc]
    right_inv g := by simp [mul_assoc]
    map_mul' a b := by simp [mul_assoc]
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }, fun g hg => cl_of_mem _⟩

theorem lc_surj (x : v.H) : ∃ g : F.G, ↑g ∈ o.w.D ∧ o.lc g = x := by
  obtain ⟨e, he⟩ := o.exists_equiv
  obtain ⟨g, rfl⟩ := (toCl_surjective _ _).comp e.surjective x
  exact ⟨⟨g, g.2.2⟩, g.2.1, he _ g.2.1⟩

theorem mem (hχ : χ ∈ Ch v.H (ZMod N)) : χ ∘ o.lc ∈ Z1 (tr F N) o.w.D := by
  obtain ⟨e, he⟩ := o.exists_equiv
  refine mem_Z1_of_continuous_of_cocycle (((continuous_of_mem_Ch hχ).comp ((toCl _ _).continuous.comp e.continuous)).congr
    fun g => congrArg χ (he ⟨g, g.2.2⟩ g.2.1).symm) fun a b ha hb => ?_
  simp only [comp, tr_apply, he a ha, he b hb, he (a * b) (mul_mem ha hb), ← additiveCharacter_mul hχ, ← map_mul]; rfl

theorem exists_additiveCharacter_comp_lc {y : F.G → ZMod N} (hy : y ∈ Z1 (tr F N) o.w.D) :
    ∃ χ ∈ Ch v.H (ZMod N), ∀ g : F.G, ↑g ∈ o.w.D → y g = (χ ∘ o.lc) g := by
  obtain ⟨e, he⟩ := o.exists_equiv
  let f : ↥(o.w.D ⊓ F.G) →ₜ* Multiplicative (ZMod N) :=
    ⟨.mk' (fun g => .ofAdd (y ⟨g, g.2.2⟩)) fun a b => hy.2 ⟨a, a.2.2⟩ ⟨b, b.2.2⟩ a.2.1 b.2.1, continuous_of_smooth hy.1⟩
  obtain ⟨χ, hχ⟩ := Cl.exists_lift (K := v.D) (S := Set.univ) (A := Multiplicative (ZMod N))
    (fun a ha => ⟨⟨⊥, isOpen_discrete _⟩, ha, (PP.tors N).imp fun _ h b => h b.toAdd⟩)
    (f.comp ⟨e.symm.toMonoidHom, e.symm.continuous⟩) fun _ h => (h trivial).elim
  refine ⟨fun x => (χ x).toAdd, toAdd_hom_mem_Ch χ.toMonoidHom, fun g hg => ?_⟩
  rw [comp_apply, he g hg, hχ]
  exact congrArg f (e.symm_apply_apply ⟨g, hg, g.2⟩).symm

end Ov

theorem lc_ov_eq_toCl (g : v.D) : (chosenPlaceAbove₃ v).lc ⟨g, g.2.2⟩ = toCl _ _ g := by
  let m : v.D := ⟨F.mover v.place, Place.mem_D.2 (by rw [F.mover_smul, F.prime_place]), F.mover_mem _⟩
  exact (cl_coe (m * g * m⁻¹)).trans (by simp)

structure Rec (o : Ov v) (x : v.H) (h : F.G → ZMod N) : Prop where
  mem : h ∈ Z1 (mu F N) o.w.D
  eq : ∀ χ ∈ Ch v.H (ZMod N), χ x = -pr o.w (χ ∘ o.lc) h

variable {o : Ov v} {x y : v.H} {h k : F.G → ZMod N}

namespace Rec
theorem one (hh : h ∈ B1 (mu F N) o.w.D) : Rec o 1 h :=
  ⟨B1_le_Z1 isDual.right.smooth hh, fun χ c => by rw [additiveCharacter_one c, localPairing_eq_zero_of_coboundary (o.mem c) hh, neg_zero]⟩
theorem mul (a : Rec o x h) (b : Rec o y k) : Rec o (x * y) (h + k) :=
  ⟨add_mem a.1 b.1, fun χ c => by rw [additiveCharacter_mul c, a.2 χ c, b.2 χ c, localPairing_add_right₂ (o.mem c) a.1 b.1, neg_add]⟩
theorem pow (a : Rec o x h) (n : ℕ) : Rec o (x ^ n) (n • h) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact one (zero_mem _)
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul a
theorem congr (a : Rec o x h) (b : k - h ∈ B1 (mu F N) o.w.D) : Rec o x k := by simpa using a.mul (one b)
theorem of_eq (a : Rec o x h) (b : ∀ g : F.G, ↑g ∈ o.w.D → h g = k g) : Rec o x k :=
  a.congr ⟨0, fun g hg => by simp [b g hg]⟩

theorem mem_B1 (a : Rec o x h) : h ∈ B1 (mu F N) o.w.D ↔ ∃ y, y ^ N = x := by
  rw [exists_pow_iff]
  refine ⟨fun b χ c => by rw [a.2 χ c, localPairing_eq_zero_of_coboundary (o.mem c) b, neg_zero], fun b => mem_B1_of_pair isDual.flip a.1 fun y hy => ?_⟩
  obtain ⟨χ, c, e⟩ := o.exists_additiveCharacter_comp_lc hy
  rw [pair_flip isDual.1 hy a.1, ← b χ c, a.2 χ c, ← localPairing_congr e]

theorem sub_mem (a : Rec o x h) (b : Rec o x k) : h - k ∈ B1 (mu F N) o.w.D := by
  have m := Submodule.sub_mem _ a.1 b.1
  refine (mem_B1 (o := o) (x := 1) ⟨m, fun χ c => ?_⟩).2 ⟨1, one_pow _⟩
  have := localPairing_add_right₂ (o.mem c) m b.1
  rw [sub_add_cancel] at this
  linear_combination additiveCharacter_one c - this + a.2 χ c - b.2 χ c

theorem cast (a : Rec o x h) (f : ZMod N →+* ZMod M) : Rec o x fun g => f (h g) := by
  obtain ⟨j, hj⟩ : ∃ j : ZMod M →+ ZMod N, Injective j := by
    obtain ⟨e, he⟩ : M ∣ N := (ZMod.natCast_eq_zero_iff _ _).1 (by rw [← map_natCast f, ZMod.natCast_self, map_zero])
    have k (m : ℤ) : zmultiplesHom _ (e : ZMod N) m = 0 ↔ (m : ZMod M) = 0 := by
      rw [show zmultiplesHom _ (e : ZMod N) m = ((m * e : ℤ) : ZMod N) by simp,
        ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd, he, Nat.cast_mul]
      exact mul_dvd_mul_iff_right (Nat.cast_ne_zero.2 (right_ne_zero_of_mul (he ▸ (PP.neZero N).1)))
    exact ⟨ZMod.lift _ ⟨_, (k _).2 (by rw [Int.cast_natCast, ZMod.natCast_self])⟩, (ZMod.lift_injective _).2 fun m => (k m).1⟩
  have lin (s t) : j s * t = j (s * f t) := by
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective t
    rw [map_intCast, ← zsmul_eq_mul', ← zsmul_eq_mul', map_zsmul]
  refine ⟨cast_mem f a.1, fun χ c => hj ((a.2 (j ∘ χ) fun s t => by simp [additiveCharacter_mul c]).trans ?_)⟩
  rw [map_neg, neg_inj]
  exact localPairing_map (o.mem c) (cast_mem f a.1) j _ _ fun _ _ _ _ => lin _ _
end Rec

theorem exists_rec (o : Ov v) (hh : h ∈ Z1 (mu F N) o.w.D) : ∃ x, Rec o x h := by
  have := PP.neZero N
  obtain ⟨x, e⟩ := exists_of_ker (fun (x : Additive v.H) (χ : Ch v.H (ZMod N)) => χ.1 x.toMul) (fun _ _ χ => χ.2 _ _) (fun _ _ _ => rfl)
    (fun χ => pr o.w (χ.1 ∘ o.lc) h) (fun a b => localPairing_add_left₂ (o.mem a.2) (o.mem b.2) hh)
    fun χ e => localPairing_eq_zero_of_left (fun g _ => e (.ofMul _)) hh
  exact ⟨x.toMul⁻¹, hh, fun χ c => (additiveCharacter_inv c _).trans (congrArg _ (e ⟨χ, c⟩))⟩

variable (N) in
theorem exists_reciprocity_cocycle (o : Ov v) (x : v.H) : ∃ h : F.G → ZMod N, Rec o x h := by
  have := PP.neZero N
  obtain ⟨h, e⟩ := exists_of_ker (fun (h : Z1 (mu F N) o.w.D) (χ : Ch v.H (ZMod N)) => pr o.w (χ.1 ∘ o.lc) h.1)
    (fun a b χ => localPairing_add_right₂ (o.mem χ.2) a.2 b.2) (fun h a b => localPairing_add_left₂ (o.mem a.2) (o.mem b.2) h.2)
    (fun χ => χ.1 x⁻¹) (fun _ _ => rfl) fun χ e => by
      obtain ⟨g, hg, a⟩ := o.lc_surj x⁻¹
      exact a ▸ mem_B1_tr.1 (mem_B1_of_pair isDual (o.mem χ.2) fun h hh => e ⟨h, hh⟩) g hg
  exact ⟨h, h.2, fun χ c => by rw [(e ⟨χ, c⟩).trans (additiveCharacter_inv c _), neg_neg]⟩

theorem exists_reciprocity_root_all_pow (v : F.Prime) : ∃ s, ∀ n : ℕ, Rec (chosenPlaceAbove₃ v) s fun g => rd (p ^ n) (F.dε g) := by
  refine Set.nonempty_iInter.1 ?_
  have c (n : ℕ) : IsClosed {s | Rec (chosenPlaceAbove₃ v) s fun g => rd (p ^ n) (F.dε g)} :=
    isClosed_of_closure_subset fun s hs => ⟨dε_mem, fun χ c =>
      closure_minimal (fun _ a => Rec.eq a χ c) (isClosed_eq (continuous_of_mem_Ch c) continuous_const) hs⟩
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n : ℕ => {s | Rec (chosenPlaceAbove₃ v) s fun g => rd (p ^ n) (F.dε g)})
    (fun n s a => (Rec.cast a (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n)))).of_eq fun _ _ => map_padicReduction _ _)
    (fun n => exists_rec _ dε_mem) (c 0).isCompact c

def rt (v : F.Prime) : v.H := (exists_reciprocity_root_all_pow v).choose

variable (N) in
theorem reciprocity_rt (v : F.Prime) : Rec (chosenPlaceAbove₃ v) (rt v) fun g => rd N (F.dε g) := by
  obtain ⟨n, rfl⟩ := hN.out; exact (exists_reciprocity_root_all_pow v).choose_spec n

theorem rec_σ (v : F.Prime) : Rec (chosenPlaceAbove₃ v) (rt v) F.σ := (reciprocity_rt p v).of_eq fun _ _ => (ringHom_apply_eq_rd _ _).symm

theorem rt_pow_q_eq_one (v : F.Prime) : rt v ^ F.q = 1 :=
  eq_one_of_chars fun n => exists_pow_iff.1 (((reciprocity_rt (p ^ n) v).pow F.q).mem_B1.1 ⟨1, fun g _ => by simp [F.ε_eq]⟩)

theorem one_lt_q (F : Fld E) : 1 < F.q := let ⟨_, h, e⟩ := F.q_spec; e ▸ Nat.one_lt_pow h.ne' hp.out.one_lt

theorem isOfFinOrder_rt (v : F.Prime) : IsOfFinOrder (rt v) := isOfFinOrder_iff_pow_eq_one.2 ⟨_, (one_lt_q F).le, rt_pow_q_eq_one v⟩

theorem rt_eq_one_of_isDeep (d : v.place.IsDeep F.G) : rt v = 1 :=
  eq_one_of_chars fun n => exists_pow_iff.1 ((reciprocity_rt (p ^ n) v).mem_B1.1 ⟨0, fun g hg => by simp [isDeep_iff_dε.1 d g hg]⟩)

theorem orderOf_rootOfUnity (d : ¬ v.place.IsDeep F.G) : orderOf (rt v) = F.q := by
  refine (orderOf_dvd_of_pow_eq_one (rt_pow_q_eq_one v)).antisymm ?_
  obtain ⟨g, hg, g0⟩ := not_forall₂.1 (mt isDeep_iff_dε.2 d)
  obtain ⟨n, hn⟩ : ∃ n, F.q * F.dε g ∣ (p : ℤ_[p]) ^ n :=
    ⟨_, (dvd_of_eq (PadicInt.unitCoeff_spec (mul_ne_zero F.cast_q_ne_zero g0))).trans (Units.mul_left_dvd.2 dvd_rfl)⟩
  obtain ⟨m, hm⟩ := ((reciprocity_rt (p ^ n) v).pow (orderOf (rt v))).mem_B1.2 ⟨1, by rw [one_pow, pow_orderOf_eq_one]⟩
  obtain ⟨m, rfl⟩ := ZMod.ringHom_surjective (rd (p ^ n)) m
  have : rd (p ^ n) (orderOf (rt v) * F.dε g - F.q * F.dε g * m) = 0 := by
    have := hm g hg
    simp only [Pi.smul_apply, mu_apply, F.ε_eq, map_add, map_mul, map_one, map_sub, map_natCast] at this ⊢
    linear_combination this
  rw [rd_eq_zero_iff_dvd, Nat.cast_pow] at this
  have := (mul_dvd_mul_iff_right g0).1 ((dvd_sub_left (dvd_mul_right _ _)).1 (hn.trans this))
  obtain ⟨k, -, e⟩ := F.q_spec
  rw [e] at this ⊢
  rwa [← rd_eq_zero_iff_dvd, map_natCast, ZMod.natCast_eq_zero_iff] at this

theorem socle (x : v.H) (hx : x ^ p = 1) : x ∈ Subgroup.zpowers (rt v) := by
  refine mem_zpowers_of_chars (isOfFinOrder_rt v) fun n χ c z => ?_
  obtain ⟨h, a⟩ := exists_reciprocity_cocycle (p ^ (n + 1)) (chosenPlaceAbove₃ v) x
  have f : ZMod (p ^ (n + 1)) →+* ZMod (p ^ n) := ZMod.castHom (pow_dvd_pow p n.le_succ) _
  obtain ⟨m, hm⟩ := (a.pow p).mem_B1.2 ⟨1, by rw [one_pow, hx]⟩
  obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective m
  obtain ⟨t, ht⟩ : p ∣ F.q := let ⟨_, h, e⟩ := F.q_spec; e ▸ dvd_pow_self p h.ne'
  refine (((a.cast f).of_eq fun g hg => ?_).2 χ c).trans
    ((((reciprocity_rt (p ^ n) v).pow (t * m)).2 χ c).symm.trans (by rw [additiveCharacter_pow c, z, mul_zero]))
  have := hm g hg
  simp only [Pi.smul_apply, mu_apply, F.ε_eq, ht, Nat.cast_mul, map_add, map_mul, map_one, map_natCast] at this
  rw [Pi.smul_apply, ← map_padicReduction f, ← map_nsmul, ← sub_eq_zero, ← map_sub, ← p_mul_eq_zero]
  linear_combination this

theorem free_deep (d : v.place.IsDeep F.G) (x : v.H) (hx : IsOfFinOrder x) : x = 1 := by
  have : x ∈ Subgroup.zpowers (rt v) := (IsFiniteZpModule.exists_pow_eq_one hx).elim (mem_zpowers_of_socle socle fun _ _ => rt_eq_one_of_isDeep d)
  simpa [rt_eq_one_of_isDeep d] using this

theorem not_deep {w : Place p} (hw : F.IsWitness w) : ¬ w.IsDeep F.G := fun d =>
  let ⟨g, hg, e⟩ := hw; e (by rw [Fld.σ, isDeep_iff_dε.1 d g hg, map_zero])

theorem torsion_witness (hw : F.IsWitness v.place) : CommGroup.torsion v.H = Subgroup.zpowers (rt v) := by
  refine le_antisymm (fun x hx => (IsFiniteZpModule.exists_pow_eq_one hx).elim (mem_zpowers_of_socle socle fun y hy => ?_))
    (Subgroup.zpowers_le.2 (isOfFinOrder_rt v))
  obtain ⟨g, hg, e⟩ := hw
  exact (e (mem_B1_tr.1 (mu_p (F := F) ▸ (rec_σ v).mem_B1.2 ⟨y, hy⟩) g hg)).elim

theorem rk_local (v : F.Prime) : rk v.H (ZMod p) = pDeg F.G v.place + 2 := by
  classical
  have := card_Z1_local_euler_characteristic (isDual (F := F) (N := p)) v.place
  rw [mu_p, show Z0 (tr F p) v.place.D = ⊤ from eq_top_iff.2 fun _ _ _ _ => rfl,
    Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_zmod] at this
  have c := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Ch v.H (ZMod p))
  rw [Nat.card_zmod] at c
  refine Nat.pow_right_injective hp.out.two_le (c.symm.trans (.trans ?_ (this.trans (by ring))))
  refine Nat.card_eq_of_bijective (fun χ => ⟨fun g => if ↑g ∈ v.place.D then χ.1 ((chosenPlaceAbove₃ v).lc g) else 0,
    (Submodule.sub_mem_iff_left _ ((chosenPlaceAbove₃ v).mem χ.2)).1 (B1_le_Z1 isDual.left.smooth (mem_B1_tr.2 fun g hg =>
      sub_eq_zero.2 (if_pos hg))), fun g hg => if_neg hg⟩) ⟨fun a b e => ?_, fun y => ?_⟩
  · ext x
    obtain ⟨g, hg : g.1 ∈ v.place.D, rfl⟩ := (chosenPlaceAbove₃ v).lc_surj x
    simpa [hg] using congr(($e).1 g)
  · obtain ⟨χ, c, e⟩ := (chosenPlaceAbove₃ v).exists_additiveCharacter_comp_lc y.2.1
    exact ⟨⟨χ, c⟩, Subtype.ext (funext fun g => ite_eq_iff'.2 ⟨fun hg => (e g hg).symm, fun hg => (y.2.2 g hg).symm⟩)⟩

theorem rk_tame (hv : v.place ∉ pPlaces p) : rk v.H (ZMod p) = 2 := by rw [rk_local, pDeg, if_neg hv]

open Classical in
theorem rk_local_padic (v : F.Prime) : rk v.H ℤ_[p] = pDeg F.G v.place + 1 + if v.place.IsDeep F.G then 1 else 0 := by
  have := rk_local v
  split_ifs with d
  · rwa [rk_of_free (free_deep d)] at this
  · rw [rk_of_cyclic (isCyclic_of_socle (isOfFinOrder_rt v) socle) (isOfFinOrder_rt v)
      fun e => (one_lt_q F).ne (by rw [← orderOf_rootOfUnity d, e, orderOf_one])] at this
    omega

theorem unr_of_orth {w : Place p} (hw : w ∉ pPlaces p) {η : F.G → ZMod p} (hη : η ∈ Z1 (tr F p) w.D)
    (h0 : ∀ u ∈ Z1 (tr F p) w.D, Unr u w → pr w u η = 0) : Unr η w := fun τ hτ => by_contra fun ne => by
  let o : Ov (F.prime w) := ⟨w, rfl⟩
  obtain ⟨φ, hφ⟩ := w.exists_isFrob F.K
  lift φ to F.G using hφ.mem
  obtain ⟨u, u1, u2, u3⟩ := exists_unr p hφ
  have m {y} (hy : y ∈ Z1 (tr F p) w.D) : y ∈ Z1 (mu F p) w.D := by rwa [mu_p]
  obtain ⟨a, a1, a2⟩ := o.exists_additiveCharacter_comp_lc u1
  obtain ⟨b, b1, b2⟩ := o.exists_additiveCharacter_comp_lc hη
  simp only [comp_apply] at a2 b2
  have li : LinearIndependent (ZMod p) ![(⟨a, a1⟩ : Ch _ (ZMod p)), ⟨b, b1⟩] := LinearIndependent.pair_iff.2 fun s t e => by
    obtain rfl : t = 0 := by simpa [← a2 τ (w.I_le_D hτ), ← b2 τ (w.I_le_D hτ), u2 τ hτ, ne] using congr(($e).1 (o.lc τ))
    simpa [← a2 φ hφ.mem_D, u3] using congr(($e).1 (o.lc φ))
  have sp := li.span_eq_top_of_card_eq_finrank ((Fintype.card_fin 2).trans
    (rk_tame (v := F.prime w) (by rwa [← F.mover_smul, Place.smul_mem_pPlaces])).symm)
  refine one_ne_zero (u3.symm.trans (mem_B1_tr.1 (mem_B1_of_pair isDual u1 fun y hy => ?_) φ hφ.mem_D))
  rw [mu_p] at hy
  obtain ⟨c, c1, c2⟩ := o.exists_additiveCharacter_comp_lc hy
  obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (sp.ge (Submodule.mem_top (x := ⟨c, c1⟩)))
  have e : ∀ g : F.G, ↑g ∈ w.D → y g = (s 0 • u + s 1 • η) g := fun g hg => by
    simpa [a2 g hg, b2 g hg, c2 g hg] using congr(($hs).1 (o.lc g)).symm
  change pr w u y = 0
  rw [pr_flip hy (m u1), localPairing_congr e, localPairing_add_left₂ (smul_mem' _ u1) (smul_mem' _ hη) (m u1), localPairing_smul_left u1 (m u1),
    localPairing_smul_left hη (m u1), pr_flip u1 (m hη), h0 u u1 u2, pr, pair_eq_zero_of_unram isDual.1 hw u1 (m u1) u2 u2]
  simp

end ArtinAllFields.BaseChange₃.UnitsAndCharacters
