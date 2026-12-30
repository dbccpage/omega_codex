import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.Defs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LargeLevelJetDerivation
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T V : F.Lev} {W : Type} [CommRing W] [IsCoef p W]

abbrev D (T : F.Lev) (f : F.G → ℤ_[p]) (x : Iwasawa W T.LevelClassGroup) : Iwasawa W T.LevelClassGroup := T.int ((Pt.univ W T.LevelClassGroup).taylor x) f

abbrev dinv (F : Fld E) : F.G → ℤ_[p] := fun g => -F.dε g⁻¹

theorem dEps_eq_dinv_add (a : F.G) : F.dε a = dinv F a + (F.q : ℤ_[p]) * (F.dε a * dinv F a) := by
  have h := F.dε_mul a a⁻¹
  have h1 := F.dε_mul 1 1
  simp only [mul_one, map_one, Units.val_one, one_mul, left_eq_add] at h1
  rw [mul_inv_cancel, h1, F.ε_eq] at h
  simp only [dinv]
  linear_combination -h

theorem dε_comb (a b : F.G) : F.dε (a * b) = F.dε a + F.dε b + (F.q : ℤ_[p]) * (F.dε a * F.dε b) := by
  rw [F.dε_mul, F.ε_eq]; ring

theorem dinv_mul (a b : F.G) : dinv F (a * b) = dinv F a + dinv F b + (-(F.q : ℤ_[p])) * (dinv F a * dinv F b) := by
  simp only [dinv, mul_inv_rev, F.dε_mul, F.ε_eq]; ring

theorem level_isFn_dinv : T.IsFn (dinv F) :=
  Lev.isFn_of_invariant (F.continuous_dε.comp continuous_inv).neg fun g k hk => by
    obtain ⟨c, hc⟩ := Lev.isFn_dε (S := T)
    have e : T.toCl (g * k)⁻¹ = T.toCl g⁻¹ := by
      have : T.toCl k = 1 := (QuotientGroup.eq_one_iff k).2 hk
      rw [map_inv, map_inv, map_mul, this, mul_one]
    simp only [dinv, hc, Function.comp_apply, e]

theorem comb_one {f : F.G → ℤ_[p]} {c : ℤ_[p]} (hc : c = F.q ∨ c = -(F.q : ℤ_[p]))
    (h : ∀ a b, f (a * b) = f a + f b + c * (f a * f b)) : f 1 = 0 := by
  have e := h 1 1
  rw [mul_one] at e
  have : f 1 * (1 + c * f 1) = 0 := by linear_combination -e
  refine (mul_eq_zero.1 this).resolve_right fun k => ?_
  obtain ⟨n, hn, hq⟩ := F.q_spec
  have hd : (p : ℤ_[p]) ∣ c * f 1 := by
    refine dvd_mul_of_dvd_left ?_ _
    have hpq : (p : ℤ_[p]) ∣ F.q := by rw [hq, Nat.cast_pow]; exact dvd_pow_self _ hn.ne'
    rcases hc with rfl | rfl
    · exact hpq
    · exact dvd_neg.2 hpq
  have : (p : ℤ_[p]) ∣ 1 := by
    rw [eq_neg_of_add_eq_zero_left k]; exact dvd_neg.2 hd
  exact PadicInt.prime_p.not_unit (isUnit_of_dvd_one this)

theorem p_dvd_q (R : Type) [CommRing R] (F : Fld E) : (p : R) ∣ (F.q : R) := by
  obtain ⟨n, hn, hq⟩ := F.q_spec
  rw [hq, Nat.cast_pow]; exact dvd_pow_self _ hn.ne'

variable {f f' : F.G → ℤ_[p]} (x y : Iwasawa W T.LevelClassGroup)

theorem D_add (hf : T.IsFn f) : D T f (x + y) = D T f x + D T f y := by
  simp only [D, map_add]; exact moment_add_left _ _ hf.continuous

theorem D_zero (hf : T.IsFn f) : D T f (0 : Iwasawa W T.LevelClassGroup) = 0 := by
  simp only [D, map_zero]; exact moment_zero_left hf.continuous

theorem D_sub (hf : T.IsFn f) : D T f (x - y) = D T f x - D T f y := by
  have := D_add (x - y) y hf
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem D_comb (hf : T.IsFn f) (c : ℤ_[p]) (h : ∀ a b, f (a * b) = f a + f b + c * (f a * f b)) :
    D T f (x * y) = D T f x * y + x * D T f y + padicIntHom p _ c * (D T f x * D T f y) := by
  simp only [D, map_mul]
  rw [hf.int_mul _ _ ![f, 1, c • f] ![1, f, f] (by simp [Fin.forall_fin_succ, hf, Lev.isFn_one, hf.smul c])
    fun a b => by simp [Fin.sum_univ_succ, h]; ring]
  simp [Fin.sum_univ_succ, Lev.int_one, hf.int_smul, Pt.aug_taylor, Pt.univ]
  ring

theorem D_of (hf : T.IsFn f) (g : F.G) : D T f (of W (T.toCl g)) = of W (T.toCl g) * padicIntHom p _ (f g) := by
  obtain ⟨c, rfl⟩ := hf
  rw [D, Lev.int_comp, Pt.taylor_of, ← Algebra.smul_def, moment_smul_left _ c.continuous, measureIntegral_of c.continuous]
  simp [Pt.chr, Pt.univ, Function.comp_apply]

theorem D_algebraMap (hf : T.IsFn f) (h1 : f 1 = 0) (a : W) : D T f (algebraMap W (Iwasawa W T.LevelClassGroup) a) = 0 := by
  obtain ⟨c, rfl⟩ := hf
  rw [D, Lev.int_comp, Pt.taylor_algebraMap]
  rw [show algebraMap (Iwasawa W T.LevelClassGroup) (Iwasawa (Iwasawa W T.LevelClassGroup) T.LevelClassGroup) ((Pt.univ W T.LevelClassGroup) (algebraMap W (Iwasawa W T.LevelClassGroup) a))
    = (Pt.univ W T.LevelClassGroup) (algebraMap W (Iwasawa W T.LevelClassGroup) a) • of (Iwasawa W T.LevelClassGroup) (1 : T.LevelClassGroup) by rw [map_one, Algebra.smul_def, mul_one]]
  rw [moment_smul_left _ c.continuous, measureIntegral_of c.continuous]
  have : c (1 : T.LevelClassGroup) = 0 := by simpa using h1
  rw [this, map_zero, mul_zero]

theorem D_natCast (hf : T.IsFn f) (h1 : f 1 = 0) (n : ℕ) : D T f (n : Iwasawa W T.LevelClassGroup) = 0 := by
  rw [← map_natCast (algebraMap W (Iwasawa W T.LevelClassGroup)), D_algebraMap hf h1]

def twist (T : F.Lev) (hf : T.IsFn f) (c : ℤ_[p]) (h : ∀ a b, f (a * b) = f a + f b + c * (f a * f b)) (h1 : f 1 = 0) :
    Iwasawa W T.LevelClassGroup →+* Iwasawa W T.LevelClassGroup where
  toFun x := x + padicIntHom p _ c * D T f x
  map_one' := by
    have e : D T f (1 : Iwasawa W T.LevelClassGroup) = 0 := by simpa using D_natCast (W := W) hf h1 1
    simp [e]
  map_mul' x y := by simp only [D_comb x y hf c h]; ring
  map_zero' := by simp [D_zero hf]
  map_add' x y := by simp only [D_add x y hf]; ring

theorem twist_apply (hf : T.IsFn f) (c : ℤ_[p]) (h : ∀ a b, f (a * b) = f a + f b + c * (f a * f b)) (h1 : f 1 = 0) :
    twist T hf c h h1 x = x + padicIntHom p _ c * D T f x := rfl

theorem q_ne_zero : ((F.q : ℕ) : Iwasawa W T.LevelClassGroup) ∈ nonZeroDivisors (Iwasawa W T.LevelClassGroup) := by
  rw [← map_natCast (algebraMap W (Iwasawa W T.LevelClassGroup))]
  refine algebraMap_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ?_)
  exact Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne p))

theorem exists_untwist : ∃ τ : Iwasawa W T.LevelClassGroup →+* Iwasawa W T.LevelClassGroup,
    (∀ x, τ x = x - (F.q : Iwasawa W T.LevelClassGroup) * diffInv T x) ∧ (∀ x, τ (diff T x) = diffInv T x) ∧
    (∀ x, τ (x + (F.q : Iwasawa W T.LevelClassGroup) * diff T x) = x) := by
  have e1 : F.dε 1 = 0 := comb_one (.inl rfl) dε_comb
  have e2 : dinv F 1 = 0 := comb_one (.inr rfl) dinv_mul
  let σ := twist (W := W) T Lev.isFn_dε _ dε_comb e1
  let τ := twist (W := W) T level_isFn_dinv _ dinv_mul e2
  have hσ : ∀ x, σ x = x + (F.q : Iwasawa W T.LevelClassGroup) * diff T x := fun x => by
    simp [σ, twist_apply, diff]
  have hτ : ∀ x, τ x = x - (F.q : Iwasawa W T.LevelClassGroup) * diffInv T x := fun x => by
    simp [τ, twist_apply, diffInv, sub_eq_add_neg]
  have : IsHausdorff (Ideal.span {(p : Iwasawa W T.LevelClassGroup)}) (Iwasawa W T.LevelClassGroup) :=
    (PComplete.out (p := p) (A := Iwasawa W T.LevelClassGroup)).toIsHausdorff
  have id' : (τ.comp σ : Pt W T.LevelClassGroup (Iwasawa W T.LevelClassGroup)) = RingHom.id _ := by
    refine Pt.ext_of_sub_mem (Ideal.span {(p : Iwasawa W T.LevelClassGroup)}) (Ideal.mem_span_singleton_self _) (fun μ => ?_) ?_
    · rw [Ideal.mem_span_singleton, RingHom.comp_apply, RingHom.id_apply, hτ, hσ]
      convert dvd_sub (dvd_mul_of_dvd_left (p_dvd_q _ F) (diff T μ))
        (dvd_mul_of_dvd_left (p_dvd_q _ F) (diffInv T (μ + (F.q : Iwasawa W T.LevelClassGroup) * diff T μ))) using 1
      ring
    · refine MonoidHom.ext fun a => Units.ext ?_
      obtain ⟨g, rfl⟩ := toCl_surjective F.G T.set a
      have hg : F.dε g = dinv F g + (F.q : ℤ_[p]) * (F.dε g * dinv F g) := dEps_eq_dinv_add g
      show τ (σ (of W (T.toCl g))) = of W (T.toCl g)
      rw [hσ, diff, ← D, D_of Lev.isFn_dε, map_add, map_mul, map_mul, map_natCast,
        show τ (padicIntHom p _ (F.dε g)) = padicIntHom p _ (F.dε g) from RingHom.congr_fun (padicIntHom_unique (τ.comp (padicIntHom p _))) _, hτ, diffInv, ← D, D_of level_isFn_dinv]
      generalize of W (T.toCl g) = u
      have := congrArg (padicIntHom p (Iwasawa W T.LevelClassGroup)) hg
      simp only [map_add, map_mul, map_natCast] at this
      linear_combination u * (F.q : Iwasawa W T.LevelClassGroup) * this
  have key : ∀ x, τ (x + (F.q : Iwasawa W T.LevelClassGroup) * diff T x) = x := fun x => by
    rw [← hσ]; exact RingHom.congr_fun id' x
  refine ⟨τ, hτ, fun x => ?_, key⟩
  have := key x
  rw [map_add, map_mul, map_natCast, hτ x] at this
  refine (mul_cancel_left_mem_nonZeroDivisors (q_ne_zero (T := T) (W := W))).1 ?_
  linear_combination this

theorem diff_sub_diffInv : diff T x - diffInv T x = (F.q : Iwasawa W T.LevelClassGroup) * D T (F.dε * dinv F) x := by
  have e : F.dε = dinv F + (F.q : ℤ_[p]) • (F.dε * dinv F) := funext dEps_eq_dinv_add
  have hm : T.IsFn (F.dε * dinv F) := Lev.isFn_dε.mul level_isFn_dinv
  have := congrArg (fun f => T.int ((Pt.univ W T.LevelClassGroup).taylor x) f) e
  simp only [level_isFn_dinv.int_add _ (hm.smul _), hm.int_smul, map_natCast] at this
  rw [diff, this, diffInv]; simp only [D, add_sub_cancel_left]

theorem p_dvd_D_second : (p : Iwasawa W T.LevelClassGroup) ∣ D T (F.dε * dinv F) x - D T (F.dε * F.dε) x :=
  (Lev.isFn_dε.mul level_isFn_dinv).p_dvd_int_sub _ (Lev.isFn_dε.mul Lev.isFn_dε) fun g => by
    have h : PadicInt.toZMod ((F.q : ℤ_[p])) = 0 := by
      obtain ⟨n, hn, hq⟩ := F.q_spec
      rw [map_natCast, hq, Nat.cast_pow, ZMod.natCast_self, zero_pow hn.ne']
    have e := congrArg PadicInt.toZMod (dEps_eq_dinv_add g)
    simp only [map_add, map_mul, h, zero_mul, add_zero] at e
    simp [e]

theorem p_dvd_D_sq : (p : Iwasawa W T.LevelClassGroup) ∣ D T (F.dε * F.dε) (x * y) -
    (D T (F.dε * F.dε) x * y + 2 * (D T F.dε x * D T F.dε y) + x * D T (F.dε * F.dε) y) := by
  have h2 : T.IsFn (F.dε * F.dε) := Lev.isFn_dε.mul Lev.isFn_dε
  have h := h2.dvd_int_mul ((Pt.univ W T.LevelClassGroup).taylor x) ((Pt.univ W T.LevelClassGroup).taylor y)
    ![F.dε * F.dε, (2 : ℤ_[p]) • F.dε, 1] ![1, F.dε, F.dε * F.dε] p
    (by simp [Fin.forall_fin_succ, h2, Lev.isFn_dε, Lev.isFn_one, Lev.isFn_dε.smul]) fun a b => by
      simp only [Fin.sum_univ_succ, Pi.mul_apply, F.dε_mul, F.ε_eq]
      simp
      refine dvd_trans (p_dvd_q _ F) ⟨(2 * F.dε a * F.dε b * (F.dε a + F.dε b) + F.q * (F.dε a * F.dε b) ^ 2), ?_⟩
      ring
  simp [Fin.sum_univ_succ, Lev.int_one, Lev.isFn_dε.int_smul, Pt.aug_taylor, Pt.univ] at h
  simp only [D, map_mul, Pt.univ, map_ofNat] at *
  convert h using 2
  ring

theorem coef_zetaMul (hf : T.IsFn f) : coef T W (T.zetaMul f) = D T f (coef T W T.zeta) := by
  rw [Lev.zetaMul, Lev.map_int _ hf, D, Pt.taylor_mapCoeff]
  refine congrArg (T.int · f) ?_
  rw [Pt.taylor_apply (x := (Pt.univ W T.LevelClassGroup).comp (mapCoeff T.LevelClassGroup (padicIntHom p W)))]
  rfl

theorem dε_of_tors {g : F.G} (hg : IsOfFinOrder (T.toCl g)) : F.dε g = 0 := by
  obtain ⟨c, hc, -, -, hz, -⟩ := F.exists_cyc
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hg
  have hpow : ∀ k : ℕ, c (g ^ k) = k * c g := fun k => by
    induction k with
    | zero =>
      have := (hc T).1 1 1
      rw [mul_one, left_eq_add] at this
      simpa using this
    | succ k ih => rw [pow_succ, (hc T).1, ih]; push_cast; ring
  have : c (g ^ n) = 0 := (hc T).2 _ ((QuotientGroup.eq_one_iff (g ^ n)).1 ((map_pow T.toCl g n).trans e))
  rw [hpow, mul_eq_zero, Nat.cast_eq_zero] at this
  have h := F.ε_eq g
  rw [(hz g).1 (this.resolve_left hn.ne'), Units.val_one, left_eq_add] at h
  exact (mul_eq_zero.1 h).resolve_left F.cast_q_ne_zero

theorem natCast_mem_fib : (p : Iwasawa W T.LevelClassGroup) ∈ fib T W := by
  rw [← map_natCast (algebraMap W (Iwasawa W T.LevelClassGroup))]
  exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (PComplete.mem_maximalIdeal p W))

theorem q_mem_fib : (F.q : Iwasawa W T.LevelClassGroup) ∈ fib T W :=
  Ideal.mem_of_dvd _ (p_dvd_q _ F) natCast_mem_fib

theorem tors_gen {a : T.LevelClassGroup} (ha : a ∈ CommGroup.torsion T.LevelClassGroup) : of W a - 1 ∈ tors W T.LevelClassGroup :=
  augIdeal_le.1 le_rfl a ha

theorem D_tors_gen (hf : T.IsFn f) (h1 : f 1 = 0) (h0 : ∀ g, IsOfFinOrder (T.toCl g) → f g = 0) {a : T.LevelClassGroup}
    (ha : a ∈ CommGroup.torsion T.LevelClassGroup) : D T f (of W a - 1) = 0 := by
  obtain ⟨g, rfl⟩ := toCl_surjective F.G T.set a
  rw [D_sub _ _ hf, D_of hf, h0 g ha, map_zero, mul_zero, zero_sub, neg_eq_zero]
  simpa using D_natCast (W := W) hf h1 1

theorem untwist_tors {τ : Iwasawa W T.LevelClassGroup →+* Iwasawa W T.LevelClassGroup} (hτ : ∀ x, τ x = x - (F.q : Iwasawa W T.LevelClassGroup) * diffInv T x) :
    tors W T.LevelClassGroup ≤ (tors W T.LevelClassGroup).comap τ :=
  augIdeal_le.2 fun a ha => by
    rw [Ideal.mem_comap, hτ, diffInv, ← D, D_tors_gen level_isFn_dinv (comb_one (.inr rfl) dinv_mul) (fun g hg => ?_) ha,
      mul_zero, sub_zero]
    · exact tors_gen ha
    · simp only [dinv, neg_eq_zero]
      exact dε_of_tors (T := T) (by rw [map_inv]; exact hg.inv)

theorem D_fib {φ : Iwasawa W T.LevelClassGroup} (h : φ ∈ fib T W) : D T F.dε φ ∈ fib T W ∧ D T (F.dε * F.dε) φ ∈ fib T W := by
  have h1 : F.dε 1 = 0 := comb_one (.inl rfl) dε_comb
  have h2 : T.IsFn (F.dε * F.dε) := Lev.isFn_dε.mul Lev.isFn_dε
  let K : Ideal (Iwasawa W T.LevelClassGroup) :=
    { carrier := {φ | φ ∈ fib T W ∧ D T F.dε φ ∈ fib T W ∧ D T (F.dε * F.dε) φ ∈ fib T W}
      zero_mem' := ⟨zero_mem _, by simp [D_zero Lev.isFn_dε], by simp [D_zero h2]⟩
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by rw [D_add a b Lev.isFn_dε]; exact add_mem ha.2.1 hb.2.1,
        by rw [D_add a b h2]; exact add_mem ha.2.2 hb.2.2⟩
      smul_mem' := fun a b hb => ⟨Ideal.mul_mem_left _ a hb.1, by
        rw [smul_eq_mul, D_comb a b Lev.isFn_dε _ dε_comb]
        exact add_mem (add_mem (Ideal.mul_mem_left _ _ hb.1) (Ideal.mul_mem_left _ _ hb.2.1))
          (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hb.2.1)), by
        rw [smul_eq_mul]
        have := Ideal.mem_of_dvd _ (p_dvd_D_sq a b) natCast_mem_fib
        refine (Submodule.sub_mem_iff_left _ ?_).1 this
        exact add_mem (add_mem (Ideal.mul_mem_left _ _ hb.1) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hb.2.1)))
          (Ideal.mul_mem_left _ _ hb.2.2)⟩ }
  refine (show fib T W ≤ K from sup_le ?_ (augIdeal_le.2 fun a ha => ?_)) h |>.2
  · rw [IsCoef.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_le_iff_mem]
    exact ⟨natCast_mem_fib, by rw [D_natCast Lev.isFn_dε h1]; exact zero_mem _,
      by rw [D_natCast h2 (by simp [h1])]; exact zero_mem _⟩
  · exact ⟨Ideal.mem_sup_right (tors_gen ha), by rw [D_tors_gen Lev.isFn_dε h1 (fun _ => dε_of_tors) ha]; exact zero_mem _,
      by rw [D_tors_gen h2 (by simp [h1]) (fun g hg => by simp [dε_of_tors hg]) ha]; exact zero_mem _⟩

theorem push_D (hf : T.IsFn f) (le : T ≤ V) (x : Iwasawa W V.LevelClassGroup) :
    push W (Lev.lower le) (D V f x) = D T f (push W (Lev.lower le) x) := by
  have h := RingHom.congr_fun (Pt.taylor_pull (x := Pt.univ W T.LevelClassGroup) (φ := Lev.lower le)) x
  simp only [Pt.pull_apply, Pt.map_apply] at h
  refine (Lev.map_int _ (hf.mono le) (push W (Lev.lower le)).toRingHom).trans ?_
  rw [D, h, ← Lev.int_lower hf le]
  refine congrArg (fun μ => T.int μ f) (congrArg (push (Iwasawa W T.LevelClassGroup) (Lev.lower le)) ?_)
  rw [Pt.taylor_apply (x := (Pt.univ W T.LevelClassGroup).pull (Lev.lower le))]
  rfl

end ArtinAllFieldsProofs.LargeLevelJetDerivation
