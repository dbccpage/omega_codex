import Mathlib

namespace PadicSections.G.RatFuncEvalTranscendental₂

open Polynomial

variable {K L : Type} [Field K] [Field L]

theorem trans_of_closed (E : Subfield L) (hE : ∀ x : L, IsIntegral E x → x ∈ E) {x : L}
    (hx : x ∉ E) (P : E[X]) (hP : P.eval₂ E.subtype x = 0) : P = 0 := by
  by_contra hne
  apply hx
  apply hE
  have : IsAlgebraic E x := ⟨P, hne, by rw [aeval_def]; exact hP⟩
  exact this.isIntegral

theorem eval₂_ne_zero (E : Subfield L) (s : K →+* E) {x : L}
    (hx : ∀ P : E[X], P.eval₂ E.subtype x = 0 → P = 0) {p : K[X]} (hp : p ≠ 0) :
    p.eval₂ (E.subtype.comp s) x ≠ 0 := by
  intro h
  have h' : (p.map s).eval₂ E.subtype x = 0 := by rwa [eval₂_map]
  exact hp (Polynomial.map_injective s s.injective (by rw [hx _ h', Polynomial.map_zero]))

theorem lift_hyp (f : K →+* L) (x : L) (hx : ∀ p : K[X], p ≠ 0 → p.eval₂ f x ≠ 0) :
    nonZeroDivisors K[X] ≤ (nonZeroDivisors L).comap (eval₂RingHom f x) := by
  intro p hp
  simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, coe_eval₂RingHom] at hp ⊢
  exact hx p hp

noncomputable def lift (f : K →+* L) (x : L) (hx : ∀ p : K[X], p ≠ 0 → p.eval₂ f x ≠ 0) :
    RatFunc K →+* L := RatFunc.liftRingHom (eval₂RingHom f x) (lift_hyp f x hx)

theorem eval_eq_lift (f : K →+* L) (x : L) (hx : ∀ p : K[X], p ≠ 0 → p.eval₂ f x ≠ 0)
    (h : RatFunc K) : RatFunc.eval f x h = lift f x hx h := by
  rw [lift, RatFunc.liftRingHom_apply]; rfl

theorem lift_alg (f : K →+* L) (x : L) (hx : ∀ p : K[X], p ≠ 0 → p.eval₂ f x ≠ 0)
    (p : K[X]) : lift f x hx (algebraMap K[X] (RatFunc K) p) = p.eval₂ f x := by
  rw [← eval_eq_lift, RatFunc.eval_algebraMap]; rfl

theorem lift_C (f : K →+* L) (x : L) (hx : ∀ p : K[X], p ≠ 0 → p.eval₂ f x ≠ 0)
    (a : K) : lift f x hx (RatFunc.C a) = f a := by
  rw [← eval_eq_lift, RatFunc.eval_C]

theorem lift_X (f : K →+* L) (x : L) (hx : ∀ p : K[X], p ≠ 0 → p.eval₂ f x ≠ 0) :
    lift f x hx RatFunc.X = x := by
  rw [← eval_eq_lift, RatFunc.eval_X]

theorem eval_not_mem (E : Subfield L) (s : K →+* E)
    {x : L} (hx : ∀ P : E[X], P.eval₂ E.subtype x = 0 → P = 0) (h : RatFunc K)
    (hh : ∀ c : K, h ≠ RatFunc.C c) : RatFunc.eval (E.subtype.comp s) x h ∉ E := by
  intro hm
  set t : E := ⟨_, hm⟩ with ht
  have hq : (h.denom).eval₂ (E.subtype.comp s) x ≠ 0 :=
    eval₂_ne_zero E s hx (RatFunc.denom_ne_zero h)
  have h1 : (h.num).eval₂ (E.subtype.comp s) x
      = (t : L) * (h.denom).eval₂ (E.subtype.comp s) x := by
    have : (t : L) = RatFunc.eval (E.subtype.comp s) x h := rfl
    rw [this, RatFunc.eval, div_mul_cancel₀ _ hq]
  have hP : (h.num.map s - Polynomial.C t * h.denom.map s).eval₂ E.subtype x = 0 := by
    rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_map, eval₂_map, h1]
    simp
  have hmap : h.num.map s = Polynomial.C t * h.denom.map s := sub_eq_zero.mp (hx _ hP)
  have hc : s (h.num.coeff h.denom.natDegree) = t := by
    have := congrArg (fun P => P.coeff h.denom.natDegree) hmap
    simp only [coeff_map, coeff_C_mul] at this
    rw [this, (RatFunc.monic_denom h).coeff_natDegree, map_one, mul_one]
  have hpq : h.num = Polynomial.C (h.num.coeff h.denom.natDegree) * h.denom := by
    apply Polynomial.map_injective s s.injective
    rw [hmap, Polynomial.map_mul, map_C, hc]
  have hd : algebraMap K[X] (RatFunc K) h.denom ≠ 0 := by
    intro h0
    exact RatFunc.denom_ne_zero h
      ((injective_iff_map_eq_zero _).mp (IsFractionRing.injective K[X] (RatFunc K)) _ h0)
  generalize h.num.coeff h.denom.natDegree = a at hpq
  apply hh a
  conv_lhs => rw [← RatFunc.num_div_denom h]
  rw [hpq, map_mul, RatFunc.algebraMap_C, mul_div_assoc, div_self hd, mul_one]

theorem sub_hyp (E : Subfield L) (hE : ∀ z : L, IsIntegral E z → z ∈ E) (s : K →+* E) {x : L}
    (hxE : x ∉ E) (h : RatFunc K) (hh : ∀ c : K, h ≠ RatFunc.C c) :
    ∀ p : K[X], p ≠ 0 → p.eval₂ RatFunc.C h ≠ 0 := by
  intro p hp h0
  have hx := trans_of_closed E hE hxE
  have hx' := trans_of_closed E hE (eval_not_mem E s hx h hh)
  have hxn : ∀ q : K[X], q ≠ 0 → q.eval₂ (E.subtype.comp s) x ≠ 0 :=
    fun q hq => eval₂_ne_zero E s hx hq
  have h2 := congrArg (lift _ x hxn) h0
  rw [Polynomial.hom_eval₂, map_zero] at h2
  have hcomp : (lift _ x hxn).comp RatFunc.C = E.subtype.comp s := by
    ext a; simp [lift_C]
  rw [hcomp, ← eval_eq_lift] at h2
  exact eval₂_ne_zero E s hx' hp h2

theorem lift_comp (f : K →+* L) (x : L) (hx : ∀ p : K[X], p ≠ 0 → p.eval₂ f x ≠ 0)
    (h : RatFunc K) (hs : ∀ p : K[X], p ≠ 0 → p.eval₂ RatFunc.C h ≠ 0)
    (hx' : ∀ p : K[X], p ≠ 0 → p.eval₂ f (RatFunc.eval f x h) ≠ 0) :
    (lift f x hx).comp (lift RatFunc.C h hs) = lift f (RatFunc.eval f x h) hx' := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, lift_alg, eval₂_C, lift_C]
  · simp only [RingHom.comp_apply, lift_alg, eval₂_X, eval_eq_lift f x hx]

theorem eval_comp (f : K →+* L) (x : L) (hx : ∀ p : K[X], p ≠ 0 → p.eval₂ f x ≠ 0)
    (h : RatFunc K) (hs : ∀ p : K[X], p ≠ 0 → p.eval₂ RatFunc.C h ≠ 0)
    (hx' : ∀ p : K[X], p ≠ 0 → p.eval₂ f (RatFunc.eval f x h) ≠ 0) (h' : RatFunc K) :
    RatFunc.eval f (RatFunc.eval f x h) h' = RatFunc.eval f x (lift RatFunc.C h hs h') := by
  have e := congrArg (fun φ => φ h') (lift_comp f x hx h hs hx')
  simp only [RingHom.comp_apply] at e
  rw [eval_eq_lift f _ hx', ← e, eval_eq_lift f x hx]

end PadicSections.G.RatFuncEvalTranscendental₂
