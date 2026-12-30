import Gln.ForMathlib.GroupTheory.HerbrandQuotient.Basic

noncomputable section
namespace HerbrandQuotient
open Function (minimalPeriod)
open MulAction (orbitRel)
open Subgroup (zpowers)
open scoped Classical

variable {X : Type} [Fintype X] {τ : Equiv.Perm X}

theorem prod_range_mul_of_periodic {M : Type} [CommMonoid M] {F : ℕ → M} {p : ℕ} (h : ∀ i, F (i + p) = F i) (d : ℕ) :
    ∏ i ∈ Finset.range (p * d), F i = (∏ i ∈ Finset.range p, F i) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [mul_add_one, add_comm, Finset.prod_range_add, pow_succ', ← ih]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [add_comm p i, h]

theorem exists_iterate_out_eq (x : X) : ∃ i : ℕ, τ^[i] (Quotient.mk _ x : orbitRel.Quotient (zpowers τ) X).out = x := by
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.mk_out (s := orbitRel (zpowers τ) X) x))
  obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.2 (inv_mem g.2)
  refine ⟨i, ?_⟩
  rw [← Equiv.Perm.coe_pow, show τ ^ i = (g : Equiv.Perm X)⁻¹ from hi, ← hg]
  exact Equiv.symm_apply_apply (g : Equiv.Perm X) x

omit [Fintype X] in
theorem mk_iterate_eq_mk (x : X) (i : ℕ) : (Quotient.mk _ (τ^[i] x) : orbitRel.Quotient (zpowers τ) X) = Quotient.mk _ x :=
  Quotient.sound (MulAction.orbitRel_apply.2
    ⟨⟨τ ^ i, Subgroup.npow_mem_zpowers τ i⟩, congrFun (Equiv.Perm.coe_pow τ i) x⟩)

theorem cardH_permutation_eq_card_pi (τ : Equiv.Perm X) (n : ℕ) (hn : 0 < n) (hτ : τ ^ n = 1)
    (σ : (X → Multiplicative ℤ) →* (X → Multiplicative ℤ)) (hσ : ∀ f x, σ f x = f (τ x))
    (d : orbitRel.Quotient (zpowers τ) X → ℕ) (hd : ∀ o, d o = n / minimalPeriod τ o.out) :
    cardH1 σ n = 1 ∧ cardH0 σ n = Nat.card (∀ o, Multiplicative (ZMod (d o))) := by
  have it : ∀ (i : ℕ) f x, (σ^[i] f) x = f (τ^[i] x) := by
    intro i
    induction i with
    | zero => exact fun _ _ => rfl
    | succ i ih =>
      intro f x
      rw [Function.iterate_succ_apply, ih, hσ, ← Function.iterate_succ_apply' τ i x]
  have hτn : ∀ x, τ^[n] x = x := fun x => by rw [← Equiv.Perm.coe_pow, hτ]; rfl
  have hP : HasPeriod σ n := ⟨hn, fun f => funext fun x => by rw [it, hτn]⟩
  have hdvd : ∀ x, minimalPeriod τ x ∣ n := fun x => Function.IsPeriodicPt.minimalPeriod_dvd (hτn x)
  have hd0 : ∀ o, d o ≠ 0 := fun o => by
    rw [hd]
    exact (Nat.div_pos (Nat.le_of_dvd hn (hdvd _)) (Nat.pos_of_dvd_of_pos (hdvd _) hn)).ne'
  have hNv : ∀ f (o : orbitRel.Quotient (zpowers τ) X), normMap σ n f o.out
      = (∏ i ∈ Finset.range (minimalPeriod τ o.out), f (τ^[i] o.out)) ^ d o := by
    intro f o
    rw [normMap_apply, Finset.prod_apply, Finset.prod_congr rfl fun i _ => it i f o.out,
      ← prod_range_mul_of_periodic (fun i => by rw [Function.iterate_add_apply, Function.iterate_minimalPeriod]),
      hd, Nat.mul_div_cancel' (hdvd _)]
  have hfix : ∀ f, f ∈ (diffMap σ).ker → ∀ x i, f (τ^[i] x) = f x := by
    intro f hf x i
    rw [← it i f x, Function.iterate_fixed (mem_ker_diffMap.1 hf) i]
  constructor
  · refine Subgroup.relIndex_eq_one.2 fun f hf => ?_
    let G : orbitRel.Quotient (zpowers τ) X → ℕ → Multiplicative ℤ := fun o k => ∏ i ∈ Finset.range k, f (τ^[i] o.out)
    have hGp : ∀ o k, G o (k + minimalPeriod τ o.out) = G o k := by
      intro o k
      have h1 : G o (minimalPeriod τ o.out) = 1 := by
        have := hNv f o
        rw [MonoidHom.mem_ker.1 hf, Pi.one_apply, eq_comm] at this
        exact (pow_eq_one_iff_left (hd0 o)).1 this
      simp only [G] at h1 ⊢
      rw [add_comm, Finset.prod_range_add, h1, one_mul]
      exact Finset.prod_congr rfl fun i _ => by
        rw [add_comm, Function.iterate_add_apply, Function.iterate_minimalPeriod]
    have hGm : ∀ o k, G o k = G o (k % minimalPeriod τ o.out) := fun o k =>
      ((Function.Periodic.map_mod_nat (f := G o) (hGp o)) k).symm
    let k : X → ℕ := fun x => (exists_iterate_out_eq (τ := τ) x).choose
    have hk : ∀ x, τ^[k x] (Quotient.mk _ x : orbitRel.Quotient (zpowers τ) X).out = x := fun x => (exists_iterate_out_eq (τ := τ) x).choose_spec
    have key : ∀ x j, τ^[j] (Quotient.mk _ x : orbitRel.Quotient (zpowers τ) X).out = x →
        G (Quotient.mk _ x) (k x) = G (Quotient.mk _ x) j := by
      intro x j hj
      rw [hGm _ (k x), hGm _ j]
      congr 1
      have e : τ^[k x] (Quotient.mk _ x : orbitRel.Quotient (zpowers τ) X).out = τ^[j] (Quotient.mk _ x : orbitRel.Quotient (zpowers τ) X).out := (hk x).trans hj.symm
      rw [← Function.iterate_mod_minimalPeriod_eq (n := k x), ← Function.iterate_mod_minimalPeriod_eq (n := j)] at e
      have hp := Nat.pos_of_dvd_of_pos (hdvd (Quotient.mk _ x : orbitRel.Quotient (zpowers τ) X).out) hn
      exact Function.iterate_injOn_Iio_minimalPeriod (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) e
    refine ⟨fun x => G (Quotient.mk _ x) (k x), funext fun x => ?_⟩
    rw [diffMap_apply, Pi.div_apply, hσ, div_eq_iff_eq_mul]
    have e : (Quotient.mk _ (τ x) : orbitRel.Quotient (zpowers τ) X) = Quotient.mk _ x := mk_iterate_eq_mk x 1
    rw [key (τ x) (k x + 1) (by rw [e, Function.iterate_succ_apply', hk]), e]
    simp only [G]
    rw [Finset.prod_range_succ, hk, mul_comm]
  · let ψ : (X → Multiplicative ℤ) →* (∀ o, Multiplicative (ZMod (d o))) :=
      MonoidHom.mk' (fun f o => Multiplicative.ofAdd ((Multiplicative.toAdd (f o.out) : ℤ) : ZMod (d o)))
        (fun f g => by ext o; simp)
    have hψ : ∀ f o, ψ f o = Multiplicative.ofAdd ((Multiplicative.toAdd (f o.out) : ℤ) : ZMod (d o)) :=
      fun _ _ => rfl
    have hsurj : (diffMap σ).ker.map ψ = ⊤ := by
      rw [eq_top_iff]
      intro t _
      refine ⟨fun x => Multiplicative.ofAdd ((Multiplicative.toAdd (t (Quotient.mk _ x))).cast : ℤ),
        mem_ker_diffMap.2 (funext fun x => ?_), funext fun o => ?_⟩
      · rw [hσ]
        exact congrArg (fun o : orbitRel.Quotient (zpowers τ) X => Multiplicative.ofAdd ((Multiplicative.toAdd (t o)).cast : ℤ)) (mk_iterate_eq_mk x 1)
      · rw [hψ]
        have gen : ∀ o' : orbitRel.Quotient (zpowers τ) X, o' = o → Multiplicative.ofAdd (((Multiplicative.toAdd (t o')).cast : ℤ) : ZMod (d o)) = t o := by
          rintro _ rfl
          simp
        exact gen _ o.out_eq
    have hR : (normMap σ n).range = ψ.ker ⊓ (diffMap σ).ker := by
      refine le_antisymm (le_inf ?_ (range_normMap_le_ker_diffMap hP)) ?_
      · rintro _ ⟨f, rfl⟩
        refine MonoidHom.mem_ker.2 (funext fun o => ?_)
        rw [hψ, hNv, toAdd_pow]
        simp
      · rintro f ⟨hf1, hf2⟩
        have hc : ∀ o : orbitRel.Quotient (zpowers τ) X, ∃ c : ℤ, Multiplicative.toAdd (f o.out) = d o * c := by
          intro o
          have := congrFun (MonoidHom.mem_ker.1 hf1) o
          rw [hψ, Pi.one_apply, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
          exact this
        choose c hc using hc
        let g : X → Multiplicative ℤ := fun x =>
          if x = (Quotient.mk _ x : orbitRel.Quotient (zpowers τ) X).out then Multiplicative.ofAdd (c (Quotient.mk _ x)) else 1
        refine ⟨g, funext fun x => ?_⟩
        obtain ⟨j, hj⟩ := exists_iterate_out_eq (τ := τ) x
        rw [← hj, hfix f hf2, hfix _ (range_normMap_le_ker_diffMap hP ⟨g, rfl⟩)]
        generalize (Quotient.mk _ x : orbitRel.Quotient (zpowers τ) X) = o
        rw [hNv, Finset.prod_eq_single 0]
        · apply Multiplicative.toAdd.injective
          rw [toAdd_pow, hc]
          simp [g, Quotient.out_eq]
        · intro i hi hi0
          refine if_neg fun e => ?_
          rw [mk_iterate_eq_mk, Quotient.out_eq] at e
          exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hi0 (Finset.mem_range.1 hi) e
        · intro h
          exact absurd (Finset.mem_range.2 (Nat.pos_of_dvd_of_pos (hdvd _) hn)) h
    rw [cardH0, hR, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker, hsurj]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv

theorem cardH_permutation (τ : Equiv.Perm X) (n : ℕ) (hn : 0 < n) (hτ : τ ^ n = 1)
    (σ : (X → Multiplicative ℤ) →* (X → Multiplicative ℤ)) (hσ : ∀ f x, σ f x = f (τ x))
    [Fintype (orbitRel.Quotient (zpowers τ) X)] :
    cardH1 σ n = 1 ∧ cardH0 σ n = ∏ o : orbitRel.Quotient (zpowers τ) X, n / minimalPeriod τ o.out := by
  obtain ⟨e1, e2⟩ := cardH_permutation_eq_card_pi τ n hn hτ σ hσ (fun o => n / minimalPeriod τ o.out) fun _ => rfl
  refine ⟨e1, e2.trans ?_⟩
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl fun o _ => (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)

end HerbrandQuotient
