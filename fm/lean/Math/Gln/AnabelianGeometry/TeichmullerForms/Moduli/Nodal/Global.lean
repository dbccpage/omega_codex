import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Local

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal
open Rigidity WithZero Filter Point MulAction

section mean
variable (A G : Type) {M : Type} [CommRing A] [Group G] [Fintype G] [AddCommGroup M] [Module A M]
  [DistribMulAction G M] [SMulCommClass G A M]

def mean : M →ₗ[A] M := Ring.inverse (Fintype.card G : A) • ∑ γ : G, DistribSMul.toLinearMap A M γ

variable {A G}

theorem mean_apply (f : M) : mean A G f = Ring.inverse (Fintype.card G : A) • ∑ γ : G, γ • f := by simp [mean]

@[simp] theorem smul_mean (γ : G) (f : M) : γ • mean A G f = mean A G f := by
  rw [mean_apply, smul_comm, Finset.smul_sum]
  exact congrArg _ (Fintype.sum_equiv (.mulLeft γ) _ _ fun δ => (mul_smul ..).symm)

theorem mean_mem {N : Submodule A M} {f : M} (h : ∀ γ : G, γ • f ∈ N) : mean A G f ∈ N := by
  rw [mean_apply]; exact N.smul_mem _ (sum_mem fun γ _ => h γ)

variable [Algebra ℚ A] {M' : Type} [AddCommGroup M'] [Module A M']

variable (A G) in
theorem isUnit_card : IsUnit (Fintype.card G : A) := by
  simpa using (IsUnit.mk0 (Fintype.card G : ℚ) (by simp)).map (algebraMap ℚ A)

theorem map_mean_eq (l : M →ₗ[A] M') {f : M} {a : M'} (h : ∀ γ : G, l (γ • f) = a) : l (mean A G f) = a := by
  simp [mean_apply, h, ← Nat.cast_smul_eq_nsmul A, smul_smul, Ring.inverse_mul_cancel _ (isUnit_card A G)]

theorem mean_eq_self {f : M} (h : ∀ γ : G, γ • f = f) : mean A G f = f := map_mean_eq .id h

theorem sub_map_mean_mem (l : M →ₗ[A] M') {N : Submodule A M'} {f : M} {a : M'} (h : ∀ γ : G, a - l (γ • f) ∈ N) :
    a - l (mean A G f) ∈ N :=
  (Submodule.Quotient.eq N).1 (map_mean_eq (N.mkQ ∘ₗ l) fun γ => ((Submodule.Quotient.eq N).2 (h γ)).symm).symm

end mean

variable {k E : Type} [Field k] [CommRing E] [Algebra k E]

def Component.part (c : Component k E) (s : Finset (Point k E)) : Finset (Place k c.F) :=
  s.preimage (Point.mk c) fun _ _ _ _ h => by simpa using h

@[simp] theorem Component.mem_part {c : Component k E} {s : Finset (Point k E)} {v : Place k c.F} :
    v ∈ c.part s ↔ ⟨c, v⟩ ∈ s := Finset.mem_preimage

variable [IsFunctionRing k E] {x : E}

theorem sum_part {M : Type} [AddCommMonoid M] (s : Finset (Point k E)) (a : Point k E → M) :
    ∑ c : Component k E, ∑ v ∈ c.part s, a ⟨c, v⟩ = ∑ P ∈ s, a P := by
  rw [Finset.sum_sigma']
  exact Finset.sum_nbij' (fun p => ⟨p.1, p.2⟩) (fun P => ⟨P.1, P.2⟩) (by simp) (by simp) (by simp) (by simp) (by simp)

theorem eventually_of_components {p : Point k E → Prop} (h : ∀ c, ∀ᶠ v in cofinite, p ⟨c, v⟩) :
    ∀ᶠ P in cofinite, p P :=
  (Set.finite_iUnion fun c => (eventually_cofinite.1 (h c)).image (Point.mk c)).subset fun P hP =>
    Set.mem_iUnion.2 ⟨P.1, P.2, hP, rfl⟩

theorem exists_finset_of_eventually {α : Type} {p : α → Prop} (h : ∀ᶠ a in cofinite, p a) :
    ∃ s : Finset α, ∀ a ∉ s, p a := ⟨(eventually_cofinite.1 h).toFinset, by simp⟩

variable (k) in
theorem eventually_mem_stalk (f : E) : ∀ᶠ P : Point k E in cofinite, f ∈ P.stalk 0 :=
  eventually_of_components fun c => (eventually_cofinite.2 (Place.finite_ord_ne_zero k (c.restrict f))).mono
    fun v hv => mem_stalk_zero.2 (v.ord_nonneg_iff.1 hv.ge)

theorem IsNonconstant.exists_pole (hx : IsNonconstant k x) (c : Component k E) :
    ∃ v, x ∉ Point.stalk ⟨c, v⟩ 0 := (Place.exists_notMem (hx c)).imp fun _ => mt mem_stalk_zero.1

theorem exists_approximation (s : Finset (Point k E)) (a : Point k E → E) (m : Point k E → ℤ) :
    ∃ f : E, ∀ P ∈ s, P.valuation (f - a P) = exp (m P) := by
  choose b hb using fun c : Component k E =>
    Place.exists_approximation (c.part s) (fun v => c.restrict (a ⟨c, v⟩)) fun v => m ⟨c, v⟩
  obtain ⟨f, hf⟩ := exists_restrict_eq b
  exact ⟨f, fun P hP => by simpa [valuation_apply, hf] using hb P.1 P.2 (by simpa)⟩

theorem exists_unit_restrict (k : Type) [Field k] [Algebra k E] [IsFunctionRing k E] (f : E) :
    ∃ u : Eˣ, ∀ c : Component k E, c.restrict f ≠ 0 → c.restrict u = c.restrict f := by
  classical
  obtain ⟨u, hu⟩ := exists_restrict_eq fun c : Component k E => if c.restrict f = 0 then 1 else c.restrict f
  lift u to Eˣ using (Component.isUnit_iff k).2 fun c => by rw [hu]; split_ifs <;> simp [*]
  exact ⟨u, fun c hc => by simp [hu, hc]⟩

variable (k) in
theorem exists_inverse (f : E) : ∃ u : E, ∀ (P : Point k E) l, P.valuation f = exp l →
    P.valuation u = exp (-l) ∧ ∀ h m, h - h * u * f ∈ P.stalk m := by
  obtain ⟨u, hu⟩ := exists_restrict_eq fun c : Component k E => (c.restrict f)⁻¹
  refine ⟨u, fun P l hP => ⟨by rw [valuation_apply, hu, map_inv₀, ← valuation_apply, hP, exp_neg], fun h m => ?_⟩⟩
  have : P.component.restrict f ≠ 0 := P.place.valuation.ne_zero_iff.1 (hP.trans_ne exp_ne_zero)
  exact mem_of_restrict_eq_zero (by simp [hu, this])

variable [IsAlgClosed k]

open Polynomial in
theorem exists_aeval_mem (x : E) (s : Finset (Point k E)) (m : Point k E → ℤ) :
    ∃ p : k[X], p.Monic ∧ (∀ P ∈ s, x ∈ P.stalk 0 → aeval x p ∈ P.stalk (m P)) ∧
      ∀ a, p.IsRoot a → ∃ P ∈ s, P.eval x = a := by
  classical
  refine ⟨∏ P ∈ s, (X - C (P.eval x)) ^ (m P).natAbs, monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _,
    fun P hP hx => ?_, fun a ha => ?_⟩
  · rw [← Finset.mul_prod_erase _ _ hP, map_mul, map_pow, map_sub, aeval_X, aeval_C]
    exact Point.mul_mem (Point.pow_mem (sub_eval_mem hx) _) (aeval_mem hx _)
  · obtain ⟨P, hP, h⟩ := (isRoot_prod ..).1 ha
    exact ⟨P, hP, by simp [sub_eq_zero] at h; exact h.1.symm⟩

open Polynomial in
theorem exists_aeval_mul_mem (x f : E) {m : Point k E → ℤ} (hm : ∀ᶠ P in cofinite, 0 ≤ m P) :
    ∃ p : k[X], p.Monic ∧ ∀ P : Point k E, x ∈ P.stalk 0 → aeval x p * f ∈ P.stalk (m P) := by
  obtain ⟨s, hs⟩ := exists_finset_of_eventually (hm.and (eventually_mem_stalk k f))
  choose l hl using fun P : Point k E => P.exists_mem_stalk f
  obtain ⟨p, h₁, h₂, -⟩ := exists_aeval_mem x s fun P => m P - l P
  refine ⟨p, h₁, fun P hx => ?_⟩
  by_cases hP : P ∈ s
  · exact Point.mul_mem (h₂ P hP hx) (hl P)
  · exact Point.mul_mem (aeval_mem hx p) (hs P hP).2 (hs P hP).1

variable (k) in
theorem eventually_residue (x f : E) : ∀ᶠ P : Point k E in cofinite, P.residue x f = 0 :=
  eventually_of_components fun c => eventually_cofinite.2 (finite_residue_ne_zero k (c.restrict x) (c.restrict f))

theorem sum_residue_eq_zero {s : Finset (Point k E)} {f : E} (h : ∀ P ∉ s, P.residue x f = 0) :
    ∑ P ∈ s, P.residue x f = 0 := by
  rw [← sum_part]
  exact Finset.sum_eq_zero fun c _ => sum_residue (x := c.restrict x) (f := c.restrict f) fun v hv =>
    h ⟨c, v⟩ (by simpa using hv)

theorem eq_zero_of_degree_neg (D : ∀ c : Component k E, Divisor k c.F) (hD : ∀ c, (D c).degree < 0) {f : E}
    (hf : ∀ P : Point k E, f ∈ P.stalk (D _ P.place)) : f = 0 :=
  IsFunctionRing.eq_zero f fun c => (sections_eq_bot (hD c)).le fun v => hf ⟨c, v⟩

theorem restrict_eq_eval {f : E} (P : Point k E) (hf : ∀ v, f ∈ Point.stalk ⟨P.component, v⟩ 0) :
    P.component.restrict f = algebraMap k _ (P.eval f) := by
  have : P.component.restrict f ∈ sections (0 : Divisor k P.component.F) := hf
  obtain ⟨a, ha⟩ := Submodule.mem_one.1 (sections_zero.le this)
  rw [eval_eq_of_sub_mem (a := a) (mem_of_restrict_eq_zero (by simp [ha])), ha]

variable [CharZero k]

variable (k) in
theorem eventually_ordDiff (x : E) : ∀ᶠ P : Point k E in cofinite, P.ordDiff x = 0 :=
  eventually_of_components fun c => (canonicalDivisor k (c.restrict x)).hasFiniteSupport

theorem exists_of_degree_lt (D : ∀ c : Component k E, Divisor k c.F)
    (hD : ∀ c, 2 * (genus k c.F : ℤ) - 2 < (D c).degree) (s : Finset (Point k E)) (a : Point k E → E) :
    ∃ f : E, (∀ P ∈ s, f - a P ∈ P.stalk (D _ P.place)) ∧ ∀ P ∉ s, f ∈ P.stalk (D _ P.place) := by
  classical
  have (c : Component k E) : Finsupp.indicator (c.part s) (fun v _ => c.restrict (a ⟨c, v⟩)) ∈ solvable (D c) := by
    rw [solvable_eq_top]
    · trivial
    · rw [arithmeticGenus_eq, Divisor.defect, finrank_sections_of_lt (hD c)]; omega
  choose b hb using this
  obtain ⟨f, hf⟩ := exists_restrict_eq b
  refine ⟨f, fun P hP => ?_, fun P hP => ?_⟩ <;> simpa [Point.stalk, hf, hP] using hb P.1 P.2

theorem IsNonconstant.exists_approximation (hx : IsNonconstant k x) (s : Finset (Point k E)) (a : Point k E → E)
    (m : Point k E → ℤ) : ∃ f : E, (∀ P ∈ s, x ∈ P.stalk 0 → f - a P ∈ P.stalk (m P)) ∧
      ∀ P ∉ s, x ∈ P.stalk 0 → f ∈ P.stalk 0 := by
  classical
  choose v hv using hx.exists_pole
  let D (c : Component k E) : Divisor k c.F := .indicator (c.part s) fun v _ => m ⟨c, v⟩
  obtain ⟨f, h₁, h₂⟩ := exists_of_degree_lt (fun c => D c + .single (v c) (2 * genus k c.F - (D c).degree))
    (fun c => by rw [map_add, Finsupp.degree_single]; omega) s a
  have (P : Point k E) (h : x ∈ P.stalk 0) : v P.1 ≠ P.2 := fun e => hv P.1 (e ▸ h)
  exact ⟨f, fun P hP h => by simpa [D, hP, this P h] using h₁ P hP,
    fun P hP h => by simpa [D, hP, this P h] using h₂ P hP⟩

theorem IsNonconstant.exists_single (hx : IsNonconstant k x) {P : Point k E} (hP : x ∈ P.stalk 0) (a : E) (l : ℤ)
    {m : Point k E → ℤ} (hm : ∀ᶠ Q in cofinite, 0 ≤ m Q) :
    ∃ f : E, f - a ∈ P.stalk l ∧ ∀ Q ≠ P, x ∈ Q.stalk 0 → f ∈ Q.stalk (m Q) := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_of_eventually hm
  obtain ⟨f, h₁, h₂⟩ := hx.exists_approximation (insert P s) (Pi.single P a) (Function.update m P l)
  refine ⟨f, by simpa using h₁ P (by simp) hP, fun Q hQ h => ?_⟩
  by_cases e : Q ∈ s
  · simpa [hQ] using h₁ Q (by simp [e]) h
  · exact mem_of_le (h₂ Q (by simp [hQ, e]) h) (hs Q e)

theorem IsNonconstant.exists_values (hx : IsNonconstant k x) (s : Finset (Point k E)) (a : Point k E → k) :
    ∃ f : E, ∀ P : Point k E, x ∈ P.stalk 0 → f ∈ P.stalk 0 ∧ (P ∈ s → P.eval f = a P) := by
  obtain ⟨f, h₁, h₂⟩ := hx.exists_approximation s (fun P => algebraMap k E (a P)) fun _ => -1
  refine ⟨f, fun P h => ⟨?_, fun hP => eval_eq_of_sub_mem (h₁ P hP h)⟩⟩
  by_cases hP : P ∈ s
  · exact (Submodule.sub_mem_iff_left _ (Point.algebraMap_mem _)).1 (mem_of_le (h₁ P hP h))
  · exact h₂ P hP h

omit [IsAlgClosed k] in
theorem IsNonconstant.derivation_self (hx : IsNonconstant k x) : derivation k x x = 1 :=
  ext_restrict k fun c => by simpa using derivative_self (hx c)

namespace Point
variable (G : Type) [Group G] [MulSemiringAction G E] [SMulCommClass G k E] (P : Point k E) {f : E} {m : ℤ}

omit [IsAlgClosed k] [CharZero k] in
variable {G P} in
theorem smul_mem_of_fixed {γ : G} (hγ : γ • P = P) (hf : f ∈ P.stalk m) : γ • f ∈ P.stalk m := by
  rwa [← hγ, mem_smul_stalk, inv_smul_smul]

def tangentCharacter : stabilizer G P →* k where
  toFun γ := P.coeff 1 (γ.1 • P.power 1)
  map_one' := by simp
  map_mul' γ δ := by
    have := smul_coeff γ.1 (smul_mem_of_fixed δ.2 (P.power_mem 1))
    rwa [show γ.1 • P = P from γ.2, mul_comm, ← mul_smul] at this

variable {G P}

omit [CharZero k] in
theorem coeff_smul_of_fixed (γ : stabilizer G P) (hf : f ∈ P.stalk m) :
    P.coeff m (γ.1 • f) = P.tangentCharacter G γ ^ m * P.coeff m f := by
  let ψ : Multiplicative ℤ →* k := ⟨⟨fun m => P.coeff m.toAdd (γ.1 • P.power m.toAdd), by simp⟩, fun l m => by
    simp only [toAdd_mul, ← power_mul_power, smul_mul']
    exact coeff_mul (smul_mem_of_fixed γ.2 (P.power_mem _)) (smul_mem_of_fixed γ.2 (P.power_mem _))⟩
  have h := map_zpow ψ (.ofAdd 1) m
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at h
  have := smul_coeff γ.1 hf
  rw [show γ.1 • P = P from γ.2] at this
  rw [this, mul_comm]
  exact congrArg (· * _) h

variable [Finite G] (H : ∃ v, ∀ γ : G, γ • (⟨P.component, v⟩ : Point k E) = ⟨P.component, v⟩ → γ = 1)
include H

theorem tangentCharacter_injective : Function.Injective (P.tangentCharacter G) := by
  refine (injective_iff_map_eq_one _).2 fun γ hγ => ?_
  have key (f : E) : P.component.restrict (γ.1 • f - f) = 0 := by
    by_contra h
    have e := valuation_eq_exp h
    have := congrArg (P.coeff (-P.place.ord (P.component.restrict (γ.1 • f - f))))
      (Finset.sum_range_sub (fun i => (γ ^ i).1 • f) (orderOf γ))
    simp only [pow_succ, Subgroup.coe_mul, mul_smul, ← smul_sub, map_sum, coeff_smul_of_fixed _ e.le,
      pow_orderOf_eq_one, pow_zero, sub_self, map_zero, map_pow, hγ, one_pow, one_zpow, one_mul,
      Finset.sum_const, Finset.card_range, smul_eq_zero] at this
    exact this.elim (orderOf_pos γ).ne' (coeff_ne_zero e)
  obtain ⟨v, hv⟩ := H
  refine Subtype.ext (inv_eq_one.1 (hv _ (ext_valuation fun f => ?_)))
  rw [smul_valuation, inv_inv]
  exact congrArg v.valuation (by simpa [sub_eq_zero] using key f)

theorem card_stabilizer_dvd (hG : ∀ γ : G, γ • f = f) (hf : P.valuation f = exp m) :
    (Nat.card (stabilizer G P) : ℤ) ∣ m := by
  have := isCyclic_of_injective_ringHom _ (tangentCharacter_injective H)
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := stabilizer G P)
  rw [← hγ, orderOf_dvd_iff_zpow_eq_one]
  refine tangentCharacter_injective H (mul_right_cancel₀ (coeff_ne_zero hf) ?_)
  rw [map_zpow, ← coeff_smul_of_fixed γ hf.le, hG, map_one, one_mul]

end Point
end MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal
