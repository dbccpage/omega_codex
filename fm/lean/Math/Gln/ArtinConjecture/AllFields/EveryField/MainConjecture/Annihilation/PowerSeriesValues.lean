import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.RingDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
noncomputable section
namespace ArtinAllFields.EF.MC.Annihilation
open ArtinSoluble ArtinSoluble.CA IsLocalRing PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] {R R' k : Type} [CommRing R] [IsCNL R] [CommRing R'] [IsCNL R'] [Field k] {x : R}

scoped instance instIsCNLPowerSeries_artinConjecture : IsCNL R⟦X⟧ := ({} : IsCNL (MvPowerSeries Unit R))

theorem exists_eval (h : x ∈ maximalIdeal R) :
    ∃ e : R⟦X⟧ →+* R, IsLocalHom e ∧ (∀ r, e (C r) = r) ∧ e X = x ∧ ∀ P, e P = 0 ↔ X - C x ∣ P := by
  have d : (Polynomial.X - Polynomial.C x).IsDistinguishedAt (maximalIdeal R) := ⟨⟨fun {n} hn => by
    obtain rfl : n = 0 := by simpa using hn
    simpa using h⟩, Polynomial.monic_X_sub_C x⟩
  obtain ⟨e, k⟩ : ∃ e : R⟦X⟧ →ₐ[R] R, ∀ P, e P = 0 ↔ X - C x ∣ P := by
    have e := d.algEquivQuotient.symm.trans (Polynomial.quotientSpanXSubCAlgEquiv x)
    exact ⟨e.toAlgHom.comp (Ideal.Quotient.mkₐ R _), fun P => by simp [Ideal.Quotient.eq_zero_iff_dvd]⟩
  have c : ∀ r, e (C r) = r := e.commutes
  exact ⟨e.toRingHom, .of_surjective _ fun r => ⟨_, c r⟩, c, by simpa [c, sub_eq_zero] using (k _).2 dvd_rfl, k⟩

theorem finite_roots [IsDomain R] {P : R⟦X⟧} (ne : P ≠ 0) {x : ℕ → R} (inj : x.Injective) (h : ∀ n, x n ∈ maximalIdeal R) :
    {n | X - C (x n) ∣ P}.Finite := by
  have key : ∀ (s : Finset ℕ) (P : R⟦X⟧), (∀ n ∈ s, X - C (x n) ∣ P) → P ∈ maximalIdeal _ ^ s.card := fun s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      intro P H
      obtain ⟨P, rfl⟩ := H a (by simp)
      rw [Finset.card_cons, pow_succ']
      refine Ideal.mul_mem_mul (fun u => h a (by simpa using u.map constantCoeff)) (ih P fun n hn => ?_)
      obtain ⟨e, -, c, eX, k⟩ := exists_eval (h n)
      simpa [← k, c, eX, sub_eq_zero, inj.eq_iff, ne_of_mem_of_not_mem hn ha] using H n (by simp [hn])
  refine by_contra fun inf => ne ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R⟦X⟧).ne_top).le (Ideal.mem_iInf.2 fun n => ?_))
  obtain ⟨s, hs, rfl⟩ := Set.Infinite.exists_subset_card_eq inf n
  exact key s P hs

theorem det_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι k) {y : k⟦X⟧} (h : constantCoeff y = 1) (ne : y ≠ 1) :
    (1 - y • M.map C).det ≠ 0 := by
  obtain ⟨P, e, nd⟩ := M.charpolyRev.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (fun e => by simpa using congrArg (Polynomial.eval 0) e) 1
  have : (1 - y • M.map C).det = Polynomial.eval₂RingHom C y M.charpolyRev := by
    rw [Matrix.charpolyRev, RingHom.map_det, map_sub, map_one]
    congr 2; ext i j : 1; simpa using mul_comm _ _
  rw [this, e, map_mul, map_pow]
  refine mul_ne_zero (pow_ne_zero _ (by simpa [sub_eq_zero])) fun z => nd (Polynomial.dvd_iff_isRoot.2 ?_)
  simpa [Polynomial.hom_eval₂, h] using congrArg constantCoeff z

theorem pow_inj : Function.Injective fun n : ℕ => (1 + X : k⟦X⟧) ^ n := fun a b h => by
  have : (Polynomial.X + .C (1 : k)) ^ a = (Polynomial.X + .C 1) ^ b := Polynomial.coe_injective k (by simpa [add_comm] using h)
  simpa only [Polynomial.natDegree_pow_X_add_C] using congrArg Polynomial.natDegree this

theorem mem_max {x : R⟦X⟧} (h : constantCoeff x = 0) : x ∈ maximalIdeal _ := fun u => not_isUnit_zero (h ▸ u.map constantCoeff)

scoped instance instIsLocalHomPowerSeriesRingHomC : IsLocalHom (C : R →+* R⟦X⟧) := ⟨fun _ u => by simpa using u.map constantCoeff⟩
scoped instance instIsLocalHomPowerSeriesRingHomConstantCoeff : IsLocalHom (constantCoeff : R⟦X⟧ →+* R) := ⟨fun _ => isUnit_iff_constantCoeff.2⟩

variable [PComplete p R] [PComplete p R']

theorem coeff_onePow (a : Multiplicative ℤ_[p]) (n) : coeff n (onePow R a).1 = padicIntHom p R (Ring.choose a.toAdd n) := by simp [onePow]

theorem const_onePow (a : Multiplicative ℤ_[p]) : constantCoeff (onePow R a).1 = 1 := by simpa using coeff_onePow (R := R) a 0

theorem onePow_nat (n : ℕ) : (onePow R (.ofAdd (n : ℤ_[p]))).1 = (1 + X) ^ n := by simp [onePow]

theorem isCont_coeff (n) : IsCont R fun a : ℤ_[p] => coeff n (onePow R (.ofAdd a)).1 :=
  (IsCont.padic (PComplete.mem_maximalIdeal p R) _ (PadicInt.continuous_choose n)).congr fun _ => (coeff_onePow ..).symm

theorem isCont_onePow : IsCont R⟦X⟧ fun a : ℤ_[p] => (onePow R (.ofAdd a)).1 := isCont_self_iff.2 fun n a => by
  filter_upwards [(Finset.range n).eventually_all.2 fun i _ => isCont_self_iff.1 ((isCont_coeff (R := R) i).localHom C) n a] with b h
  simp only [← map_sub] at h
  generalize (onePow R (.ofAdd b)).1 - _ = P at h ⊢
  refine (Submodule.sub_mem_iff_left _ (Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right (X ^ i) _ (h i hi))).1
    (Ideal.mem_of_dvd _ (X_pow_dvd_iff.2 fun m hm => ?_) (Ideal.pow_mem_pow (mem_max constantCoeff_X) n))
  simp [coeff_X_pow, hm]

theorem onePow_ne_one (f : R →+* k) {a : ℤ_[p]} (ne : a ≠ 0) : (onePow R (.ofAdd a)).1.map f ≠ 1 := fun e => by
  let := f.toAlgebra
  have all : ∀ b, (onePow R (.ofAdd (b * a))).1.map f = 1 := fun b => PowerSeries.ext fun i => by
    refine PadicInt.denseRange_natCast.induction_on b
      ((((isCont_coeff (R := R) i).comp (continuous_mul_const a)).algebraMap k).isClosed_eq (.const _)) fun n => ?_
    rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val, map_pow, e, one_pow]
  have := all (PadicInt.unitCoeff ne)⁻¹.1
  rw [(Units.inv_mul_eq_iff_eq_mul _).2 (PadicInt.unitCoeff_spec ne), ← Nat.cast_pow, onePow_nat] at this
  exact NeZero.ne (p ^ a.valuation) (pow_inj (k := k) (by simpa using this))

variable (p) in
theorem exists_power (x : R) : ∃ π : Multiplicative ℤ_[p] →* Rˣ, (IsCont R fun a => (π (.ofAdd a)).1) ∧
    (x ∈ maximalIdeal R → π (.ofAdd 1) = 1 + x) := by
  by_cases h : x ∈ maximalIdeal R
  swap; · exact ⟨1, .const 1, h.elim⟩
  obtain ⟨e, _, -, eX, -⟩ := exists_eval h
  exact ⟨(Units.map e.toMonoidHom).comp (onePow R), isCont_onePow.localHom e, fun _ => by simpa [eX] using congrArg e (onePow_nat (p := p) 1)⟩

def power (x : R) : Multiplicative ℤ_[p] →* Rˣ := (exists_power p x).choose

theorem isCont_power (x : R) : IsCont R fun a : ℤ_[p] => (power x (.ofAdd a)).1 := (exists_power p x).choose_spec.1
theorem power_one (h : x ∈ maximalIdeal R) : power x (.ofAdd (1 : ℤ_[p])) = 1 + x := (exists_power p x).choose_spec.2 h

theorem power_nat (h : x ∈ maximalIdeal R) (n : ℕ) : power x (.ofAdd (n : ℤ_[p])) = (1 + x) ^ n := by
  rw [← nsmul_one, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val, power_one h]

theorem power_eq (h : x ∈ maximalIdeal R) {π : ℤ_[p] → R} (c : IsCont R π) (e : ∀ n : ℕ, π n = (1 + x) ^ n) (a) : power x (.ofAdd a) = π a :=
  PadicInt.denseRange_natCast.induction_on a ((isCont_power x).isClosed_eq c) fun n => by rw [e, power_nat h]

theorem map_power (f : R →+* R') [IsLocalHom f] (h : x ∈ maximalIdeal R) (a : Multiplicative ℤ_[p]) : f (power x a) = power (f x) a :=
  (power_eq (map_nonunit f x h) ((isCont_power (p := p) x).localHom f) (by simp [power_nat h]) a.toAdd).symm

theorem power_X : power (p := p) (X : R⟦X⟧) = onePow R :=
  MonoidHom.ext fun a => Units.ext (power_eq (mem_max constantCoeff_X) isCont_onePow onePow_nat a.toAdd)

theorem power_pow (h : x ∈ maximalIdeal R) (n : ℕ) (a : Multiplicative ℤ_[p]) : power ((1 + x) ^ n - 1) a = power x a ^ n :=
  Units.ext (power_eq (Ideal.mem_of_dvd _ (sub_one_dvd_pow_sub_one _ n) (by rwa [add_sub_cancel_left])) ((isCont_power (p := p) x).pow n)
    (fun m => by rw [power_nat h, add_sub_cancel, pow_right_comm]) a.toAdd)

theorem power_zero : power (p := p) (0 : R) = 1 := MonoidHom.ext fun a => by simpa using power_pow (zero_mem (maximalIdeal R)) 0 a

end ArtinAllFields.EF.MC.Annihilation
