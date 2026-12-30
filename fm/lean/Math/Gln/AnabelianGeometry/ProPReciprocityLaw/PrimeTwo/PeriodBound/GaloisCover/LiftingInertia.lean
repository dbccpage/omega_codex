import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.GaloisCover.IntegrallyClosedSubrings
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover

open Polynomial
open scoped NNReal

variable {G B F : Type} [Group G] [CommRing B] [MulSemiringAction G B] [CommRing F] [IsDomain F]

theorem exists_smul_of_finite (φ φ' : B →+* F) (same : ∀ b, (∀ g : G, g • b = b) → φ b = φ' b) (b : B)
    (fin : (MulAction.orbit G b).Finite) : ∃ g : G, φ (g • b) = φ' b := by
  have := fin.fintype
  let P : B[X] := ∏ c : MulAction.orbit G b, (X - C c.1)
  have fixed (g : G) : g • P = P := by
    simp only [P, Finset.smul_prod', smul_sub, smul_X, smul_C]
    exact Equiv.prod_comp (MulAction.toPerm g) fun c : MulAction.orbit G b => X - C c.1
  have e : P.map φ = P.map φ' := Polynomial.ext fun i => by
    simpa using same (P.coeff i) fun g => by rw [← coeff_smul, fixed]
  replace e := congrArg (eval (φ' b) · = 0) e
  simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub, eval_X,
    eval_C, Finset.prod_eq_zero_iff, sub_eq_zero] at e
  obtain ⟨⟨_, g, rfl⟩, -, h⟩ := e.mpr ⟨⟨b, MulAction.mem_orbit_self b⟩, Finset.mem_univ _, rfl⟩
  exact ⟨g, h.symm⟩

theorem exists_smul_of_invariants [TopologicalSpace G] [CompactSpace G]
    (cont : ∀ b : B, IsLocallyConstant fun g : G => g • b) (φ φ' : B →+* F)
    (same : ∀ b, (∀ g : G, g • b = b) → φ b = φ' b) : ∃ g : G, ∀ b, φ (g • b) = φ' b := by
  classical
  suffices h : (⋂ b, {g : G | φ (g • b) = φ' b}).Nonempty from h.imp fun _ => Set.mem_iInter.1
  refine CompactSpace.iInter_nonempty (fun b => ⟨cont b {x | φ x ≠ φ' b}⟩) fun t => ?_
  obtain ⟨U, lc, hU⟩ : ∃ U : B[X], IsLocallyConstant (fun g : G => g • U) ∧
      ∀ b ∈ t, ∃ i, U.coeff i = b := by
    induction t using Finset.induction with
    | empty => exact ⟨0, by simp only [smul_zero]; exact .const _, by simp⟩
    | insert b t _ ih =>
      obtain ⟨U, lc, hU⟩ := ih
      refine ⟨U * X + C b, ?_, (Finset.forall_mem_insert _ _ _).2 ⟨⟨0, by simp⟩, fun c hc => ?_⟩⟩
      · simp only [smul_add, smul_mul', smul_X, smul_C]
        exact lc.comp₂ (cont b) (· * X + C ·)
      · obtain ⟨i, e⟩ := hU c hc
        exact ⟨i + 1, by simpa using e⟩
  obtain ⟨g, e⟩ := exists_smul_of_finite (G := G) (mapRingHom φ) (mapRingHom φ')
    (fun P fixed => Polynomial.ext fun i => by
      simpa using same (P.coeff i) fun g => by rw [← coeff_smul, fixed]) U lc.range_finite
  refine ⟨g, Set.mem_iInter₂.2 fun b hb => ?_⟩
  obtain ⟨i, rfl⟩ := hU b hb
  simpa using congrArg (coeff · i) e

variable (v : Valuation ℂ ℝ≥0)

def prime : Ideal v.integer := centre (v.comap v.integer.subtype) (·.2)

instance instIsPrimeSubtypeComplexMemSubringIntegerNNRealPrime : (prime v).IsPrime := isPrime_valuation_centre _ _

def IsInertial (ρ : ℂ ≃+* ℂ) : Prop := ∀ c, IsAlgebraic ℚ c → v c ≤ 1 → v (ρ c - c) < 1

variable (two : v 2 < 1)
include two

theorem exists_isInertial_eqOn (E : Subfield ℂ) [Countable E] (ρ₀ : ℂ ≃+* ℂ)
    (inert : ∀ x ∈ E, v x ≤ 1 → v (ρ₀ x - x) < 1) : ∃ ρ, IsInertial v ρ ∧ ∀ x ∈ E, ρ x = ρ₀ x := by
  let Ω := algebraicClosure E ℂ
  have : IsAlgClosure E Ω := algebraicClosure.isAlgClosure E ℂ
  have : IsGalois E Ω := {}
  have : Countable Ω := ((Algebraic.countable E ℂ).mono fun _ => mem_algebraicClosure_iff.1).to_subtype
  have le (j : Ω →+* ℂ) (b : integralClosure ℤ Ω) : v (j b) ≤ 1 := le_one_of_isIntegral (v.comap j) b.2
  let red (j : Ω →+* ℂ) := (Ideal.Quotient.mk (prime v)).comp
    ((j.comp (integralClosure ℤ Ω).val.toRingHom).codRestrict v.integer (le j))
  let j := algebraMap Ω ℂ
  obtain ⟨g, hg⟩ := exists_smul_of_invariants (G := Gal(Ω/E)) (fun b => by
      let : TopologicalSpace Ω := ⊥
      have : DiscreteTopology Ω := ⟨rfl⟩
      have : ContinuousSMul Gal(Ω/E) Ω :=
        continuousSMul_iff_stabilizer_isOpen.2 stabilizer_isOpen_of_isIntegral
      exact .desc _ Subtype.val ((IsLocallyConstant.iff_continuous _).2
        (continuous_id.smul (continuous_const (y := b.1)))) Subtype.val_injective)
    (red (ρ₀.toRingHom.comp j)) (red j) fun b fixed => by
      obtain ⟨x, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) b.1).2 fun g =>
        congrArg Subtype.val (fixed g)
      exact Ideal.Quotient.eq.2 (inert (j b) (e ▸ x.2) (le j b))
  obtain ⟨ρ, hρ⟩ := MumfordTateTateForms.ext_hom j ((ρ₀.toRingHom.comp j).comp g.toRingHom)
  refine ⟨ρ, fun c alg hc => ?_, fun x hx =>
    (hρ (algebraMap E Ω ⟨x, hx⟩)).trans (congrArg (ρ₀ ∘ j) (g.commutes _))⟩
  refine map_sub_self_lt_one v (isIntegrallyClosedIn_integralClosure ℤ ℂ)
    (fun _ => le_one_of_isIntegral v) two two_ne_zero.isUnit (I := ⊥) (by simp)
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 alg) hc ρ.toRingHom fun s (hs : IsIntegral ℤ s) => ?_
  let x : Ω := ⟨s, hs.tower_top⟩
  change v (ρ (j x) - s) < 1
  rw [hρ]
  exact Ideal.Quotient.eq.1 (hg ⟨x, (isIntegral_algHom_iff j.toIntAlgHom j.injective).1 hs⟩)

theorem exists_isInertial {A : Type} [CommRing A] [Countable A] (unit : IsUnit (2 : A)) (χ χ' : A →+* ℂ)
    (alg : ∀ f, IsAlgebraic ℤ (χ f)) (inert : ∀ f, v (χ f) ≤ 1 → v (χ' f - χ f) < 1) :
    ∃ ρ, IsInertial v ρ ∧ ∀ f, ρ (χ f) = χ' f := by
  have ker f (h : χ f = 0) : χ' f = 0 := by
    by_contra ne
    obtain ⟨k, lt⟩ := exists_pow_lt_of_lt_one (v.pos_iff.2 ne) two
    obtain ⟨r, rfl⟩ : 2 ^ k ∣ f := (unit.pow k).dvd
    have h : χ r = 0 := by simpa [map_ofNat] using h
    have le : v (χ' r) ≤ 1 := by simpa [h] using (inert r (by simp [h])).le
    simp only [map_mul, map_pow, map_ofNat χ'] at lt
    exact lt.not_ge (mul_le_of_le_one_right' le)
  have := RingHom.ker_isPrime χ
  have dvd f (h : χ f ≠ 0) : ∃ (m : ℤ) (r : A), Odd m ∧ χ (f * r) = m := by
    have a : IsAlgebraic ℤ (χ.rangeRestrict f) :=
      (isAlgebraic_algHom_iff χ.range.subtype.toIntAlgHom Subtype.val_injective).1 (alg f)
    obtain ⟨m, ne, ⟨_, r, rfl⟩, e⟩ := a.exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero fun e => h (congrArg Subtype.val e))
    replace e : m = χ f * χ r := congrArg Subtype.val e
    obtain ⟨k, m, odd, rfl⟩ := WfDvdMonoid.max_power_factor ne Int.prime_two.irreducible
    obtain ⟨r, rfl⟩ : 2 ^ k ∣ r := (unit.pow k).dvd
    exact ⟨m, r, Int.odd_iff.2 (by omega), by simpa [map_ofNat, mul_left_comm] using e.symm⟩
  have : Countable (A ⧸ RingHom.ker χ) := Ideal.Quotient.mk_surjective.countable
  obtain ⟨ρ₀, h₀⟩ := MumfordTateTateForms.aut_dom χ.kerLift (Ideal.Quotient.lift _ χ' ker) χ.kerLift_injective
    (RingHom.lift_injective_of_ker_le_ideal _ _ fun f (h : χ' f = 0) => by
      by_contra ne
      obtain ⟨m, r, odd, e⟩ := dvd f ne
      obtain rfl : m = 0 := by simpa [h] using ker (f * r - m) (by rw [map_sub, e]; simp)
      simp at odd)
  replace h₀ f : ρ₀ (χ f) = χ' f := h₀ (Ideal.Quotient.mk _ f)
  let E := Subfield.closure (χ.range : Set ℂ)
  have frac x (hx : x ∈ E) : ∃ p : A × A, χ p.1 / χ p.2 = x := by
    rw [Subfield.mem_closure_iff, Subring.closure_eq] at hx
    simpa using hx
  have : Countable E := ((Set.countable_range _).mono frac).to_subtype
  obtain ⟨ρ, h, e⟩ := exists_isInertial_eqOn v two E ρ₀ fun x hx le => by
    obtain ⟨⟨f, f'⟩, e⟩ := frac x hx
    by_cases ne : χ f' = 0
    · simp [← e, ne]
    obtain ⟨m, r, odd, hm⟩ := dvd f' ne
    have k : χ (f * r) = m * x := by rw [← hm, ← e, map_mul, map_mul]; field_simp
    have := inert (f * r)
    rw [← h₀, k, map_mul ρ₀, map_intCast, ← mul_sub, map_mul, map_mul, map_odd v two odd, one_mul,
      one_mul] at this
    exact this le
  exact ⟨ρ, h, fun f => (e _ (Subfield.subset_closure ⟨f, rfl⟩)).trans (h₀ f)⟩

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover
