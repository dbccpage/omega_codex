import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CurvesAndFunctionFields.CoordinateRing
noncomputable section
open Classical MvPolynomial
namespace PadicSections.G.FunctionFieldLanglands.NonvanishingLocus
open HE LocalSystemEquidistribution TestFunctionExceptionalSet IsCompactTestForm TestFunctionFixedPoints FrobeniusPower CoordinateFunction CoordinateRing₂ SpecializationOpenStabilizer GeometricEquivalenceCharacter
variable {ka kb ka' K A : Type} [Field ka] [Field kb] [Field ka'] [Field K] [Algebra ka K] [Algebra ka kb] [Algebra ka ka'] [Algebra ka' kb] [IsScalarTower ka ka' kb] [IsAlgClosure ka kb]
  [CommRing A] [IsDomain A] [Algebra ka' A] {C : FunctionFieldLanglands.CoordinateChart K} {S : ValuationSubringSet K} {j : kb →ₐ[ka] Cl K} {c : ℕ} {t : Fin C.m → A} {E : FractionFieldClosure A ≃+* Cl K} (H : CoordinateRingData ka' C S j c t E)
include H
theorem qq (n : ℕ) : Nat.card ka' ^ n = C.p ^ (C.f * (c * n)) := by rw [H.hq, ← pow_mul, mul_assoc]
theorem exists_frobenius_pow_ringEquiv (n : ℕ) : ∃ φ : kb ≃+* kb, (∀ x, φ x = x ^ Nat.card ka' ^ n) ∧ ∀ k, φ (algebraMap ka' kb k) = algebraMap ka' kb k := by
  have := Fact.mk H.ok.1
  have := charP_constantField₄ H.ok
  have := H.fin
  have := Fintype.ofFinite ka'
  have := IsAlgClosure.isAlgClosed ka (K := kb)
  have : CharP kb C.p := charP_of_injective_algebraMap (algebraMap ka kb).injective _
  refine ⟨iterateFrobeniusEquiv kb C.p (C.f * (c * n)), fun x => by rw [qq H]; rfl, fun k => ?_⟩
  rw [iterateFrobeniusEquiv_def, ← qq H, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]
theorem mem {s z} (hz : ValuationLiesOverPoint C s z) (x : Ab A) : E x ∈ s := by
  have := Fact.mk H.ok.1
  refine ab_mem (O := s.comap E.toRingHom) (H.ind (s.toSubring.comap (E.toRingHom.comp (algebraMap A _))) (fun k => ?_) fun i => ?_) x.2
  · show E _ ∈ s
    rw [H.hk]; exact (s.valuation_le_one_iff _).1 (k_le s ((jr H.ok j).2 ⟨_, rfl⟩))
  · show E _ ∈ s
    rw [H.ht]; exact t_mem hz i
theorem pt {s z} (hz : ValuationLiesOverPoint C s z) : ∃ ρ : Ab A →+* kb, (∀ x, ρ x = 0 ↔ s.valuation (E x) < 1) ∧ (∀ k, ρ (algebraMap A _ (algebraMap ka' A k)) = algebraMap ka' kb k) ∧
    ∀ i, j (ρ (algebraMap A _ (t i))) = z i := by
  obtain ⟨r, e⟩ := resid H.ok j hz.1
  refine ⟨r.comp ((E.toRingHom.comp (Ab A).val.toRingHom).codRestrict s (mem H hz)), fun x => (e _ _).trans (by simp), fun k => (e _ _).2 ?_, fun i => ?_⟩
  · show s.valuation (E (algebraMap A _ _) - _) < 1
    rw [H.hk]; simp
  · obtain ⟨y, hy⟩ := (jr H.ok j).1 (hz.2 i).1
    rw [← hy]; refine congrArg j ((e _ _).2 ?_)
    show s.valuation (E (algebraMap A _ _) - _) < 1
    rw [H.ht, hy]; exact (hz.2 i).2
theorem back (z : A →ₐ[ka'] kb) (ph : Ab A →+* kb) (hp : ∀ a, ph (algebraMap A _ a) = z a) :
    ∃ b s, ValuationLiesOverPoint C s (th C (c * b) fun k => j (z (t k))) ∧ ∀ x, ph x = 0 ↔ s.valuation (E x) < 1 := by
  have := Fact.mk H.ok.1
  have := H.fin
  have : IsAlgClosure ka' kb := ⟨IsAlgClosure.isAlgClosed ka, .tower_top _ (K := ka)⟩
  let κ : kb →+* Ab A := (E.symm.toRingHom.comp j.toRingHom).codRestrict (Ab A) fun x => (Algebra.IsIntegral.isIntegral (R := ka') x).map_of_comp_eq (algebraMap ka' A) _
    (RingHom.ext fun k => E.injective ((H.hk k).trans (E.apply_symm_apply _).symm))
  have hκ : ∀ x, E (κ x) = j x := fun x => E.apply_symm_apply _
  let σ₀ : kb →ₐ[ka'] kb := ⟨ph.comp κ, fun k => by
    rw [← z.commutes, ← hp]; exact congrArg ph (Subtype.ext (E.injective (by rw [hp, z.commutes]; exact (hκ _).trans (H.hk k).symm)))⟩
  let σ := AlgEquiv.ofBijective σ₀ (Algebra.IsAlgebraic.algHom_bijective σ₀)
  obtain ⟨s, -, h2⟩ := dom (E.toRingHom.comp (Ab A).val.toRingHom) (E.injective.comp Subtype.val_injective) (RingHom.ker ph) (RingHom.ker_ne_top _)
  have h3 : ∀ x : Ab A, s.valuation (E x - j (σ.symm (ph x))) < 1 := fun x => by
    rw [← hκ, ← map_sub]
    exact h2 (x - κ _) (by rw [RingHom.mem_ker, map_sub, sub_eq_zero]; exact (σ.apply_symm_apply _).symm)
  obtain ⟨b, hb⟩ := pw σ.symm fun k => z (t k)
  refine ⟨b, s, ⟨?_, fun i => ?_⟩, fun x => ⟨h2 x, fun e => ?_⟩⟩
  · rintro rfl
    have h4 : ∀ P : MvPolynomial (Fin C.m) ka, IsAlgebraic ka (aeval C.t P) := fun P => by
      have := h3 (algebraMap A _ (P.eval₂ ((algebraMap ka' A).comp (algebraMap ka ka')) t))
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this
      have := (H.ev P).symm.trans (sub_eq_zero.1 (this.resolve_right fun e => e trivial))
      rw [← isAlgebraic_algebraMap_iff (algebraMap K (Cl K)).injective, this]
      exact (Algebra.IsAlgebraic.isAlgebraic _).algHom j
    obtain ⟨x, hx, -⟩ := H.ok.2.2.2.1.2.1
    obtain ⟨u, w, h1, h2⟩ := frac H.ok x (by rintro rfl; exact hx isAlgebraic_zero)
    exact hx (by rw [(eq_div_iff h1).2 h2, div_eq_mul_inv]; exact (h4 u).mul (h4 w).inv)
  · rw [th, ← qq H, ← map_pow, ← hb, ← H.ht, ← hp]
    exact ⟨(jr H.ok j).2 ⟨_, rfl⟩, h3 (algebraMap A _ (t i))⟩
  · by_contra hn
    have := s.valuation.map_sub_lt e (h3 x)
    rw [sub_sub_cancel, LabelledCurveModuli.valuation_constant_eq_one₆ ((jr H.ok j).2 ⟨_, rfl⟩) (by simpa using hn)] at this
    exact this.false
theorem lo {s z} (hz : ValuationLiesOverPoint C s z) (hb : below s ∉ S) {x} (hx : x ∈ s) : ∃ u w : Ab A, s.valuation (E w) = 1 ∧ E w * x = E u := by
  let β := E.toRingHom.comp (Ab A).val.toRingHom
  let e : Ab A ≃+* β.range := RingEquiv.ofBijective β.rangeRestrict ⟨fun a b h => Subtype.ext (E.injective (congrArg Subtype.val h)), β.rangeRestrict_surjective⟩
  obtain ⟨_, ⟨w, rfl⟩, h1, u, h2⟩ := FrobeniusPower.loc (K := K) β.range (fun y hy => ⟨⟨E.symm y, isIntegral_trans (A := Ab A) _ (hy.map_of_comp_eq e.symm.toRingHom E.symm.toRingHom
    (RingHom.ext (e.surjective.forall.2 fun a => by
      have : e.symm.toRingHom (e a) = a := e.symm_apply_apply a
      rw [RingHom.comp_apply, this]; exact (E.symm_apply_apply _).symm)))⟩, E.apply_symm_apply y⟩) s (by rintro _ ⟨w, rfl⟩; exact mem H hz w) (fun a ha => by
    obtain ⟨b, hb, c, hc, e1, e2⟩ := (H.ok.2.2.2.2.2.1 _ hb).2 a ha
    rw [Algebra.adjoin_range_eq_range_aeval] at hb hc
    obtain ⟨b, rfl⟩ := hb; obtain ⟨c, rfl⟩ := hc
    exact ⟨_, ⟨algebraMap A _ _, H.ev c⟩, (equiv s).eq_one_iff_eq_one.1 e1, algebraMap A _ _, (H.ev b).trans (by rw [← map_mul, mul_comm]; exact congrArg _ e2.symm)⟩)
    (Algebra.IsAlgebraic.isAlgebraic x) hx
  exact ⟨u, w, h1, h2.symm⟩
theorem off {S' v} (hv : Cut C S' v) {s z} (hz : ValuationLiesOverPoint C s z) {ph : Ab A →+* kb} (h : ∀ x, ph x = 0 ↔ s.valuation (E x) < 1) :
    ph (algebraMap A _ (v.eval₂ ((algebraMap ka' A).comp (algebraMap ka ka')) t)) ≠ 0 ↔ below s ∉ S' := by
  rw [← hv s z hz, Ne, Ne, aeval_eq_zero_iff_below_valuation_lt_one H.ok hz, h, (equiv s).lt_one_iff_lt_one, Valuation.comap_apply, ← H.ev]; rfl
end PadicSections.G.FunctionFieldLanglands.NonvanishingLocus
