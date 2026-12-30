import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.LocalPower
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.Part07
import Gln.AnabelianGeometry.Foundations.Curves.LocalPowerRoots.FiniteRepresentatives

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section
variable {F : Type} [Field F] (V : ValuationSubring F)
theorem c2_u {x : F} (h : V.valuation (x - 1) < 1) : V.valuation x = 1 := by
  simpa using V.valuation.map_add_eq_of_lt_right (x := x - 1) (y := 1) (by simpa using h)
theorem c2_mul {x y : F} (hx : V.valuation (x - 1) < 1) (hy : V.valuation (y - 1) < 1) : V.valuation (x * y - 1) < 1 := by
  rw [show x * y - 1 = x * (y - 1) + (x - 1) by ring]
  exact (V.valuation.map_add _ _).trans_lt (max_lt (by rw [map_mul, c2_u V hx, one_mul]; exact hy) hx)
theorem c2_div {x y : F} (hx : V.valuation (x - 1) < 1) (hy : V.valuation (y - 1) < 1) : V.valuation (x / y - 1) < 1 := by
  have y0 : y ≠ 0 := fun e => by simpa [e] using c2_u V hy
  rw [show x / y - 1 = ((x - 1) - (y - 1)) / y by field_simp; ring, map_div₀, c2_u V hy, div_one]
  exact (V.valuation.map_sub _ _).trans_lt (max_lt hx hy)
def isPowerNearValuation (q : ℕ) (f : F) : Prop := ∃ h, V.valuation (h ^ q / f - 1) < 1
variable {V} {q : ℕ} {f f' : F}
theorem isPowerNearValuation_mul (a : isPowerNearValuation V q f) (a' : isPowerNearValuation V q f') : isPowerNearValuation V q (f * f') :=
  let ⟨h, k⟩ := a; let ⟨h', k'⟩ := a'; ⟨h * h', by rw [mul_pow, mul_div_mul_comm]; exact c2_mul V k k'⟩
theorem isPowerNearValuation_div (a : isPowerNearValuation V q f) (a' : isPowerNearValuation V q f') : isPowerNearValuation V q (f / f') :=
  let ⟨h, k⟩ := a; let ⟨h', k'⟩ := a'; ⟨h / h', by rw [div_pow, div_div_div_comm]; exact c2_div V k k'⟩
variable (V q) in
theorem isPowerNearValuation_pow {x : F} (x0 : x ≠ 0) : isPowerNearValuation V q (x ^ q) := ⟨x, by rw [div_self (pow_ne_zero _ x0), sub_self, map_zero]; exact zero_lt_one⟩
variable (V) in
theorem c2_v1 (x : F) : V.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ V ∧ x⁻¹ ∈ V := by
  refine ⟨fun h => ⟨fun e => by simp [e] at h, (V.valuation_le_one_iff _).1 h.le, (V.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])⟩, fun ⟨a, b, c⟩ => ?_⟩
  have c' := (V.valuation_le_one_iff _).2 c
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((V.valuation.ne_zero_iff).2 a))] at c'
  exact le_antisymm ((V.valuation_le_one_iff _).2 b) c'
theorem c2_cm {F' : Type} [Field F'] (φ : F →+* F') (V' : ValuationSubring F') (x : F) : (V'.comap φ).valuation x = 1 ↔ V'.valuation (φ x) = 1 := by
  simp only [c2_v1, ValuationSubring.mem_comap, map_inv₀, ne_eq, map_eq_zero]
end
theorem principal_divisor_unique {k L : Type} [Field k] [Field L] [Algebra k L] (hu : ∀ V : HPlace k L, ∃ t, IsUnif V t) {a : L} {D D' : HDiv k L} (h : IsPrincipalDivisorOf a D) (h' : IsPrincipalDivisorOf a D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  exact zpow_right_injective₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.ne ((h.2 V t ht).symm.trans (h'.2 V t ht))
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem gauss_map_of_gauss_comap {F' : Type} [Field F'] [Algebra Ω F'] (φ : F →ₐ[Ω] F') {V' : ValuationSubring F'} {t : F} (h : LiesOverGaussPoint₂ b t (V'.comap φ.toRingHom)) : LiesOverGaussPoint₂ b (φ t) V' :=
  ⟨fun c => by rw [← h.1 c, ValuationSubring.mem_comap]; simp, fun c hc => by simpa using (c2_cm φ.toRingHom V' _).1 (h.2 c hc)⟩
theorem c2_one (hC1 : C1) (M₀ : GaussModel b F) {q : ℕ} (hq : q.Prime) (hl : q ≠ l) (ur : IsUnramifiedOnSpecialFibres b F q) (F' : Type) [Field F'] [Algebra Ω F'] [Algebra F F'] [IsScalarTower Ω F F'] (c : PadicSections.O.CycCov (k := Ω) (F := F) q F') (tr : Tr b F') :
    ∃ S : Set (ValuationSubring F), S.Finite ∧ (∀ V ∈ S, ∃ u, LiesOverGaussPoint₂ b u V) ∧ ∀ M : GaussModel b F, S ⊆ Set.range M.V → GeneraAddUp M → ∃! i, ¬ isPowerNearValuation (M.V i) q c.f := by
  obtain ⟨N, hN⟩ := tr
  let φ : F →ₐ[Ω] F' := IsScalarTower.toAlgHom Ω F F'
  refine ⟨Set.range fun i => (N.V i).comap φ.toRingHom, Set.finite_range _, ?_, fun M hS sg => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (hM7 l Ω κ F' b N F M₀ φ i).1
  · obtain ⟨M', e, -⟩ := ((hM0 l Ω F').2 κ b).2.2 (algebraMap F F' M.t) N.ff.1 ((transcendental_algebraMap_iff (algebraMap F F').injective).2 M.ff.2.1)
    have le : N.ValuationRangeLe M' := by
      rintro _ ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hS ⟨i, rfl⟩
      exact (M'.ff.2.2.2 _).1 (by rw [e]; exact gauss_map_of_gauss_comap φ ((M.ff.2.2.2 _).2 ⟨j, hj⟩))
    exact hC1 l Ω κ F b M q F' c M' hq hl ur e sg (hN M' le)
end ProPGrothendieck.PlaceModelReduction.L.K
