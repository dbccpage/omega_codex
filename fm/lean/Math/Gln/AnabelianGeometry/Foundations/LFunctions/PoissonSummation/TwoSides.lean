import Gln.AnabelianGeometry.Foundations.LFunctions.PoissonSummation.TwistedSums
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.FiniteRing

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem finsum_inv_char_mul_addChar_eq_dite {R Ω : Type} [CommRing R] [Finite R] [Field Ω] (ψ : AddChar R Ω) (χ : Rˣ →* Ωˣ)
    (hχ : ∀ y : R, ¬ IsUnit y → ∃ h : Rˣ, χ h ≠ 1 ∧ y * h = y) (c : R) :
    ∑ᶠ u : Rˣ, (((χ u)⁻¹ : Ωˣ) : Ω) * ψ (c * u) =
      if hc : IsUnit c then (χ hc.unit : Ω) * ∑ᶠ v : Rˣ, (χ⁻¹ v : Ω) * ψ v else 0 := by
  have := Fintype.ofFinite R
  rw [finsum_eq_sum_of_fintype]
  split_ifs with hc
  · rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft hc.unit) _ _ (fun v => ?_)
    have hne : (χ hc.unit : Ω) ≠ 0 := Units.ne_zero _
    simp only [Equiv.coe_mulLeft, map_mul, MonoidHom.inv_apply, Units.val_mul,
      Units.val_inv_eq_inv_val, IsUnit.unit_spec]
    field_simp
  · obtain ⟨h, hh, hyh⟩ := hχ c hc
    have hh' : χ⁻¹ h ≠ 1 := by rw [MonoidHom.inv_apply]; exact fun e => hh (inv_eq_one.1 e)
    have := sum_char_mul_addChar_eq_zero_of_mul_eq ψ χ⁻¹ c h hh' hyh
    rw [← this]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [MonoidHom.inv_apply, mul_comm c]


theorem divisorQuotientUnitChar_unit_eq_char_chosenDivisor {Rm : Type} [CommMonoid Rm] {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) {f : B.HDiv ka K} (hf0 : f ≠ 0)
    {ch : Ide ka K →* Rmˣ} (hP : PrD f ch) (E : B.HDiv ka K) {a : K} (ha : B.InL E a)
    (hx : IsUnit (reduceModDivisor f (uniformizerScaledFamily pi E a))) :
    divisorQuotientUnitChar hP.1.1 (fun V => ⟨_, hpi V⟩) ch hP.1.2.2.2 hx.unit = (ch (piE pi (chosenDivisor (ka := ka) a)))⁻¹ := by
  have hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t := fun V => ⟨_, hpi V⟩
  obtain ⟨ha0, hex⟩ := (isUnit_reduce_uniformizerScaledFamily_iff hpi hd hP.1.1 hf0 E ha).1 hx
  set a' : Kˣ := Units.mk0 a ha0
  have hdiv : B.IsDivOf ka K (a' : K) (chosenDivisor (ka := ka) a) := isDivOf_chosenDivisor hd ha0
  set x := unitPartIdele pi a' (chosenDivisor (ka := ka) a) with hxdef
  have hxU : x ∈ UnitIdelesOneModDivisor (0 : B.HDiv ka K) := by
    refine mem_UD_iff.2 ⟨fun v => valuation_unitPartIdele hpi hdiv hu v, fun v => ?_⟩
    rw [Finsupp.zero_apply]
    exact og_zero_of_mem (sub_mem ((v.1.valuation_le_one_iff _).1
      (le_of_eq (valuation_unitPartIdele hpi hdiv hu v))) v.1.one_mem)
  have he : hx.unit = unitIdeleReduction f ⟨x, hxU⟩ := by
    ext1
    rw [IsUnit.unit_spec, unitIdeleReduction_val₂]
    refine reduceModDivisor_congr fun V hV => ?_
    simp only [ideleComponentFamily, hxdef, unitPartIdele_apply hdiv hu, uniformizerScaledFamily, hex V hV, Units.val_mul, a',
      Units.val_mk0, Units.val_zpow_eq_zpow_val, zpow_neg, inv_inv]
  rw [he, divisorQuotientUnitChar_U]
  have h1 : ch (piE pi (chosenDivisor (ka := ka) a)) = (ch x)⁻¹ := by
    rw [hxdef]; unfold unitPartIdele
    rw [map_mul, character_constantIdele_eq_one hP, one_mul, map_inv, inv_inv]
  rw [h1, inv_inv]

theorem smul_xi (pi : B.HPlace ka K → Kˣ) (K0 D f : B.HDiv ka K) (a : K) (u : divisorQuotientRing f) :
    a • poissonRepartition pi K0 D f u = scaledSupportFamily pi K0 f (uniformizerScaledFamily pi (D + f) a * liftModDivisor f u) := by
  funext V
  simp only [Pi.smul_apply, smul_eq_mul, poissonRepartition, scaledSupportFamily, uniformizerScaledFamily, Pi.mul_apply, piE_val]
  split_ifs with hV
  · have hp0 : (pi V : K) ≠ 0 := Units.ne_zero _
    rw [show (D - K0) V = (-K0 - f) V + (D + f) V by
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.neg_apply]; ring, zpow_add₀ hp0]
    ring
  · ring

theorem poisson_fourier_term_eq_ite {l : ℕ} [Fact l.Prime] {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) (ψ : AddChar ka (EllAdicAlgClosure l)) {pi : B.HPlace ka K → Kˣ}
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (hres : ∀ w : B.HPlace ka K, Finite (PlaceResidueField ka K w))
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) {f : B.HDiv ka K} (hf0 : f ≠ 0)
    {ch : Ide ka K →* (EllAdicAlgClosure l)ˣ} (hP : PrD f ch) (D : B.HDiv ka K) {a : K} (ha : B.InL (D + f) a) :
    ∑ᶠ u : (divisorQuotientRing f)ˣ, ((((divisorQuotientUnitChar hP.1.1 (fun V => ⟨_, hpi V⟩) ch hP.1.2.2.2) u)⁻¹ : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l) *
        ψ (om (a • poissonRepartition pi K0 D f u)) =
      if a ≠ 0 ∧ ∀ V ∈ f.support, chosenDivisor (ka := ka) a V = -((D + f) V) then
        (((ch (piE pi (chosenDivisor (ka := ka) a)))⁻¹ : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l) *
          ∑ᶠ v : (divisorQuotientRing f)ˣ, ((divisorQuotientUnitChar hP.1.1 (fun V => ⟨_, hpi V⟩) ch hP.1.2.2.2)⁻¹ v : EllAdicAlgClosure l) *
            divisorQuotientAddChar hW ψ hpi hP.1.1 v
      else 0 := by
  have hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t := fun V => ⟨_, hpi V⟩
  have hf := hP.1.1
  have hR := finite_divisorQuotientRing f hu hres
  have hAi := isIntegralOnSupport_uniformizerScaledFamily hpi f (D + f) ha
  have hψu : ∀ u : (divisorQuotientRing f)ˣ, ψ (om (a • poissonRepartition pi K0 D f u)) =
      divisorQuotientAddChar hW ψ hpi hf (reduceModDivisor f (uniformizerScaledFamily pi (D + f) a) * u) := by
    intro u
    rw [smul_xi, ← reduceModDivisor_liftModDivisor f (u : divisorQuotientRing f), ← reduceModDivisor_mul hAi (isIntegralOnSupport_liftModDivisor f _),
      divisorQuotientAddChar_red hW ψ hpi hf (isIntegralOnSupport_mul hAi (isIntegralOnSupport_liftModDivisor f _)), reduceModDivisor_liftModDivisor]
    rfl
  rw [finsum_congr fun u => by rw [hψu u]]
  rw [finsum_inv_char_mul_addChar_eq_dite _ _ (exists_unitChar_ne_one_of_not_isUnit hu hP)]
  by_cases hx : IsUnit (reduceModDivisor f (uniformizerScaledFamily pi (D + f) a))
  · rw [dif_pos hx, if_pos ((isUnit_reduce_uniformizerScaledFamily_iff hpi hd hf hf0 (D + f) ha).1 hx), divisorQuotientUnitChar_unit_eq_char_chosenDivisor hpi hd hf0 hP (D + f) ha hx]
  · rw [dif_neg hx, if_neg (fun h => hx ((isUnit_reduce_uniformizerScaledFamily_iff hpi hd hf hf0 (D + f) ha).2 h))]

theorem poisson_indicator_term_eq_ite {l : ℕ} [Fact l.Prime] {pi : B.HPlace ka K → Kˣ}
    (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) {f : B.HDiv ka K} (hf0 : f ≠ 0)
    {ch : Ide ka K →* (EllAdicAlgClosure l)ˣ} (hP : PrD f ch) (K0 D : B.HDiv ka K) {b : K} (hb : B.InL (K0 - D) b) :
    ∑ᶠ u : (divisorQuotientRing f)ˣ, (if poissonRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka b ∈ PadicSections.K.RrA (K0 - D - f) then
        ((((divisorQuotientUnitChar hP.1.1 (fun V => ⟨_, hpi V⟩) ch hP.1.2.2.2) u)⁻¹ : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l) else 0) =
      if b ≠ 0 ∧ ∀ V ∈ f.support, chosenDivisor (ka := ka) b V = -((K0 - D) V) then
        ((ch (piE pi (chosenDivisor (ka := ka) b)) : (EllAdicAlgClosure l)ˣ) : EllAdicAlgClosure l) else 0 := by
  have hf := hP.1.1
  have hc : ∀ u : (divisorQuotientRing f)ˣ, (poissonRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka b ∈ PadicSections.K.RrA (K0 - D - f)) ↔
      reduceModDivisor f (uniformizerScaledFamily pi (K0 - D) b) = u := by
    intro u
    rw [poissonRepartition_sub_principal_mem_iff hpi hf K0 D u b]
    exact ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩
  simp only [hc]
  by_cases hx : IsUnit (reduceModDivisor f (uniformizerScaledFamily pi (K0 - D) b))
  · rw [if_pos ((isUnit_reduce_uniformizerScaledFamily_iff hpi hd hf hf0 (K0 - D) hb).1 hx)]
    rw [finsum_eq_single _ hx.unit (fun u hu => if_neg (fun h => hu (Units.ext (h.symm.trans hx.unit_spec.symm))))]
    rw [if_pos hx.unit_spec.symm, divisorQuotientUnitChar_unit_eq_char_chosenDivisor hpi hd hf0 hP (K0 - D) hb hx, inv_inv]
  · rw [if_neg (fun h => hx ((isUnit_reduce_uniformizerScaledFamily_iff hpi hd hf hf0 (K0 - D) hb).2 h))]
    refine finsum_eq_zero_of_forall_eq_zero fun u => if_neg fun (h : reduceModDivisor f (uniformizerScaledFamily pi (K0 - D) b) = ↑u) => hx (by rw [h]; exact u.isUnit)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
