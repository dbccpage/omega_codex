import Gln.AutomorphicForms.UnramifiedPlaces.LocalGroups.LocalLanglandsGroups
import Gln.AutomorphicForms.UnramifiedPlaces.LocalGroups.OpenSubgroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesAtOnePrime
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverRationals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverNumberField

noncomputable section
open Filter Complex
open GaussianFoundations GaussianFoundations.Integers QuaternionForms LanglandsGroupTheory
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
open Maass.Further.Relation (HasOrder)

theorem _root_.UnramifiedPlaces.overQ_of_weightTwoAll (W : UnramifiedPlaces.WeightTwoAll) : SlicesOverRationalsImplication := by
  intro one L _ _ Z Θ N hE _
  obtain ⟨ι, j, -, pos_j_eq_deg_mul_log, jfr, eqn⟩ := (W.localMaps hE N).places
  choose X XT X1 XF using fun p : Nat.Primes => @one p ⟨p.2⟩
  choose θ hθ using fun p : Nat.Primes => @Local.deg_surjective p ⟨p.2⟩ 1
  refine ⟨fun p => (X p).map (j p), fun φ ⟨d, hφ⟩ => ?_⟩
  obtain ⟨π, cπ, eπ⟩ := Automorphic.isChar_iff.1 hφ
  constructor
  · have key := FiniteCoverTheory.Completion.induct_twists (P := fun f => ∃ ψ : C(Z, ℂ), ⇑ψ = f ∧ IsLogDerivTerms fun p k => ((X p).map (j p)).E k ψ) ⟨π, cπ⟩
      ⟨0, rfl, by simp only [map_zero]; exact IsLogDerivTerms.zero⟩ ?_ fun ρ β => ?_
    · obtain ⟨ψ, e, h⟩ := key
      rwa [show φ = ψ from ContinuousMap.ext fun z => by rw [e, ← eπ]; rfl]
    · rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
      exact ⟨f + g, rfl, by simp only [map_add]; exact hf.add hg⟩
    · let := ρ.fintype; let := ρ.dec
      let χ : C(Z, ℂ) := ⟨ρ.char, ρ.continuous_char⟩
      obtain ⟨μ, hμ⟩ := FiniteCoverTheory.exists_hasShifts (ContinuousMonoidHom.comp ⟨ρ.hom.codRestrict _ ρ.mem_unitary, ρ.continuous.subtype_mk _⟩ ι)
      choose M hM using fun p => FiniteCoverTheory.Infinity.exists_factor ρ (j p) (hθ p)
      obtain ⟨r, hr⟩ := eqn ρ _ M hμ.factorOf hM
      choose A B h1 h2 h3 using fun p => XF p (χ.comp (j p)) (M p) (hM p)
      have := Z.continuous_pos
      refine ⟨⟨fun z => exp (β * Z.pos z * I), by fun_prop⟩ * χ, rfl, ?_⟩
      convert (IsLogDerivTerms.equation hμ.re_nonneg hr h1 h2).twist β using 3 with p k
      rw [← h3]
      refine (X p).smul fun g hg => congrArg (· * χ (j p g)) ?_
      rw [XT] at hg
      show exp (β * Z.pos (j p g) * I) = _
      rw [pos_j_eq_deg_mul_log, hg, cpow_def_of_ne_zero (by exact_mod_cast p.2.ne_zero), ← exp_nat_mul]
      congr 1; push_cast; ring
  · filter_upwards [jfr _ ⟨π, cπ⟩ (FiniteCoverTheory.Join.lie_unitary d)] with p ⟨h0, h1⟩ k
    rw [← mul_one (φ _), ← X1 p k]
    refine (X p).smul fun g hg => ?_
    rw [XT] at hg
    have e := h0 (((θ p, 1) ^ (k : ℕ))⁻¹ * g) (by simp [Local.Fields.deg_mul, Local.Fields.deg_inv, Local.Fields.deg_pow, hθ, show _ = _ from hg])
    obtain ⟨c, hc⟩ := isConj_iff.1 ((h1 (θ p, 1) (hθ p)).pow k)
    simp only [map_mul, map_inv, map_pow, inv_mul_eq_one] at e
    rw [e, ← map_pow] at hc
    show φ (j p g) = _ * 1
    rw [mul_one, ← eπ, ← eπ]
    refine (congrArg (fun x => x.val.trace) hc).symm.trans ?_
    simp only [Submonoid.coe_mul]
    rw [Matrix.trace_mul_cycle, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul]; rfl

end GeneralLinearForms.Local
end

open NumberField Filter RamanujanSelberg

namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link

theorem _root_.UnramifiedPlaces.pre_of (W : UnramifiedPlaces.WeightTwoAll) : St_pre := by
  intro L _ _ Θ hE
  obtain ⟨Z, N, hA⟩ := LanglandsGroupTheory.CountablyMany.exists_absolute Θ
  have Λ (E : Type) [Field E] [NumberField E] : LanglandsGroupTheory.Labels N E := (UnramifiedPlaces.labels hE hA E).some
  have chr : ∀ (E : Type) [Field E] [NumberField E] (e : Pl E → ℂ), Chr e → LanglandsGroupTheory.Represents Θ (ch e) := fun E _ _ e he => by
    obtain ⟨χ, hχ⟩ := (allFieldsUnramifiedCharacterRules_holds E).idele e he
    have h : LanglandsGroupTheory.Represents Θ fun v : Pl E => ({charAt v χ} : Multiset ℂ) := hE.character Θ ⟨χ, rfl⟩
    exact h.congr (.of_forall fun v => by rw [hχ]; rfl)
  refine ⟨fun E _ _ => ⟨level hA (Λ E)⟩, ⟨level hA (Λ ℚ), Local.s_sub (UnramifiedPlaces.overQ_of_weightTwoAll W Local.s_one) L Z Θ N hE hA ℚ (Λ ℚ)⟩, chr ℚ _ (allFieldsUnramifiedCharacterRules_holds ℚ).one,
    fun _ _ _ _ _ a e => a.congr e, fun E _ _ r c h => ?_, fun E _ _ α e a he => ?_, fun K _ _ α a => ?_, fun K _ _ γ h => ?_⟩
  · exact Finset.sum_induction c _ (fun _ _ a b => a.add b) ⟨Z, N, Λ E, 0, 1, .of_forall fun v u _ => by simp⟩ fun i _ => h i
  · have h : LanglandsGroupTheory.Represents Θ fun v => tensor (α v) (ch e v) := a.tensor (chr E e he)
    refine h.congr (.of_forall fun v => ?_)
    simp [multiset_tensor_eq_ten, ten, tw, ch, Multiset.bind_singleton]
  · have d := degs K
    refine a.induce ((d.evP _ (indM K α α (spl K _ (level hA (Λ K)) α a).1).2.2).mono fun p hp w hw => ?_)
    replace hw := Maass.Legs.mem_primesAbove.1 hw
    refine ⟨fun h0 => by simpa using hp w hw 0 h0, fun x => ?_⟩
    have : {v : Pl K | v.under (𝓞 ℚ) = w} = Maass.Legs.primesAbove K p := Set.ext fun v => (Maass.Legs.mem_primesAbove.trans (d.mem p w hw v)).symm
    change ((inductionToRat α w).map fun z => 1 - z * x).prod = ∏ v ∈ Maass.Legs.primesAbove K p, ((α v).map fun z => 1 - z * x ^ primeDegreeK v).prod
    rw [inductionToRat, WhittakerExponentBound.ind, this, finsum_mem_coe_finset, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Multiset.coe_mapAddMonoidHom, Multiset.map_bind, Multiset.prod_bind, ← (d.deg v).1]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => prod_nthRoots ?_ z x)
    rw [primeDegreeK, ArithmeticFunction.cardFactors_pos_iff_one_lt]
    exact NumberField.HeightOneSpectrum.one_lt_absNorm v
  · refine h.restrict (Λ K) (.of_forall fun p w hw v hv => ?_)
    change res K γ v = (γ w).map (· ^ primeDegreeK v)
    rw [res, ((degs K).mem p w (Maass.Legs.mem_primesAbove.1 hw) v).1 (Maass.Legs.mem_primesAbove.1 hv), ((degs K).deg v).1]

end GeneralLinearForms.Descent
