import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.SiegelParabolicDatum
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.EvenMatrixIdentities
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ParabolicIntegrationFormulas
open UnitaryLift Hh
open SymplecticTransfer (IsQ UniT)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG jG_tG_eq_self tG_jG_eq_self)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem countable_rational_gl_subgroup (k : ℕ) : Countable (RankinSelbergTheory.ΓR E n k) :=
  (Set.countable_range (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n))).mono (by rintro _ ⟨γ, -, rfl⟩; exact ⟨γ, rfl⟩) |>.to_subtype
theorem countable_of_le_rational (A : Subgroup (AdelicUnitaryNN E n)) (h : A ≤ ΓH E n) : Countable A := (Subgroup.inclusion_injective h).countable
theorem countable_rational_siegelRadical : Countable (ΓUH E n) :=
  (show Function.Injective fun u : ΓUH E n => (⟨u.1.1, u.2⟩ : ΓH E n) from fun a b h =>
    Subtype.ext (Subtype.ext (Subtype.mk.inj h))).countable
def bb {k : ℕ} (p : RankinSelbergTheory.ΓR E n k × ΓUH E n) : ΓH E n := ⟨mA p.1.1 * p.2.1.1, mul_mem (mA_rational_mem_rational_points p.1) p.2.2⟩
theorem bb_injective {k : ℕ} : Function.Injective (bb (E := E) (n := n) (k := k)) := fun p q h => by
  obtain ⟨a, b⟩ := mu_inj p.2.1.2 q.2.1.2 (congrArg Subtype.val h)
  exact Prod.ext (Subtype.ext a) (Subtype.ext (Subtype.ext b))
theorem bb_mem_rationalParabolic {k : ℕ} (p : RankinSelbergTheory.ΓR E n k × ΓUH E n) : bb p ∈ PΓ E n := Subgroup.subset_closure (P_mem _ p.2.1.2)
theorem PΓ_Q {g : ΓH E n} (h : g ∈ PΓ E n) : g.1 ∈ AdelicSiegelParabolic E n :=
  (Subgroup.closure_le ((AdelicSiegelParabolic E n).comap (ΓH E n).subtype)).2 (fun _ h => h) h
theorem exists_bb_eq_of_mem_rationalParabolic {g : ΓH E n} (h : g ∈ PΓ E n) : ∃ p : RankinSelbergTheory.ΓR E n n × ΓUH E n, bb p = g := by
  obtain ⟨γ, u, e, -⟩ := par_rat g.2 (PΓ_Q h)
  exact ⟨(⟨_, γ, fun i j hi _ => absurd i.2 (by omega), rfl⟩, u), Subtype.ext e.symm⟩
theorem bb_val_mem_NH (p : RankinSelbergTheory.ΓR E n 0 × ΓUH E n) : (bb p).1 ∈ EvenUnitaryBorelRadical n (AdeleRingProduct E) := by
  obtain ⟨γ, hγ, e⟩ := ΓR_rat p.1.2
  obtain ⟨b, hb⟩ := mem_siegelRadical_iff₂.1 p.2.1.2
  refine mem_evenUnitaryBorelRadical_iff.2 ⟨jG p.1.1, b, ?_, by rw [hb]; rfl⟩
  rw [← e, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]; exact RankinSelbergTheory.Eu.rat_uni.2 hγ
theorem e2_bij : Function.Bijective fun p : RankinSelbergTheory.ΓR E n 0 × ΓUH E n =>
    (⟨(bb p).1, (bb p).2, bb_val_mem_NH p⟩ : (ΓH E n ⊓ EvenUnitaryBorelRadical n (AdeleRingProduct E) : Subgroup _)) := by
  refine ⟨fun p q h => bb_injective (Subtype.ext (Subtype.mk.inj h)), fun ⟨g, h1, h2⟩ => ?_⟩
  obtain ⟨u, b, hu, e⟩ := mem_evenUnitaryBorelRadical_iff.1 h2
  have hm : UnitaryLift.mat g = fromBlocks u.val (u.val * b.1) 0 (u⁻¹).valᴴ := by
    rw [e, Hh.mat_mul, UnitaryWhittaker.mat_siegelLevi_adelic, UnitaryWhittaker.mat_siegelUnipotent_adelic, fromBlocks_multiply]; simp
  obtain ⟨γ, w, e', e3⟩ := par_rat h1 (show (UnitaryLift.mat g).toBlocks₂₁ = 0 by rw [hm]; rfl)
  have : GeneralLinearGroup.map (φK E) γ = u := Units.ext (by rw [e3, hm]; rfl)
  exact ⟨(⟨_, γ, RankinSelbergTheory.Eu.rat_uni.1 (this ▸ hu), rfl⟩, w), Subtype.ext e'.symm⟩
theorem e1_bij : Function.Bijective fun p : (RankinSelbergTheory.ΓR E n n × ΓUH E n) × RationalSiegelCosets E n => (p.2.out)⁻¹ * bb p.1 := by
  refine ⟨fun ⟨p, r⟩ ⟨p', r'⟩ e => ?_, fun g => ?_⟩
  · have e0 : (r.out)⁻¹ * bb p = (r'.out)⁻¹ * bb p' := e
    have e1 : r'.out * (r.out)⁻¹ = bb p' * (bb p)⁻¹ := by
      have : (r.out)⁻¹ = (r'.out)⁻¹ * bb p' * (bb p)⁻¹ := by rw [← e0]; group
      rw [this]; group
    have e2 : r = r' := by
      rw [← Quotient.out_eq r, ← Quotient.out_eq r']
      refine Quotient.sound ?_
      show QuotientGroup.rightRel _ _ _
      rw [QuotientGroup.rightRel_apply, e1]
      exact mul_mem (bb_mem_rationalParabolic p') (inv_mem (bb_mem_rationalParabolic p))
    subst e2
    rw [bb_injective (mul_left_cancel e0)]
  · let q : RationalSiegelCosets E n := Quotient.mk _ g⁻¹
    have : QuotientGroup.rightRel (PΓ E n) g⁻¹ q.out := Quotient.exact (Quotient.out_eq q).symm
    rw [QuotientGroup.rightRel_apply, inv_inv] at this
    obtain ⟨p, hp⟩ := exists_bb_eq_of_mem_rationalParabolic this
    exact ⟨(p, q), by simp [hp]⟩
end UnitaryWhittaker.ParabolicIntegrationFormulas
namespace UnitaryWhittaker.UnitaryUnfolding
open UnitaryLift Hh ParabolicIntegrationFormulas
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
theorem tMeasH : TMeasH := by
  intro B E _ _ _ n hu hn _ μ D DN hμ hD hN μL ν FU κ hL hq hκ hκ1
  have hI : HasIwasawaDecomposition₂ (unitaryDatumH E n) := B.1 E _ _ _ hu
  have : μ.IsMulRightInvariant := ((B.2.2.2.1 E _ _ (unitaryDatumH E n) hu).2.2.2.1 μ hμ).1
  have := hq.1
  have X := dat hI hq
  have := countable_rational_siegelRadical (E := E) (n := n)
  have := countable_rational_gl_subgroup (E := E) (n := n) n
  have := countable_rational_gl_subgroup (E := E) (n := n) 0
  have := countable_of_le_rational (ΓH E n ⊓ EvenUnitaryBorelRadical n (AdeleRingProduct E)) inf_le_left
  have := sfH μ
  obtain ⟨c, c0, c1, hc⟩ := X.formula μ μL κ
  have h1 : ∀ k, ∀ l ∈ RankinSelbergTheory.ΓR E n k, adL l ^ (-(n : ℝ)) = 1 := fun k l hl => by
    obtain ⟨γ, -, rfl⟩ := ΓR_rat hl
    rw [adL_rational_eq_one, Real.one_rpow]
  refine ⟨c.toReal, ENNReal.toReal_pos c0 c1, fun DL hDL G hG hi => ?_, fun DL hDL G hG hi => ?_⟩
  · obtain ⟨D', m1, m2, m3⟩ := fd_one μ hD
    have hi' : Measurable (D'.indicator (1 : AdelicUnitaryNN E n → ℝ≥0∞)) := measurable_one.indicator m1
    let μ1 := Measure.sum fun q : RationalSiegelCosets E n => (μ.restrict D).map fun h => q.out.1 * h
    have l1 : ∀ g : AdelicUnitaryNN E n → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂μ1 = ∑' q : RationalSiegelCosets E n, ∫⁻ h in D, g (q.out.1 * h) ∂μ :=
      fun g hg => by
        rw [lintegral_sum_measure]
        exact tsum_congr fun q => lintegral_map hg (measurable_const_mul _)
    have l2 : ∫⁻ h in D, ∑' q : RationalSiegelCosets E n, ‖G (q.out.1 * h)‖ₑ ∂μ = ∫⁻ x, ‖G x‖ₑ ∂μ1 := by
      rw [l1 _ hG.enorm]
      exact lintegral_tsum fun q => (hG.enorm.comp (measurable_const_mul _)).aemeasurable
    obtain ⟨a, b⟩ := X.both hDL hq.2.1 (h1 n) hc c0 c1 (w := fun x => ∑' q : RationalSiegelCosets E n, D'.indicator 1 ((q.out.1)⁻¹ * x))
      (Measurable.ennreal_tsum fun q => hi'.comp (measurable_const_mul _)) μ1 (m3.mono fun x hx => by
        rw [← hx, ← (Equiv.ofBijective _ e1_bij).tsum_eq]
        refine Eq.trans ?_ ENNReal.tsum_prod'.symm
        exact tsum_congr fun p => tsum_congr fun q => by simp [bb, mul_assoc]) (fun g hg => by
        rw [l1 g hg]
        simp only [← ENNReal.tsum_mul_right]
        rw [lintegral_tsum (f := fun (q : RationalSiegelCosets E n) x => D'.indicator 1 ((q.out.1)⁻¹ * x) * g x)
          fun q => ((hi'.comp (measurable_const_mul _)).mul hg).aemeasurable]
        refine tsum_congr fun q => ?_
        rw [← Measure.restrict_congr_set m2, ← lintegral_indicator m1,
          ← lintegral_mul_left_eq_self (fun x => D'.indicator 1 ((q.out.1)⁻¹ * x) * g x) q.out.1]
        refine lintegral_congr fun x => ?_
        by_cases h : x ∈ D' <;> simp [h]) hG fun p x => hi _ (bb_mem_rationalParabolic p) x
    refine ⟨l2.trans a, fun fin => ?_⟩
    have fin' := fin
    rw [l2] at fin'
    rw [← b fin', integral_sum_measure ⟨hG.aestronglyMeasurable, fin'.lt_top⟩, integral_tsum (f := fun (q : RationalSiegelCosets E n) h => G (q.out.1 * h))
      (fun q => (hG.comp (measurable_const_mul _)).aestronglyMeasurable) (by rw [← l1 _ hG.enorm]; exact fin')]
    exact tsum_congr fun q => (integral_map (measurable_const_mul _).aemeasurable hG.aestronglyMeasurable).symm
  · obtain ⟨D', m1, m2, m3⟩ := fd_one μ hN
    obtain ⟨a, b⟩ := X.both hDL hq.2.1 (h1 0) hc c0 c1 (w := D'.indicator 1) (measurable_one.indicator m1) (μ.restrict DN)
      (m3.mono fun x hx => by rw [← hx, ← (Equiv.ofBijective _ e2_bij).tsum_eq]; rfl) (fun g hg => by
        rw [← Measure.restrict_congr_set m2, ← lintegral_indicator m1]
        refine lintegral_congr fun x => ?_
        by_cases h : x ∈ D' <;> simp [h]) hG fun p x => hi _ ⟨(bb p).2, bb_val_mem_NH p⟩ x
    exact ⟨a, fun fin => b fin.2.ne⟩
end UnitaryWhittaker.UnitaryUnfolding
