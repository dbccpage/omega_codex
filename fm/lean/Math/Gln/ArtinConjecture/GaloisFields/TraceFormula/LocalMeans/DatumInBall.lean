import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeans.ProductLimit
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.FiniteProductMean.Main
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_norm7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf ArtinGaloisProofs.FinitePlacesProduct ArtinGaloisProofs.LocalTraceVariables

theorem x_one_ne {B : Base} (W : TowerWithFamilies B) (hn : 1 ≤ W.n) (i : W.Fam) (p : B.P) : W.x i p 1 ≠ 0 := by
  have hdeg : (0 : ℝ) < (deg p : ℝ) := by exact_mod_cast PNat.pos _
  have hsq : (Real.sqrt (deg p) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hdeg).ne'
  unfold TowerWithFamilies.x
  refine div_ne_zero ?_ hsq
  have hN : (3 : ℝ) ≤ (2 * W.n + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 2 * W.n + 1)
  have hmu : ‖(mu p : ℂ)‖ ≤ 1 := by unfold mu; split_ifs <;> simp
  have htr : ‖W.tracePowerAtPrime i p 1‖ = (2 * W.n + 1 : ℕ) := by
    unfold TowerWithFamilies.tracePowerAtPrime
    split_ifs <;> simp [Matrix.trace_smul, Matrix.trace_one, smul_pow, norm_pow, Circle.norm_coe, map_ofNat] <;>
      norm_cast
  intro h0
  have : ‖W.tracePowerAtPrime i p 1‖ ≤ 1 := by
    have e : W.tracePowerAtPrime i p 1 = mu p := sub_eq_zero.mp h0
    rw [e]; exact hmu
  rw [htr] at this
  linarith

end ArtinGaloisProofs.a12_l7n_norm7

namespace ArtinGaloisProofs.a12_l7n_norm7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf ArtinGaloisProofs.FinitePlacesProduct ArtinGaloisProofs.LocalTraceVariables

theorem finprod_supp {B : Base} {M : Type} [CommMonoid M] (μ : B.P →₀ ℕ) (F : B.V → M)
    (hF : ∀ v, (∀ p ∈ μ.support, pl p ≠ v) → F v = 1) : ∏ᶠ v, F v = ∏ v ∈ μ.support.image pl, F v := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  by_contra h
  apply hv
  apply hF
  intro p hp hpv
  exact h (Finset.mem_image.mpr ⟨p, hp, hpv⟩)

theorem fact_local {B : Base} (W : TowerWithFamilies B) (hn : 1 ≤ W.n) (i : W.Fam) (μ : B.P →₀ ℕ)
    (f : ∀ v, grp W.n (B.split v) → ℂ)
    (hmono : ∀ x : W.K, ∏ᶠ v, f v (x v) = mono (fun p => W.x i p x) μ)
    (hone : ∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) (v₀ : B.V) :
    ∃ C : ℂ, ∀ y, f v₀ y = C * localMonomial W.n (B.split v₀) (W.ζ i v₀) (nuOf v₀ μ) y := by
  set Ps := μ.support.image pl
  have hPs : ∀ p ∈ μ.support, pl p ∈ Ps := fun p hp => Finset.mem_image_of_mem _ hp
  have hprod : ∀ x : W.K, ∏ v ∈ Ps, f v (x v) = ∏ v ∈ Ps, localMonomial W.n (B.split v) (W.ζ i v) (nuOf v μ) (x v) := by
    intro x
    rw [← finprod_supp μ (fun v => f v (x v)) (fun v hv => by rw [hone v hv]; rfl), hmono x, mono_eq W i Ps μ hPs x]
  by_cases h0 : v₀ ∈ Ps
  · set D := ∏ v ∈ Ps.erase v₀, f v 1
    set E := ∏ v ∈ Ps.erase v₀, localMonomial W.n (B.split v) (W.ζ i v) (nuOf v μ) 1
    have hy : ∀ y, f v₀ y * D = localMonomial W.n (B.split v₀) (W.ζ i v₀) (nuOf v₀ μ) y * E := by
      intro y
      have h := hprod (Pi.mulSingle v₀ y)
      rw [← Finset.mul_prod_erase Ps _ h0, ← Finset.mul_prod_erase Ps _ h0] at h
      simp only [Pi.mulSingle_eq_same] at h
      have e1 : ∀ v ∈ Ps.erase v₀, f v ((Pi.mulSingle v₀ y : W.K) v) = f v 1 := fun v hv => by
        rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hv)]
      have e2 : ∀ v ∈ Ps.erase v₀, localMonomial W.n (B.split v) (W.ζ i v) (nuOf v μ) ((Pi.mulSingle v₀ y : W.K) v) =
          localMonomial W.n (B.split v) (W.ζ i v) (nuOf v μ) 1 := fun v hv => by
        rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hv)]
      rw [Finset.prod_congr rfl e1, Finset.prod_congr rfl e2] at h
      exact h
    have hD : D ≠ 0 := by
      intro hD0
      have h1 := hy 1
      rw [hD0, mul_zero] at h1
      have h2 : mono (fun p => W.x i p 1) μ ≠ 0 := by
        unfold mono
        exact Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (x_one_ne W hn i p)
      apply h2
      rw [mono_eq W i Ps μ hPs 1, ← Finset.mul_prod_erase Ps _ h0]
      exact h1.symm
    refine ⟨E * D⁻¹, fun y => ?_⟩
    have := hy y
    field_simp
    linear_combination this
  · refine ⟨1, fun y => ?_⟩
    have hv : ∀ p ∈ μ.support, pl p ≠ v₀ := fun p hp hpv => h0 (hpv ▸ hPs p hp)
    rw [hone v₀ hv, one_mul]
    have hnu : nuOf v₀ μ = 0 := by
      ext sk
      simp only [nuOf, Finsupp.comapDomain_apply, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      exact hv _ (Finsupp.mem_support_iff.mpr hne) rfl
    rw [hnu]
    simp [localMonomial]
end ArtinGaloisProofs.a12_l7n_norm7


namespace ArtinGaloisProofs.a12_l7n_norm7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf ArtinGaloisProofs.FinitePlacesProduct ArtinGaloisProofs.LocalTraceVariables
open scoped ComplexConjugate

theorem loc_cont {B : Base} (W : TowerWithFamilies B) (R : ℕ) (hq : ∀ v, 2 ≤ B.q v)
    (hprob : ∀ v, IsProbabilityMeasure (W.hμ v)) (hinv : ∀ v, (W.hμ v).IsMulLeftInvariant)
    (hloc : ∀ (sp : Prop) (μ : Measure (grp W.n sp)), IsProbabilityMeasure μ → μ.IsMulLeftInvariant → ∀ ζ : Circle,
      ∃ (φ : ℕ → grp W.n sp → ℂ) (dg : ℕ → ℕ),
        (∀ j, Continuous (φ j)) ∧ (∀ j, ∃ C : ℝ, ∀ g, ‖φ j g‖ ≤ C) ∧
        (∀ j k, ∫ g, φ j g * conj (φ k g) ∂μ = if j = k then 1 else 0) ∧
        (∀ e, {j | dg j ≤ e}.Finite) ∧
        (∀ e, ∀ h ∈ LocPoly W.n sp (ζ : ℂ) e, ∀ j, e < dg j → ∫ g, h g * φ j g ∂μ = 0) ∧
        ∀ q : ℕ, 2 ≤ q → ∀ (m m' : ℕ) (A : Fin m → PlaceSide sp → Multiset ℂ) (B : Fin m' → PlaceSide sp → Multiset ℂ),
        (∀ s, ∑ a, (A a s).card ≤ R) → (∀ s, ∑ j, (B j s).card ≤ 2 * R) →
        (∀ a s, ∀ α ∈ A a s, ‖α‖ ≤ (q : ℝ) ^ (-th R)) → (∀ j s, ∀ β ∈ B j s, ‖β‖ ≤ (q : ℝ) ^ (-th (2 * R))) →
        ∃ c : ℕ → (Fin m → ℂ) × (Fin m' → ℂ) → ℂ, (∀ j, DifferentiableOn ℂ (c j) (Uset (th R) m m')) ∧
          (∀ z, Reg (th R) 0 z → ∀ e, ∀ h ∈ LocPoly W.n sp (ζ : ℂ) e,
            ∫ g, h g * LocalFactorOnLocalGroup W.n sp (ζ : ℂ) (PLc q A B z) g ∂μ = ∑' j, c j z * ∫ g, h g * φ j g ∂μ) ∧
          True)
    (i : W.Fam) (v : B.V) (hvS : v ∉ W.S) {m m' : ℕ} (π : Fin m → B.Form) (ρ : Fin m' → B.Form)
    (rA : Fin m → PlaceSide (B.split v) → Multiset ℂ) (rB : Fin m' → PlaceSide (B.split v) → Multiset ℂ)
    (cA : ∀ s, ∑ a, (rA a s).card ≤ R) (cB : ∀ s, ∑ j, (rB j s).card ≤ 2 * R)
    (hA2 : ∀ a s, ∀ α ∈ rA a s, ‖α‖ ≤ (B.q v : ℝ) ^ (-th R)) (hB2 : ∀ j s, ∀ β ∈ rB j s, ‖β‖ ≤ (B.q v : ℝ) ^ (-th (2 * R)))
    (hA : ∀ a (s : PlaceSide (B.split v)) (k : ℕ+), B.dat (π a) (mkP v s k) = ((rA a s).map (· ^ (k : ℕ))).sum / (Real.sqrt (k : ℕ) : ℂ))
    (hB : ∀ j (s : PlaceSide (B.split v)) (k : ℕ+), B.dat (ρ j) (mkP v s k) = ((rB j s).map (· ^ (k : ℕ))).sum / (Real.sqrt (k : ℕ) : ℂ))
    (h : grp W.n (B.split v) → ℂ) (e : ℕ) (hh : h ∈ LocPoly W.n (B.split v) (W.ζ i v : ℂ) e) (hhc : Continuous h) :
    ∃ F : (Fin m → ℂ) × (Fin m' → ℂ) → ℂ, DifferentiableOn ℂ F (Uset (th R) m m') ∧
      ∀ z, Reg (th R) 0 z → F z = ∫ g, h (g v) * LocalExponentialFactor₂ W i v (dz W π ρ z) g ∂W.μK := by
  have hb : ∀ w : B.V, BorelSpace (grp W.n (B.split w)) := fun w => ⟨rfl⟩
  obtain ⟨φ, dg, hφc, hφb, hon, hfd, horth, hrest⟩ := hloc (B.split v) (W.hμ v) (hprob v) (hinv v) (W.ζ i v)
  obtain ⟨c, hcd, hagr, -⟩ := hrest (B.q v) (hq v) m m' rA rB cA cB hA2 hB2
  set s := (hfd e).toFinset
  refine ⟨fun z => ∑ j ∈ s, c j z * ∫ y, h y * φ j y ∂W.hμ v, ?_, fun z hz => ?_⟩
  · exact DifferentiableOn.fun_sum fun j _ => (hcd j).mul_const _
  · have hcc := shiftedData_eq_localCoefficient W π ρ v hvS rA rB hA hB z
    have hsum := summable_norm_localCoefficient R _ (hq v) rA rB cA cB hA2 hB2 z hz
    have hζ : ‖(W.ζ i v : ℂ)‖ = 1 := Circle.norm_coe _
    have hVl : ∀ g : W.K, LocalExponentialFactor₂ W i v (dz W π ρ z) g = LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v) (PLc (B.q v) rA rB z) (g v) :=
      fun g => localFactor_eq_onLocalGroup W i v _ _ hcc g
    simp_rw [hVl]
    have hFc : Continuous fun y => h y * LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v) (PLc (B.q v) rA rB z) y :=
      hhc.mul (continuous_localFactorOnLocalGroup _ _ _ hζ _ hsum)
    have hmp := measurePreserving_eval_infinitePi W.hμ v
    have e1 : ∫ g, h (g v) * LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v) (PLc (B.q v) rA rB z) (g v) ∂W.μK =
        ∫ y, h y * LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v) (PLc (B.q v) rA rB z) y ∂W.hμ v := by
      have hi := integral_map (μ := Measure.infinitePi W.hμ) (φ := Function.eval v) hmp.measurable.aemeasurable
        (f := fun y => h y * LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v) (PLc (B.q v) rA rB z) y)
        (by rw [hmp.map_eq]; exact hFc.measurable.aestronglyMeasurable)
      rw [hmp.map_eq] at hi
      exact hi.symm
    rw [e1, hagr z hz e h hh]
    have key : ∀ j ∉ s, c j z * ∫ y, h y * φ j y ∂W.hμ v = 0 := by
      intro j hj
      have : e < dg j := by
        by_contra hle
        exact hj ((hfd e).mem_toFinset.mpr (not_lt.mp hle))
      rw [horth e h hh j this, mul_zero]
    rw [tsum_eq_sum key]
end ArtinGaloisProofs.a12_l7n_norm7


namespace ArtinGaloisProofs.a12_l7n_norm7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf ArtinGaloisProofs.FinitePlacesProduct ArtinGaloisProofs.LocalTraceVariables
open scoped ComplexConjugate

theorem mult_sub {β : Type} (h : β → ℂ) (hs : Summable fun v => ‖h v - 1‖) (s : Set β) :
    Multipliable fun x : s => h x := by
  have := multipliable_one_add_of_summable (f := fun x : s => h x - 1) (hs.subtype s)
  simpa using this

theorem prod_ident {B : Base} (W : TowerWithFamilies B) (hq : ∀ v, 2 ≤ B.q v) (hAx : Places.HasBoundedNormMultiplicity B.toPlaces)
    (hprob : ∀ v, IsProbabilityMeasure (W.hμ v)) (i : W.Fam) (μ : B.P →₀ ℕ)
    (f : ∀ v, grp W.n (B.split v) → ℂ)
    (hmono : ∀ x : W.K, ∏ᶠ v, f v (x v) = mono (fun p => W.x i p x) μ)
    (hone : ∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) (hfc : ∀ v, Continuous (f v))
    (l : ℝ) (hl : (len μ : ℝ) ≤ l) (a : B.P → ℂ)
    (hmeasV : ∀ v, Measurable (LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v) (fun s k => a (mkP v s k))))
    (hv : B.V → ℂ) (hstrip : ∀ v, hv v = ∫ g, f v (g v) * LocalExponentialFactor₂ W i v a g ∂W.μK)
    (hsum : Summable fun v => ‖hv v - 1‖)
    (hfact : W.placewiseMean i (fun g => mono (fun p => W.x i p g) μ) a =
      TruncatedProductMean W i l (fun g => mono (fun p => W.x i p g) μ) a * ∏' v : Big B l, LocalFactorMean W i v.1 a) :
    ∏' v, hv v = W.placewiseMean i (fun g => mono (fun p => W.x i p g) μ) a := by
  have hb : ∀ w : B.V, BorelSpace (grp W.n (B.split w)) := fun w => ⟨rfl⟩
  have hfin := fin_places hAx l
  set Pl := hfin.toFinset
  have hPl : ∀ v, v ∈ Pl ↔ (B.q v : ℝ) ≤ l := fun v => by simp [Pl]
  have hsm : ∀ v, l < (B.q v : ℝ) → f v = 1 := by
    intro v hv'
    apply hone
    intro p hp hpv
    have h1 := residueCard_place_le_norm p
    have h2 := norm_le_length_of_two_le hq μ p hp
    have : ((B.q (pl p) : ℕ) : ℝ) ≤ (len μ : ℝ) := by exact_mod_cast h1.trans h2
    rw [hpv] at this
    linarith
  have hvl : ∀ v (g : W.K), LocalExponentialFactor₂ W i v a g = LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v) (fun s k => a (mkP v s k)) (g v) :=
    fun v g => localFactor_eq_onLocalGroup W i v a _ (fun s k => rfl) g
  have hloc : ∀ v, hv v = ∫ y, f v y * LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v) (fun s k => a (mkP v s k)) y ∂W.hμ v := by
    intro v
    rw [hstrip v]
    simp_rw [hvl v]
    have hmp := measurePreserving_eval_infinitePi W.hμ v
    have hi := integral_map (μ := Measure.infinitePi W.hμ) (φ := Function.eval v) hmp.measurable.aemeasurable
      (f := fun y => f v y * LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v) (fun s k => a (mkP v s k)) y)
      (by rw [hmp.map_eq]; exact ((hfc v).measurable.mul (hmeasV v)).aestronglyMeasurable)
    rw [hmp.map_eq] at hi
    exact hi.symm
  have hFp : TruncatedProductMean W i l (fun g => mono (fun p => W.x i p g) μ) a = ∏ v ∈ Pl, hv v := by
    unfold TruncatedProductMean
    have e1 : ∀ g : W.K, mono (fun p => W.x i p g) μ * ∏ᶠ (v : B.V) (_ : (B.q v : ℝ) ≤ l), LocalExponentialFactor₂ W i v a g =
        ∏ v ∈ Pl, (fun v y => f v y * LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v) (fun s k => a (mkP v s k)) y) v (g v) := by
      intro g
      rw [← hmono g]
      have e2 : ∏ᶠ v, f v (g v) = ∏ v ∈ Pl, f v (g v) := by
        apply finprod_eq_prod_of_mulSupport_subset
        intro v hv'
        by_contra hvP
        apply hv'
        have : l < (B.q v : ℝ) := by
          by_contra hle
          exact hvP ((hPl v).mpr (not_lt.mp hle))
        simp [hsm v this]
      have e3 : ∏ᶠ (v : B.V) (_ : (B.q v : ℝ) ≤ l), LocalExponentialFactor₂ W i v a g = ∏ v ∈ Pl, LocalExponentialFactor₂ W i v a g :=
        finprod_mem_eq_finite_toFinset_prod _ hfin
      rw [e2, e3, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ => by rw [hvl v g]
    simp_rw [e1]
    unfold TowerWithFamilies.μK
    exact (int_prod W.hμ Pl (fun v y => f v y * LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v) (fun s k => a (mkP v s k)) y)
      (fun v => (hfc v).measurable.mul (hmeasV v))).trans (Finset.prod_congr rfl fun v _ => (hloc v).symm)
  have hBig : ∏' v : Big B l, LocalFactorMean W i v.1 a = ∏' v : Big B l, hv v.1 := by
    refine tprod_congr fun v => ?_
    rw [hstrip v.1, hsm v.1 v.2]
    simp [LocalFactorMean]
  have hsplit := Multipliable.tprod_mul_tprod_compl (f := hv) (s := (Pl : Set B.V)) (mult_sub hv hsum _)
    (mult_sub hv hsum _)
  rw [← hsplit, hfact, hFp, hBig, Finset.tprod_subtype']
  congr 1
  let e : Big B l ≃ ↥((Pl : Set B.V)ᶜ) := Equiv.subtypeEquivRight fun v => by
    simp only [Set.mem_compl_iff, Finset.mem_coe, hPl, not_le]
  exact (Equiv.tprod_eq e (fun v : ↥((Pl : Set B.V)ᶜ) => hv v.1)).symm
end ArtinGaloisProofs.a12_l7n_norm7


namespace ArtinGaloisProofs.a12_l7n_norm7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf ArtinGaloisProofs.FinitePlacesProduct ArtinGaloisProofs.LocalTraceVariables ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit
open scoped ComplexConjugate

theorem norm_sh_le {B : Base} (a : B.P → ℂ) (u : ℂ) (p : B.P) (hq : 1 ≤ nm p) :
    ‖sh a u p‖ = ‖a p‖ * (nm p : ℝ) ^ (-u.re) := by
  unfold sh
  rw [norm_mul]
  congr 1
  have hpos : (0 : ℝ) < (nm p : ℝ) := by exact_mod_cast (by omega : 0 < nm p)
  rw [show ((nm p : ℕ) : ℂ) = (((nm p : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  simp

theorem norm_dz_le_of_reg_zero {B : Base} (W : TowerWithFamilies B) (hq : ∀ v, 2 ≤ B.q v) {R : ℕ} (K₁ : ℝ) (hK : 0 ≤ K₁)
    (hdat : ∀ (π : B.Form) p, B.rank π ≤ R → ‖B.dat π p‖ ≤ K₁ * (nm p : ℝ) ^ (-th R))
    {m : ℕ} (π ρ : Fin m → B.Form) (hπ : ∀ a, B.rank (π a) ≤ R) (hρ : ∀ a, B.rank (ρ a) ≤ R)
    (ϑ' : ℝ) (hϑ' : ϑ' ≤ th R) (z : (Fin m → ℂ) × (Fin m → ℂ)) (hz : Reg (th R) 0 z) (p : B.P) :
    ‖dz W π ρ z p‖ ≤ (2 * m * K₁) * (nm p : ℝ) ^ (-ϑ' / 2) := by
  have hnm : 1 ≤ nm p := Nat.one_le_pow _ _ (by have := hq (pl p); omega)
  have hnmR : (1 : ℝ) ≤ nm p := by exact_mod_cast hnm
  have hth := th_pos R
  have hwd : ∀ σ : B.Form, B.rank σ ≤ R → ‖W.dat σ p‖ ≤ K₁ * (nm p : ℝ) ^ (-th R) := by
    intro σ hσ
    unfold TowerWithFamilies.dat off
    split_ifs
    · simp; positivity
    · exact hdat σ p hσ
  have hexp : (nm p : ℝ) ^ (-th R) * (nm p : ℝ) ^ (th R / 8) ≤ (nm p : ℝ) ^ (-ϑ' / 2) := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hnmR (by linarith)
  have hterm : ∀ (σ : B.Form) (u : ℂ), B.rank σ ≤ R → -(th R / 8) < u.re →
      ‖sh (W.dat σ) u p‖ ≤ K₁ * (nm p : ℝ) ^ (-ϑ' / 2) := by
    intro σ u hσ hu
    rw [norm_sh_le _ _ _ hnm]
    calc ‖W.dat σ p‖ * (nm p : ℝ) ^ (-u.re) ≤ (K₁ * (nm p : ℝ) ^ (-th R)) * (nm p : ℝ) ^ (th R / 8) :=
          mul_le_mul (hwd σ hσ) (Real.rpow_le_rpow_of_exponent_le hnmR (by linarith)) (by positivity) (by positivity)
      _ = K₁ * ((nm p : ℝ) ^ (-th R) * (nm p : ℝ) ^ (th R / 8)) := by ring
      _ ≤ K₁ * (nm p : ℝ) ^ (-ϑ' / 2) := mul_le_mul_of_nonneg_left hexp hK
  unfold dz
  simp only [Finset.sum_apply, Pi.sub_apply]
  calc ‖∑ j, sh (W.dat (ρ j)) (z.2 j) p - ∑ a, sh (W.dat (π a)) (z.1 a) p‖
      ≤ ∑ j, ‖sh (W.dat (ρ j)) (z.2 j) p‖ + ∑ a, ‖sh (W.dat (π a)) (z.1 a) p‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
    _ ≤ ∑ j : Fin m, K₁ * (nm p : ℝ) ^ (-ϑ' / 2) + ∑ a : Fin m, K₁ * (nm p : ℝ) ^ (-ϑ' / 2) := by
        refine add_le_add (Finset.sum_le_sum fun j _ => hterm _ _ (hρ j) ?_) (Finset.sum_le_sum fun a _ => hterm _ _ (hπ a) ?_)
        · have := hz.2 j; simp at this; linarith
        · have := hz.1 a; rw [abs_lt] at this; simp at this; linarith
    _ = (2 * m * K₁) * (nm p : ℝ) ^ (-ϑ' / 2) := by simp; ring
end ArtinGaloisProofs.a12_l7n_norm7
