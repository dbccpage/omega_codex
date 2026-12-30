import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.ExponentialSeriesMatching
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.ExponentialInequalities
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.QuotientForm
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.LogarithmLowerBound
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_as
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW
def GrowMain : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
  Module.finrank K L = 2 → ∀ (n : ℕ), 0 < n → ∀ ρ : AutomorphicRepresentationsGL.Cusp L (Fin n), ρ.Unitary → AutomorphicRepresentationsGL.Cen ρ.1 0 → ∀ ρ₀ : ℝ, 0 < ρ₀ →
    ∃ (S₀ : Finset (RankinSelbergTheory.Pl K)) (α : RankinSelbergTheory.Pl L → Fin n → ℂ), (∀ v ∉ S₀, ∀ w ∈ AutomorphicRepresentationsGL.placesOver₃ L v, AutomorphicRepresentationsGL.HeckeM (ρ.loc w) (α w)) ∧
      ∀ S' ⊇ S₀, ∃ (I M : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ I ∧ Differentiable ℂ M ∧
        (∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v : {v // v ∉ S'} =>
          (Polynomial.eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)) (CMBaseChange.asaiEulerPolynomial (AutomorphicRepresentationsGL.placesOver₃ L v.1) fun w => AutomorphicRepresentationsGL.ms (α w)))⁻¹) a ∧
          I s = M s * ((s - 1) * a)) ∧
        ∃ C : ℝ, 0 < C ∧ (∀ s : ℂ, -1 ≤ s.re → s.re ≤ 5 → ‖I s‖ ≤ C * Real.exp (‖s‖ ^ (3 / 2 : ℝ) / 128)) ∧
          ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 3 → ∃ r : ℝ, 0 < r ∧ r ≤ ρ₀ ∧
            ∀ z ∈ Metric.sphere s r, C⁻¹ * Real.exp (-‖z‖ ^ (3 / 2 : ℝ) / 128) ≤ ‖M z‖

section bridge
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (Tw : Tower2 k) (n : ℕ)

theorem bridge (hI : ArtinGalois.BaseChangeLemmaOfInputs.In) (hB41 : SatakeBoundAndDual) (hk : BaseField k) (π : Form k)
    (ρ : AutomorphicRepresentationsGL.Cusp k (Fin π.out.1.n)) (hU : ρ.Unitary)
    (hsat : ∀ (v : RamanujanSelberg.Pl k) (a : Multiset ℂ), RamanujanSelberg.Sat v π.out.1.φ a → (ρ.loc v).Sph ∧ RamanujanSelberg.satR ρ v = a)
    (S₀ : Finset (RankinSelbergTheory.Pl (NumberField.maximalRealSubfield k))) (α : RankinSelbergTheory.Pl k → Fin π.out.1.n → ℂ)
    (hα : ∀ v ∉ S₀, ∀ w ∈ AutomorphicRepresentationsGL.placesOver₃ k v, AutomorphicRepresentationsGL.HeckeM (ρ.loc w) (α w)) :
    ∃ (S' : Finset (RankinSelbergTheory.Pl (NumberField.maximalRealSubfield k))) (S : Finset (base T).V), S' ⊇ S₀ ∧
      ∀ u : ℂ, 1 < u.re → ∀ A, HasProd (fun v : {v // v ∉ S'} => (Polynomial.eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(1 + 2 * u)))
        (CMBaseChange.asaiEulerPolynomial (AutomorphicRepresentationsGL.placesOver₃ k v.1) fun w => AutomorphicRepresentationsGL.ms (α w)))⁻¹) A → A = Apm 1 (sh (off S ((W0 T Tw n gc).dat π)) u) := by
  have hN : ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm π.out.1 := π.out.2
  have h2 : Module.finrank (NumberField.maximalRealSubfield k) k = 2 := Algebra.IsQuadraticExtension.finrank_eq_two _ _
  obtain ⟨E⟩ := CyclicBaseChange.embAll (NumberField.maximalRealSubfield k) k h2
  have hae := E.ae
  have hsph : ∀ᶠ w : RamanujanSelberg.Pl k in Filter.cofinite, ∃ a, RamanujanSelberg.Sat w π.out.1.φ a := hN.1
  set B1 := (Filter.eventually_cofinite.1 hae).toFinset
  set B2 := (Filter.eventually_cofinite.1 hsph).toFinset.image
    (fun w : RamanujanSelberg.Pl k => w.under (NumberField.RingOfIntegers (NumberField.maximalRealSubfield k)))
  set B3 := (W0 T Tw n gc).S.image ArtinGaloisProofs.a12_as.ch
  set S' := S₀ ∪ B1 ∪ B2 ∪ B3 with hS'd
  set S : Finset (base T).V := S'.preimage ArtinGaloisProofs.a12_as.ch (ArtinGaloisProofs.a12_as.ch_injective₃.injOn) with hSd
  have hSS : ∀ w, ArtinGaloisProofs.a12_as.ch w ∈ S' ↔ w ∈ S := fun w => (Finset.mem_preimage).symm
  refine ⟨S', S, fun v hv => by simp [hS'd, hv], fun u hu A hA => ?_⟩
  set a := (W0 T Tw n gc).dat π with had
  obtain ⟨K₁, hK₁⟩ := dat_bound T gc Tw n hB41 hk ((base T).rank π)
  have hax : (base T).toPlaces.HasBoundedNormMultiplicity := ArtinGalois.PW.placeNormCount_holds k
  have hθ : 0 < th ((base T).rank π) := by unfold th; positivity
  have hb : ∀ p, ‖off S a p‖ ≤ K₁ * ((nm p : ℕ) : ℝ) ^ (-th ((base T).rank π)) :=
    fun p => (ArtinGaloisProofs.a12_as.norm_off_le S a p).trans (hK₁ π le_rfl p)
  obtain ⟨h1, h2'⟩ := ArtinGaloisProofs.a12_as.summable_asai_series hax (fun s hs => inSum_holds k s hs) (off S a) K₁ _ hθ hb u
    (by linarith)
  have hgood : ∀ v ∉ S', ∀ w ∈ AutomorphicRepresentationsGL.placesOver₃ k v, AutomorphicRepresentationsGL.ms (α w) = ArtinGalois.PW.roots π.out.1 w := by
    intro v hv w hw
    have hv0 : v ∉ S₀ := fun h => hv (by simp [hS'd, h])
    have hv2 : v ∉ B2 := fun h => hv (by simp [hS'd, h])
    have hwv : w.under (NumberField.RingOfIntegers (NumberField.maximalRealSubfield k)) = v := CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq.1 hw
    have hsw : ∃ a, RamanujanSelberg.Sat w π.out.1.φ a := by
      by_contra hn
      exact hv2 (Finset.mem_image.2 ⟨w, (Set.Finite.mem_toFinset _).2 hn, hwv⟩)
    have hr : ArtinGalois.PW.roots π.out.1 w = hsw.choose := by unfold ArtinGalois.PW.roots; rw [dif_pos hsw]
    rw [hr, ← (hsat w _ hsw.choose_spec).2]
    exact (AutomorphicTensorProduct.sat_of_hecke (hα v hv0 w hw)).symm
  have hJS : ∀ v ∉ S', ∀ w' ∈ AutomorphicRepresentationsGL.placesOver₃ k v, ∀ x ∈ ArtinGalois.PW.roots π.out.1 w', ‖x‖ ^ 2 < SymplecticTransfer.qv w' := by
    intro v hv w hw x hx
    rw [← hgood v hv w hw] at hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    have hv0 : v ∉ S₀ := fun h => hv (by simp [hS'd, h])
    set SL := S₀.biUnion (AutomorphicRepresentationsGL.placesOver₃ k) with hSL
    have hSat : RankinSelbergTheory.Sat ρ SL α := fun w' hw' => by
      have hv' : w'.under (NumberField.RingOfIntegers (NumberField.maximalRealSubfield k)) ∉ S₀ := fun h =>
        hw' (Finset.mem_biUnion.2 ⟨_, h, CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq.2 rfl⟩)
      exact hα _ hv' w' (CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq.2 rfl)
    have hwS : w ∉ SL := by
      intro h
      obtain ⟨v', hv', hw'⟩ := Finset.mem_biUnion.1 h
      have e1 := CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq.1 hw'
      have e2 := CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq.1 hw
      exact hv0 (e2 ▸ e1 ▸ hv')
    exact (hI.rs.js k π.out.1.n ρ SL α π.out.1.pos hU hSat).1 w hwS i
  have ha : ∀ p, pl p ∉ S → a p = ArtinGaloisProofs.a12_as.psum (ArtinGalois.PW.roots π.out.1 (wOf p)) (deg p) /
      (Real.sqrt ((deg p : ℝ) * (Ideal.absNorm (wOf p).asIdeal : ℝ) ^ deg p) : ℂ) := by
    intro p hp
    have hp3 : pl p ∉ (W0 T Tw n gc).S := fun h =>
      hp ((hSS _).1 (by simp only [hS'd, Finset.mem_union]; exact Or.inr (Finset.mem_image_of_mem _ h)))
    rw [had]
    simp only [ArtinGalois.AW.TowerWithFamilies.dat, ArtinGalois.AW.Places.off]
    rw [if_neg hp3]
    rfl
  have hcls : ∀ v ∉ S', CMBaseChange.Spl k v ∨ CMBaseChange.Ine k v := by
    intro v hv
    by_contra h
    exact hv (by simp only [hS'd, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr ((Set.Finite.mem_toFinset _).2 h))))
  have hG := ArtinGaloisProofs.a12_as.euler_global (ArtinGalois.PW.roots π.out.1) a S S' hSS ha hcls hJS u (by linarith) h1 h2'
  have hA' : HasProd (fun v : {v // v ∉ S'} => (Polynomial.eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(1 + 2 * u)))
      (CMBaseChange.asaiEulerPolynomial (AutomorphicRepresentationsGL.placesOver₃ k v.1) (ArtinGalois.PW.roots π.out.1)))⁻¹) A := by
    refine hA.congr_fun fun v => ?_
    rw [CMBaseChange.AsaiHolomorphy.asaiEulerPolynomial_congr (t := ArtinGalois.PW.roots π.out.1) (t' := fun w => AutomorphicRepresentationsGL.ms (α w)) (fun w hw => (hgood _ v.2 w hw).symm)]
  rw [hA'.unique hG, Apm_one_eq_exp_tsum (off S a) u h1 h2']
  rfl
end bridge

theorem asaiPlusGrowthQuotient_of (hG : GrowMain) : ArtinGalois.BaseChangeLemmaOfInputs.CenInf → AsaiPlusGrowthQuotient := by
  intro hC hI hSubgroupTreeOfCharts hB41 hTwA
  unfold ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk Tw n π
  have hN : ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm π.out.1 := π.out.2
  obtain ⟨ρ, hU, hc, hsat⟩ := centralExponent_zero_holds hC k π.out.1 hN
  set θ := th ((base T).rank π) with hθd
  have hθ : 0 < θ := by rw [hθd]; unfold th; positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθd, th, div_le_one (by positivity)]; nlinarith [sq_nonneg ((base T).rank π : ℝ)]
  have h2 : Module.finrank (NumberField.maximalRealSubfield k) k = 2 := Algebra.IsQuadraticExtension.finrank_eq_two _ _
  obtain ⟨S₀, α, hα, H⟩ := hG (NumberField.maximalRealSubfield k) k h2 π.out.1.n π.out.1.pos ρ hU hc (θ / 2)
    (by positivity)
  obtain ⟨S', S, hsub, hbr⟩ := bridge T gc Tw n hI hB41 hk π ρ hU hsat S₀ α hα
  obtain ⟨I, M, x₀, hI', hM', hrep, C, hC0, hIb, hMb⟩ := H S' hsub
  have hlin : Differentiable ℂ (fun u : ℂ => 1 + 2 * u) := (differentiable_const _).add (differentiable_id.const_mul _)
  refine ⟨S, fun u => I (1 + 2 * u), fun u => 2 * M (1 + 2 * u), (hI'.comp hlin).differentiableOn,
    ((hM'.comp hlin).const_mul _).differentiableOn, fun u hu => ?_, C * Real.exp 1, by positivity,
    fun u hu1 hu2 => ?_, fun u hu1 hu2 => ?_⟩
  ·
    obtain ⟨K₁, hK₁⟩ := dat_bound T gc Tw n hB41 hk ((base T).rank π)
    have hax : (base T).toPlaces.HasBoundedNormMultiplicity := ArtinGalois.PW.placeNormCount_holds k
    set a := off S ((W0 T Tw n gc).dat π)
    have ha : ∀ p, ‖a p‖ ≤ K₁ * ((nm p : ℕ) : ℝ) ^ (-th ((base T).rank π)) :=
      fun p => (ArtinGaloisProofs.a12_as.norm_off_le S _ p).trans (hK₁ π le_rfl p)
    have hA := ArtinGaloisProofs.a12_as.differentiableOn_asai_shift hax (fun s hs => inSum_holds k s hs) a K₁ _ hθ ha 1
    set U : Set ℂ := {u | 1 / 2 < u.re} with hUd
    have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hfa : AnalyticOnNhd ℂ (fun u => I (1 + 2 * u)) U := fun z _ => (hI'.comp hlin).analyticAt z
    have hga : AnalyticOnNhd ℂ (fun u => 2 * M (1 + 2 * u) * (u * Apm 1 (sh a u))) U :=
      ((((hM'.comp hlin).const_mul (2 : ℂ)).differentiableOn).mul (differentiableOn_id.mul hA)).analyticOnNhd hUo
    set z₀ : ℂ := ((max x₀ 1 + 1 : ℝ) : ℂ)
    have hz₀ : z₀ ∈ U := by
      show 1 / 2 < z₀.re
      simp only [z₀, Complex.ofReal_re]; linarith [le_max_right x₀ 1]
    have hev : (fun u => I (1 + 2 * u)) =ᶠ[nhds z₀] fun u => 2 * M (1 + 2 * u) * (u * Apm 1 (sh a u)) := by
      have : {u : ℂ | max x₀ 1 < u.re} ∈ nhds z₀ :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
          show max x₀ 1 < z₀.re; simp only [z₀, Complex.ofReal_re]; linarith)
      filter_upwards [this] with v hv
      have hv1 : 1 < v.re := lt_of_le_of_lt (le_max_right _ _) hv
      have hvx : x₀ < v.re := lt_of_le_of_lt (le_max_left _ _) hv
      obtain ⟨A, hAp, hIA⟩ := hrep (1 + 2 * v) (by simp; linarith)
      rw [hIA, hbr v hv1 A hAp]
      ring
    have := hfa.eqOn_of_preconnected_of_eventuallyEq hga (convex_halfSpace_re_gt (1 / 2)).isPreconnected hz₀ hev hu
    show I (1 + 2 * u) = 2 * M (1 + 2 * u) * (u * Apm 1 (sh a u))
    exact this
  ·
    have hs1 : -1 ≤ (1 + 2 * u).re := by simp; linarith
    have hs2 : (1 + 2 * u).re ≤ 5 := by simp; linarith
    have h1 := hIb (1 + 2 * u) hs1 hs2
    have h3 := ArtinGaloisProofs.a12_as.ineq_shift u
    calc ‖I (1 + 2 * u)‖ ≤ C * Real.exp (‖1 + 2 * u‖ ^ (3 / 2 : ℝ) / 128) := h1
      _ ≤ C * Real.exp (‖u‖ ^ (3 / 2 : ℝ) / 8 + 1) := by gcongr
      _ = C * Real.exp 1 * Real.exp (‖u‖ ^ (3 / 2 : ℝ) / 8) := by rw [Real.exp_add]; ring
  ·
    have hs1 : -1 ≤ (1 + 2 * u).re := by simp; linarith
    have hs2 : (1 + 2 * u).re ≤ 3 := by simp; linarith
    obtain ⟨r, hr, hrθ, hrM⟩ := hMb (1 + 2 * u) hs1 hs2
    refine ⟨r / 2, by positivity, by linarith, fun z hz => ?_⟩
    have hz' : 1 + 2 * z ∈ Metric.sphere (1 + 2 * u) r := by
      rw [Metric.mem_sphere, dist_eq_norm] at hz ⊢
      rw [show 1 + 2 * z - (1 + 2 * u) = 2 * (z - u) by ring, norm_mul]
      simp [hz]; ring
    have h1 := hrM _ hz'
    have h3 := ArtinGaloisProofs.a12_as.ineq_shift z
    have hE : Real.exp (-‖z‖ ^ (3 / 2 : ℝ) / 8 - 1) ≤ Real.exp (-‖1 + 2 * z‖ ^ (3 / 2 : ℝ) / 128) :=
      Real.exp_le_exp.2 (by linarith)
    rw [norm_mul]
    calc (C * Real.exp 1)⁻¹ * Real.exp (-‖z‖ ^ (3 / 2 : ℝ) / 8)
        = C⁻¹ * Real.exp (-‖z‖ ^ (3 / 2 : ℝ) / 8 - 1) := by
          rw [mul_inv, sub_eq_add_neg, Real.exp_add, Real.exp_neg]; ring
      _ ≤ C⁻¹ * Real.exp (-‖1 + 2 * z‖ ^ (3 / 2 : ℝ) / 128) := by gcongr
      _ ≤ ‖M (1 + 2 * z)‖ := h1
      _ ≤ ‖(2 : ℂ)‖ * ‖M (1 + 2 * z)‖ := by
          rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith [norm_nonneg (M (1 + 2 * z))]

theorem asaiGrowth_of_growMain (hG : GrowMain) : ArtinGalois.BaseChangeLemmaOfInputs.NAs2 :=
  fun hC => assembleE (partialAsaiPlusEntire_of_centralExponent centralExponent_zero_holds hC) (asaiPlusGrowthQuotient_of hG hC)

def GrowRep : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
  Module.finrank K L = 2 → ∀ (n : ℕ), 0 < n → ∀ ρ : AutomorphicRepresentationsGL.Cusp L (Fin n), ρ.Unitary → AutomorphicRepresentationsGL.Cen ρ.1 0 →
    ∃ (S₀ : Finset (RankinSelbergTheory.Pl K)) (α : RankinSelbergTheory.Pl L → Fin n → ℂ), (∀ v ∉ S₀, ∀ w ∈ AutomorphicRepresentationsGL.placesOver₃ L v, AutomorphicRepresentationsGL.HeckeM (ρ.loc w) (α w)) ∧
      ∀ S' ⊇ S₀, ∃ (I M : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ I ∧ Differentiable ℂ M ∧ (∃ s₁, M s₁ ≠ 0) ∧
        (∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v : {v // v ∉ S'} =>
          (Polynomial.eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)) (CMBaseChange.asaiEulerPolynomial (AutomorphicRepresentationsGL.placesOver₃ L v.1) fun w => AutomorphicRepresentationsGL.ms (α w)))⁻¹) a ∧
          I s = M s * ((s - 1) * a)) ∧
        ∃ C : ℝ, (∀ s : ℂ, -1 ≤ s.re → s.re ≤ 5 → ‖I s‖ ≤ C * (1 + ‖s‖) ^ C) ∧ ∀ s : ℂ, ‖M s‖ ≤ C * Real.exp (C * ‖s‖)

def MinMod : Prop := ∀ M : ℂ → ℂ, Differentiable ℂ M → (∃ s₁, M s₁ ≠ 0) →
  (∃ C : ℝ, ∀ s, ‖M s‖ ≤ C * Real.exp (C * ‖s‖)) → ∀ ρ₀ : ℝ, 0 < ρ₀ → ∃ C' : ℝ, 0 < C' ∧
    ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 3 → ∃ r : ℝ, 0 < r ∧ r ≤ ρ₀ ∧
      ∀ z ∈ Metric.sphere s r, C'⁻¹ * Real.exp (-‖z‖ ^ (3 / 2 : ℝ) / 128) ≤ ‖M z‖

theorem growMain_of (hR : GrowRep) (hM : MinMod) : GrowMain := by
  intro K L _ _ _ _ _ h2 n hn ρ hU hc ρ₀ hρ₀
  obtain ⟨S₀, α, hα, H⟩ := hR K L h2 n hn ρ hU hc
  refine ⟨S₀, α, hα, fun S' hS' => ?_⟩
  obtain ⟨I, M, x₀, hI, hM', hs₁, hrep, C, hIb, hMe⟩ := H S' hS'
  obtain ⟨C', hC', hcirc⟩ := hM M hM' hs₁ ⟨C, hMe⟩ ρ₀ hρ₀
  obtain ⟨K₀, hK₀, hpoly⟩ := ArtinGaloisProofs.a12_as.poly_le_exp (max C 0)
  refine ⟨I, M, x₀, hI, hM', hrep, max (max C 0 * K₀ + 1) C', by positivity, fun s h1 h2 => ?_, fun s h1 h2 => ?_⟩
  · have hb := hIb s h1 h2
    have hp := hpoly ‖s‖ (norm_nonneg _)
    calc ‖I s‖ ≤ C * (1 + ‖s‖) ^ C := hb
      _ ≤ max C 0 * (1 + ‖s‖) ^ max C 0 := by
          have h1s : 1 ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
          have := Real.rpow_le_rpow_of_exponent_le h1s (le_max_left C 0)
          have h0 : 0 ≤ (1 + ‖s‖) ^ C := by positivity
          calc C * (1 + ‖s‖) ^ C ≤ max C 0 * (1 + ‖s‖) ^ C := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
            _ ≤ _ := mul_le_mul_of_nonneg_left this (le_max_right _ _)
      _ ≤ max C 0 * (K₀ * Real.exp (‖s‖ ^ (3 / 2 : ℝ) / 128)) := mul_le_mul_of_nonneg_left hp (le_max_right _ _)
      _ ≤ max (max C 0 * K₀ + 1) C' * Real.exp (‖s‖ ^ (3 / 2 : ℝ) / 128) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) (by positivity)
  · obtain ⟨r, hr, hrρ, hz⟩ := hcirc s h1 h2
    refine ⟨r, hr, hrρ, fun z hzs => le_trans ?_ (hz z hzs)⟩
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hC' (le_max_right _ _)) (by positivity)

theorem asaiGrowth_of_growRep_of_minimumModulus (hR : GrowRep) (hM : MinMod) : ArtinGalois.BaseChangeLemmaOfInputs.NAs2 := asaiGrowth_of_growMain (growMain_of hR hM)

theorem growRep_holds : GrowRep := by
  intro K L _ _ _ _ _ h2 n hn ρ hU hc
  obtain ⟨E⟩ := CyclicBaseChange.embAll K L h2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨S, α, hα, H⟩ := ArtinGaloisProofs.a12_as.exists_quotient_growth_bounds E (π := ρ) hc
  exact ⟨S, α, hα, fun S' hS' => H S' hS'⟩

theorem asaiGrowth_of_minimumModulus (hM : MinMod) : ArtinGalois.BaseChangeLemmaOfInputs.NAs2 := asaiGrowth_of_growRep_of_minimumModulus growRep_holds hM
theorem minMod_holds : MinMod := fun M hM hs hC ρ₀ hρ₀ => by
  obtain ⟨C', hC', h⟩ := ArtinGaloisProofs.a12_as.minMod' M hM hs hC ρ₀ hρ₀
  exact ⟨C', hC', fun s _ _ => h s⟩

theorem asaiGrowth : ArtinGalois.BaseChangeLemmaOfInputs.NAs2 := asaiGrowth_of_minimumModulus minMod_holds
end ArtinGaloisProofs.a12_as
