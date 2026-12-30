import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.Reduction
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.GlobalEulerProduct
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.ArchimedeanScalarInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_as
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW
def PartialAsaiPlusEntire : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.AutomorphicAnalyticInputs.Tree → SatakeBoundAndDual → AsaiSignTwistExists → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc =>
  ∀ (Tw : Tower2 k) (n : ℕ) (π : Form k), ∃ (S : Finset (base T).V) (F : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ F ∧
    ∀ u : ℂ, x₀ < u.re → F u = u * Apm 1 (sh (off S ((W0 T Tw n gc).dat π)) u)

theorem partialAsaiPlusContinuation_of_entire (h : PartialAsaiPlusEntire) : PartialAsaiPlusContinuation := by
  intro hI hSubgroupTreeOfCharts hB41 hTwA
  unfold ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk Tw n π
  obtain ⟨S, F, x₀, hF, hFe⟩ := h hI hSubgroupTreeOfCharts hB41 hTwA k k' L K hS T gc hk Tw n π
  refine ⟨S, F, hF.differentiableOn, fun u hu => ?_⟩
  obtain ⟨K₁, hK₁⟩ := dat_bound T gc Tw n hB41 hk ((base T).rank π)
  have hax : (base T).toPlaces.HasBoundedNormMultiplicity := ArtinGalois.PW.placeNormCount_holds k
  have hθ : 0 < th ((base T).rank π) := by unfold th; positivity
  set a := off S ((W0 T Tw n gc).dat π)
  have ha : ∀ p, ‖a p‖ ≤ K₁ * ((nm p : ℕ) : ℝ) ^ (-th ((base T).rank π)) :=
    fun p => (ArtinGaloisProofs.a12_as.norm_off_le S _ p).trans (hK₁ π le_rfl p)
  have hA := ArtinGaloisProofs.a12_as.differentiableOn_asai_shift hax (fun s hs => inSum_holds k s hs) a K₁ _ hθ ha 1
  set U : Set ℂ := {u | 1 / 2 < u.re} with hUd
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hfa : AnalyticOnNhd ℂ F U := fun z _ => hF.analyticAt z
  have hga : AnalyticOnNhd ℂ (fun u => u * Apm 1 (sh a u)) U :=
    (differentiableOn_id.mul hA).analyticOnNhd hUo
  set z₀ : ℂ := ((max x₀ 1 + 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ U := by
    show 1 / 2 < z₀.re
    simp only [z₀, Complex.ofReal_re]; linarith [le_max_right x₀ 1]
  have hev : F =ᶠ[nhds z₀] fun u => u * Apm 1 (sh a u) := by
    have : {u : ℂ | x₀ < u.re} ∈ nhds z₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
        show x₀ < z₀.re; simp only [z₀, Complex.ofReal_re]; linarith [le_max_left x₀ 1])
    filter_upwards [this] with v hv using hFe v hv
  exact hfa.eqOn_of_preconnected_of_eventuallyEq hga (convex_halfSpace_re_gt (1 / 2)).isPreconnected hz₀ hev hu

theorem assembleE (hOff : PartialAsaiPlusEntire) (hGr : AsaiPlusGrowthQuotient) : ArtinGalois.BaseChangeLemmaOfInputs.GAs := assembleP (partialAsaiPlusContinuation_of_entire hOff) hGr

theorem assemble2 (hOff : ArtinGalois.BaseChangeLemmaOfInputs.CenInf → PartialAsaiPlusEntire) (hGr : AsaiPlusGrowthQuotient) : ArtinGalois.BaseChangeLemmaOfInputs.NAs2 :=
  fun hC => assembleE (hOff hC) hGr
def DnZ : Prop := ArtinGalois.BaseChangeLemmaOfInputs.CenInf → ∀ (k : Fld) [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k), ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm f →
  ∃ ρ : AutomorphicRepresentationsGL.Cusp k (Fin f.n), ρ.Unitary ∧ AutomorphicRepresentationsGL.Cen ρ.1 0 ∧
    ∀ (v : RamanujanSelberg.Pl k) (a : Multiset ℂ), RamanujanSelberg.Sat v f.φ a → (ρ.loc v).Sph ∧ RamanujanSelberg.satR ρ v = a

theorem Apm_one_eq_exp_tsum {B : Base} (b : B.P → ℂ) (u : ℂ)
    (h1 : Summable fun p => mu p * sh b u p / (Real.sqrt (deg p) : ℂ))
    (h2 : Summable fun p => sh b u p * sh b u (bar p)) :
    Apm 1 (sh b u) = Complex.exp (∑' p, (mu p * sh b u p / (Real.sqrt (deg p) : ℂ) + sh b u p * sh b u (bar p) / 2)) := by
  unfold Apm pr
  rw [h1.tsum_add (h2.div_const 2), tsum_div_const]
  simp

theorem partialAsaiPlusEntire_of_centralExponent (hD : DnZ) : ArtinGalois.BaseChangeLemmaOfInputs.CenInf → PartialAsaiPlusEntire := by
  intro hC hI hSubgroupTreeOfCharts hB41 hTwA
  unfold ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk Tw n π
  set f : RamanujanSelberg.Form k := π.out.1 with hfd
  have hN : ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm f := π.out.2
  obtain ⟨ρ, hU, hc, hsat⟩ := hD hC k f hN
  have h2 : Module.finrank (NumberField.maximalRealSubfield k) k = 2 := Algebra.IsQuadraticExtension.finrank_eq_two _ _
  obtain ⟨S₀, α, hα, H⟩ := ArtinGaloisProofs.a12_as.main_cont h2 f.pos ρ hc
  obtain ⟨E⟩ := CyclicBaseChange.embAll (NumberField.maximalRealSubfield k) k h2
  have hae := E.ae
  have hsph : ∀ᶠ w : RamanujanSelberg.Pl k in Filter.cofinite, ∃ a, RamanujanSelberg.Sat w f.φ a := hN.1
  set B1 := (Filter.eventually_cofinite.1 hae).toFinset
  set B2 := (Filter.eventually_cofinite.1 hsph).toFinset.image
    (fun w : RamanujanSelberg.Pl k => w.under (NumberField.RingOfIntegers (NumberField.maximalRealSubfield k)))
  set B3 := (W0 T Tw n gc).S.image ArtinGaloisProofs.a12_as.ch
  set S' := S₀ ∪ B1 ∪ B2 ∪ B3 with hS'd
  set S : Finset (base T).V := S'.preimage ArtinGaloisProofs.a12_as.ch (ArtinGaloisProofs.a12_as.ch_injective₃.injOn) with hSd
  have hSS : ∀ w, ArtinGaloisProofs.a12_as.ch w ∈ S' ↔ w ∈ S := fun w => (Finset.mem_preimage).symm
  have hsub : S' ⊇ S₀ := fun v hv => by simp [hS'd, hv]
  obtain ⟨f₀, x₀, hf₀, hp⟩ := H S' hsub
  refine ⟨S, fun u => f₀ (1 + 2 * u) / 2, max 1 x₀,
    (hf₀.comp ((differentiable_const _).add (differentiable_id.const_mul _))).div_const _, fun u hu => ?_⟩
  have hu1 : 1 < u.re := lt_of_le_of_lt (le_max_left _ _) hu
  have hux : x₀ < u.re := lt_of_le_of_lt (le_max_right _ _) hu
  obtain ⟨A, hA, hfA⟩ := hp (1 + 2 * u) (by simp; linarith)
  set a := (W0 T Tw n gc).dat π with had
  obtain ⟨K₁, hK₁⟩ := dat_bound T gc Tw n hB41 hk ((base T).rank π)
  have hax : (base T).toPlaces.HasBoundedNormMultiplicity := ArtinGalois.PW.placeNormCount_holds k
  have hθ : 0 < th ((base T).rank π) := by unfold th; positivity
  have hb : ∀ p, ‖off S a p‖ ≤ K₁ * ((nm p : ℕ) : ℝ) ^ (-th ((base T).rank π)) :=
    fun p => (ArtinGaloisProofs.a12_as.norm_off_le S a p).trans (hK₁ π le_rfl p)
  obtain ⟨h1, h2'⟩ := ArtinGaloisProofs.a12_as.summable_asai_series hax (fun s hs => inSum_holds k s hs) (off S a) K₁ _ hθ hb u
    (by linarith)
  have hgood : ∀ v ∉ S', ∀ w ∈ AutomorphicRepresentationsGL.placesOver₃ k v, AutomorphicRepresentationsGL.ms (α w) = ArtinGalois.PW.roots f w := by
    intro v hv w hw
    have hv0 : v ∉ S₀ := fun h => hv (by simp [hS'd, h])
    have hv2 : v ∉ B2 := fun h => hv (by simp [hS'd, h])
    have hwv : w.under (NumberField.RingOfIntegers (NumberField.maximalRealSubfield k)) = v := CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq.1 hw
    have hsw : ∃ a, RamanujanSelberg.Sat w f.φ a := by
      by_contra hn
      exact hv2 (Finset.mem_image.2 ⟨w, (Set.Finite.mem_toFinset _).2 hn, hwv⟩)
    have hr : ArtinGalois.PW.roots f w = hsw.choose := by unfold ArtinGalois.PW.roots; rw [dif_pos hsw]
    rw [hr, ← (hsat w _ hsw.choose_spec).2]
    exact (AutomorphicTensorProduct.sat_of_hecke (hα v hv0 w hw)).symm
  have hJS : ∀ v ∉ S', ∀ w' ∈ AutomorphicRepresentationsGL.placesOver₃ k v, ∀ x ∈ ArtinGalois.PW.roots f w', ‖x‖ ^ 2 < SymplecticTransfer.qv w' := by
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
    exact (hI.rs.js k f.n ρ SL α f.pos hU hSat).1 w hwS i
  have ha : ∀ p, pl p ∉ S → a p = ArtinGaloisProofs.a12_as.psum (ArtinGalois.PW.roots f (wOf p)) (deg p) /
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
  have hG := ArtinGaloisProofs.a12_as.euler_global (ArtinGalois.PW.roots f) a S S' hSS ha hcls hJS u (by linarith) h1 h2'
  have hA' : HasProd (fun v : {v // v ∉ S'} => (Polynomial.eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(1 + 2 * u)))
      (CMBaseChange.asaiEulerPolynomial (AutomorphicRepresentationsGL.placesOver₃ k v.1) (ArtinGalois.PW.roots f)))⁻¹) A := by
    refine hA.congr_fun fun v => ?_
    rw [CMBaseChange.AsaiHolomorphy.asaiEulerPolynomial_congr (t := ArtinGalois.PW.roots f) (t' := fun w => AutomorphicRepresentationsGL.ms (α w)) (fun w hw => (hgood _ v.2 w hw).symm)]
  have hAeq := hA'.unique hG
  show f₀ (1 + 2 * u) / 2 = u * Apm 1 (sh (off S a) u)
  rw [hfA, hAeq, Apm_one_eq_exp_tsum (off S a) u h1 h2']
  have e : (∑' p : (places k).P, ArtinGaloisProofs.a12_as.Tm (off S a) u p) = ∑' p : (base T).P,
      (mu p * sh (off S a) u p / (Real.sqrt (deg p) : ℂ) + sh (off S a) u p * sh (off S a) u (bar p) / 2) := rfl
  rw [e]
  ring

theorem assemble3 (hD : DnZ) (hGr : AsaiPlusGrowthQuotient) : ArtinGalois.BaseChangeLemmaOfInputs.NAs2 := assemble2 (partialAsaiPlusEntire_of_centralExponent hD) hGr
theorem centralExponent_zero_holds : DnZ := by
  intro hC k _ _ f hN
  obtain ⟨π, e, s, he, hs0, hcs, hcs', hl⟩ := ArtinGaloisProofs.a12_as.dn_cen k f
  have hd := fun v => RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k f.n f.φ π v hl
  obtain ⟨g0, hg0⟩ : ∃ g, f.φ g ≠ 0 := by
    by_contra h
    push Not at h
    exact f.cusp.ne (funext h)
  have hexp : ∀ t : ℝ, Complex.exp (s * t) = 1 := by
    intro t
    have h1 := hcs' (fun x => f.φ (e.symm x)) (Submodule.mem_span_singleton_self _) t (e g0)
    simp only [map_mul] at h1
    rw [e.symm_apply_apply] at h1
    rw [ArtinGaloisProofs.a12_as.cen_triv hC k f hN.1 hN.2 e he t g0] at h1
    have h2 : (Complex.exp (s * t) - 1) * f.φ g0 = 0 := by rw [sub_mul, ← h1]; ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hg0)
  have hs : s = 0 := by
    set y := s.im with hy
    have hsi : s = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [hs0, hy]
    by_contra hne
    have him : y ≠ 0 := fun h => hne (by rw [hsi, h]; simp)
    have him' : (y : ℂ) ≠ 0 := by exact_mod_cast him
    have key : s * ((Real.pi / y : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      rw [hsi]
      push_cast; field_simp
    have := hexp (Real.pi / y)
    rw [key, Complex.exp_pi_mul_I] at this
    norm_num at this
  subst hs
  exact ⟨π, ⟨0, by simp, hcs⟩, hcs, fun v a h => (hd v).1 a h⟩

theorem assemble4 (hGr : AsaiPlusGrowthQuotient) : ArtinGalois.BaseChangeLemmaOfInputs.NAs2 := assemble3 centralExponent_zero_holds hGr

end ArtinGaloisProofs.a12_as
