import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.LocalDuality
import Gln.ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.Bracket
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField Complex Filter Polynomial ArtinSoluble ArtinSoluble.Z ArtinGalois ArtinGalois.Z ArtinGalois.ZZ
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CriticalFormFunctionalEquation₂

theorem main (hfl : AutomorphicRepresentation.FormLink) (hSL : AutomorphicRepresentation.SatLink) (hG : WeilDeligneDictionary.Operations) (hLLC : LocalCorrespondence.LLC) (hM : CompletedLFunctionResults.Main)
    (hDL : DualLoc) (hLink : Link) (hLW : LocWell) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) :
    CriticalFormFunctionalEquation := by
  intro π π' Φ S hty hΦ hdual hS
  have hT := totallyComplex_of_isType hty
  have hK := field_eq hdual.1
  obtain ⟨K', f', x', odd', sph', wts', inf'⟩ := π'
  simp only at hK
  subst hK
  let π' : Form := { K := π.K, f := f', x := x', odd := odd', sph := sph', weights := wts', inf := inf' }
  have hT' : IsOverTotallyComplexField π' := hT
  obtain ⟨ρ, φ, hR⟩ := hLink a ε r hL π hT
  obtain ⟨ρ', φ', hR'⟩ := hLink a ε r hL π' hT'
  obtain ⟨A, hc⟩ := (hM.2.2.1 π.K).1 1
  obtain ⟨χ, hχ⟩ := (hM.2.2.1 π.K).2.1 _ φ
  have hd : ∀ᶠ w in cofinite, ∃ b, π.euler w = ofRoots b ∧ π'.euler w = ofRoots (b.map (·⁻¹)) :=
    eventually_cofinite_of_almostAll₂ π.pl (fun _ => rfl) hdual.2
  have hpair : ∀ᶠ v in cofinite, ∃ b b', ρ.HasSatakeParameters v b ∧ ρ'.HasSatakeParameters v b' ∧ ‖b.prod‖ = 1 ∧ ‖b'.prod‖ = 1 ∧
      b'.map (· * ((LocalCorrespondence.lf v).q : ℂ) ^ (-(x' : ℂ))) = (b.map (· * ((LocalCorrespondence.lf v).q : ℂ) ^ (-(π.x : ℂ)))).map (·⁻¹) := by
    filter_upwards [euler_sat hSL hLW hL A hT hR, euler_sat (π := π') hSL hLW hL A hT' hR', hd]
      with v ⟨b, hb, h0, hp, he⟩ ⟨b', hb', h0', hp', he'⟩ ⟨c, hc1, hc2⟩
    refine ⟨b, b', hb, hb', hp, hp', ?_⟩
    have hq : ((LocalCorrespondence.lf v).q : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
    have nz : ∀ (b : Multiset ℂ) (y : ℂ), (0 : ℂ) ∉ b →
        (b.map (· * ((LocalCorrespondence.lf v).q : ℂ) ^ y)).filter (· ≠ 0) = b.map (· * ((LocalCorrespondence.lf v).q : ℂ) ^ y) := fun b y h => by
      refine Multiset.filter_eq_self.2 fun z hz => ?_
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hz
      exact mul_ne_zero (fun e => h (e ▸ hu)) (Complex.cpow_ne_zero_iff.2 (.inl hq))
    have e1 := ofRoots_inj (hc1.symm.trans he)
    have e2 := ofRoots_inj (hc2.symm.trans he')
    rw [nz _ _ h0] at e1
    rw [nz _ _ h0', Multiset.filter_map] at e2
    show b'.map (· * ((LocalCorrespondence.lf v).q : ℂ) ^ (-(π'.x : ℂ))) = _
    rw [← e2, ← e1]
    exact congrArg (Multiset.map _) (Multiset.filter_congr fun z _ => by simp)
  obtain ⟨hx, hlin⟩ := dual_key hDL hG hL π.x x' (Odd.pos π.odd) hR.cusp hR'.cusp hR.unit hR'.unit hR.par hR'.par hχ.1 hpair
  obtain ⟨E, E', hE, hE', hΛ, hε, hfe⟩ := exists_functional_equation_data hM hfl hL hR hty hΦ hT hχ A
  obtain ⟨hi, hi'⟩ := linvInf_diff (A := A) hR hχ.2 hΦ hty hT
  have he' : ∀ w s, (π'.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)) = CompletedLFunctionResults.InverseLocalLFactor₂ A χ (.inl w) (s + π'.x) := fun w s =>
    (euler_eq (π := π') hLW hT' hR' (A := A) w s).trans (hlin w _ (A.frob w) _)
  have hfin := finite_pl_image_of_isFinitePlaceSet π hS
  obtain ⟨hB, eB⟩ := bracket_side π A φ hE hi (euler_eq hLW hT hR) (fun s hs => ⟨(hΛ s hs).1, (hΛ s hs).2.2.1⟩) hfin
  obtain ⟨hB', eB'⟩ := bracket_side π' A χ hE' hi' he' (fun s hs => ⟨(hΛ s hs).2.1, (hΛ s hs).2.2.2⟩) (S := S) hfin
  refine ⟨hB, hB', ?_, ?_⟩
  · filter_upwards [Sum.inl_injective.tendsto_cofinite.eventually hε] with w hw
    funext s
    rw [local_epsilon_eq_parameter_epsilon hLLC hL hR hc, hw]
    rfl
  let Z : Set ℂ := (fun z => 1 - π.x - z) ⁻¹' {z | CompletedLFunctionResults.InfiniteLFactorInv A χ z = 0} ∪
    ⋃ v ∈ hfin.toFinset, (fun z => 1 - π.x - z) ⁻¹' {z | CompletedLFunctionResults.InverseLocalLFactor₂ A χ (.inl v) z = 0}
  have h2 : (1 : ℝ) < (2 : ℂ).re := by simp
  obtain ⟨-, h0⟩ := lam_split (hΛ 2 h2).2.1 (hΛ 2 h2).2.2.2 hfin
  have inj : Function.Injective fun z : ℂ => 1 - π.x - z := fun _ _ h => sub_right_injective h
  refine ⟨Z, ((countable_zero hi' (z₀ := 2) (Finset.prod_ne_zero_iff.2 fun w _ => h0 _)).preimage inj).union
    (Set.Countable.biUnion hfin.toFinset.countable_toSet fun v _ =>
      (countable_zero (differentiable_inverse_LFactor π' (he' v)) (h0 (.inl v))).preimage inj), fun s hs => ?_⟩
  simp only [Z, Set.mem_union, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_exists] at hs
  have e1 : 1 - (s + π.x) = 1 - π.x - s := by ring
  have e2 : 1 - s + (π'.x : ℂ) = 1 - π.x - s := by rw [show π'.x = -π.x from hx]; push_cast; ring
  show π.bracket S ∅ s = gamInf π Φ s * _ * _ * π'.bracket S ∅ (1 - s)
  rw [eB, eB', gamInf_eq hR hχ.2 hΦ hty hT ε A hc]
  simp only [side, finprod_mem_eq_finite_toFinset_prod _ hfin, gamma_eq hG hLLC hLW hL hT hR hχ.1 hc,
    local_epsilon_eq_parameter_epsilon hLLC hL hR hc, e1, e2]
  rw [hfe, eps_split hε hfin.toFinset, e1, hfin.coe_toFinset, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have n1 : CompletedLFunctionResults.InfiniteLFactorInv A χ (1 - π.x - s) ≠ 0 := hs.1
  have n2 : ∏ v ∈ hfin.toFinset, CompletedLFunctionResults.InverseLocalLFactor₂ A χ (.inl v) (1 - π.x - s) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v hv => hs.2 v hv
  field_simp
  rfl

end ArtinGaloisProofs.CriticalFormFunctionalEquation₂

theorem ArtinGalois.ZZ.functionalEquationOfExtra_holds : ArtinGalois.ZZ.FunctionalEquationOfExtra := by
  intro hx _ hLink hLW
  obtain ⟨hlent, -, -, -, -, hDL, -⟩ := hx
  obtain ⟨-, hchk, -, ⟨hLLC, -, -, -⟩, -, -, hM, -, -⟩ := hlent
  obtain ⟨⟨-, hfl, -, -⟩, ⟨-, -, hSL, -, -, -⟩, -, -, -, hXG, -⟩ := hchk
  obtain ⟨a, ε, r, hL⟩ := hLLC.2.2.1
  exact ArtinGaloisProofs.CriticalFormFunctionalEquation₂.main hfl hSL hXG.1 hLLC hM hDL hLink hLW hL
