import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.ArchimedeanFactors
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
section
open NumberField Filter Complex
open scoped Topology Classical
noncomputable section
namespace TotallyRealFunctoriality.RealPlaceInduction
open AutomorphicRepresentationsGL hiding WBC
open BaseChangeAndInduction SymmetricPowerDeduction AutomorphicTensorProduct
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
abbrev gD (d : Ba.InducedArchimedeanData k n) (e : Ba.InducedArchimedeanData k m) : ℂ → ℂ := gP d.e d.u d.l d.z e.e e.u e.l e.z
abbrev IsInducedFromArchimedeanData (π : Cusp k (Fin n)) (d : Ba.InducedArchimedeanData k n) : Prop := RankinSelbergTheory.Ind π d.e d.u d.l d.z
theorem gl (hx : MbX) (L : GammaComparisonOverExtensions) {F : CharactersWithLocalConditions.Fld} [NumberField F] {I J : Type} [Fintype I] [Fintype J] (p : I → UnitaryCuspFormPair F) (q : J → UnitaryCuspFormPair F)
    (eul : ∀ᶠ v in cofinite, ∏ i, (p i).eul v = ∏ j, (q j).eul v) (χ : Hecke F) (uχ : UH χ)
    (d : ∀ i, Ba.InducedArchimedeanData (p i).K (p i).a.rk) (e : ∀ i, Ba.InducedArchimedeanData (p i).K (p i).b.rk)
    (d' : ∀ j, Ba.InducedArchimedeanData (q j).K (q j).a.rk) (e' : ∀ j, Ba.InducedArchimedeanData (q j).K (q j).b.rk)
    (hd : ∀ i, IsInducedFromArchimedeanData (p i).a.f (d i)) (he : ∀ i, IsInducedFromArchimedeanData ((p i).b.f.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (p i).le χ)) (e i))
    (hd' : ∀ j, IsInducedFromArchimedeanData (q j).a.f (d' j)) (he' : ∀ j, IsInducedFromArchimedeanData ((q j).b.f.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (q j).le χ)) (e' j)) :
    ∃ c : ℂ, c ≠ 0 ∧ MeromorphicEq (fun s => ∏ i, gD (d i) (e i) s) fun s => c * ∏ j, gD (d' j) (e' j) s := by
  obtain ⟨c, c0, -, -, hinf⟩ := L F I J p q eul
  have U : ∀ r : UnitaryCuspFormPair F, (r.b.f.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm r.le χ)).Unitary := fun r =>
    r.ub.tw (BaseChangeAndInduction.QuadraticBaseChangeDatum.hecke_unit (BaseChangeAndInduction.SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm r.le uχ))
  have E : ∀ r : UnitaryCuspFormPair F, ∃ x y : ℂ → ℂ, RankinSelbergTheory.Gam r.a.f (r.b.f.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm r.le χ)) x y := fun r => by
    obtain ⟨x, y, H⟩ := RankinSelbergTheory.Main.fe r.K _ _ r.a.f (r.b.f.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm r.le χ)) r.a.2 r.b.2 r.ua (U r)
    exact ⟨x, y, H _ _ r.ua (U r) (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
  choose x y h using fun i => E (p i)
  choose x' y' h' using fun j => E (q j)
  have idn := hinf χ x y x' y' uχ h h'
  have e1 : ∀ i, MeromorphicEq (x i / y i) (gD (d i) (e i)) := fun i =>
    hx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (p i).a.2 (p i).b.2 (p i).ua (U _) (hd i) (he i) (h i)
  have e2 : ∀ j, MeromorphicEq (x' j / y' j) (gD (d' j) (e' j)) := fun j =>
    hx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (q j).a.2 (q j).b.2 (q j).ua (U _) (hd' j) (he' j) (h' j)
  have ny : ∀ᶠ s in codiscrete ℂ, ∀ i, y i s ≠ 0 := eventually_all.2 fun i => AutomorphicTensorProduct.Ar.gam_ne (h i)
  have ny' : ∀ᶠ s in codiscrete ℂ, ∀ j, y' j s ≠ 0 := eventually_all.2 fun j => AutomorphicTensorProduct.Ar.gam_ne (h' j)
  refine ⟨(∏ᶠ v, c v)⁻¹, inv_ne_zero (BaseChangeAndInduction.Ar.finprod_ne c0), ?_⟩
  filter_upwards [MeromorphicEq.prod Finset.univ fun i _ => e1 i, MeromorphicEq.prod Finset.univ fun j _ => e2 j, ny, ny'] with s a b n n'
  rw [← a, ← b]
  simp only [Pi.div_apply, Finset.prod_div_distrib]
  have f0 := BaseChangeAndInduction.Ar.finprod_ne c0
  have a0 : (∏ i, y i s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => n i
  have b0 : (∏ j, y' j s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => n' j
  have := idn s
  field_simp
  linear_combination this
def chK (d : Ba.InducedArchimedeanData k n) (w : CP k) : Multiset (ℤ × ℂ) := Finset.univ.val.map fun i => (d.l w i, d.z w i)
theorem ind_all (π : Cusp k (Fin n)) : ∃ d : Ba.InducedArchimedeanData k n, IsInducedFromArchimedeanData π d ∧
    (∀ w, ∃ M : Rx.Bk, M.map Prod.fst = π.parR w ∧ Rx.chM d w = Rx.ex M) ∧ ∀ w, chK d w = π.parC w := by
  have h : ∀ w, HasRealParameter (jR w) π.1 (π.parR w) := fun w => (LocalHarmonicAnalysis.parR_iff π w _).2 rfl
  choose β a ε a0 a1 ha hM using h
  have hc : ∀ w, HasComplexParameter (jC w) π.1 (π.parC w) := fun w => (LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl
  choose b b1 hb hN using hc
  refine ⟨⟨fun w i => (Rx.cE (β w) (a w) (ε w) i).1, fun w i => (Rx.cE (β w) (a w) (ε w) i).2,
      fun w i => (b w i).1, fun w i => (b w i).2⟩,
    ⟨fun w => ⟨realStandardModule (β w) (a w) (ε w), ?_, Loc.realStandardModule_eq_span _ _ _ ▸ Loc.isLieKModule_span_standard, hM w⟩,
    fun w => ⟨_, le_rfl, Loc.isGK_span_prin, hN w⟩⟩, fun w => ?_, fun w => ?_⟩
  · show _ ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (Rx.cE (β w) (a w) (ε w) i).1 (Rx.cE (β w) (a w) (ε w) i).2)
    rw [← Rx.realInducingCharacter_eq₂]
    exact Submodule.span_mono fun _ h => h.1
  · refine ⟨Finset.univ.val.map fun b => (a w b, ε w b), ?_, ?_⟩
    · rw [Multiset.map_map, ha w]; rfl
    · show Finset.univ.val.map (fun i => (Rx.cE (β w) (a w) (ε w) i)) = _
      rw [Rx.fib (β w), Rx.ex]
      simp only [Multiset.bind, Multiset.map_map, Function.comp_def]
      exact congrArg _ (Multiset.map_congr rfl fun b _ => Rx.map_cE_filter_blk_eq_Ex _ _ _ (a0 w) b)
  · rw [hb w]; rfl
end TotallyRealFunctoriality.RealPlaceInduction
end
end
section
open NumberField Filter Complex
open scoped Topology
noncomputable section
namespace TotallyRealFunctoriality.RealPlaceInduction
open BaseChangeAndInduction SymmetricPowerDeduction
open Rx (Ch G tn Ex Bk ex gW ComplexGammaRatio IsProportional₂)
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
def H (P : Multiset (ℤ × ℂ)) (l : ℤ) (s : ℂ) : ℂ := (P.map fun c => gC (c.1 + l) c.2 s).prod
theorem realGamma_add_shift (e : ℕ) (u p s : ℂ) : gR e (u + p) s = gR e u (s + p) := by
  simp only [gR]
  rw [show s + (u + p) = s + p + u by ring, show 1 - s - (u + p) = 1 - (s + p) - u by ring]
theorem complexGamma_add_shift (l : ℤ) (u p s : ℂ) : gC l (u + p) s = gC l u (s + p) := by
  simp only [gC]
  rw [show s + (u + p) = s + p + u by ring, show 1 - s - (u + p) = 1 - (s + p) - u by ring]
theorem gammaQuotient_gR (e : ℕ) (u : ℂ) : IsQuotientOfEntire (gR e u) := by
  have d := RankinSelbergTheory.GodementJacquetArchimedean.differentiable_iR₂ e
  obtain ⟨s₀, h₀⟩ := ex_cod (Ba.eventually_codiscrete_dR_ne_zero e u)
  refine ⟨Ba.nR e u, Ba.realFactorDenominator e u, ⟨(d.comp (f := fun s => s + u) (by fun_prop)).const_mul _, 1 - s₀ - 2 * u, ?_⟩,
    ⟨d.comp (f := fun s => 1 - s - u) (by fun_prop), s₀, h₀⟩, fun s => rfl⟩
  refine mul_ne_zero (pow_ne_zero _ I_ne_zero) ?_
  rw [show 1 - s₀ - 2 * u + u = 1 - s₀ - u by ring]
  exact h₀
theorem gammaQuotient_gC (l : ℤ) (u : ℂ) : IsQuotientOfEntire (gC l u) := by
  have d := RankinSelbergTheory.GodementJacquetArchimedean.differentiable_iC_int l
  obtain ⟨s₀, h₀⟩ := ex_cod (Ba.eventually_codiscrete_dC_ne_zero l u)
  refine ⟨Ba.nC l u, Ba.dC l u, ⟨(d.comp (f := fun s => s + u) (by fun_prop)).const_mul _, 1 - s₀ - 2 * u, ?_⟩,
    ⟨d.comp (f := fun s => 1 - s - u) (by fun_prop), s₀, h₀⟩, fun s => rfl⟩
  refine mul_ne_zero (pow_ne_zero _ I_ne_zero) ?_
  rw [show 1 - s₀ - 2 * u + u = 1 - s₀ - u by ring]
  exact h₀
theorem gammaQuotient_G (P : Ch) (q : ℕ) : IsQuotientOfEntire (G P q) := IsQuotientOfEntire.mprod P fun c _ => gammaQuotient_gR _ _
theorem gammaQuotient_H (P : Multiset (ℤ × ℂ)) (l : ℤ) : IsQuotientOfEntire (H P l) := IsQuotientOfEntire.mprod P fun c _ => gammaQuotient_gC _ _
def tp (q : Ba.ArchimedeanDiscreteParameter k) (p : Ba.ArchimedeanContinuousParameter k) : Ba.InducedArchimedeanData k 1 := ⟨fun w _ => q.1 w, fun w _ => p.1 w, fun w _ => q.2 w, fun w _ => p.2 w⟩
theorem gD_tp_eq_prod_G_mul_prod_H (d : Ba.InducedArchimedeanData k n) (q : Ba.ArchimedeanDiscreteParameter k) (p : Ba.ArchimedeanContinuousParameter k) (s : ℂ) :
    gD d (tp q p) s = (∏ w, G (Rx.chM d w) (q.1 w) (s + p.1 w)) * ∏ w, H (chK d w) (q.2 w) (s + p.2 w) := by
  simp only [gD, gP, tp, Finset.univ_unique, Finset.prod_singleton, G, H, Rx.chM, chK, Multiset.map_map, Function.comp_def, realGamma_add_shift, complexGamma_add_shift]
  rfl
theorem meromorphicOrderAt_eq_of_isProportional {f g : ℂ → ℂ} (hf : IsQuotientOfEntire f) (h : IsProportional₂ f g) (x : ℂ) : meromorphicOrderAt g x = meromorphicOrderAt f x := by
  obtain ⟨c, c0, e⟩ := h
  have e' : MeromorphicEq g fun s => c⁻¹ * f s := by
    filter_upwards [e] with s a
    rw [a]; field_simp
  rw [e'.order x]
  have := (isMeromorphicNowhereLocallyZero_const (inv_ne_zero c0)).order_mul hf.mer x
  rw [this, meromorphicOrderAt_const]
  simp [c0]
theorem IsProportional.symm {f g : ℂ → ℂ} (h : IsProportional₂ f g) : IsProportional₂ g f := by
  obtain ⟨c, c0, e⟩ := h
  refine ⟨c⁻¹, inv_ne_zero c0, ?_⟩
  filter_upwards [e] with s a
  rw [a]; field_simp
theorem IsProportional.finprod {ι : Type} (A : Finset ι) {f g : ι → ℂ → ℂ} (h : ∀ i ∈ A, IsProportional₂ (f i) (g i)) :
    IsProportional₂ (fun s => ∏ i ∈ A, f i s) fun s => ∏ i ∈ A, g i s := IsProportional₂.mprod A.val h
theorem isProportional_complexGamma_Kc (l : ℤ) (u : ℂ) : IsProportional₂ (gC l u) (ComplexGammaRatio ((l.natAbs : ℂ) / 2) u) := by
  refine ⟨I ^ l.natAbs, pow_ne_zero _ I_ne_zero, MeromorphicEq.of_eq fun s => ?_⟩
  simp only [gC, RankinSelbergTheory.iC, ComplexGammaRatio]
  rw [mul_div_assoc, inv_div_inv]
theorem Pr_Kc_neg_half (m : ℕ) (U : ℂ) : IsProportional₂ (ComplexGammaRatio (-((m : ℂ) / 2)) U) (ComplexGammaRatio ((m : ℂ) / 2) U) := by
  refine ⟨(-1) ^ m, pow_ne_zero _ (by norm_num), ?_⟩
  filter_upwards [InductionCentralCharacter.sin_ev (U - (m : ℂ) / 2), InductionCentralCharacter.sin_ev (U + (m : ℂ) / 2)] with s a b
  set A := s + (U - (m : ℂ) / 2) with hA
  set B := s + (U + (m : ℂ) / 2) with hB
  have gA := InductionCentralCharacter.gammaComplex_mul_gammaComplex_one_sub₂ A
  have gB := InductionCentralCharacter.gammaComplex_mul_gammaComplex_one_sub₂ B
  have sn : Complex.sin (Real.pi * B) = (-1) ^ m * Complex.sin (Real.pi * A) := by
    rw [show (Real.pi : ℂ) * B = Real.pi * A + m * Real.pi by rw [hA, hB]; ring, Complex.sin_antiperiodic.add_nat_mul_eq m]
  have nA : Gammaℂ A ≠ 0 := fun e => by
    rw [e, zero_mul] at gA; exact (div_ne_zero two_ne_zero a) gA.symm
  have nB : Gammaℂ B ≠ 0 := fun e => by
    rw [e, zero_mul] at gB; exact (div_ne_zero two_ne_zero b) gB.symm
  simp only [ComplexGammaRatio]
  rw [show 1 - s - U + -((m : ℂ) / 2) = 1 - B by rw [hB]; ring, show s + U + -((m : ℂ) / 2) = A by rw [hA]; ring,
    show 1 - s - U + (m : ℂ) / 2 = 1 - A by rw [hA]; ring, show s + U + (m : ℂ) / 2 = B by rw [hB]; ring]
  have σ : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  field_simp
  have g2 : Gammaℂ A * Gammaℂ (1 - A) * Complex.sin (Real.pi * A) = 2 := by rw [gA]; field_simp
  have g3 : Gammaℂ B * Gammaℂ (1 - B) * Complex.sin (Real.pi * B) = 2 := by rw [gB]; field_simp
  rw [sn] at g3
  have a' : Complex.sin (Real.pi * A) ≠ 0 := a
  apply mul_left_cancel₀ a'
  linear_combination (-1) ^ m * g3 - (-1) ^ m * g2 - (Gammaℂ B * Gammaℂ (1 - B) * Complex.sin (Real.pi * A)) * σ
theorem Pr_Kc_natAbs_half (m : ℤ) (U : ℂ) : IsProportional₂ (ComplexGammaRatio ((m : ℂ) / 2) U) (ComplexGammaRatio ((m.natAbs : ℂ) / 2) U) := by
  rcases Int.natAbs_eq m with e | e
  · rw [e]; simpa using Rx.IsProportional₂.of_eq fun s => rfl
  · rw [e]
    simpa [neg_div] using Pr_Kc_neg_half m.natAbs U
end TotallyRealFunctoriality.RealPlaceInduction
end
end
