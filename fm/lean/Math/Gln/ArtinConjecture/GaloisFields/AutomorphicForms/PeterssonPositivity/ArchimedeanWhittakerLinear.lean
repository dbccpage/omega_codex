import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.WhittakerFunctional
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.StatementComparison
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestArchimedean
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz
variable {k : Fld} [NumberField k] [IsCMField k]

theorem memEx {Tw : Tower2 k} {n : ℕ} (hN : Tw.N = 2 * n + 1) {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i) :
    ∃ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsFormOfMember τ φ := by
  obtain ⟨t, ht, hF⟩ := i.2.2
  have h1 : τ.1 ∈ i.2.1 := τ.2.1
  have h2 := (Set.ext_iff.1 hF τ.1).1 h1
  obtain ⟨f, hf⟩ := h2.1
  obtain ⟨m, pos, φ, hφ⟩ := f
  have hm : m = 2 * n + 1 := hf.1.1.trans hN
  subst hm
  exact ⟨φ, hφ, hf⟩

theorem sp_eq {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i} {f f' : RamanujanSelberg.G k (2 * n + 1) → ℂ}
    (h : IsFormOfMember τ f) (h' : IsFormOfMember τ f') : ArtinGalois.Aut.SatakeSpan f = ArtinGalois.Aut.SatakeSpan f' := by
  obtain ⟨hf, hm⟩ := h
  obtain ⟨hf', hm'⟩ := h'
  have hs : ArtinGalois.Aut.Sph f := hm.1.2.2.1
  have hs' : ArtinGalois.Aut.Sph f' := hm'.1.2.2.1
  have key : ∀ᶠ u in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u f a ↔ RamanujanSelberg.Sat u f' a := by
    have hfin : (↑Tw.S : Set (RamanujanSelberg.Pl k)).Finite := Tw.S.finite_toSet
    filter_upwards [hfin.compl_mem_cofinite] with u hu a
    have hu' : u ∉ Tw.S := hu
    have t1 : RamanujanSelberg.Sat u f (τ.1 ⟨u, hu'⟩) := hm.2.2.1 ⟨u, hu'⟩
    have t2 : RamanujanSelberg.Sat u f' (τ.1 ⟨u, hu'⟩) := hm'.2.2.1 ⟨u, hu'⟩
    constructor
    · intro ha
      rw [AutomorphyLifting.SplitPrimesAndLiftingRestatement.sat_unique hf ha t1]; exact t2
    · intro ha
      rw [AutomorphyLifting.SplitPrimesAndLiftingRestatement.sat_unique hf' ha t2]; exact t1
  unfold ArtinGalois.Aut.SatakeSpan
  congr 1
  ext ψ
  constructor
  · rintro ⟨_, hc, hev⟩
    refine ⟨hs', hc, ?_⟩
    filter_upwards [hev, key] with u h1 h2 a ha
    exact h1 a ((h2 a).2 ha)
  · rintro ⟨_, hc, hev⟩
    refine ⟨hs, hc, ?_⟩
    filter_upwards [hev, key] with u h1 h2 a ha
    exact h1 a ((h2 a).1 ha)

theorem inSp_sub_smul {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i} {φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ} (a : ℂ)
    (h : IsVectorOfMember τ φ) (h' : IsVectorOfMember τ φ') : IsVectorOfMember τ (φ - a • φ') := by
  obtain ⟨f, hf, hφ⟩ := h
  obtain ⟨f', hf', hφ'⟩ := h'
  rw [sp_eq hf' hf] at hφ'
  exact ⟨f, hf, Submodule.sub_mem _ hφ (Submodule.smul_mem _ a hφ')⟩

theorem inSp_zero_function {Tw : Tower2 k} {n : ℕ} (hN : Tw.N = 2 * n + 1) {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i) :
    IsVectorOfMember τ (0 : RamanujanSelberg.G k (2 * n + 1) → ℂ) := by
  obtain ⟨φ, hφ⟩ := memEx hN τ
  exact ⟨φ, hφ, Submodule.zero_mem _⟩

theorem kFinite_zero₂ {N : ℕ} : IsArchimedeanKFinite (0 : RamanujanSelberg.G k N → ℂ) := by
  intro w
  have : Submodule.span ℂ {f : RamanujanSelberg.G k N → ℂ | ∃ u : GL (Fin N) ℂ,
      (u : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ f = fun x => (0 : RamanujanSelberg.G k N → ℂ) (x * complexPlaceInclusion₂ w u)} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro f ⟨u, -, rfl⟩
    rfl
  rw [this]
  infer_instance

theorem kFin_sub_smul {N : ℕ} {φ φ' : RamanujanSelberg.G k N → ℂ} (a : ℂ) (h : IsArchimedeanKFinite φ) (h' : IsArchimedeanKFinite φ') : IsArchimedeanKFinite (φ - a • φ') := by
  intro w
  have := h w
  have := h' w
  have hle : Submodule.span ℂ {f : RamanujanSelberg.G k N → ℂ | ∃ u : GL (Fin N) ℂ,
      (u : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ f = fun x => (φ - a • φ') (x * complexPlaceInclusion₂ w u)} ≤
    Submodule.span ℂ {f : RamanujanSelberg.G k N → ℂ | ∃ u : GL (Fin N) ℂ,
      (u : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ f = fun x => φ (x * complexPlaceInclusion₂ w u)} ⊔
    Submodule.span ℂ {f : RamanujanSelberg.G k N → ℂ | ∃ u : GL (Fin N) ℂ,
      (u : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ f = fun x => φ' (x * complexPlaceInclusion₂ w u)} := by
    refine Submodule.span_le.2 ?_
    rintro f ⟨u, hu, rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨u, hu, rfl⟩))
      (Submodule.smul_mem _ a (Submodule.mem_sup_right (Submodule.subset_span ⟨u, hu, rfl⟩)))
  exact Submodule.finiteDimensional_of_le hle
theorem goodE_zero {N : ℕ} (E₀ : Finset (places k).V) : IsKFiniteUnramifiedOff E₀ (0 : RamanujanSelberg.G k N → ℂ) := by
  refine ⟨kFinite_zero₂, fun _ _ _ _ _ => rfl, fun _ _ _ _ => ⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩⟩

theorem goodE_sub {N : ℕ} {E₀ : Finset (places k).V} {φ φ' : RamanujanSelberg.G k N → ℂ} (a : ℂ) (h : IsKFiniteUnramifiedOff E₀ φ) (h' : IsKFiniteUnramifiedOff E₀ φ') :
    IsKFiniteUnramifiedOff E₀ (φ - a • φ') := by
  obtain ⟨k1, o1, e1⟩ := h
  obtain ⟨k2, o2, e2⟩ := h'
  refine ⟨kFin_sub_smul a k1 k2, fun w hw x hx y => ?_, fun v hv w hw => ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, o1 w hw x hx y, o2 w hw x hx y]
  · obtain ⟨U, hU, hU'⟩ := e1 v hv w hw
    obtain ⟨U', hV, hV'⟩ := e2 v hv w hw
    refine ⟨U ⊓ U', by rw [Subgroup.coe_inf]; exact hU.inter hV, fun x hx y => ?_⟩
    simp only [Pi.sub_apply, Pi.smul_apply, hU' x hx.1 y, hV' x hx.2 y]

theorem whittakerCoeff_zero₂ (g : GlobalChoices k) {N : ℕ} (x : RamanujanSelberg.G k N) : (g.Z N).WhittakerCoefficientAt (0 : RamanujanSelberg.G k N → ℂ) x = 0 := by
  simp [Fix.WhittakerCoefficientAt]

end ArtinGaloisProofs.MeanTestArchimedean

namespace ArtinGaloisProofs.MeanTestArchimedean
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz
variable {k : Fld} [NumberField k] [IsCMField k]

theorem continuous_and_bounded_of_mem_automorphicSpace {n : ℕ} (f : RamanujanSelberg.G k (2 * n + 1) → ℂ) {ψ : RamanujanSelberg.G k (2 * n + 1) → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan f) :
    Continuous ψ ∧ ∃ C, ∀ x, ‖ψ x‖ ≤ C := by
  induction hψ using Submodule.span_induction with
  | mem x hx => exact ⟨hx.2.1.cont, hx.2.1.bdd⟩
  | zero => exact ⟨continuous_const, 0, fun _ => by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨c1, C1, b1⟩ := h1
    obtain ⟨c2, C2, b2⟩ := h2
    exact ⟨c1.add c2, C1 + C2, fun z => (norm_add_le _ _).trans (add_le_add (b1 z) (b2 z))⟩
  | smul a x _ h1 =>
    obtain ⟨c1, C1, b1⟩ := h1
    refine ⟨c1.const_smul a, ‖a‖ * C1, fun z => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (b1 z) (norm_nonneg _)

instance borelSpace_unipotentAdelic_implicit {r : ℕ} : BorelSpace (AdelicUpperUnipotent k r) := ⟨rfl⟩

theorem chi_cont {r : ℕ} (Z : Fix k r) : Continuous fun u : AdelicUpperUnipotent k r => (Z.χ u.1)⁻¹ := by
  refine Continuous.inv₀ ?_ (fun u => by simp [Fix.χ])
  unfold Fix.χ
  refine continuous_subtype_val.comp (Z.cont.comp ?_)
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split_ifs
  · exact ((Units.continuous_val (M := Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))).comp continuous_subtype_val).matrix_elem i j
  · exact continuous_const

theorem integrableOn_whittakerIntegrand₂ {r : ℕ} (Z : Fix k r) {ψ : RamanujanSelberg.G k r → ℂ} (hc : Continuous ψ) (hb : ∃ C, ∀ x, ‖ψ x‖ ≤ C) (x : RamanujanSelberg.G k r) :
    IntegrableOn (fun u : AdelicUpperUnipotent k r => ψ (u.1 * x) * (Z.χ u.1)⁻¹) Z.DU Z.μU := by
  obtain ⟨C, hC⟩ := hb
  refine Measure.integrableOn_of_bounded (M := C) (by rw [Z.one]; exact ENNReal.one_ne_top) ?_ ?_
  · exact ((hc.comp (continuous_subtype_val.mul continuous_const)).mul (chi_cont Z)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u => ?_
    simp only [norm_mul, norm_inv, Fix.χ, Circle.norm_coe, inv_one, mul_one]
    exact hC _

end ArtinGaloisProofs.MeanTestArchimedean

namespace ArtinGaloisProofs.MeanTestArchimedean
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz
variable {k : Fld} [NumberField k] [IsCMField k]

theorem whittakerCoeff_sub_smul (g : GlobalChoices k) {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i} {φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ}
    (a : ℂ) (h : IsVectorOfMember τ φ) (h' : IsVectorOfMember τ φ') (x : RamanujanSelberg.G k (2 * n + 1)) :
    (g.Z (2 * n + 1)).WhittakerCoefficientAt (φ - a • φ') x = (g.Z (2 * n + 1)).WhittakerCoefficientAt φ x - a * (g.Z (2 * n + 1)).WhittakerCoefficientAt φ' x := by
  obtain ⟨f, hf, hφ⟩ := h
  obtain ⟨f', hf', hφ'⟩ := h'
  obtain ⟨c1, b1⟩ := continuous_and_bounded_of_mem_automorphicSpace f hφ
  obtain ⟨c2, b2⟩ := continuous_and_bounded_of_mem_automorphicSpace f' hφ'
  have i1 := integrableOn_whittakerIntegrand₂ (g.Z (2 * n + 1)) c1 b1 x
  have i2 := integrableOn_whittakerIntegrand₂ (g.Z (2 * n + 1)) c2 b2 x
  unfold Fix.WhittakerCoefficientAt
  have e : (fun u : AdelicUpperUnipotent k (2 * n + 1) => (φ - a • φ') (u.1 * x) * ((g.Z (2 * n + 1)).χ u.1)⁻¹) =
      fun u => φ (u.1 * x) * ((g.Z (2 * n + 1)).χ u.1)⁻¹ - a * (φ' (u.1 * x) * ((g.Z (2 * n + 1)).χ u.1)⁻¹) := by
    funext u
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, integral_sub i1 (i2.const_mul a), integral_const_mul]

end ArtinGaloisProofs.MeanTestArchimedean
