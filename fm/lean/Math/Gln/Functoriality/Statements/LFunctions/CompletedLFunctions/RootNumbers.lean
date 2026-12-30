import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.LocalConductor
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.RankinSelbergIsobaric
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.FormalEulerProduct
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open CompletedLFunctionResults
open AutomorphicRepresentation (Fam Rep)
open AutomorphicRepComparison (famC sumParameterFamily FamPar IsRepresentationOfModelCuspForm)
open CompletedLFunctionTheory.LocalAdjointLifts (oneF isOne_eq)

theorem conductorComparisonReduction_holds : ConductorComparisonReduction := fun S P E DF DI a ε rec hL k _ K _ _ σ n χ χ₀ hp => by
  have hEps : ∀ A : Aux K, (∀ᶠ v in cofinite, eF (cOf σ A) χ₀ v = 1) →
      (∀ᶠ v in cofinite, epsAt ε A χ v = 1) ∧ globalEpsilon ε A χ = eG (cOf σ A) χ₀ := fun A h =>
    ⟨PolePolynomials.eps_cof (σ := σ) (fun v => funext fun s => (DF a ε rec hL k K σ A n χ χ₀ hp v s).2) h,
      funext fun s => PolePolynomials.eps_eq (σ := σ) (fun v => funext fun s => (DF a ε rec hL k K σ A n χ χ₀ hp v s).2) h
        (((DI k K σ n χ χ₀ hp).2.2.2 A s).2.2 ε)⟩
  refine ⟨hEps, fun hI hn => ?_⟩
  obtain ⟨A₀, hA⟩ := E K 1
  have h1 : cOf σ A₀ = 1 := by simp [cOf, hA]
  obtain ⟨hc, hs⟩ := LocalConductor.global S P hL σ A₀ h1 χ χ₀ (fun v s => by
    have := (DF a ε rec hL k K σ A₀ n χ χ₀ hp v s).2
    rwa [h1] at this) (hI 1).1
  have all : ∀ A s, globalEpsilon ε A χ s = eG 1 χ₀ (1 / 2) * (globalConductorNorm χ : ℂ) ^ (1 / 2 - s) := fun A s => by
    rw [(hEps A (hI _).1).2, (hI _).2, hs]
  exact ⟨⟨hc, _, hn, all⟩, all⟩

theorem rootNumberReduction_holds : RootNumberReduction := fun kit du sc dd hc uc cc a ε rec hL F _ _ => by
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  have root : ∀ N (χ : Fam F N) φ₀ T, FamPar σ χ φ₀ → HasFunctionalEquationWithPoles φ₀ T → Herm φ₀ → Root ε χ := fun N χ φ₀ T hp pre he => by
    have ind : HasCharacterIndependentEpsilon φ₀ := by
      obtain ⟨f, f', a0, B, -, -, -, -, h, -⟩ := id pre
      exact fun c => ⟨(h c).1, funext fun s => by rw [(h c).2, (h 1).2]⟩
    exact ((cc a ε rec hL k F σ N χ φ₀ hp).2 ind (uc k φ₀ he (Or.inl ⟨T, pre⟩))).1
  have lift : ∀ {n r : ℕ} {m : Fin r → ℕ} {ρ : ∀ i, Rep F (m i)} {ψ : Fam F n}, ψ.IsIsobaricSum rec ρ 0 →
      ∃ π : ∀ i, Cusp k (Fin (m i)), (∀ i, 0 < m i ∧ (π i).Unitary) ∧ FamPar σ ψ (sumParameterFamily fun i => famC (π i)) :=
    fun {n r m ρ ψ} hI => by
      obtain ⟨φs, hφ, -, -⟩ := id hI.1
      choose π L using fun i => (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k F σ (m i)).1 (ρ i) (hφ i).1
      obtain ⟨-, hψ⟩ := (AutomorphicRepComparison.formalSumModelLifting_holds kit a ε rec hL k F σ).2.2 n ψ r m ρ π L hI.1
      exact ⟨π, fun i => ⟨(hφ i).1.1, (L i).uni.1 (RankinSelbergIsobaric.uni_of (hI.2 i))⟩, hψ⟩
  have herm : ∀ {r : ℕ} {m : Fin r → ℕ} (π : ∀ i, Cusp k (Fin (m i))), (∀ i, 0 < m i ∧ (π i).Unitary) →
      Herm (sumParameterFamily fun i => famC (π i)) := fun π U =>
    (hc k).2.2.1 _ (fun i => famC (π i)) fun i => (hc k).1 _ _ (U i).1 (U i).2
  intro n r m ρ ψ hI
  obtain ⟨π, U, hψ⟩ := lift hI
  refine ⟨?_, fun n' r' m' ρ' ψ' χ hI' ht => ?_⟩
  · obtain ⟨o, ou, oten, osat⟩ := (du kit.sch k).2.2.2
    obtain ⟨T, hP, -⟩ := sc k r m π 1 (fun _ => 1) (fun _ => o) U fun _ => ⟨one_pos, ou⟩
    have hQ : HasFunctionalEquationWithPoles (tenF (sumParameterFamily fun i => famC (π i)) (sumParameterFamily fun _ : Fin 1 => famC o)) T := hP
    rw [RankinSelbergIsobaric.sum_one, oten] at hQ
    exact root _ _ _ T hψ hQ (herm π U)
  · obtain ⟨π', U', hψ'⟩ := lift hI'
    have hχ := (dd k F σ n ψ _ hψ).2.2.2 n' ψ' _ χ hψ' ht
    obtain ⟨T, hP, -⟩ := sc k r m π r' m' π' U U'
    exact root _ _ _ T hχ hP ((hc k).2.1 _ _ (herm π U) (herm π' U'))

theorem dedekindZetaReduction_holds : DedekindZetaReduction := fun kit du pc dF dI cd hc uc cc a ε rec hL F _ _ π φ A s hcu hab hr => by
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  obtain ⟨o, ou, oten, osat⟩ := (du kit.sch k).2.2.2
  obtain ⟨Ro, Lo⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k F σ 1).2 one_pos o
  have hs : Ro.HasSatakeFamily fun _ => {1} := Eventually.of_forall fun v => (Lo.sat v _).2 (osat _)
  have hV : π.V = Ro.V := AutomorphicRepComparison.checks.2.2.1 F 1 π Ro hcu Lo.cusp (by
    filter_upwards [hab, hs] with v h1 h2
    refine ⟨{1}, ?_, h2⟩
    simpa [contra] using h1)
  obtain rfl : π = Ro := LocalConductor.rep_eq hV (hcu.2.1.trans Lo.cusp.2.1.symm)
  have eo : famC o = oneF k := isOne_eq oten
  have hφ : FamPar σ φ (oneF k) := eo ▸ (Lo.rc φ).1 hr
  have hpre : ∃ T, HasFunctionalEquationWithPoles (oneF k) T := by
    have P := pc k 1 1 o o one_pos one_pos ou ou
    rw [oten, eo] at P
    by_cases h : ∃ t, RankinSelbergTheory.Du o o t
    · obtain ⟨t, ht⟩ := h
      exact ⟨_, P.2 t ht⟩
    · exact ⟨_, P.1 fun t ht => h ⟨t, ht⟩⟩
  obtain ⟨T, f, f', a0, B, -, -, -, -, h, -⟩ := hpre
  have hA := ((cc a ε rec hL k F σ 1 φ _ hφ).1 A (h _).1).2
  have hD := (dI k F σ 1 φ _ hφ).2.2.2 A s
  refine ⟨?_, fun hre => ?_⟩
  · rw [hA]
    have e1 : eG (cOf σ A) (oneF k) s = eG 1 (oneF k) s := by rw [(h _).2, (h _).2]
    rw [e1, LocalConductor.eG_oneF_eq_abs_discr_cpow, discr_eq_discr_of_ringEquiv k σ]
    congr 1
    rw [← Int.cast_abs (R := ℝ)]
    exact Complex.ofReal_intCast _
  · have hy : HasProd (fun u => (LF (oneF k) u s)⁻¹) (dedekindZeta F s) := by
      refine ((plE σ).hasProd_iff (f := fun u => (LF (oneF k) u s)⁻¹)).1 ?_
      have e : (fun u => (LF (oneF k) u s)⁻¹) ∘ plE σ = fun v : RamanujanSelberg.Pl F => (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ :=
        funext fun v => by
          simp only [Function.comp, LocalConductor.finiteLFactor_oneFamily, AutomorphicRepComparison.FormalSumUnramified.residueCard_modelPlace_eq]
          rfl
      rw [e]
      exact ArtinSatoTate.eulerZ F s hre
    have := PolePolynomials.lam_of (σ := σ) (fun v => (dF a ε rec hL k F σ A 1 φ _ hφ v s).1) hD.2.1 hy
    have hI : LI (oneF k) s = (Gammaℝ s)⁻¹ ^ InfinitePlace.nrRealPlaces F * (Gammaℂ s)⁻¹ ^ InfinitePlace.nrComplexPlaces F := by
      rw [← hD.2.1, InfiniteLFactorInv, ← LocalConductor.prod_infinitePlace_ite_isReal]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [hD.1 w, LocalConductor.infinitePlaceLFactor_oneFamily]
      have c : (w.comap σ.toRingHom).IsReal ↔ w.IsReal := InfinitePlace.isReal_comap_iff σ
      simp only [c]
    rw [hI, mul_inv, inv_pow, inv_pow, inv_inv, inv_inv, mul_comm (dedekindZeta F s)] at this
    exact this
end CompletedLFunctionTheory
end
