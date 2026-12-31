import Gln.Functoriality.SmallRank.HarmonicAnalysis.DivisionAlgebraPoisson.IndicatorFunctions
import Gln.Functoriality.SmallRank.HarmonicAnalysis.DivisionAlgebraPoisson.LatticeSums
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Norm
import Gln.Functoriality.SmallRank.Adeles.DivisionAlgebra.LocalAlgebras
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Topology
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField MeasureTheory
open AutomorphicRepresentationsGL (RP CP GA FiniteAdeles₄)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct)
open AutomorphyLiftingStatement (Ad)
open AdelicSymplecticBasics (Pl Fv)
open scoped DefiniteUnitaryGroup
open scoped SimpleTraceFormula.BoundedConductorFiniteness
open DefiniteUnitaryGroup (LocalAlgebraAt Ew Spl)
open SimpleTraceFormula.BoundedConductorFiniteness (nm PrincipalUnitSet)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
namespace FourierProductFactorisation
section loc
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [Nontrivial D] [TopologicalSpace D] [IsTopologicalRing D]
  [MeasurableSpace D] [BorelSpace D]
theorem fourier_indicator_principalUnits_eq (um : ∀ x y : D, nm v (x + y) ≤ max (nm v x) (nm v y)) (cont : Continuous (nm v : D → ℝ))
    (cpt : ∀ ε : ℝ, IsCompact {x : D | nm v x ≤ ε}) (hU : ∀ m : ℕ, IsCompact (PrincipalUnitSet v m : Set D))
    (μ : Measure D) (hμ : μ.IsAddHaarMeasure) :
    (∀ (m : ℕ) (a x : D), nm v a ≤ (SymplecticTransfer.qv v ^ m)⁻¹ → (a + x ∈ PrincipalUnitSet v m ↔ x ∈ PrincipalUnitSet v m)) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ (κ : Type) (_ : Fintype κ) (t : κ → D),
      (∀ d, (PrincipalUnitSet v 1).indicator (1 : D → ℂ) d = ∑ k, (PrincipalUnitSet v m).indicator (1 : D → ℂ) (d + t k)) ∧
      μ.real (PrincipalUnitSet v 1 : Set D) = Fintype.card κ * μ.real (PrincipalUnitSet v m : Set D)) ∧
    0 < μ.real (PrincipalUnitSet v 1 : Set D) ∧
    (∀ (ψ : AddChar D ℂ) (m : ℕ) (y : D), BoundedConductorFiniteness.FT ψ μ ((PrincipalUnitSet v m).indicator 1) y =
      if ∀ a : D, nm v a ≤ (SymplecticTransfer.qv v ^ m)⁻¹ → ψ (a * y) = 1 then ψ y * μ.real (PrincipalUnitSet v m) else 0) ∧
    ∀ m : ℕ, nm v (0 : D) ≤ (SymplecticTransfer.qv v ^ m)⁻¹ := by
  refine ⟨fun m a x h => DivisionAlgebraNormShell.add_mem_principalUnits_iff um h, fun m hm => ?_, measureReal_Um_one_pos cont μ (hU 1),
    fun ψ m y => DivisionAlgebraNormShell.FTe um cont ψ μ m y, fun m => ?_⟩
  · obtain ⟨κ, i, t, -, ht⟩ := cos um cont cpt hm
    exact ⟨κ, i, t, ht, measureReal_Um_one_eq_card_mul um cont μ (hU m) (DivisionAlgebraNormShell.isClosed_Um um cont 1).measurableSet ht⟩
  · rw [DivisionAlgebraNormShell.nm_zero]; positivity [SymplecticTransfer.residueCard_pos₃ v]
end loc
section main
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B} {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
  [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) {S : Finset (Pl E)}
def hm (S : Finset (Pl E)) (m : S → ℕ) (d : ∀ w : S, LocalAlgebraAt B w.1) : ℂ :=
  ∏ w : S, (PrincipalUnitSet w.1 (m w)).indicator 1 (d w)
theorem FT_PhV_eq_Fi (Φ0 : RankinSelbergTheory.AdelicRowVector E ι → ℂ) (m : S → ℕ) (z : RankinSelbergTheory.AdelicRowVector E ι) :
    RankinSelbergTheory.FT (PhV e S Φ0 m) z = CharacterTwistedIntegral (RankinSelbergTheory.μV E ι) Φ0 (cS e S) (hm S m) (th z) := rfl
variable (f : Fr A S) (hdiv : ∀ w ∈ S, ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x)
  (μ : ∀ w : S, Measure (LocalAlgebraAt B w.1))
  (L : ∀ w : S, (∀ (m : ℕ) (a x : LocalAlgebraAt B w.1), nm w.1 a ≤ (SymplecticTransfer.qv w.1 ^ m)⁻¹ → (a + x ∈ PrincipalUnitSet w.1 m ↔ x ∈ PrincipalUnitSet w.1 m)) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ (κ : Type) (_ : Fintype κ) (t : κ → LocalAlgebraAt B w.1),
      (∀ d, (PrincipalUnitSet w.1 1).indicator (1 : LocalAlgebraAt B w.1 → ℂ) d = ∑ k, (PrincipalUnitSet w.1 m).indicator (1 : LocalAlgebraAt B w.1 → ℂ) (d + t k)) ∧
      (μ w).real (PrincipalUnitSet w.1 1 : Set (LocalAlgebraAt B w.1)) = Fintype.card κ * (μ w).real (PrincipalUnitSet w.1 m : Set (LocalAlgebraAt B w.1))) ∧
    0 < (μ w).real (PrincipalUnitSet w.1 1 : Set (LocalAlgebraAt B w.1)) ∧
    (∀ (ψ : AddChar (LocalAlgebraAt B w.1) ℂ) (m : ℕ) (y : LocalAlgebraAt B w.1), BoundedConductorFiniteness.FT ψ (μ w) ((PrincipalUnitSet w.1 m).indicator 1) y =
      if ∀ a : LocalAlgebraAt B w.1, nm w.1 a ≤ (SymplecticTransfer.qv w.1 ^ m)⁻¹ → ψ (a * y) = 1 then ψ y * (μ w).real (PrincipalUnitSet w.1 m) else 0) ∧
    ∀ m : ℕ, nm w.1 (0 : LocalAlgebraAt B w.1) ≤ (SymplecticTransfer.qv w.1 ^ m)⁻¹)
  (Φ0 : RankinSelbergTheory.AdelicRowVector E ι → ℂ)
  (hΦ : ∀ y t : RankinSelbergTheory.AdelicRowVector E ι, (∀ j, (t j).1 = 0 ∧ ∀ v ∉ S, DefiniteUnitaryGroup.ev v (t j).2 = 0) → Φ0 (y + t) = Φ0 y)
  (hSB : ∀ m : S → ℕ, (∀ w, 1 ≤ m w) → RankinSelbergTheory.RapidDecayWithFourier (PhV e S Φ0 m))
include hdiv L hΦ hSB
theorem main_eq (m : S → ℕ) (hm1 : ∀ w, 1 ≤ m w) (y : DivisionAlgebraAdelicUnits A) :
    RankinSelbergTheory.FT (PhV e S Φ0 m) (cf A e hn hd (u A y) ᵥ* AdelicTraceGramMatrix A e hn hd) * ∏ w : S, ((μ w).real (PrincipalUnitSet w.1 1 : Set (LocalAlgebraAt B w.1)) : ℂ) =
      RankinSelbergTheory.FT (PhV e S Φ0 fun _ => 1) (zeroAtPlaces₂ S (ka e hn hd f (f.e y).1 ᵥ* AdelicTraceGramMatrix A e hn hd)) *
        ∏ w : S, BoundedConductorFiniteness.FT (localTraceAddChar A e hn hd w.1) (μ w) ((PrincipalUnitSet w.1 (m w)).indicator 1)
            (((f.e y).2 w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1) := by
  have hx : ∀ w : S, (((f.e y).2 w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1) = DefiniteUnitaryGroup.pr B w.1 (y.2 : Ad E ⊗[E] B) :=
    fun w => congrArg Units.val (f.ram y w)
  have hz : zeroAtPlaces₂ S (ka e hn hd f (f.e y).1 ᵥ* AdelicTraceGramMatrix A e hn hd) = zeroAtPlaces₂ S (cf A e hn hd (u A y) ᵥ* AdelicTraceGramMatrix A e hn hd) :=
    ((Ag_cf_ka e hn hd f y).vecMul _).zeroAtPlaces_eq.symm
  rw [hz]
  simp only [hx, (L _).2.2.2.1]
  generalize hzz : cf A e hn hd (u A y) ᵥ* AdelicTraceGramMatrix A e hn hd = z
  have hcz : ∀ (w : S) a b, localTraceAddChar A e hn hd w.1 (a * b) = localTraceAddChar A e hn hd w.1 (b * a) :=
    fun w => (AdelicModulusComputation.good A e hn hd w.1 (hdiv w.1 w.2)).2.1
  have hs : ∀ d, th z (sS e S d) = ∏ w : S, localTraceAddChar A e hn hd w.1 (d w * DefiniteUnitaryGroup.pr B w.1 (y.2 : Ad E ⊗[E] B)) := fun d => by
    rw [← hzz, adelicChar_extendFromS_eq_prod]
    exact Finset.prod_congr rfl fun w _ => hcz w _ _
  have hΦ' : ∀ x d, Φ0 (x + sS e S d) = Φ0 x := fun x d =>
    hΦ x _ fun j => ⟨rfl, fun v hv => eval_sum_singleAdele_of_notMem _ hv⟩
  have hcs := componentsAtS_extendFromS e S
  rw [FT_PhV_eq_Fi, FT_PhV_eq_Fi]
  by_cases hc : ∀ (w : S) (a : LocalAlgebraAt B w.1), nm w.1 a ≤ (SymplecticTransfer.qv w.1 ^ m w)⁻¹ →
      localTraceAddChar A e hn hd w.1 (a * DefiniteUnitaryGroup.pr B w.1 (y.2 : Ad E ⊗[E] B)) = 1
  · have h1 : CharacterTwistedIntegral (RankinSelbergTheory.μV E ι) Φ0 (cS e S) (hm S m) (th z) =
        th z (sS e S 1) * CharacterTwistedIntegral (RankinSelbergTheory.μV E ι) Φ0 (cS e S) (hm S m) (th (zeroAtPlaces₂ S z)) := by
      refine Fi_eq_addChar_mul_Fi _ _ _ _ 1 (fun g hg => ?_) (fun x => th_split e S x z)
      rw [hs]
      refine Finset.prod_eq_one fun w _ => hc w _ ?_
      have h2 := (Finset.prod_ne_zero_iff.1 hg) w (Finset.mem_univ w)
      have h3 : g w ∈ PrincipalUnitSet w.1 (m w) := Set.mem_of_indicator_ne_zero h2
      exact h3
    choose κ fκ t ht hcard using fun w => (L w).2.1 (m w) (hm1 w)
    have h2 : CharacterTwistedIntegral (RankinSelbergTheory.μV E ι) Φ0 (cS e S) (hm S fun _ => 1) (th (zeroAtPlaces₂ S z)) =
        Fintype.card (∀ w, κ w) * CharacterTwistedIntegral (RankinSelbergTheory.μV E ι) Φ0 (cS e S) (hm S m) (th (zeroAtPlaces₂ S z)) := by
      refine Fi_eq_card_mul_Fi _ _ _ _ hΦ' hcs (fun k w => t w (k w)) (fun g => ?_) (adelicChar_zeroAtS_extendFromS e S z) ?_
      · simp only [hm, ht]
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
        rfl
      · exact (hSB m hm1).1.int.mul_bdd (c := 1) (th_cont _).aestronglyMeasurable
          (.of_forall fun x => (th_nrm _ _).le)
    have h3 : th z (sS e S 1) = ∏ w : S, localTraceAddChar A e hn hd w.1 (DefiniteUnitaryGroup.pr B w.1 (y.2 : Ad E ⊗[E] B)) := by
      rw [hs]; simp
    have h4 : ∏ w : S, ((μ w).real (PrincipalUnitSet w.1 1 : Set (LocalAlgebraAt B w.1)) : ℂ) = Fintype.card (∀ w, κ w) *
        ∏ w : S, ((μ w).real (PrincipalUnitSet w.1 (m w) : Set (LocalAlgebraAt B w.1)) : ℂ) := by
      simp only [hcard, Fintype.card_pi, Nat.cast_prod, Complex.ofReal_mul, Finset.prod_mul_distrib,
        Complex.ofReal_natCast]
    have h5 : ∀ w : S, (if ∀ a : LocalAlgebraAt B w.1, nm w.1 a ≤ (SymplecticTransfer.qv w.1 ^ m w)⁻¹ →
        localTraceAddChar A e hn hd w.1 (a * DefiniteUnitaryGroup.pr B w.1 (y.2 : Ad E ⊗[E] B)) = 1 then
        localTraceAddChar A e hn hd w.1 (DefiniteUnitaryGroup.pr B w.1 (y.2 : Ad E ⊗[E] B)) * ((μ w).real (PrincipalUnitSet w.1 (m w) : Set (LocalAlgebraAt B w.1)) : ℂ) else 0) =
        localTraceAddChar A e hn hd w.1 (DefiniteUnitaryGroup.pr B w.1 (y.2 : Ad E ⊗[E] B)) * ((μ w).real (PrincipalUnitSet w.1 (m w) : Set (LocalAlgebraAt B w.1)) : ℂ) :=
      fun w => if_pos (hc w)
    simp only [h5]
    rw [Finset.prod_mul_distrib, h1, h2, h3, h4]
    ring
  · push Not at hc
    obtain ⟨w, a, ha, hne⟩ := hc
    have h1 : CharacterTwistedIntegral (RankinSelbergTheory.μV E ι) Φ0 (cS e S) (hm S m) (th z) = 0 := by
      refine Fi_eq_zero_of_periodic _ _ _ _ hΦ' hcs (p := Pi.single w a) (fun g => ?_) ?_
      · refine Finset.prod_congr rfl fun u _ => ?_
        have hp : nm u.1 ((Pi.single w a : ∀ w : S, LocalAlgebraAt B w.1) u) ≤ (SymplecticTransfer.qv u.1 ^ m u)⁻¹ := by
          by_cases h : u = w
          · subst h; simpa using ha
          · rw [Pi.single_eq_of_ne h]; exact (L u).2.2.2.2 _
        have h6 := (L u).1 (m u) _ (g u) hp
        have h7 : (g + (Pi.single w a : ∀ w : S, LocalAlgebraAt B w.1)) u ∈ PrincipalUnitSet u.1 (m u) ↔ g u ∈ PrincipalUnitSet u.1 (m u) := by
          rw [Pi.add_apply, add_comm]; exact h6
        by_cases h8 : g u ∈ PrincipalUnitSet u.1 (m u)
        · rw [Set.indicator_of_mem h8, Set.indicator_of_mem (h7.2 h8)]; rfl
        · rw [Set.indicator_of_notMem h8, Set.indicator_of_notMem (fun h => h8 (h7.1 h))]
      · rw [hs, Finset.prod_eq_single w (fun u _ hu => by
          rw [Pi.single_eq_of_ne hu, zero_mul, AddChar.map_zero_eq_one]) (by simp), Pi.single_eq_same]
        exact hne
    have h2 : ∏ u : S, (if ∀ a : LocalAlgebraAt B u.1, nm u.1 a ≤ (SymplecticTransfer.qv u.1 ^ m u)⁻¹ →
        localTraceAddChar A e hn hd u.1 (a * DefiniteUnitaryGroup.pr B u.1 (y.2 : Ad E ⊗[E] B)) = 1 then
        localTraceAddChar A e hn hd u.1 (DefiniteUnitaryGroup.pr B u.1 (y.2 : Ad E ⊗[E] B)) * ((μ u).real (PrincipalUnitSet u.1 (m u) : Set (LocalAlgebraAt B u.1)) : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ w) (if_neg fun h => hne (h a ha))
    rw [h1, h2]
    simp
end main
end FourierProductFactorisation
theorem fac : FourierTransformFactorisation := fun n E _ _ _ B _ _ _ _ A S ι _ _ e hn hd h1 hdiv hspl f Φ0 hΦ hSB μ hμ => by
  have hb := BoundedConductorFiniteness.ramifiedCompletionProperties_holds (sfb soft) div n E B A S h1 inferInstance hd hdiv hspl
  have L : ∀ w : S, _ := fun w => by
    obtain ⟨i1, i2, i3, -, -, -, -, -, um, cont, cpt, -, hU, -⟩ := hb w
    have : BorelSpace (LocalAlgebraAt B w.1) := ⟨rfl⟩
    exact FourierProductFactorisation.fourier_indicator_principalUnits_eq um cont cpt hU (μ w) (hμ w)
  have hp : ∀ w : S, 0 < (μ w).real (PrincipalUnitSet w.1 1 : Set (LocalAlgebraAt B w.1)) := fun w => (L w).2.2.1
  have hC : ∏ w : S, ((μ w).real (PrincipalUnitSet w.1 1 : Set (LocalAlgebraAt B w.1)) : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ => Complex.ofReal_ne_zero.2 (hp w).ne'
  have hS1 := hSB (fun _ => 1) fun _ => le_rfl
  obtain ⟨-, N, hN, hb'⟩ := hS1.2
  refine ⟨fun v => RankinSelbergTheory.FT (PhV e S Φ0 fun _ => 1) (zeroAtPlaces₂ S v) / ∏ w : S, ((μ w).real (PrincipalUnitSet w.1 1 : Set (LocalAlgebraAt B w.1)) : ℂ),
    (hS1.2.1.comp (EquidistributionTestFunctions.continuous_zS S)).div_const _, ⟨N, hN, fun k => ?_⟩, fun m hm y => ?_⟩
  · obtain ⟨c0, hc0⟩ := hb' k
    refine ⟨c0 / ‖∏ w : S, ((μ w).real (PrincipalUnitSet w.1 1 : Set (LocalAlgebraAt B w.1)) : ℂ)‖, fun v => ⟨?_, fun hv => ?_⟩⟩
    · rw [norm_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hc0 (zeroAtPlaces₂ S v)).1 (norm_nonneg _)
    · exact (hc0 (zeroAtPlaces₂ S v)).2 fun h0 => hv (by simp [h0])
  · have := FourierProductFactorisation.main_eq e hn hd f hdiv μ L Φ0 hΦ hSB m hm y
    rw [div_mul_eq_mul_div, eq_div_iff hC]
    exact this
end SimpleTraceFormula.DivisionAlgebraPoissonSum
