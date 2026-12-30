import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryDescent.DistinctPlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryDescent.ConjugateSelfDual
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryDescent.UnramifiedTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.Factorisation
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.DoubleCosets
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData

namespace ArtinGaloisProofs.UnitaryDescentSetup

theorem comp_iso {E : Type} [Field E] [NumberField E] [IsCMField E] {B : Type} [DivisionRing B] [Algebra E B]
    [StarRing B] [StarModule E B] {n : ℕ} {C : AutomorphyLiftingStatement.AdConj E} {ι : Type} [Fintype ι] [DecidableEq ι]
    {τ : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ} {π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)} {w : AutomorphyLiftingStatement.Pl E} {ψ : DefiniteUnitaryGroup.Spl B n w}
    {σ σ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) w)} (h : DefiniteUnitaryGroup.Comp τ π ψ σ) (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') (g : σ'.Good) :
    DefiniteUnitaryGroup.Comp τ π ψ σ' := by
  obtain ⟨-, φ, hφ0, hφm, hφe⟩ := h
  obtain ⟨E', hE'⟩ := repIso_symm₉ e
  refine ⟨g, φ ∘ₗ E'.toLinearMap, fun h0 => hφ0 ?_, fun y => hφm _, fun g' hg' y => ?_⟩
  · ext y : 1
    have := LinearMap.congr_fun h0 (E'.symm y)
    simpa using this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hE', hφe g' hg']

theorem wt_of {k : Type} [Field k] [NumberField k] (b κ N : ℕ) (hN : N = 2 * b + 1) (hκ : 0 < κ)
    (P : AutomorphicRepresentationsGL.Cusp k (Fin N)) (hP : ∀ τ, P.inf τ = (ArtinGalois.Data.stepWeights b κ).map (fun a : ℤ => (a : ℂ))) :
    P.Wt (fun _ j => ((κ : ℤ) - 1) * ((b : ℤ) - j.val)) := by
  subst hN
  intro τ
  refine ⟨fun i j hij => ?_, ?_⟩
  · have h1 : (i.val : ℤ) ≤ j.val := by exact_mod_cast hij
    have h2 : (0 : ℤ) ≤ (κ : ℤ) - 1 := by omega
    exact mul_le_mul_of_nonneg_left (by omega) h2
  · rw [hP τ, ArtinGalois.Data.stepWeights, ← icc_eq b, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, AutomorphicRepresentationsGL.rhoB]
    push_cast
    ring

theorem setup_of
    (hunr : ∀ (d1 : I1) (d2 : I2 d1) [IsCMField d2.k], UnitaryLift.Unr d2.k)
    (hram : ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) [IsCMField d2.k] (w : RamanujanSelberg.Pl d2.k),
      w.asIdeal = d3.v0.under (𝓞 d2.k) → (p : 𝓞 d2.k) ∉ w.asIdeal ^ 2)
    (htf : ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) [IsCMField d2.k] (w : RamanujanSelberg.Pl d2.k),
      w.asIdeal = d3.v1.under (𝓞 d2.k) → ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w p 1, IsOfFinOrder g → g = 1)
    (hSI : StepInf) (hNV : NewVec) (hD : UnitaryBaseChange.UnitaryBaseChangeDescent) (hS : UnitaryBaseChange.UnitaryBasicFacts) (hE : UnitaryBaseChange.ExB) : ArtinGalois.GL.Setup := by
  intro p _ d1 d2 d3 κ _ Sf f₀ r₀ w₀ w₁ w₁' hκ hB hw₀ hw₁ hc
  refine ⟨eq_cPl hc, ?_⟩
  have hodd : Odd p := ⟨d3.b, d3.hb⟩
  have h1p : 1 < p := (Fact.out : p.Prime).one_lt
  have hU0 : UnitaryLift.Unr d2.k := hunr d1 d2
  have hSfc : ∀ w ∈ Sf, AutomorphyLiftingStatement.conjPlace d2.k w ≠ w ∧ AutomorphyLiftingStatement.conjPlace d2.k w ∈ Sf := fun w hw =>
    ⟨ArtinGaloisProofs.B3low.conjugatePlace_ne_of_split (conjPl_cPl w) (hB.split w hw), hB.conj w hw _ (conjPl_cPl w)⟩
  obtain ⟨B, i1, i2, i3, i4, i5, hDat, ⟨A⟩⟩ := hE d2.k p (UnitaryLift.cA d2.k) Sf hU0 hodd h1p hB.ne hSfc
  obtain ⟨hwgt, ⟨F, hF⟩, -, -⟩ := hS d2.k B p (UnitaryLift.cA d2.k) Sf A hU0 hodd h1p hDat
  have hanti : ∀ τ : d2.k →+* ℂ, Antitone (fun j : Fin p => ((κ : ℤ) - 1) * ((d3.b : ℤ) - j.val)) := by
    intro τ i j hij
    have h1 : (i.val : ℤ) ≤ j.val := by exact_mod_cast hij
    have h2 : (0 : ℤ) ≤ (κ : ℤ) - 1 := by omega
    exact mul_le_mul_of_nonneg_left (by omega) h2
  have hcj : ∀ (τ : d2.k →+* ℂ) (i : Fin p), ((κ : ℤ) - 1) * ((d3.b : ℤ) - i.val) =
      -(((κ : ℤ) - 1) * ((d3.b : ℤ) - (i.rev).val)) := by
    intro τ i
    have hi := i.isLt
    rw [Fin.val_rev]
    have hb' : (p : ℤ) = 2 * d3.b + 1 := by exact_mod_cast d3.hb
    have e : ((p - (i.val + 1) : ℕ) : ℤ) = (p : ℤ) - i.val - 1 := by omega
    rw [e]
    linear_combination (1 - (κ : ℤ)) * hb'
  obtain ⟨l, hl⟩ := hwgt (fun _ j => ((κ : ℤ) - 1) * ((d3.b : ℤ) - j.val)) hanti (fun τ i => hcj τ i)
  cases f₀ with
  | mk n npos φ hφ =>
  obtain rfl : n = p := hB.rank
  obtain ⟨P, hPU, hL⟩ := RamanujanSelberg.down d2.k ⟨n, npos, φ, hφ⟩
  have hsph : ArtinGalois.Aut.Sph φ := hB.pol.1
  have hCsd : UnitaryBaseChange.IsConjugateSelfDual₂ P := conjSelfDual_of_polarised ⟨n, npos, φ, hφ⟩ hB.pol P hPU hL
  have hWt : P.Wt l.a := by
    rw [hl]
    exact wt_of d3.b κ n d3.hb hκ P (pi_wt hSI ⟨n, npos, φ, hφ⟩ d3.b κ d3.hb hB.pol hB.step P hL)
  have hSC : ∀ w ∈ Sf, AutomorphicRepresentationsGL.SC (P.loc w) := fun w hw => pi_sc ⟨n, npos, φ, hφ⟩ hsph P hL w (hB.sc w hw)
  have hin : ∀ w, AutomorphyLiftingStatement.conjPlace d2.k w = w → (P.loc w).Sph := fun w hw =>
    pi_sph ⟨n, npos, φ, hφ⟩ P hL w (hB.unr w (fun h => (hSfc w h).1 hw))
  obtain ⟨π, hConst, hBC, hLoc, hFx⟩ := hD d2.k B n (UnitaryLift.cA d2.k) Sf A hU0 hodd h1p hDat l P hPU hCsd hWt hSC hin
  have hnv : ∀ w ∈ Sf, ∃ (e : ℕ) (y : (P.loc w).Y), y ≠ 0 ∧ ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), (∀ i j : Fin n, i.val + 1 = n →
      ‖g.val i j - if j = i then 1 else 0‖ ≤ ‖((SymplecticTransfer.unif w : (AdelicSymplecticBasics.Fv d2.k w)ˣ) : AdelicSymplecticBasics.Fv d2.k w)‖ ^ e) →
        (P.loc w).π g y = y :=
    fun w hw => hNV d2.k w n (P.loc w) (hSC w hw)
  choose! ew hew using hnv
  have hunif : ∀ w : RamanujanSelberg.Pl d2.k, ‖((SymplecticTransfer.unif w : (AdelicSymplecticBasics.Fv d2.k w)ˣ) : AdelicSymplecticBasics.Fv d2.k w)‖ ≤ 1 := fun w => by
    apply (Valued.toNormedField.norm_le_one_iff).2
    rw [UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif]
    exact le_of_lt (by decide)
  refine ⟨Sf.sup ew, B, i1, i2, i3, i4, i5, UnitaryLift.cA d2.k, A, F, l, π, P.loc, ?_⟩
  refine ⟨hU0, hDat, hF, fun τ j => by rw [hl], over_p d3 Sf hB.off, p_mem d3 d3.o0 hw₀, hram n d1 d2 d3 w₀ hw₀,
    residueCard_eq_prime_sq d3 hw₀ d3.deg0, p_mem d3 d3.o1 hw₁, residueCard_eq_prime_sq d3 hw₁ d3.deg1, w0_ne_w1 d3 hw₀ hw₁,
    ArtinGaloisProofs.B3low.ne_conj d3 hw₀ hw₁ (conjPl_cPl w₁), htf n d1 d2 d3 w₁ hw₁,
    ⟨hConst, fun w hw => hFx w hw _ (hF w hw), fun w hw hcw => ?_, fun w hw => hLoc w hw⟩,
    fun w hw _ => pi_sph _ P hL w (hB.unr w hw),
    fun w _ _ a₀ ha => (pi_sat _ hsph P hL w a₀ ha).2,
    fun w hw σ' hUT => ⟨supercuspidal_of_unramifiedTwist hUT (hSC w hw), ?_⟩⟩
  · obtain ⟨σ, hcomp, hIL⟩ := hBC.split w hw hcw (F.ψ w hw)
    exact comp_iso hcomp ((RankinSelbergTheory.WhittakerModels.loc_spec P w).2.2 σ hIL) (RamanujanSelberg.satakeLocalComponentProperties_holds d2.k n P w).1
  · obtain ⟨y, hy0, hy⟩ := hew w hw
    obtain ⟨y', h0, hfix⟩ := exists_fixed_vector_of_unramifiedTwist hUT {g | g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ∧ ∀ i j : Fin n, i.val + 1 = n →
      ‖g.val i j - if j = i then 1 else 0‖ ≤ ‖((SymplecticTransfer.unif w : (AdelicSymplecticBasics.Fv d2.k w)ˣ) : AdelicSymplecticBasics.Fv d2.k w)‖ ^ Sf.sup ew}
      (fun g hg => hg.1) y hy0 (fun g hg => hy g hg.1 (fun i j hij => (hg.2 i j hij).trans
        (pow_le_pow_of_le_one (norm_nonneg _) (hunif w) (Finset.le_sup hw))))
    exact ⟨y', h0, fun g hg hc => hfix g ⟨hg, hc⟩⟩

end ArtinGaloisProofs.UnitaryDescentSetup
