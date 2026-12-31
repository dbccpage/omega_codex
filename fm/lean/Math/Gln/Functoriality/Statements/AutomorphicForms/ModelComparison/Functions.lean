import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
namespace Eb
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem unitOfMatrix_matrixOfUnit (y : ArchimedeanGL₃ K n) : RankinSelbergTheory.uI (rI y) = y := by
  have h : ∃ g, rI g = rI y := ⟨y, rfl⟩
  rw [RankinSelbergTheory.uI, dif_pos h]
  exact (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).emb.injective h.choose_spec

theorem localChart_matrixOfUnit (φ : Fa K n) (g : GK K n) (y : ArchimedeanGL₃ K n) : RankinSelbergTheory.lc φ g (rI y) = φ (g * (y, 1)) := by
  rw [RankinSelbergTheory.lc, unitOfMatrix_matrixOfUnit]

theorem cont_of {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n)))
    (hf : RankinSelbergTheory.Fix U φ) : Continuous φ := by
  rw [continuous_iff_continuousAt]
  rintro ⟨h0, k0⟩
  have c1 : Continuous fun y : GK K n => RankinSelbergTheory.lc φ (1, k0) (rI y.1) :=
    (hs (1, k0)).continuousOn.comp_continuous
      ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).emb.continuous.comp continuous_fst) fun y => ⟨y.1, rfl⟩
  refine c1.continuousAt.congr ?_
  have hN : IsOpen ((fun y : GK K n => k0⁻¹ * y.2) ⁻¹' (U : Set (GF K n))) :=
    hU.preimage (continuous_const.mul continuous_snd)
  have hm : ((h0, k0) : GK K n) ∈ (fun y : GK K n => k0⁻¹ * y.2) ⁻¹' (U : Set (GF K n)) := by
    show k0⁻¹ * k0 ∈ U
    rw [inv_mul_cancel]
    exact U.one_mem
  filter_upwards [hN.mem_nhds hm] with y hy
  rw [localChart_matrixOfUnit]
  have e1 : y = ((1, k0) * (y.1, 1)) * (1, k0⁻¹ * y.2) := by
    refine Prod.ext ?_ ?_
    · show y.1 = 1 * y.1 * 1
      simp
    · show y.2 = k0 * 1 * (k0⁻¹ * y.2)
      simp
  conv_rhs => rw [e1]
  exact (hf _ hy _).symm

def stab (φ : Fa K n) : Subgroup (GF K n) where
  carrier := {k | ∀ g, φ (g * (1, k)) = φ g}
  mul_mem' := by
    intro a b ha hb g
    have e1 : g * ((1, a * b) : GK K n) = g * (1, a) * (1, b) := by
      rw [mul_assoc]
      refine congrArg (g * ·) (Prod.ext ?_ rfl)
      show (1 : ArchimedeanGL₃ K n) = 1 * 1
      simp
    rw [e1, hb, ha]
  one_mem' := by
    intro g
    have e1 : ((1, 1) : GK K n) = 1 := rfl
    rw [e1, mul_one]
  inv_mem' := by
    intro a ha g
    have e1 : g = g * (1, a⁻¹) * (1, a) := by
      rw [mul_assoc]
      have : ((1, a⁻¹) : GK K n) * (1, a) = 1 := Prod.ext (by show (1 : ArchimedeanGL₃ K n) * 1 = 1; simp) (by show a⁻¹ * a = 1; simp)
      rw [this, mul_one]
    conv_rhs => rw [e1]
    exact (ha _).symm

theorem lev_iff' (φ : Fa K n) : IsOpen ((stab φ : Subgroup (GF K n)) : Set (GF K n)) ↔
    ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U φ :=
  ⟨fun h => ⟨stab φ, h, fun u hu g => hu g⟩, fun ⟨U, hU, hf⟩ =>
    Subgroup.isOpen_mono (H₁ := U) (fun u hu g => hf u hu g) hU⟩

def pr (e : RamanujanSelberg.G K n ≃ₜ* GK K n) : Fa K n ≃ₗ[ℂ] AdelicFunction K n := LinearEquiv.funCongrLeft ℂ ℂ e.toMulEquiv.toEquiv

theorem pullbackFunction_apply (e : RamanujanSelberg.G K n ≃ₜ* GK K n) (f : Fa K n) : pr e f = f ∘ e := rfl

theorem fd_map (e : RamanujanSelberg.G K n ≃ₜ* GK K n) (S : Submodule ℂ (Fa K n)) :
    FiniteDimensional ℂ (S.map (pr e).toLinearMap) ↔ FiniteDimensional ℂ S :=
  ⟨fun h => ((pr e).submoduleMap S).symm.finiteDimensional, fun h => ((pr e).submoduleMap S).finiteDimensional⟩

section cap
variable {𝕜 : Type} [RCLike 𝕜] {H H' : Type} [Group H] [Group H']

theorem lie_comp (j : GL (Fin n) 𝕜 →* H) (f : H →* H') (X : Matrix (Fin n) (Fin n) 𝕜) (ψ : H' → ℂ) (g : H) :
    RamanujanSelberg.lie j X (ψ ∘ f) g = RamanujanSelberg.lie (f.comp j) X ψ (f g) := by
  simp only [RamanujanSelberg.lie, Function.comp, map_mul, MonoidHom.comp_apply]

theorem dE_comp_monoidHom (j : GL (Fin n) 𝕜 →* H) (f : H →* H') (a b : Fin n) (ψ : H' → ℂ) (g : H) :
    RamanujanSelberg.elementaryLieDerivative j a b (ψ ∘ f) g = RamanujanSelberg.elementaryLieDerivative (f.comp j) a b ψ (f g) := by
  simp only [RamanujanSelberg.elementaryLieDerivative, lie_comp]

theorem capelli_comp (j : GL (Fin n) 𝕜 →* H) (f : H →* H') (u : ℂ) (ψ : H' → ℂ) :
    capelli j u (ψ ∘ f) = capelli (f.comp j) u ψ ∘ f := by
  have key : ∀ (σ : Equiv.Perm (Fin n)) (L : List (Fin n)),
      L.foldr (fun b h x => RamanujanSelberg.elementaryLieDerivative j (σ b) b h x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * h x else 0) (ψ ∘ f) =
      (L.foldr (fun b h x => RamanujanSelberg.elementaryLieDerivative (f.comp j) (σ b) b h x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * h x else 0) ψ) ∘ f := by
    intro σ L
    induction L with
    | nil => rfl
    | cons b L ih =>
      simp only [List.foldr_cons]
      rw [ih]
      funext x
      simp only [Function.comp, dE_comp_monoidHom]
  funext g
  simp only [capelli, Function.comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [key]
  rfl

end cap
end Eb
end AutomorphicRepComparison
