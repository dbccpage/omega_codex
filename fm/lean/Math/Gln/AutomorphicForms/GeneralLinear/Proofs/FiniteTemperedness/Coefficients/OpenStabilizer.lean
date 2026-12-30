import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.Coefficients.SmallCongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.ColumnAverageEquivariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_coef
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {v : Pl k}

omit [AdeleTopologyProperties k] in
theorem exists_boundedContinuous_of_isCuspForm₂ {u : G k n → ℂ} (h : IsCuspForm u) : ∃ b : AdelicBoundedContinuous k n, ⇑b = u := by
  obtain ⟨C, hC⟩ := h.bdd
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup u h.cont C hC, rfl⟩

theorem exists_boundedContinuous_of_mem_span (clsp : LocalZetaFunction.ClassClosedUnderSpan) {f : Form k} {ψ u} (hψ : InCuspidalClass f ψ) (hu : u ∈ spn {v} ψ) : ∃ b : AdelicBoundedContinuous k f.n, ⇑b = u := by
  by_cases h : u = 0
  · exact ⟨0, by simp [h]⟩
  · exact exists_boundedContinuous_of_isCuspForm₂ (clsp k f ψ u _ hψ hu h).1

def WhittakerLinearMap (clsp : LocalZetaFunction.ClassClosedUnderSpan) (co1 : MirabolicExpansion.St_co1) (v : Pl k) {f : Form k} {ψ} (hψ : InCuspidalClass f ψ) : spn {v} ψ →ₗ[ℂ] G k f.n → ℂ where
  toFun u := co 1 0 u.1
  map_add' u u' := by
    obtain ⟨L, -, hL⟩ := (co1 k f.n 1).clm 0
    obtain ⟨b, hb⟩ := exists_boundedContinuous_of_mem_span clsp hψ u.2
    obtain ⟨b', hb'⟩ := exists_boundedContinuous_of_mem_span clsp hψ u'.2
    rw [Submodule.coe_add, ← hb, ← hb', ← BoundedContinuousFunction.coe_add, ← hL, ← hL, ← hL, map_add, BoundedContinuousFunction.coe_add]
  map_smul' a u := by
    obtain ⟨L, -, hL⟩ := (co1 k f.n 1).clm 0
    obtain ⟨b, hb⟩ := exists_boundedContinuous_of_mem_span clsp hψ u.2
    rw [Submodule.coe_smul, ← hb, show a • ⇑b = ⇑(a • b) from rfl, ← hL, ← hL, map_smul]
    rfl

theorem Wl_ne_zero_of_ne_zero (clsp : LocalZetaFunction.ClassClosedUnderSpan) (co1 : MirabolicExpansion.St_co1) (co4 : MirabolicExpansion.CoefficientFourierRelation) (cusp : AdelicAnalysis.St_cusp) {f : Form k} {ψ} (hψ : InCuspidalClass f ψ) (u : spn {v} ψ) (hu : u ≠ 0) :
    WhittakerLinearMap clsp co1 v hψ u ≠ 0 := by
  have h0 : u.1 ≠ 0 := fun e => hu (Subtype.ext e)
  have h1 := (clsp k f ψ u.1 _ hψ u.2 h0).1
  obtain ⟨b, hb⟩ := exists_boundedContinuous_of_isCuspForm₂ h1
  have := (co4 k f.n 1 b one_ne_zero (hb ▸ (cusp k f.n _).1 h1)).2 fun e => h0 (by rw [← hb, e]; rfl)
  rwa [hb] at this

theorem zn (pc : PoincareParseval.AllPlaceFactorProperties) (pcF : PoincareParseval.FinitePlaceFactorExists) (mat : ReductionTheory.St_mat) (co1 : MirabolicExpansion.St_co1) (co2 : MirabolicExpansion.St_co2) (cusp : AdelicAnalysis.St_cusp) (chr : AdelicAnalysis.St_char) (hpsi : AdelicAnalysis.St_psi)
    (h0 : 0 < n) {ψ : G k n → ℂ} (hψ : IsCuspForm ψ) (y : G k n) (hy : gv v y = 1) : NormInvariantUnipotentCentre (AdaptedFunctions.lw v 1 ψ y) := by
  obtain ⟨P, -, hP, -⟩ := pcF k v
  have A := pc k _ P n
  obtain ⟨e1, e2⟩ := hP n
  have com : ∀ x, y * finitePlaceEmbedding v x = finitePlaceEmbedding v x * y := fun x => by rw [← e1]; exact A.commuteOfProjEqOne y x (by rw [e2]; exact hy)
  obtain ⟨b, hb⟩ := exists_boundedContinuous_of_isCuspForm₂ hψ
  constructor
  · intro u g hu
    have h1 : IsUnipotentTrivialColumns₂ (0 + 1) (finitePlaceEmbedding v u) := ((mat _ n).z0 _).2.2.1.1 (by rw [← e1]; exact (A.uni.1 u hu).1)
    have h2 := (co2 k n 1 b (hb ▸ ((cusp k n _).1 hψ).1) 0).2.1 _ (y * finitePlaceEmbedding v g) h1
    rw [hb] at h2
    simp only [AdaptedFunctions.lw]
    rw [map_mul, ← mul_assoc, com u, mul_assoc, h2, norm_mul, (hpsi k).2.1, one_mul]
  · intro z g
    obtain ⟨η, h1, h2, -⟩ := (chr k).1 ⟨n, h0, ψ, hψ⟩
    have h3 : finitePlaceEmbedding v (blockScalarDiagonal n z : GL (Fin n) _) = blockScalarDiagonal n (P.ι z) := by rw [← e1]; exact A.dg.2.1 n z
    simp only [AdaptedFunctions.lw]
    rw [map_mul, ← mul_assoc, com, mul_assoc, h3, (co1 k n 1).cen 0 ψ _ _ (h2 _), norm_mul, h1.abs, one_mul]

omit [AdeleTopologyProperties k] in
theorem stab (bas : AdelicAnalysis.St_bas) (cmp : AdelicAnalysis.St_cmp) (levj : LocalZetaFunction.LevelIffLocalLevel) {f : Form k} {ψ} (hψ : InCuspidalClass f ψ) (h : GL (Fin f.n) (v.adicCompletion k)) :
    ∃ H : Subgroup (GL (Fin f.n) (v.adicCompletion k)), IsOpen (H : Set (GL (Fin f.n) (v.adicCompletion k))) ∧ ∀ x ∈ H, ∀ z g, ψ (g * finitePlaceEmbedding v (z * x * h)) = ψ (g * finitePlaceEmbedding v (z * h)) := by
  obtain ⟨-, -, M, -, hM⟩ := hψ
  have h1 : LocalZetaFunction.HasLevelAlong v (finitePlaceEmbedding v) (pv v M.val) ψ := (levj k v f.n M ψ).1 fun y g hy => hM y g (TestVectorFinitePlaces.near_mono hy (Set.subset_univ _) fun _ => le_rfl)
  have h2 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  refine ⟨(RecurrencesAndSeparation_Lib_klS.KlS (bas k) (cmp k f.n) v (pv v M.val)).comap (MulAut.conj h⁻¹).toMonoidHom,
    (RecurrencesAndSeparation_Lib_klS.isOpen_congruenceSubgroup₄ (bas k) (cmp k f.n) v h2).preimage (f := fun x => h⁻¹ * x * h⁻¹⁻¹) (by fun_prop), fun x hx z g => ?_⟩
  have := h1 (h⁻¹ * x * h⁻¹⁻¹) hx (g * finitePlaceEmbedding v (z * h))
  rw [mul_assoc, ← map_mul] at this
  rw [← this]
  congr 3
  group

end GeneralLinearForms.Proofs₂.FiniteTemperedness_coef
