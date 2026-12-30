import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.UnitaryGroup.SphericalEigenvalues
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open scoped Matrix Classical Topology DefiniteUnitaryGroup UnitaryBaseChange
open NumberField Finset
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG splitPlaceProjection act)
open AutomorphyLiftingStatement (conjPlace)
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceHeckeEigenvalues

theorem reps_mul_central {G : Type} [Group G] (K : Subgroup G) {t z : G} (hz : ∀ g, z * g = g * z)
    {J : Finset G} (h : DefiniteUnitaryGroup.IsReps K t J) : DefiniteUnitaryGroup.IsReps K (t * z) (J.image (· * z)) := by
  have e1 : ∀ u v : G, u * (t * z) * v = (u * t * v) * z := fun u v => by
    calc u * (t * z) * v = u * t * (z * v) := by group
      _ = u * t * (v * z) := by rw [hz v]
      _ = (u * t * v) * z := by group
  have hz' : ∀ g, z⁻¹ * g * z = g := fun g => by rw [mul_assoc, ← hz g]; group
  have e2 : ∀ d X : G, (d * z)⁻¹ * (X * z) = d⁻¹ * X := fun d X => by
    rw [mul_inv_rev, show z⁻¹ * d⁻¹ * (X * z) = z⁻¹ * (d⁻¹ * X) * z by group, hz']
  refine ⟨fun j hj => ?_, fun u hu v hv => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨u, hu, v, hv, rfl⟩ := h.1 c hc
    exact ⟨u, hu, v, hv, (e1 u v).symm⟩
  · obtain ⟨c, ⟨hcJ, hcK⟩, huniq⟩ := h.2 u hu v hv
    refine ⟨c * z, ⟨Finset.mem_image_of_mem _ hcJ, by rw [e1, e2]; exact hcK⟩, ?_⟩
    rintro j ⟨hj, hjK⟩
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hj
    rw [e1, e2] at hjK
    rw [huniq c' ⟨hc', hjK⟩]

theorem reps_central {G : Type} [Group G] (K : Subgroup G) {z : G} (hz : ∀ g, z * g = g * z) :
    DefiniteUnitaryGroup.IsReps K z {z} := by
  refine ⟨fun j hj => ⟨1, one_mem _, 1, one_mem _, by rw [Finset.mem_singleton.1 hj]; group⟩,
    fun u hu v hv => ⟨z, ⟨Finset.mem_singleton_self _, ?_⟩, fun j hj => Finset.mem_singleton.1 hj.1⟩⟩
  rw [show z⁻¹ * (u * z * v) = z⁻¹ * (z * u) * v by rw [← hz u]; group]
  simpa using mul_mem hu hv

section loc
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}

theorem z_central (g : GLv (Fin N) w) : UnitaryTraceFormula.tk w N N * g = g * UnitaryTraceFormula.tk w N N := by
  apply Units.ext
  ext a b
  simp [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem tk_inv_mul_tk_eq {i : ℕ} (hi : i ≤ N) :
    (UnitaryTraceFormula.tk w N i)⁻¹ * UnitaryTraceFormula.tk w N N = SymplecticTransfer.tμ N w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N (N - i))) := by
  rw [UnitaryTraceFormula.tk, UnitaryTraceFormula.tk, ← SymplecticTransfer.tμ_neg, ← SymplecticTransfer.tμ_add]
  congr 1
  funext a
  have := a.isLt
  by_cases h : (a : ℕ) < i
  · simp [LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj, h]; omega
  · simp [LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj, h]; omega

theorem lam_eq (α : Fin N → ℂ) : UnitarySimilitudeShimura.HeckePolynomialTransfer.cT w N α N = ∏ i, α i := by
  have hps : powersetCard N (univ : Finset (Fin N)) = {univ} := by
    have := Finset.powersetCard_self (univ : Finset (Fin N))
    simpa using this
  rw [cT_eq_ev_ms le_rfl, UnitaryTraceFormula.ev, AutomorphicRepresentationsGL.ms, Finset.esymm_map_val, hps]
  simp

theorem heckeEigenvalue_sub_eq_prod_mul_inv {i : ℕ} (hi : i ≤ N) (α : Fin N → ℂ) (h0 : ∀ a, α a ≠ 0) :
    UnitarySimilitudeShimura.HeckePolynomialTransfer.cT w N α (N - i) = (∏ a, α a) * UnitaryTraceFormula.ev w N i ((AutomorphicRepresentationsGL.ms α).map (·⁻¹)) := by
  rw [cT_eq_ev_ms (Nat.sub_le N i), UnitaryTraceFormula.ev, UnitaryTraceFormula.ev, esymm_inv hi α h0, show N - (N - i) = i by omega, mul_comm (N - i) i]
  ring
end loc

section glob
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)}
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem eig_fwd (F : DefiniteUnitaryGroup.Frame N B C S) {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)}
    (hirr : DefiniteUnitaryGroup.Irr (act UnitaryBaseChange.t1) π) {w : Pl k} (hw : w ∉ S) (hc : conjPlace k w ≠ w)
    {σ : Rp (GLv (Fin N) w)} (hσ : DefiniteUnitaryGroup.Comp UnitaryBaseChange.t1 π (F.ψ w hw) σ) {α : Fin N → ℂ} (hα : AutomorphicRepresentationsGL.HeckeM σ α)
    {f : FiniteAdelicUnitaryGroup₄ B C → κ → ℂ} (hf : f ∈ π) (hK : ∀ u ∈ F.K ⊓ LocalUnitarySubgroup₂ B C w, act UnitaryBaseChange.t1 u f = f) {i : ℕ} (hi : i ≤ N)
    {J : Finset (GLv (Fin N) w)} (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (UnitaryTraceFormula.tk w N i) J) :
    ArtinGalois.DC.LocalHeckeSum F w hw J f = UnitaryTraceFormula.ev w N i (AutomorphicRepresentationsGL.ms α) • f := by
  obtain ⟨k1, hk1, k2, hk2, e⟩ := UnitarySimilitudeShimura.HeckePolynomialTransfer.exists_ind_Fj_eq_mul_ind_Lj_mul (w := w) hi
  rw [hc_eq, ← cT_eq_ev_ms hi]
  exact sum_act_reps_eq_eigenvalue_smul F hirr hw hc hσ hα hf hK hi (reps_conv _ hk1 hk2 (by rw [heckeElement_eq_cocharacter₂]; exact e) hJ)

theorem eig_inv (F : DefiniteUnitaryGroup.Frame N B C S) {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)}
    (hirr : DefiniteUnitaryGroup.Irr (act UnitaryBaseChange.t1) π) {w : Pl k} (hw : w ∉ S) (hc : conjPlace k w ≠ w)
    {σ : Rp (GLv (Fin N) w)} (hσ : DefiniteUnitaryGroup.Comp UnitaryBaseChange.t1 π (F.ψ w hw) σ) {α : Fin N → ℂ} (hα : AutomorphicRepresentationsGL.HeckeM σ α)
    {f : FiniteAdelicUnitaryGroup₄ B C → κ → ℂ} (hf : f ∈ π) (hK : ∀ u ∈ F.K ⊓ LocalUnitarySubgroup₂ B C w, act UnitaryBaseChange.t1 u f = f) {i : ℕ} (hi : i ≤ N)
    {J : Finset (GLv (Fin N) w)} (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (UnitaryTraceFormula.tk w N i)⁻¹ J) :
    ArtinGalois.DC.LocalHeckeSum F w hw J f = UnitaryTraceFormula.ev w N i ((AutomorphicRepresentationsGL.ms α).map (·⁻¹)) • f := by
  have hz : ∀ g : GLv (Fin N) w, UnitaryTraceFormula.tk w N N * g = g * UnitaryTraceFormula.tk w N N := z_central
  have hzeig : act UnitaryBaseChange.t1 (ArtinGalois.DC.jw F w hw (UnitaryTraceFormula.tk w N N)) f = UnitarySimilitudeShimura.HeckePolynomialTransfer.cT w N α N • f := by
    obtain ⟨k1, hk1, k2, hk2, e⟩ := UnitarySimilitudeShimura.HeckePolynomialTransfer.exists_ind_Fj_eq_mul_ind_Lj_mul (w := w) (N := N) le_rfl
    have := sum_act_reps_eq_eigenvalue_smul F hirr hw hc hσ hα hf hK le_rfl
      (reps_conv _ hk1 hk2 (by rw [heckeElement_eq_cocharacter₂]; exact e) (reps_central (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) hz))
    simpa using this
  have hR0 := reps_mul_central (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) hz hJ
  have hR : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (SymplecticTransfer.tμ N w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N (N - i))))
      (J.image (· * UnitaryTraceFormula.tk w N N)) := by
    rw [tk_inv_mul_tk_eq (w := w) hi] at hR0
    convert hR0
  have h2 := sum_act_reps_eq_eigenvalue_smul F hirr hw hc hσ hα hf hK (Nat.sub_le N i) hR
  have inj : Set.InjOn (· * UnitaryTraceFormula.tk w N N) (J : Set (GLv (Fin N) w)) := fun a _ b _ e => mul_right_cancel e
  rw [Finset.sum_image (f := fun c => act UnitaryBaseChange.t1 (ArtinGalois.DC.jw F w hw c) f) inj] at h2
  have h3 : ∑ c ∈ J, act UnitaryBaseChange.t1 (ArtinGalois.DC.jw F w hw (c * UnitaryTraceFormula.tk w N N)) f =
      UnitarySimilitudeShimura.HeckePolynomialTransfer.cT w N α N • ∑ c ∈ J, act UnitaryBaseChange.t1 (ArtinGalois.DC.jw F w hw c) f := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, map_mul, Module.End.mul_apply, hzeig, map_smul]
  rw [h3] at h2
  rw [hc_eq]
  by_cases f0 : f = 0
  · subst f0; simp
  have l0 : UnitarySimilitudeShimura.HeckePolynomialTransfer.cT w N α N ≠ 0 := by
    intro e
    apply f0
    rw [e, zero_smul] at hzeig
    have := congrArg (act UnitaryBaseChange.t1 (ArtinGalois.DC.jw F w hw (UnitaryTraceFormula.tk w N N))⁻¹) hzeig
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, map_zero] at this
  have h0 : ∀ a, α a ≠ 0 := by
    rw [lam_eq] at l0
    exact fun a => (Finset.prod_ne_zero_iff.1 l0) a (Finset.mem_univ a)
  rw [heckeEigenvalue_sub_eq_prod_mul_inv hi α h0, lam_eq] at h2
  rw [lam_eq] at l0
  rw [mul_smul] at h2
  exact smul_right_injective _ l0 h2
end glob
end ArtinGaloisProofs.SplitPlaceHeckeEigenvalues
