import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.PairingHeckeAdjoint
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnitaryRepresentation
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.SmoothFunctions
set_option autoImplicit false
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ latticeImage OpenLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.HeckeAdjointForm
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : UnitaryBaseChange.Sym G A ι κ}
  {w : S.CoefficientSystem δ} {g : UnitaryBaseChange.Glob G Gf} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)}
  {h : M.Y →ₗ[ℂ] AutomorphicCohomology.Frm G Gf ι δ} {L : ArithmeticGroupCohomology.Level ℂ Gf} {c : AutomorphicCohomology.Frm G Gf ι δ}
theorem form_cont (hL : OpenLev L) (hc : AutomorphicCohomology.Form w (latticeImage g) L c) : Continuous c := by
  obtain ⟨-, J, o, -, hle, e⟩ := hL
  have hi : ∀ x y, ∀ u ∈ J, c (x, y * u) = c (x, y) := fun x y u hu => by
    have := hc.1.lev ⟨u, hle hu⟩ (x, y)
    simpa [e u hu] using this
  refine continuous_iff_continuousAt.2 fun q0 => ?_
  obtain ⟨x0, y0⟩ := q0
  have ho : IsOpen {q : G × Gf | y0⁻¹ * q.2 ∈ J} := o.preimage (by fun_prop)
  have : (fun q => c q) =ᶠ[𝓝 (x0, y0)] fun q => c (q.1, y0) := by
    filter_upwards [ho.mem_nhds (show (x0, y0) ∈ _ by simpa using J.one_mem)] with q hq
    simpa using hi q.1 y0 _ hq
  exact (((UnitaryBaseChange.IsLocallySmoothRestriction.cont (L := S.toLG) (hc.2 y0))).comp continuous_fst).continuousAt.congr this.symm

theorem bdd {Γ : Subgroup (G × Gf)} {u : G × Gf → ℂ} (hu : Continuous u) (hΓ : ∀ γ ∈ Γ, ∀ x, u (γ * x) = u x)
    {Q : Set (G × Gf)} (hQ : IsCompact Q) (hs : ∀ x, u x ≠ 0 → ∃ γ ∈ Γ, ∃ q ∈ Q, x = γ * q) : ∃ B, ∀ x, ‖u x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn hu.continuousOn
  refine ⟨max B 0, fun x => ?_⟩
  by_cases h : u x = 0
  · simp [h]
  · obtain ⟨γ, hγ, q, hq, e⟩ := hs x h
    rw [e, hΓ γ hγ]
    exact (hB q hq).trans (le_max_left _ _)

theorem fd_int (g : UnitaryBaseChange.Glob G Gf) {f : g.H → ℂ} (hf : ∀ γ ∈ g.Γ, ∀ x, f (γ * x) = f x) (y : g.H) :
    ∫ x in g.D, f (x * y) ∂g.μ = ∫ x in g.D, f x ∂g.μ := by
  have fy : IsFundamentalDomain g.Γ ((· * y) ⁻¹' g.D) g.μ :=
    g.hD.preimage_of_equiv (measurePreserving_mul_right g.μ y).quasiMeasurePreserving Function.bijective_id
      fun γ x => mul_assoc γ.1 x y
  rw [g.hD.setIntegral_eq fy (f := fun x => f (x * y))
    fun γ x => by show f (γ.1 * x * y) = _; rw [mul_assoc, hf _ γ.2]]
  exact (measurePreserving_mul_right g.μ y).setIntegral_preimage_emb (measurableEmbedding_mulRight y) f g.D

theorem heck_apply_eq_asAlgebraHom (H : AutomorphicCohomology.HarmonicRepresentatives w g i h) (t : MonoidAlgebra ℂ Gf) (y : M.Y) :
    AutomorphicCohomology.heckeActionForm t (h y) = h (M.π.asAlgebraHom t y) := by
  funext x
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp [AutomorphicCohomology.heckeActionForm]
  | add a b ha hb =>
    show ArithmeticGroupCohomology.transl _ (a + b) _ _ = _
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, Pi.add_apply, Pi.add_apply, ← ha, ← hb]
    rfl
  | single u s =>
    show ArithmeticGroupCohomology.transl _ (MonoidAlgebra.single u s) _ _ = _
    rw [ArithmeticGroupCohomology.transl_single, Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul, Pi.smul_apply, H.eqv]

theorem int_pair (H : AutomorphicCohomology.HarmonicRepresentatives w g i h) (hL : OpenLev L) (hc : AutomorphicCohomology.Form w (latticeImage g) L c) (hs : AutomorphicCohomology.HasCompactSupportModLattice (latticeImage g) c) (y : M.Y) :
    Integrable (fun x => ∑ p, c (g.e x) p * conj (h y (g.e x) p)) (g.μ.restrict g.D) := by
  have fin : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
  refine integrable_finsetSum _ fun p _ => ?_
  obtain ⟨φ, -, hφ⟩ := H.rep y p
  have e : (fun x => c (g.e x) p * conj (h y (g.e x) p)) = fun x => c (g.e x) p * conj (φ.1 x) :=
    funext fun x => by rw [hφ x]
  rw [e]
  have hu : Continuous fun x => c x p := (continuous_apply p).comp (form_cont hL hc)
  obtain ⟨Q, hQ, hq⟩ := hs
  obtain ⟨B, hB⟩ := bdd hu (fun γ hγ x => by simp only [hc.1.inv γ hγ x]) hQ
    fun x hx => hq x fun h0 => hx (by simp [h0])
  have i1 : Integrable φ.1 (g.μ.restrict g.D) := φ.2.2.2.1.integrable one_le_two
  have i2 : Integrable (fun x => conj (φ.1 x)) (g.μ.restrict g.D) :=
    i1.norm.mono' (Complex.continuous_conj.comp φ.2.1).aestronglyMeasurable (.of_forall fun x => by simp)
  exact i2.bdd_mul (hu.comp g.e.continuous).aestronglyMeasurable (.of_forall fun x => hB _)

theorem innr_map_add_right (H : AutomorphicCohomology.HarmonicRepresentatives w g i h) (hL : OpenLev L) (hc : AutomorphicCohomology.Form w (latticeImage g) L c) (hs : AutomorphicCohomology.HasCompactSupportModLattice (latticeImage g) c) (y z : M.Y) :
    AutomorphicCohomology.formInnerProduct g c (h (y + z)) = AutomorphicCohomology.formInnerProduct g c (h y) + AutomorphicCohomology.formInnerProduct g c (h z) := by
  simp only [AutomorphicCohomology.formInnerProduct]
  rw [← integral_add (int_pair H hL hc hs y) (int_pair H hL hc hs z)]
  refine congrArg _ (funext fun x => ?_)
  simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem innr_map_smul_right (s : ℂ) (y : M.Y) : AutomorphicCohomology.formInnerProduct g c (h (s • y)) = conj s * AutomorphicCohomology.formInnerProduct g c (h y) := by
  simp only [AutomorphicCohomology.formInnerProduct]
  rw [← integral_const_mul]
  refine congrArg _ (funext fun x => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

theorem innr_map_pi_eq_of_character_eq_one (H : AutomorphicCohomology.HarmonicRepresentatives w g i h) (hc : AutomorphicCohomology.Form w (latticeImage g) L c) {k : Gf} (hk : k ∈ L.K) (hχ : L.χ ⟨k, hk⟩ = 1)
    (y : M.Y) : AutomorphicCohomology.formInnerProduct g c (h (M.π k y)) = AutomorphicCohomology.formInnerProduct g c (h y) := by
  let F : g.H → ℂ := fun x => ∑ p, c (g.e x) p * conj (h y (g.e x) p)
  have hinv : ∀ γ ∈ g.Γ, ∀ x, F (γ * x) = F x := fun γ hγ x => by
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨φ, -, hφ⟩ := H.rep y p
    have hφ' : ∀ z, φ.1 z = h y (g.e z) p := hφ
    rw [← hφ', ← hφ', φ.2.2.1 γ hγ x, map_mul, hc.1.inv (g.e γ) ⟨γ, hγ, rfl⟩]
  have he : ∀ x, g.e (x * g.j2 k) = ((g.e x).1, (g.e x).2 * k) := fun x => by
    have e2 : g.e (g.j2 k) = ((1 : G), k) := g.e.apply_symm_apply _
    rw [map_mul, e2]
    exact Prod.ext (mul_one _) rfl
  have e1 : ∀ x, (∑ p, c (g.e x) p * conj (h (M.π k y) (g.e x) p)) = F (x * g.j2 k) := fun x => by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [he, H.eqv]
    have := congrFun (hc.1.lev ⟨k, hk⟩ (g.e x)) p
    rw [hχ, Units.val_one, one_smul] at this
    rw [this]
  show ∫ x in g.D, _ ∂g.μ = ∫ x in g.D, F x ∂g.μ
  simp only [e1]
  exact fd_int g hinv _

end ArtinGaloisProofs.HeckeAdjointForm
