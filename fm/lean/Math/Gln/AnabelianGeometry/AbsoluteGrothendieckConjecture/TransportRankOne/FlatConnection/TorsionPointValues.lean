import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.PolydiscAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Intertwining

namespace AbsoluteGrothendieck.TransportRankOne.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def polydiscFunctionSubring (p : ℕ) [Fact p.Prime] (h : ℕ) : Subring (padicComplexPowerSeries p h) where
  carrier := {f | ConvergesOnOpenPolydisc₂ p f}
  mul_mem' := fun ha hb r hr => mul_mem (ha r hr) (hb r hr)
  one_mem' := fun _ _ => one_mem _
  add_mem' := fun ha hb r hr => add_mem (ha r hr) (hb r hr)
  zero_mem' := fun _ _ => zero_mem _
  neg_mem' := fun ha r hr => neg_mem (ha r hr)

theorem C_mem_polydiscFunctionSubring {h : ℕ} (a : ℂ_[p]) : (C a : padicComplexPowerSeries p h) ∈ polydiscFunctionSubring p h := fun _ _ => isRestricted_monomial _ _ _

theorem evZ_C₂ (hS : TorsionTranslationRingHom p) {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (a : ℂ_[p]) :
    evZ p ζ (C a : padicComplexPowerSeries p h) = a := by
  obtain ⟨h1, -, h3, -⟩ := (hS h).2.2.2.2.2 ζ hζ
  rw [← (h1 _ (C_mem_polydiscFunctionSubring a)).2, h3, constantCoeff_C]

section
variable (hS : TorsionTranslationRingHom p) {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ)
include hS hζ
theorem evZ_mul {f g : padicComplexPowerSeries p h} (hf : f ∈ polydiscFunctionSubring p h) (hg : g ∈ polydiscFunctionSubring p h) :
    evZ p ζ (f * g) = evZ p ζ f * evZ p ζ g := by
  obtain ⟨h1, h2, -⟩ := (hS h).2.2.2.2.2 ζ hζ
  rw [← (h1 _ (mul_mem hf hg : f * g ∈ polydiscFunctionSubring p h)).2, ← (h1 _ hf).2, ← (h1 _ hg).2, (h2 _ _ hf hg).2, map_mul]
theorem evZ_add {f g : padicComplexPowerSeries p h} (hf : f ∈ polydiscFunctionSubring p h) (hg : g ∈ polydiscFunctionSubring p h) :
    evZ p ζ (f + g) = evZ p ζ f + evZ p ζ g := by
  obtain ⟨h1, h2, -⟩ := (hS h).2.2.2.2.2 ζ hζ
  rw [← (h1 _ (add_mem hf hg : f + g ∈ polydiscFunctionSubring p h)).2, ← (h1 _ hf).2, ← (h1 _ hg).2, (h2 _ _ hf hg).1, map_add]
theorem evZ_sub {f g : padicComplexPowerSeries p h} (hf : f ∈ polydiscFunctionSubring p h) (hg : g ∈ polydiscFunctionSubring p h) :
    evZ p ζ (f - g) = evZ p ζ f - evZ p ζ g := by
  rw [eq_sub_iff_add_eq, ← evZ_add hS hζ (sub_mem hf hg) hg, sub_add_cancel]
theorem evZ_zero : evZ p ζ (0 : padicComplexPowerSeries p h) = 0 := by simpa using evZ_C₂ hS hζ 0
theorem evZ_sum {ι : Type} (t : Finset ι) {f : ι → padicComplexPowerSeries p h} (hf : ∀ i, f i ∈ polydiscFunctionSubring p h) :
    evZ p ζ (∑ i ∈ t, f i) = ∑ i ∈ t, evZ p ζ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using evZ_zero hS hζ
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, evZ_add hS hζ (hf i) (sum_mem fun j _ => hf j), ih]
theorem matrix_map_evZ_mul {l m n : ℕ} {A : Matrix (Fin l) (Fin m) (padicComplexPowerSeries p h)} {B : Matrix (Fin m) (Fin n) (padicComplexPowerSeries p h)}
    (hA : ∀ i j, A i j ∈ polydiscFunctionSubring p h) (hB : ∀ i j, B i j ∈ polydiscFunctionSubring p h) :
    (A * B).map (evZ p ζ) = A.map (evZ p ζ) * B.map (evZ p ζ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [evZ_sum hS hζ _ fun k => mul_mem (hA i k) (hB k j)]
  exact Finset.sum_congr rfl fun k _ => evZ_mul hS hζ (hA i k) (hB k j)
theorem evZ_log (i : Fin h) : evZ p ζ (logOneAddX₂ p i) = 0 := by
  obtain ⟨h1, -, -, -, -, h6, -⟩ := (hS h).2.2.2.2.2 ζ hζ
  rw [← (h1 _ ((hS h).2.2.1 i)).2, h6]
  show logOneAddX₂ p i 0 = 0
  simp [logOneAddX₂]
end

variable {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}

theorem inertiaAction_mem_polydiscFunctionSubring (hS : TorsionTranslationRingHom p) (σ : padicInertiaSubgroup p) {f : padicComplexPowerSeries p (d + 1 + e)} (hf : f ∈ polydiscFunctionSubring p _) :
    inertiaActionPowerSeriesHom act σ f ∈ polydiscFunctionSubring p _ := by
  rw [← ps_R_eq]
  exact (hS _).2.2.2.2.1 _ _ _ f hf

theorem evZ_inertiaAction_eq_smul_evZ (hS : TorsionTranslationRingHom p) {ζ : Fin (d + 1 + e) → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (σ : padicInertiaSubgroup p)
    (ζ0 : Fin (d + 1 + e) → ℂ_[p])
    (h0 : ∀ i, (σ : padicAbsGaloisGroup p) • ζ0 i = evZ p ζ (iA p (th p (openActionMatrixEntry p act σ i)))) :
    IsPrimePowerTorsionPoint p ζ0 ∧ ∀ f ∈ polydiscFunctionSubring p _, evZ p ζ (inertiaActionPowerSeriesHom act σ f) = σ • evZ p ζ0 f := by
  obtain ⟨h1, -, -, -, -, -, -, h8⟩ := (hS _).2.2.2.2.2 ζ hζ
  obtain ⟨h2, h3⟩ := h8 _ σ _ ζ0 h0
  refine ⟨h2, fun f hf => ?_⟩
  rw [← (h1 _ (inertiaAction_mem_polydiscFunctionSubring hS σ hf)).2, ← ps_R_eq, h3 f hf, ← (((hS _).2.2.2.2.2 ζ0 h2).1 f hf).2, pshC_eq,
    AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.constantCoeff_subst_of_constantCoeff_zero₂ (hasSubst_transportSubstSeries _) (constantCoeff_transportSubstSeries _), constantCoeff_map]
  rfl

theorem ev_s_ex (hS : TorsionTranslationRingHom p) {ζ : Fin (d + 1 + e) → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (σ : padicInertiaSubgroup p) :
    ∃ ζ0, IsPrimePowerTorsionPoint p ζ0 ∧ ∀ f ∈ polydiscFunctionSubring p _, evZ p ζ (inertiaActionPowerSeriesHom act σ f) = σ • evZ p ζ0 f :=
  ⟨_, evZ_inertiaAction_eq_smul_evZ hS hζ σ (fun i => (σ : padicAbsGaloisGroup p)⁻¹ • evZ p ζ (iA p (th p (openActionMatrixEntry p act σ i))))
    fun _ => smul_inv_smul _ _⟩

theorem isCompatibleRootsOfUnity_eps₂ : isCompatibleRootsOfUnity p (eps p) := Classical.epsilon_spec (exists_isCompatibleRootsOfUnity (p := p) (CC := ℂ_[p]))

theorem exists_isOpen_evZ_inertiaAction_eq_smul (hS : TorsionTranslationRingHom p) {R : ℕ} {H0 : Subgroup (padicInertiaSubgroup p)}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))} (hG : galoisOpenActionCocycleData p (d + 1 + e) R act H0 U)
    {ζ : Fin (d + 1 + e) → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      H ≤ H0 ∧ ∀ σ ∈ H, ∀ f ∈ polydiscFunctionSubring p _, evZ p ζ (inertiaActionPowerSeriesHom act σ f) = σ • evZ p ζ f := by
  have hε := isCompatibleRootsOfUnity_eps₂ (p := p)
  obtain ⟨n, hn⟩ := id hζ
  have hn1 : ∀ i, ζ i ^ p ^ (n + 1) = 1 := fun i => by rw [pow_succ, pow_mul, hn, one_pow]
  obtain ⟨H, h1, h2, h3, -⟩ := hG.2.2.2.2 (n + 1) (fun i => ζ i - 1) (fun i => by rw [add_sub_cancel, hn1]) 0
  refine ⟨H, h1, h2, fun σ hσ => (evZ_inertiaAction_eq_smul_evZ hS hζ σ ζ fun i => ?_).2⟩
  haveI : NeZero (p ^ (n + 1)) := ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  have h4 : ∀ i, ∃ l : ℕ, eps p (n + 1) ^ l = ζ i := fun i => by
    obtain ⟨l, -, hl⟩ := (isCompatibleRootsOfUnity_isPrimitiveRoot hε (n + 1)).eq_pow_of_pow_eq_one (hn1 i)
    exact ⟨l, hl⟩
  choose l hl using h4
  have he := isCompatibleRootsOfUnity_pow_eq_one hε (n + 1)
  have hψ : ∀ a, sz_chr (p := p) (n + 1) _ he l a ^ p ^ (n + 1) = 1 := fun a => by
    rw [sz_chr_apply, ← pow_mul, mul_comm, pow_mul, he, one_pow]
  rw [((hS _).2.2.2.2.2 ζ hζ).2.2.2.2.1 (sz_chr (n + 1) _ he l) ⟨_, hψ⟩ fun i => by rw [sz_chr_single, hl]]
  choose b hb using (h3 σ hσ).2 i
  have e1 : openActionMatrixEntry p act σ i = Pi.single i 1 + (p ^ (n + 1)) • b := by
    funext j
    have := hb j
    rw [sub_eq_iff_eq_add'] at this
    rw [this, Pi.add_apply, Pi.single_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
    simp only [eq_comm]
  rw [e1, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, hψ, mul_one, sz_chr_single, hl]
  exact AbsoluteGrothendieck.MultivariableSenOperator.J.smul_rootOfUnity_eq_self_of_pow_dvd_chi_sub_one (S := rankOneBaseCp p) (by omega) (hn1 i) σ (h3 σ hσ).1

end
end AbsoluteGrothendieck.TransportRankOne.Fl
