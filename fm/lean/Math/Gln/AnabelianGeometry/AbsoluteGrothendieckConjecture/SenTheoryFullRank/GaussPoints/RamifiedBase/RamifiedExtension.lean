import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.GaloisAutomorphisms.FiniteExtensionAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.SpectralNorms.ClosedFiniteExtensions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.ShiftedPolynomials
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.GaloisPreliminaries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.CompletedUnramifiedField

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def rootOfP (m : ℕ) : PadicAlgCl p :=
  if h : 0 < m then Classical.choose (IsAlgClosed.exists_pow_nat_eq ((p : ℕ) : PadicAlgCl p) h)
  else 1

theorem rootOfP_pow {m : ℕ} (hm : 0 < m) : rootOfP p m ^ m = (p : PadicAlgCl p) := by
  unfold rootOfP
  rw [dif_pos hm]
  exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq ((p : ℕ) : PadicAlgCl p) hm)

variable (p) in
def rootOfPPadicComplex (m : ℕ) : ℂ_[p] := ((rootOfP p m : PadicAlgCl p) : ℂ_[p])

theorem rootOfPPadicComplex_pow {m : ℕ} (hm : 0 < m) : rootOfPPadicComplex p m ^ m = (p : ℂ_[p]) := by
  unfold rootOfPPadicComplex
  rw [PadicComplex.coe_eq, ← map_pow, rootOfP_pow hm, map_natCast]

theorem rootOfPPadicComplex_norm_pow {m : ℕ} (hm : 0 < m) : ‖rootOfPPadicComplex p m‖ ^ m = (p : ℝ)⁻¹ := by
  rw [← norm_pow, rootOfPPadicComplex_pow hm, padicComplex_norm_prime₄]

theorem rootOfPPadicComplex_norm_pos {m : ℕ} (hm : 0 < m) : 0 < ‖rootOfPPadicComplex p m‖ := by
  rcases (norm_nonneg (rootOfPPadicComplex p m)).lt_or_eq with h | h
  · exact h
  · have h1 := rootOfPPadicComplex_norm_pow (p := p) hm
    rw [← h, zero_pow hm.ne'] at h1
    have : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
    linarith

theorem rootOfPPadicComplex_norm_lt {m : ℕ} (hm : 0 < m) : ‖rootOfPPadicComplex p m‖ < 1 := by
  by_contra h
  rw [not_lt] at h
  have h1 := rootOfPPadicComplex_norm_pow (p := p) hm
  have h2 : (1 : ℝ) ≤ ‖rootOfPPadicComplex p m‖ ^ m := one_le_pow₀ h
  have h3 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  linarith

variable (p) in
def adjoinRootOfP (m : ℕ) : IntermediateField (completedMaxUnramified p) ℂ_[p] :=
  IntermediateField.adjoin (completedMaxUnramified p) {rootOfPPadicComplex p m}

theorem rootOfPPadicComplex_int (m : ℕ) : IsIntegral (completedMaxUnramified p) (rootOfPPadicComplex p m) :=
  (isAlgebraic_completedMaxUnramified_coe _).isIntegral

instance adjoinRootOfP_fd (m : ℕ) : FiniteDimensional (completedMaxUnramified p) (adjoinRootOfP p m) :=
  IntermediateField.adjoin.finiteDimensional (rootOfPPadicComplex_int m)

theorem rootOfPPadicComplex_mem (m : ℕ) : rootOfPPadicComplex p m ∈ adjoinRootOfP p m :=
  IntermediateField.mem_adjoin_simple_self _ _

theorem mem_adjoinRootOfP_of_mem_completedMaxUnramified (m : ℕ) {x : ℂ_[p]} (hx : x ∈ completedMaxUnramified p) : x ∈ adjoinRootOfP p m :=
  (adjoinRootOfP p m).algebraMap_mem ⟨x, hx⟩

theorem adjoinRootOfP_closed (m : ℕ) : IsClosed ((adjoinRootOfP p m : Set ℂ_[p])) :=
  AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms.isClosed_finite_intermediateField p (completedMaxUnramified p) (completedMaxUnramified_closed p) (adjoinRootOfP p m)

def padicComplexFixedField (τ : padicInertiaSubgroup p) : IntermediateField (completedMaxUnramified p) ℂ_[p] :=
  Subfield.toIntermediateField
    (RingHom.eqLocusField (galoisExtendCompletion (τ : padicAbsGaloisGroup p)) (RingHom.id ℂ_[p]))
    (fun x => by
      show galoisExtendCompletion (τ : padicAbsGaloisGroup p) (x : ℂ_[p]) = (x : ℂ_[p])
      rw [← padicAbsGalois_smul_def, ← padicAbsGalois_subgroup_smul_def]
      exact completedMaxUnramified_fix τ x x.2)

theorem smul_eq_self_of_mem_adjoinRootOfP (m : ℕ) (τ : padicInertiaSubgroup p) (hτ : τ • rootOfPPadicComplex p m = rootOfPPadicComplex p m) :
    ∀ x ∈ adjoinRootOfP p m, τ • x = x := by
  intro x hx
  have hτ' : rootOfPPadicComplex p m ∈ padicComplexFixedField τ := by
    show galoisExtendCompletion (τ : padicAbsGaloisGroup p) (rootOfPPadicComplex p m) = rootOfPPadicComplex p m
    rw [← padicAbsGalois_smul_def, ← padicAbsGalois_subgroup_smul_def]
    exact hτ
  have hle : adjoinRootOfP p m ≤ padicComplexFixedField τ := IntermediateField.adjoin_simple_le_iff.2 hτ'
  have h2 : x ∈ padicComplexFixedField τ := hle hx
  have h3 : galoisExtendCompletion (τ : padicAbsGaloisGroup p) x = x := h2
  rw [padicAbsGalois_subgroup_smul_def, padicAbsGalois_smul_def]
  exact h3

theorem smul_rootOfPPadicComplex (m : ℕ) (τ : padicInertiaSubgroup p) :
    τ • rootOfPPadicComplex p m = (((τ : padicAbsGaloisGroup p) (rootOfP p m) : PadicAlgCl p) : ℂ_[p]) := by
  rw [padicAbsGalois_subgroup_smul_def, rootOfPPadicComplex, padicAbsGalois_smul_coe]

theorem isOpen_stabilizer_rootOfPPadicComplex (m : ℕ) :
    IsOpen {τ : padicInertiaSubgroup p | τ • rootOfPPadicComplex p m = rootOfPPadicComplex p m} := by
  have h1 : {τ : padicInertiaSubgroup p | τ • rootOfPPadicComplex p m = rootOfPPadicComplex p m} =
      Subtype.val ⁻¹' (MulAction.stabilizer (padicAbsGaloisGroup p) (rootOfP p m) : Set (padicAbsGaloisGroup p)) := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
      AlgEquiv.smul_def]
    rw [smul_rootOfPPadicComplex]
    exact ⟨fun h => AbsoluteGrothendieck.PadicGaloisTowers.Gal.padicAlgCl_coe_injective h, fun h => by rw [h]; rfl⟩
  rw [h1]
  exact (stabilizer_isOpen_of_isIntegral _).preimage continuous_subtype_val

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB
