import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitFlickerIntegrals.FiniteSumKernel
import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitFlickerIntegrals.LocalConstancy
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.FourierInversion
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.Periods
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceFold
open SymplecticTransfer LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} {Q : QS G} {n r : ℕ}

def p₁ (Q : QS G) (a : Q.x.G (r + 1)) : Fin (r + 1) → Q.y.K := pv Q (SymplecticTransfer.eA (r + 1) _ ᵥ* a.val)
theorem p₁_cont : Continuous (p₁ (r := r) Q) :=
  (continuous_embeddingPreimage_vector Q).comp (continuous_const.matrix_vecMul Units.continuous_val)

theorem row_last {K : Type} [Field K] (a : GL (Fin (r + 1)) K) (v : Fin (r + 1) → K)
    (hv : ∀ i, v i = if i = Fin.last r then 1 else 0) : v ᵥ* a.val = a.val (Fin.last r) := by
  funext j
  simp [vecMul, dotProduct, hv]

theorem flickerIntegral_eq (Q : QS G) (r : ℕ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (V₁ V₂ : Q.x.G (r + 1) → ℂ)
    (Fs : (Fin (r + 1) → Q.y.K) → ℂ) (z : ℂ),
    Q.flickerIntegral V₁ V₂ Fs z = κ * AutomorphicRepresentationsGL.intN (v := Q.x.v) fun a : Q.x.G (r + 1) =>
      V₁ a * V₂ a * Fs (p₁ Q a) * ((‖a.val.det‖ : ℝ) : ℂ) ^ z := by
  obtain ⟨c, c0, hc⟩ := LocalCorrespondence.jacquet_piatetski_shapiro_shalika_first_property Q.y Q.Dy (r + 1)
  refine ⟨c, c0, fun V₁ V₂ Fs z => ?_⟩
  have T := LocalCorrespondence.model_aux_statement_holds Q.y Q.x (RingEquiv.ofBijective Q.e.f (ArtinGaloisProofs.SupercuspidalFixedPlace.f_bij Q)) Q.e.cont
  rw [QS.flickerIntegral, hc, ← T.intN]
  refine congrArg _ (congrArg _ (funext fun h => ?_))
  have e : p₁ Q (Q.up h) = h.val (Fin.last r) := by
    funext j
    rw [p₁, pv, row_last (Q.up h) _ fun i => by simp [SymplecticTransfer.eA, Fin.ext_iff]]
    exact pe_apply_embedding Q _
  have d : (Q.up h).val.det = Q.e.f h.val.det := (Q.e.f.map_det h.val).symm
  rw [LocalCorrespondence.LocalFunctionalEquation.ev_val, LocalCorrespondence.LocalFunctionalEquation.ev_val, ← e, ← d]
  rfl

theorem isLocallyConstant_hat_and_hasCompactSupport (D : LocalCorrespondence.Ms Q.y) {φ : (Fin r → Q.y.K) → ℂ} (h1 : IsLocallyConstant φ) (h2 : HasCompactSupport φ) :
    IsLocallyConstant (LocalCorrespondence.hat D φ) ∧ HasCompactSupport (LocalCorrespondence.hat D φ) := by
  obtain ⟨c, hc⟩ := SymplecticTransfer.exists_conductor (F := Q.y.F) (v := Q.y.v) D.ψ D.cont D.ne
  have h : LocalHarmonicAnalysis.WeilRepresentationPresentation.Cond (F := Q.y.F) (v := Q.y.v) D.ψ c := hc
  rw [(LocalCorrespondence.jacquet_piatetskiShapiro_first_statement Q.y D).2 r φ]
  have e1 : AutomorphicRepresentationsGL.hat D.ψ φ =
      (((AutomorphicRepresentationsGL.selfDualVolume₂ (K := Q.y.F) (v := Q.y.v) D.ψ ^ r : ℝ) : ℂ) • h.W ⟨φ, h1, h2⟩).1 := rfl
  rw [e1]
  exact (((AutomorphicRepresentationsGL.selfDualVolume₂ (K := Q.y.F) (v := Q.y.v) D.ψ ^ r : ℝ) : ℂ) • h.W ⟨φ, h1, h2⟩).2

def lastRowFunctionFourier (Q : QS G) (n : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (g : Q.x.G r) : (Fin r → Q.y.K) → ℂ :=
  LocalCorrespondence.hat Q.Dy (lastRowFunction Q n Φ g)

theorem lastRowFunction_support_and_schwartzBruhat {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hr : r < n) (hT : Q.Test ω Φ) :
    (∃ K : Set (Q.x.G r), IsCompact K ∧ ∀ g, lastRowFunction Q n Φ g ≠ 0 → g ∈ K) ∧
      ∀ g : Q.x.G r, IsLocallyConstant (lastRowFunction Q n Φ g) ∧ HasCompactSupport (lastRowFunction Q n Φ g) := by
  obtain ⟨B, hB⟩ := phi_supp hr hT
  refine ⟨⟨_, box_cpt B, fun g hg => ?_⟩, fun g => ⟨isLocallyConstant_lastRowFunction_apply hr hT g, ?_⟩⟩
  · obtain ⟨xr, hx⟩ := Function.ne_iff.1 hg
    exact (hB g xr hx).1
  · refine HasCompactSupport.intro
      (isCompact_univ_pi fun _ : Fin r => isCompact_closedBall (0 : Q.y.K) B) fun xr hx => ?_
    by_contra hne
    exact hx fun i _ => mem_closedBall_zero_iff.2 ((hB g xr hne).2 i)

theorem invTranspose_mul₉ {x : LocalCorrespondence.LF} (a b : x.G r) : invTranspose (a * b) = invTranspose a * invTranspose b := Units.ext (by simp [invTranspose, Matrix.mul_inv_rev])
theorem invTranspose_invTranspose₇ {x : LocalCorrespondence.LF} (a : x.G r) : invTranspose (invTranspose a) = a := Units.ext (by simp [invTranspose])

def th {x : LocalCorrespondence.LF} {r : ℕ} (h : x.G r) : x.G r := Jn r _ * invTranspose h

theorem th_th {x : LocalCorrespondence.LF} {r : ℕ} (h : x.G r) : th (th h) = h := by
  refine Units.ext ?_
  rw [th, th, invTranspose_mul₉, ← mul_assoc, invTranspose_invTranspose₇]
  have : Jn r (AdelicSymplecticBasics.Fv x.F x.v) * invTranspose (Jn r _) = 1 := by rw [LocalHarmonicAnalysis.WhittakerTypeLFactors.inverseTranspose_antidiagonal_eq_self, Jn_mul_self_eq_one]
  rw [this, one_mul]

theorem nn_th {x : LocalCorrespondence.LF} {r : ℕ} (h : x.G r) : nn (th h) = (nn h)⁻¹ := by
  have j : nn (Jn r (AdelicSymplecticBasics.Fv x.F x.v)) = 1 := by
    have := congrArg nn (Jn_mul_self_eq_one (n := r) (A := AdelicSymplecticBasics.Fv x.F x.v))
    rw [nn_mul, nn_one] at this
    nlinarith [nn_pos (x := x) (Jn r (AdelicSymplecticBasics.Fv x.F x.v))]
  rw [th, nn_mul, j, one_mul]
  show ‖((h⁻¹).valᵀ).det‖ = _
  rw [Matrix.det_transpose, Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv]

def p₂ (Q : QS G) (a : Q.x.G (r + 1)) : Fin (r + 1) → Q.y.K := (pG Q a⁻¹).val *ᵥ firstBasisVector (r + 1)
theorem p₂_cont : Continuous (p₂ (r := r) Q) := by
  refine Continuous.matrix_mulVec ?_ continuous_const
  exact (Units.continuous_val.comp continuous_inv).matrix_map (continuous_embeddingPreimage Q)

theorem p₂_th (a : Q.x.G (r + 1)) : p₂ Q (th a) = p₁ Q a := by
  funext i
  have hc : (pG Q (th a)⁻¹).val i 0 = pe Q (a.val (Fin.last r) i) := by
    rw [val_embeddingPreimage_matrix_apply]
    refine congrArg _ ?_
    have j : (Jn (r + 1) (AdelicSymplecticBasics.Fv Q.x.F Q.x.v))⁻¹ = Jn (r + 1) _ := inv_eq_of_mul_eq_one_right Jn_mul_self_eq_one
    rw [th, _root_.mul_inv_rev, j, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last r) (fun c _ hc => ?_) (by simp)]
    · show a.valᵀ i (Fin.last r) * _ = _
      simp [Jn_val]
    · have : c.rev ≠ 0 := fun z => hc (by rw [← Fin.rev_rev c, z, Fin.rev_zero])
      simp [Jn_val, Ne.symm this]
  rw [p₁, pv, row_last a _ fun i => by simp [SymplecticTransfer.eA, Fin.ext_iff], ← hc]
  simp [p₂, mulVec, dotProduct, firstBasisVector]

end ArtinGaloisProofs.SplitPlaceFold
