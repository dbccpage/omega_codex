import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitFunctionalHypotheses
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalVectors.MultiplicityOne
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalVectors.PowerSumRootBound
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SatakeParameterBound

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem orb_fin (t : x.G n) :
    (MulAction.orbit (RamanujanSelberg.KO x.v n) ((t : x.G n) : x.G n ⧸ RamanujanSelberg.KO x.v n)).Finite := by
  have hc : IsCompact (RamanujanSelberg.KO x.v n : Set (x.G n)) := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact
  have ho : IsOpen (RamanujanSelberg.KO x.v n : Set (x.G n)) := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open
  exact ArtinGaloisProofs.SphericalMultiplicityOne₂.orbit_fin' hc ho t

theorem orb_smul {t : x.G n} {k : x.G n} (hk : k ∈ RamanujanSelberg.KO x.v n) {h : x.G n ⧸ RamanujanSelberg.KO x.v n}
    (hh : h ∈ MulAction.orbit (RamanujanSelberg.KO x.v n) ((t : x.G n) : x.G n ⧸ RamanujanSelberg.KO x.v n)) :
    k • h ∈ MulAction.orbit (RamanujanSelberg.KO x.v n) ((t : x.G n) : x.G n ⧸ RamanujanSelberg.KO x.v n) := by
  obtain ⟨κ, rfl⟩ := hh
  exact ⟨⟨k, hk⟩ * κ, by show (⟨k, hk⟩ * κ : RamanujanSelberg.KO x.v n) • _ = _; rw [mul_smul]; rfl⟩

theorem hs_fix (σ : LocalCorrespondence.Irr x n) (t : x.G n) {y : σ.V} (hy : ∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k y = y)
    (k : x.G n) (hk : k ∈ RamanujanSelberg.KO x.v n) :
    σ.π k (∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO x.v n) ((t : x.G n) : x.G n ⧸ RamanujanSelberg.KO x.v n), σ.π h.out y) =
      ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO x.v n) ((t : x.G n) : x.G n ⧸ RamanujanSelberg.KO x.v n), σ.π h.out y := by
  have hO := orb_fin (n := n) t
  have e0 : σ.π k (∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO x.v n) ((t : x.G n) : x.G n ⧸ RamanujanSelberg.KO x.v n), σ.π h.out y) =
      ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO x.v n) ((t : x.G n) : x.G n ⧸ RamanujanSelberg.KO x.v n), σ.π k (σ.π h.out y) :=
    (σ.π k).toAddMonoidHom.map_finsum_mem _ hO
  have e1 : ∀ h : x.G n ⧸ RamanujanSelberg.KO x.v n, σ.π k (σ.π h.out y) = σ.π ((k • h).out) y := by
    intro h
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO x.v n) (k * h.out)
    have e2 : k • h = ((k * h.out : x.G n) : x.G n ⧸ RamanujanSelberg.KO x.v n) := by
      conv_lhs => rw [← QuotientGroup.out_eq' h]
      rfl
    rw [e2, ha, map_mul, Module.End.mul_apply, hy _ a.2, map_mul, Module.End.mul_apply]
  rw [e0]
  refine finsum_mem_eq_of_bijOn (fun h => k • h) ⟨fun h hh => orb_smul hk hh, ?_, ?_⟩ (fun h _ => e1 h)
  · intro a _ b _ hab
    exact smul_left_cancel k hab
  · intro j hj
    refine ⟨k⁻¹ • j, orb_smul (inv_mem hk) hj, ?_⟩
    show k • k⁻¹ • j = j
    rw [smul_inv_smul]

theorem diagonalElement_mul {A : Type} [CommRing A] (i : ℕ) (s t : Aˣ) :
    (RamanujanSelberg.blockScalarDiagonal i (s * t) : GL (Fin n) A) = RamanujanSelberg.blockScalarDiagonal i s * RamanujanSelberg.blockScalarDiagonal i t := by
  ext a b
  simp only [RamanujanSelberg.blockScalarDiagonal, Units.val_mul, Matrix.diagonal_mul_diagonal]
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem diagonalElement_mem_glIntegers (i : ℕ) {u : x.Kˣ} (hu : Valued.v (u : x.K) = 1) :
    (RamanujanSelberg.blockScalarDiagonal i u : x.G n) ∈ RamanujanSelberg.KO x.v n := by
  have h1 : (u : x.K) ∈ x.v.adicCompletionIntegers x.F := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, hu]
  have h2 : ((u⁻¹ : x.Kˣ) : x.K) ∈ x.v.adicCompletionIntegers x.F := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, Units.val_inv_eq_inv_val, map_inv₀, hu,
      inv_one]
  let U : (x.v.adicCompletionIntegers x.F)ˣ :=
    ⟨⟨u, h1⟩, ⟨_, h2⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  refine ⟨RamanujanSelberg.blockScalarDiagonal i U, ?_⟩
  ext a b
  simp only [RamanujanSelberg.blockScalarDiagonal, Matrix.GeneralLinearGroup.map_apply]
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs <;> simp [U]

theorem dia_coset_eq_of_unif (i : ℕ) {ϖ ϖ' : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (h' : RamanujanSelberg.Unif x.v ϖ') :
    ((RamanujanSelberg.blockScalarDiagonal i ϖ : x.G n) : x.G n ⧸ RamanujanSelberg.KO x.v n) = ((RamanujanSelberg.blockScalarDiagonal i ϖ' : x.G n) : x.G n ⧸ RamanujanSelberg.KO x.v n) := by
  rw [QuotientGroup.eq]
  have e : (RamanujanSelberg.blockScalarDiagonal i ϖ : x.G n)⁻¹ * RamanujanSelberg.blockScalarDiagonal i ϖ' = RamanujanSelberg.blockScalarDiagonal i (ϖ⁻¹ * ϖ') := by
    rw [inv_mul_eq_iff_eq_mul, ← diagonalElement_mul, mul_inv_cancel_left]
  rw [e]
  refine diagonalElement_mem_glIntegers i ?_
  unfold RamanujanSelberg.Unif at h h'
  rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, h, h', inv_mul_cancel₀]
  exact WithZero.coe_ne_zero

theorem hs_zero (σ : LocalCorrespondence.Irr x n) {y : σ.V} (hy : ∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k y = y) (ϖ : x.Kˣ) :
    ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO x.v n) ((RamanujanSelberg.blockScalarDiagonal 0 ϖ : x.G n) : x.G n ⧸ RamanujanSelberg.KO x.v n), σ.π h.out y = y := by
  have e0 : (RamanujanSelberg.blockScalarDiagonal 0 ϖ : x.G n) = 1 := by
    ext a b
    simp [RamanujanSelberg.blockScalarDiagonal]
  have eo : MulAction.orbit (RamanujanSelberg.KO x.v n) ((RamanujanSelberg.blockScalarDiagonal 0 ϖ : x.G n) : x.G n ⧸ RamanujanSelberg.KO x.v n) =
      {((1 : x.G n) : x.G n ⧸ RamanujanSelberg.KO x.v n)} := by
    rw [e0]
    ext δ
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨κ, rfl⟩
      show (((κ : x.G n) * 1 : x.G n) : x.G n ⧸ RamanujanSelberg.KO x.v n) = _
      rw [mul_one, QuotientGroup.eq, mul_one]
      exact inv_mem κ.2
    · rintro rfl
      exact MulAction.mem_orbit_self _
  rw [eo, finsum_mem_singleton]
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO x.v n) (1 : x.G n)
  rw [ha, one_mul]
  exact hy _ a.2

theorem q_pos' (x : LocalCorrespondence.LF) : (0 : ℝ) < x.q := by
  exact_mod_cast Nat.pos_of_ne_zero fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem exists_satakeParameter_of_spherical (σ : LocalCorrespondence.Irr x n) (v : σ.V) (hv : v ≠ 0) (hK : ∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k v = v) :
    ∃ α, ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.HasLocalSatakeParameters σ v α := by
  by_cases hu : ∃ ϖ : x.Kˣ, RamanujanSelberg.Unif x.v ϖ
  · obtain ⟨ϖ0, h0⟩ := hu
    have hc : ∀ i, ∃ c : ℂ, (∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO x.v n)
        ((RamanujanSelberg.blockScalarDiagonal i ϖ0 : x.G n) : x.G n ⧸ RamanujanSelberg.KO x.v n), σ.π h.out v) = c • v := fun i => by
      obtain ⟨c, hc⟩ := ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.sphOne_holds x n σ v _ hK (hs_fix σ _ hK) hv
      exact ⟨c, hc⟩
    choose c hc using hc
    set r : ℕ → ℂ := fun i => (((Real.sqrt (x.q : ℝ)) ^ (i * (n - i)) : ℝ) : ℂ) with hr
    have hr0 : ∀ i, r i ≠ 0 := fun i => by
      exact Complex.ofReal_ne_zero.2 (pow_pos (Real.sqrt_pos.2 (q_pos' x)) _).ne'
    have hc0 : c 0 = 1 := by
      have h1 := hc 0
      rw [hs_zero σ hK] at h1
      have h2 : (c 0 - 1) • v = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact (sub_eq_zero.1 h3)
      · exact absurd h3 hv
    obtain ⟨α, hcard, hes⟩ := exists_esymm n (fun i => c i / r i) (by simp [hc0, hr])
    refine ⟨α, hcard, hK, fun ϖ hϖ i hi => ?_⟩
    rw [dia_coset_eq_of_unif i hϖ h0, hc i, hes i hi]
    congr 1
    show c i = r i * (c i / r i)
    rw [mul_div_cancel₀ _ (hr0 i)]
  · exact ⟨Multiset.replicate n 0, by simp, hK, fun ϖ hϖ => absurd ⟨ϖ, hϖ⟩ hu⟩

end ArtinGaloisProofs.SatakeParameterBound
