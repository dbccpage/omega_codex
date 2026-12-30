import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.LevelChange
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitSchurOrthogonality
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem int_of_cs {F : x.G m → ℂ} (h : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) F) : Integrable F (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN m x.v) := by
  classical
  refine ⟨h.1.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, LocalHarmonicAnalysis.MirabolicRankinSelberg.lm (fun g => ‖F g‖ₑ) h.1.measurable.enorm]
  rw [tsum_eq_sum (s := h.2.toFinset) fun μ hμ => ?_]
  · exact ENNReal.sum_lt_top.2 fun μ _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (LocalHarmonicAnalysis.Ja.int_K h.1 μ).hasFiniteIntegral
  · have : ∀ k : IntegralGLSubgroup x.v (Fin m), F (tμ m x.v μ * k.1) = 0 := fun k => by
      by_contra c
      exact hμ (h.2.mem_toFinset.2 ⟨k, k.2, c⟩)
    simp [this]

theorem unipotentQuotient_integral_mul_right {F : x.G m → ℂ} (h : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) F) (g : x.G m)
    (hg : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) fun y => F (y * g)) (hU : ∀ u, UniT u → ∀ y, F (u * y) = F y) :
    AutomorphicRepresentationsGL.intN (v := x.v) (fun y => F (y * g)) = AutomorphicRepresentationsGL.intN (v := x.v) F := by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ (int_of_cs hg) hg.1, LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ (int_of_cs h) h.1]
  exact LocalHarmonicAnalysis.MirabolicRankinSelberg.int_inv h.1 hU g

theorem unipotentQuotient_integral_add {H H' : x.G m → ℂ} (h : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) H) (h' : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) H') (c : ℂ) :
    AutomorphicRepresentationsGL.intN (v := x.v) (fun g => H g + c * H' g) = AutomorphicRepresentationsGL.intN (v := x.v) H + c * AutomorphicRepresentationsGL.intN (v := x.v) H' := by
  have := (unipotentQuotientIntegral_linear_combination (Finset.univ : Finset Bool) (fun b => if b then 1 else c) (fun b => if b then H else H')
    (fun b => by cases b <;> simpa)).2
  simpa [Fintype.sum_bool] using this

theorem psi_inv_mul (ψ : AddChar x.K Circle) (s : x.K) : (ψ s : ℂ) * ((ψ⁻¹ : AddChar x.K Circle) s : ℂ) = 1 := by
  rw [← Circle.coe_mul, AddChar.inv_apply, AddChar.map_neg_eq_inv, mul_inv_cancel, Circle.coe_one]

section pint
variable {σ₁ σ₂ : LocalCorrespondence.Irr x (m + 1)} (Λ₁ : σ₁.V →ₗ[ℂ] ℂ) (Λ₂ : σ₂.V →ₗ[ℂ] ℂ)

def kirillovBilinearIntegral (a : σ₁.V) (b : σ₂.V) : ℂ := AutomorphicRepresentationsGL.intN (v := x.v) fun h => kf Λ₁ a h * kf Λ₂ b h

variable {Λ₁ Λ₂} (hcs : ∀ a, LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) (kf Λ₁ a)) (hct : ∀ b, Continuous (kf Λ₂ b))
include hcs hct

theorem pint_add_left (a a' : σ₁.V) (b : σ₂.V) : kirillovBilinearIntegral Λ₁ Λ₂ (a + a') b = kirillovBilinearIntegral Λ₁ Λ₂ a b + kirillovBilinearIntegral Λ₁ Λ₂ a' b := by
  have := unipotentQuotient_integral_add (cs_mul (hcs a) (hct b)) (cs_mul (hcs a') (hct b)) 1
  simp only [one_mul] at this
  rw [kirillovBilinearIntegral, kirillovBilinearIntegral, kirillovBilinearIntegral, ← this]
  exact congrArg _ (funext fun h => by rw [kf_add]; ring)

theorem pint_smul_left (c : ℂ) (a : σ₁.V) (b : σ₂.V) : kirillovBilinearIntegral Λ₁ Λ₂ (c • a) b = c * kirillovBilinearIntegral Λ₁ Λ₂ a b := by
  rw [kirillovBilinearIntegral, kirillovBilinearIntegral, ← intN_mul]
  exact congrArg _ (funext fun h => by rw [kf_smul]; ring)

theorem pint_add_right (a : σ₁.V) (b b' : σ₂.V) : kirillovBilinearIntegral Λ₁ Λ₂ a (b + b') = kirillovBilinearIntegral Λ₁ Λ₂ a b + kirillovBilinearIntegral Λ₁ Λ₂ a b' := by
  have := unipotentQuotient_integral_add (cs_mul (hcs a) (hct b)) (cs_mul (hcs a) (hct b')) 1
  simp only [one_mul] at this
  rw [kirillovBilinearIntegral, kirillovBilinearIntegral, kirillovBilinearIntegral, ← this]
  exact congrArg _ (funext fun h => by rw [kf_add]; ring)

theorem pint_smul_right (c : ℂ) (a : σ₁.V) (b : σ₂.V) : kirillovBilinearIntegral Λ₁ Λ₂ a (c • b) = c * kirillovBilinearIntegral Λ₁ Λ₂ a b := by
  rw [kirillovBilinearIntegral, kirillovBilinearIntegral, ← intN_mul]
  exact congrArg _ (funext fun h => by rw [kf_smul]; ring)

def whittakerIntegralBilinear : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (kirillovBilinearIntegral Λ₁ Λ₂) (pint_add_left hcs hct) (fun c a b => by rw [pint_smul_left hcs hct, smul_eq_mul])
    (pint_add_right hcs hct) (fun c a b => by rw [pint_smul_right hcs hct, smul_eq_mul])

theorem whittakerIntegralBilinear_apply (a : σ₁.V) (b : σ₂.V) : whittakerIntegralBilinear hcs hct a b = kirillovBilinearIntegral Λ₁ Λ₂ a b := rfl

theorem whittakerIntegralBilinear_inv {ψ : AddChar x.K Circle} (h1 : ArtinGalois.EllipticWhittakerLocal.IsWhittakerFunctional ψ σ₁ Λ₁) (h2 : ArtinGalois.EllipticWhittakerLocal.IsWhittakerFunctional ψ⁻¹ σ₂ Λ₂) :
    IsBlockDiagInvariantForm (whittakerIntegralBilinear hcs hct) := by
  intro g a b
  rw [whittakerIntegralBilinear_apply, whittakerIntegralBilinear_apply, kirillovBilinearIntegral, kirillovBilinearIntegral]
  have e : (fun h => kf Λ₁ (σ₁.π (dG g) a) h * kf Λ₂ (σ₂.π (dG g) b) h) =
      fun h => (fun y => kf Λ₁ a y * kf Λ₂ b y) (h * g) := funext fun h => by rw [kf_pi, kf_pi]
  rw [e]
  refine unipotentQuotient_integral_mul_right (cs_mul (hcs a) (hct b)) g ?_ fun u hu y => ?_
  · rw [← e]; exact cs_mul (hcs _) (hct _)
  · rw [kf_u Λ₁ h1 a hu, kf_u Λ₂ h2 b hu]
    have := psi_inv_mul ψ (supA u.val)
    linear_combination (kf Λ₁ a y * kf Λ₂ b y) * this

end pint

theorem pint_deltaVector_left {σ₁ σ₂ : LocalCorrespondence.Irr x (m + 1)} {Λ₁ : σ₁.V →ₗ[ℂ] ℂ} {Λ₂ : σ₂.V →ₗ[ℂ] ℂ} {ψ : AddChar x.K Circle}
    (h2 : ArtinGalois.EllipticWhittakerLocal.IsWhittakerFunctional ψ⁻¹ σ₂ Λ₂) {l : ℕ} {e : σ₁.V} (he : IsKirillovDeltaVector ψ Λ₁ l e) {b : σ₂.V}
    (hb : ∀ k ∈ CongruenceSubgroupFamily x m l, σ₂.π (dG k) b = b) :
    kirillovBilinearIntegral Λ₁ Λ₂ e b = (AutomorphicRepresentationsGL.intN (v := x.v) fun h => kf Λ₁ e h * conj (kf Λ₁ e h)) * Λ₂ b := by
  rw [kirillovBilinearIntegral, mul_comm, ← intN_mul]
  refine congrArg _ (funext fun h => ?_)
  by_cases hz : kf Λ₁ e h = 0
  · simp [hz]
  obtain ⟨v, k, hv, hk, rfl⟩ := he.2 _ hz
  have hk' : kf Λ₂ b k = Λ₂ b := by rw [kf, hb k hk]
  rw [he.1 _ _ hv hk, kf_u Λ₂ h2 b hv, hk']
  have h1 := psi_inv_mul ψ (supA v.val)
  have h3 : (ψ (supA v.val) : ℂ) * conj (ψ (supA v.val) : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe]; simp
  linear_combination (Λ₂ b) * h1 - (Λ₂ b) * h3

theorem kirillovDeltaVector_nonvanishing {σ₁ : LocalCorrespondence.Irr x (m + 1)} {Λ₁ : σ₁.V →ₗ[ℂ] ℂ} {ψ : AddChar x.K Circle} {l : ℕ} {e : σ₁.V}
    (he : IsKirillovDeltaVector ψ Λ₁ l e) (hcs : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) (kf Λ₁ e)) :
    (AutomorphicRepresentationsGL.intN (v := x.v) fun h => kf Λ₁ e h * conj (kf Λ₁ e h)) ≠ 0 := by
  refine LocalHarmonicAnalysis.Ja.integralModUnipotent_mul_conj_ne_zero hcs ?_
  have := he.1 1 1 UniT.one (one_mem _)
  rw [mul_one] at this
  rw [this]; exact psi_ne _ _

end ArtinGaloisProofs.SplitSchurOrthogonality
