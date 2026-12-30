import Gln.ArtinConjecture.GaloisFields.Statements.CompactMeans.Basic
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.UnramifiedTestFunctions.SchurPolynomialOrthogonality
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.UnramifiedTestFunctions.WhittakerTransformUnit
open MeasureTheory Matrix ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitUnramifiedVector
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (cocharacterDiagonal casselmanShalikaValue₂)
open scoped Classical ComplexConjugate
namespace ArtinSoluble.X.Fr.Out
namespace WhittakerMean
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G) {n : ℕ}

theorem haar : Q.splitQuotientMeasure.IsAddHaarMeasure := by
  have := Q.D.haar
  refine .smul _ (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 fun z => Q.Dy.ne (DFunLike.ext _ _ fun a => ?_)) _)).ne' ENNReal.ofReal_ne_top
  exact (Q.psiF a).trans ((congrArg _ (mul_eq_zero_of_left z _)).trans Q.D.ψ.map_zero_eq_one)

theorem phi_eq (t c) {ω} (u : IsUnramifiedLocalCharacter ω) (s) : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.conjugateMaximalCompactTestFunction Q n t c ω s = c * sphericalIndicator ω (t⁻¹.val * s * t.val) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.conjugateMaximalCompactTestFunction
  split_ifs with h
  · rw [sphericalIndicator_eq (by omega) u _ ⟨h.choose_spec.1, h.choose_spec.2.1⟩]
  rw [sphericalIndicator_eq_zero fun z k => h ⟨z, k.1, k.2, fun i j => ?_⟩]
  rw [Nat.cast_zero, neg_zero, zpow_zero, Matrix.sub_apply, sub_eq_add_neg]
  exact ult _ _ (k.1 i j) (by rw [one_apply]; split_ifs <;> simp)

theorem wPhi_eq (t c) {ω} (u : IsUnramifiedLocalCharacter ω) (g h) : Q.SplitWhittakerOfTestFunction (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.conjugateMaximalCompactTestFunction Q n t c ω) g h = c * orb Q.D Q.splitQuotientMeasure ω (g * t) (h * t) := by
  rw [orb, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [phi_eq Q t c u, Units.val_mul, Matrix.mul_inv_rev, coe_units_inv, mul_assoc]; rfl

theorem modulus_half_mul (w : RamanujanSelberg.Pl k) {μ ν : Fin (n + 1) → ℤ} {c} (h : ∀ i, μ i = ν i + c) :
    ArtinGalois.AutomorphicAnalyticInputs.dl w (1 / 2) μ * ArtinGalois.AutomorphicAnalyticInputs.dl w (1 / 2) ν = ((LocalCorrespondence.lf w).q : ℂ) ^ ht μ := by
  have this (μ : Fin (n + 1) → ℤ) : ArtinGalois.AutomorphicAnalyticInputs.dl w (1 / 2) μ = (((LocalCorrespondence.lf w).q : ℝ) ^ (ht μ / 2 : ℝ) : ℝ) :=
    congrArg (fun s : ℝ => ((RamanujanSelberg.q w ^ s : ℝ) : ℂ)) (by rw [ht, tri_sum]; simp; ring)
  rw [this, this, show ht ν = ht μ by simp [ht, h], ← Complex.ofReal_mul, ← Real.rpow_add (one_pos.trans (q1 _))]; simp

end WhittakerMean

open WhittakerMean in
theorem KMean0_holds : ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity.KMean0 := by
  intro _ weyl F k _ _ _ _ _ G Q _ _ n sp s m _ _ t dg
  have := haar Q
  obtain ⟨τ, k₀, hk, eq⟩ := exists_eq_diagonalElt_mul Q.D dg
  have q0 : (Q.x.q : ℂ) ≠ 0 := mod_cast (one_pos.trans (q1 Q.x)).ne'
  have v0 := vol_ne Q.splitQuotientMeasure
  refine ⟨(vol Q.splitQuotientMeasure ^ Fintype.card (QL.Tri (2 * n + 1)) * (Q.x.q : ℂ) ^ ht τ)⁻¹, inv_ne_zero (mul_ne_zero (pow_ne_zero _ v0) (zpow_ne_zero _ q0)), fun un e => ?_, ?_⟩
  · have u : ‖(2 : Q.x.K) * Q.dv‖ = 1 := unit_two_d Q.e Q.deg1 Q.D Q.Dy _ Q.psiF un.1 un.2
    obtain rfl := eq_zero_of_mem Q.D (τ := τ) ((mul_mem_cancel_right hk).1 (by rw [← eq, e]; exact one_mem _))
    rw [QS.splitQuotientMeasure, u, Real.one_rpow, ENNReal.ofReal_one, one_smul, vol, dx_unit_ball_eq_one Q.D un.1]; simp [ht]
  rintro ζ W W' e ⟨uni, inv, one, cs, hecke, cp, -⟩ ω un hω g g'
  have inv' (g h) (mem : h ∈ RamanujanSelberg.KO Q.w _) : W 1 (g * (cocharacterDiagonal Q.D τ * h * (cocharacterDiagonal Q.D τ)⁻¹)) = W 1 g :=
    .trans (congrArg _ (by rw [eq]; group)) (inv 1 g (k₀⁻¹ * h * k₀) (mul_mem (mul_mem (inv_mem hk) mem) hk)).1
  have cond := conductor Q.D (W := W 1) (fun u g h => by rw [(uni 1 u g h.1 h.2).1, sum_eq]) inv' (one 1).1 (fun μ h => (cs 1 μ).1.trans (if_neg h)) fun g y z => by
    have this (y) : W 1 (y * (cocharacterDiagonal Q.D τ)⁻¹) = W 1 (y * t⁻¹) := .trans (congrArg _ (by rw [eq]; group)) (inv' _ k₀ hk)
    simp only [this] at z ⊢
    exact (hecke 1 g y).1.trans (mul_eq_zero_of_right _ z)
  have base (μ ν) : Integrable (fun o => W o (cocharacterDiagonal Q.D μ) * W' o (cocharacterDiagonal Q.D ν)) m ∧ orb Q.D Q.splitQuotientMeasure ω (cocharacterDiagonal Q.D (μ + τ)) (cocharacterDiagonal Q.D (ν + τ)) =
      vol Q.splitQuotientMeasure ^ Fintype.card (QL.Tri (2 * n + 1)) * (Q.x.q : ℂ) ^ ht τ * ∫ o, W o (cocharacterDiagonal Q.D μ) * W' o (cocharacterDiagonal Q.D ν) ∂m := by
    simp only [(cs _ _).1, (cs _ _).2, casselmanShalikaValue₂, ite_zero_mul_ite_zero, mul_mul_mul_comm (ArtinGalois.AutomorphicAnalyticInputs.dl _ _ _) (SymplecticTransfer.schur _ _)]
    rw [orb_diagonalElt Q.D Q.splitQuotientMeasure un cond]
    by_cases a : Antitone μ ∧ Antitone ν; swap
    · rw [if_neg fun ⟨b, c, h⟩ => a ⟨b, fun i j l => by simpa [h] using b l⟩]; simp [a]
    obtain ⟨i, val⟩ := orth a.1 a.2 weyl s m cp
    simp only [a.1, a.2, true_and, if_true]
    refine ⟨i.const_mul _, ?_⟩
    rw [integral_const_mul, val]
    split_ifs with h; swap; · simp
    obtain ⟨c, h⟩ := h
    rw [modulus_half_mul _ h, hω, zpow_add₀ q0, _root_.inv_zpow', ← zpow_natCast (ζ : ℂ), ← _root_.zpow_mul,
      show ∑ i, μ i - ∑ i, ν i = (2 * n + 1 : ℕ) * -(ν 0 - μ 0) by simp [h, Finset.sum_add_distrib]]
    ring
  obtain ⟨u, μ, h, a, b, c, rfl⟩ := ArtinGaloisProofs.CasselmanShalikaMeasurability.decomp Q.D t dg g
  obtain ⟨u', ν, h', a', b', c', rfl⟩ := ArtinGaloisProofs.CasselmanShalikaMeasurability.decomp Q.D t dg g'
  have mv (u μ h) : u * cocharacterDiagonal Q.D μ * (t * h * t⁻¹) * t = u * cocharacterDiagonal Q.D (μ + τ) * (k₀ * h) := by rw [eq, diagonalElt_add]; group
  simp only [(inv _ _ _ c).1, (inv _ _ _ c').2, (uni _ u _ a b).1, (uni _ u' _ a' b').2, mul_mul_mul_comm _ (W _ _)]
  refine ⟨(base μ ν).1.const_mul _, ?_⟩
  rw [wPhi_eq Q _ _ un, mv, mv, orb_right _ _ un (mul_mem hk c) (mul_mem hk c'), orb_left _ _ ⟨a, b⟩ ⟨a', b'⟩, (base μ ν).2, integral_const_mul, sum_eq, sum_eq]
  field_simp

end ArtinSoluble.X.Fr.Out
