import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.LatticeAverages
import Gln.ArtinConjecture.GaloisFields.LFunctions.Rationality.CommonDenominator
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Polynomial
namespace ArtinGaloisProofs.a5_x3
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem lam_ne {G : Glob F k} (Q : QL G) {a : LocalCorrespondence.ArtinMapFamily} {εf : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} {lam : ℂ}
    (hL : LocalCorrespondence.IsLocalLanglandsData a εf rr) (hLam : Q.Lam εf lam) : lam ≠ 0 := by
  obtain ⟨D', U, V, -, -, -, -, rfl⟩ := hLam
  exact div_ne_zero (hL.2.1.ne _ _ _ _) (hL.2.1.ne _ _ _ _)

theorem tr_mem {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle) (W : x.G n → ℂ) (hW : W ∈ σ.Wh ψ)
    (g : x.G n) : (fun h => W (h * g)) ∈ σ.Wh ψ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  refine ⟨Λ, σ.π g a, hΛ, ?_⟩
  funext h
  simp [map_mul]

theorem q_gt (x : LocalCorrespondence.LF) : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v

theorem norm_zpow (x : LocalCorrespondence.LF) (z : x.K) (hz : z ≠ 0) : ∃ k : ℤ, ‖z‖ = (x.q : ℝ) ^ k := by
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow (F := x.F) (v := x.v) hz
  exact ⟨k, by rw [hk]; rfl⟩

theorem exists_absDet_eq_zpow {G : Glob F k} (Q : QL G) {r : ℕ} (g : Q.x.G r) :
    ∃ e : ℤ, ∀ s : ℂ, Q.absDetPow g s = ((Q.x.q : ℂ) ^ (-s)) ^ e := by
  obtain ⟨k, hk⟩ := norm_zpow Q.x _ (Matrix.GeneralLinearGroup.det_ne_zero g)
  exact ⟨-k, fun s => by rw [QL.absDetPow, hk, zpow_cpow (q_gt Q.x)]⟩

theorem inert_eq {G : Glob F k} (Q : QL G) (s : ℂ) : (Q.y.q : ℂ) ^ (-(2 * s)) = (Q.x.q : ℂ) ^ (-s) := by
  rw [inert_cpow _ (q_gt Q.y), show Q.y.q ^ 2 = Q.x.q from Q.inert.symm]

theorem ofReal_inv_cpow (r : ℝ) (hr : 0 ≤ r) (w : ℂ) : ((r⁻¹ : ℝ) : ℂ) ^ w = (((r : ℝ) : ℂ) ^ w)⁻¹ := by
  rw [Complex.ofReal_inv, Complex.inv_cpow]
  rw [Complex.arg_ofReal_of_nonneg hr]; exact Real.pi_ne_zero.symm

theorem localFactor_inv {G : Glob F k} (Q : QL G) (c : Fin 3 → kˣ) (j : ℤ) (lam : ℂ) (ωP : Q.x.Kˣ →* ℂˣ) (s : ℂ) :
    Q.inertProportionalityFactor (fun i => (c i)⁻¹) (-j) lam ωP s = (Q.inertProportionalityFactor c j lam ωP s)⁻¹ := by
  simp only [QL.inertProportionalityFactor, Units.val_inv_eq_inv_val, map_inv₀, norm_inv]
  rw [ofReal_inv_cpow _ (norm_nonneg _), ofReal_inv_cpow _ (norm_nonneg _), _root_.zpow_neg, map_inv, map_inv,
    Units.val_inv_eq_inv_val]
  simp only [mul_inv]

end ArtinGaloisProofs.a5_x3
