import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.PoincareDuality
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ListCochains.PrismHomotopy
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ListUniversalCoefficients
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.PoincareDualCycles ArtinSoluble ArtinSoluble.Z.K

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
variable {E : Type} [Fintype E] [DecidableEq E] {𝒱 : ArtinSoluble.L.Loc.Weight N} (eq : X.δ ≃ (E → 𝒱.d))

def prL (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)) : VCh X →ₗ[ℂ] ℂ where
  toFun := pr X eq θ
  map_add' w₁ w₂ := by
    unfold pr
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [mul_add, Finset.sum_add_distrib])
  map_smul' c w := by
    unfold pr
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.mul_sum, Finset.mul_sum]
    apply Finsupp.sum_congr
    intro x _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem cochainPairingLinear_apply (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)) (w : VCh X) : prL X eq θ w = pr X eq θ w := rfl

def ofFun (φ : VCh X →ₗ[ℂ] ℂ) : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d) :=
  fun s a i => φ (Finsupp.single (s, a) (Pi.single (eq.symm i) 1))

theorem pairing_ofFun_apply (φ : VCh X →ₗ[ℂ] ℂ) (w : VCh X) : pr X eq (ofFun X eq φ) w = φ w := by
  rw [← cochainPairingLinear_apply]
  congr 1
  apply Finsupp.lhom_ext
  intro x v
  rw [cochainPairingLinear_apply]
  unfold pr
  rw [Finsupp.sum_single_index (by simp)]
  have hv : v = ∑ j, v j • (Pi.single j 1 : X.δ → ℂ) := by
    ext i; simp [Pi.single_apply]
  conv_rhs => rw [hv, Finsupp.single_finsetSum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finsupp.smul_single, map_smul, smul_eq_mul, mul_comm]
  simp [ofFun]

theorem cochainPairing_ext (θ₁ θ₂ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)) (h : ∀ w, pr X eq θ₁ w = pr X eq θ₂ w) : θ₁ = θ₂ := by
  funext s a i
  have := h (Finsupp.single (s, a) (Pi.single (eq.symm i) 1))
  unfold pr at this
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at this
  simpa [Pi.single_apply, eq_comm (a := eq.symm i), Equiv.symm_apply_eq] using this

theorem pairing_single_basis (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)) (x : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N) (i : E → 𝒱.d) :
    pr X eq θ (Finsupp.single x (Pi.single (eq.symm i) 1)) = θ x.1 x.2 i := by
  unfold pr
  rw [Finsupp.sum_single_index (by simp)]
  simp [Pi.single_apply]

theorem pairing_single_eq_vecMul (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)) (x : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N)
    (M : Matrix (E → 𝒱.d) (E → 𝒱.d) ℂ) (i : E → 𝒱.d) :
    pr X eq θ (Finsupp.single x (fun d => M (eq d) i)) = (θ x.1 x.2 ᵥ* M) i := by
  unfold pr
  rw [Finsupp.sum_single_index (by simp)]
  simp only [vecMul, dotProduct]
  exact Equiv.sum_comp eq (fun m => θ x.1 x.2 m * M m i)

theorem cochainPairing_sub_right (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)) (w₁ w₂ : VCh X) :
    pr X eq θ (w₁ - w₂) = pr X eq θ w₁ - pr X eq θ w₂ := (prL X eq θ).map_sub w₁ w₂

theorem inv_of_ann (V : GL (Fin N) K →* Matrix (E → 𝒱.d) (E → 𝒱.d) ℂ) (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d))
    (h : ∀ w, (∀ β, ArtinSoluble.L.Op.IsComplexCochain V X.U β → pr X eq β w = 0) → pr X eq θ w = 0) : ArtinSoluble.L.Op.IsComplexCochain V X.U θ where
  nil := by
    funext a i
    have := h (Finsupp.single ([], a) (Pi.single (eq.symm i) 1)) (fun β hβ => by rw [pairing_single_basis, hβ.nil]; rfl)
    rw [pairing_single_basis] at this
    exact this
  left := by
    intro γ s a
    funext i
    have := h (Finsupp.single (s.map (γ * ·), iK K N γ * a) (fun d => V γ (eq d) i) -
      Finsupp.single (s, a) (Pi.single (eq.symm i) 1)) (fun β hβ => by
        rw [cochainPairing_sub_right, pairing_single_eq_vecMul, pairing_single_basis, hβ.left, sub_self])
    rw [cochainPairing_sub_right, pairing_single_eq_vecMul, pairing_single_basis, sub_eq_zero] at this
    exact this
  right := by
    intro u hu s a
    funext i
    have := h (Finsupp.single (s, a * u) (Pi.single (eq.symm i) 1) - Finsupp.single (s, a) (Pi.single (eq.symm i) 1))
      (fun β hβ => by rw [cochainPairing_sub_right, pairing_single_basis, pairing_single_basis, hβ.right u hu, sub_self])
    rw [cochainPairing_sub_right, pairing_single_basis, pairing_single_basis, sub_eq_zero] at this
    exact this

theorem cochainPairing_sum_right (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)) (w : VCh X) (F : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) → VCh X) :
    pr X eq θ (w.sum F) = w.sum fun x v => pr X eq θ (F x v) := by
  rw [← cochainPairingLinear_apply, map_finsuppSum]
  rfl

def bdL : VCh X →ₗ[ℂ] VCh X where
  toFun := bdV X
  map_add' w₁ w₂ := by
    unfold bdV
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [smul_add, Finset.sum_add_distrib])
  map_smul' c w := by
    unfold bdV
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    simp only [RingHom.id_apply, Finsupp.smul_sum, Finset.smul_sum, Finsupp.smul_single]
    apply Finsupp.sum_congr
    intro x _
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_comm]

theorem pairing_coboundary_eq_pairing_boundary (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ (E → 𝒱.d)) (w : VCh X) : pr X eq (cob θ) w = pr X eq θ (bdV X w) := by
  rw [← cochainPairingLinear_apply, ← cochainPairingLinear_apply]
  change prL X eq (cob θ) w = (prL X eq θ ∘ₗ bdL X) w
  congr 1
  apply Finsupp.lhom_ext
  intro x v
  rw [LinearMap.comp_apply, cochainPairingLinear_apply, cochainPairingLinear_apply]
  change pr X eq (cob θ) (Finsupp.single x v) = pr X eq θ (bdV X (Finsupp.single x v))
  unfold bdV
  rw [Finsupp.sum_single_index (by simp), show pr X eq θ = prL X eq θ from rfl, map_sum]
  simp only [cochainPairingLinear_apply]
  unfold pr
  rw [Finsupp.sum_single_index (by simp)]
  rw [cob_eq_sum']
  have hs : ∀ k : ℕ, ((Finsupp.single (x.1.eraseIdx k, x.2) (((-1 : ℂ) ^ k) • v)).sum
      fun x v => ∑ j, θ x.1 x.2 (eq j) * v j) = ∑ j, θ (x.1.eraseIdx k) x.2 (eq j) * (((-1 : ℂ) ^ k) • v) j :=
    fun k => Finsupp.sum_single_index (by simp)
  simp only [hs, Finset.sum_apply, Pi.smul_apply]
  simp only [Finset.sum_mul, smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

end ArtinGaloisProofs.ListUniversalCoefficients
