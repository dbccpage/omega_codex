import Gln.ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.FinitePlace
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.locFin
open ArtinGaloisProofs.SmallParameterLocalFactorBounds
variable {x : LocalCorrespondence.LF} {n : ℕ}

def eig (U : WD x n) (μ : x.W →* ℂˣ) : Submodule ℂ (Fin n → ℂ) :=
  ⨅ w, LinearMap.ker (U.ρ w - (μ w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin

theorem mem_eig {U : WD x n} {μ : x.W →* ℂˣ} {a : Fin n → ℂ} :
    a ∈ eig U μ ↔ ∀ w, U.ρ w *ᵥ a = (μ w : ℂ) • a := by
  simp [eig, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    Matrix.smul_mulVec, sub_eq_zero]

theorem mult_eq (U : WD x n) (μ : x.W →* ℂˣ) : ArtinGalois.Par.mult U μ = Module.finrank ℂ (eig U μ) := rfl

theorem mat_ext {A B : LocalCorrespondence.Mat n} (h : ∀ a, A *ᵥ a = B *ᵥ a) : A = B := by
  ext i k
  have := congrFun (h (Pi.single k 1)) i
  simpa [Matrix.mulVec_single] using this

theorem mat_ext_b {ι : Type} (b : Module.Basis ι ℂ (Fin n → ℂ)) {A B : LocalCorrespondence.Mat n}
    (h : ∀ k, A *ᵥ b k = B *ᵥ b k) : A = B := by
  have e : A.mulVecLin = B.mulVecLin := b.ext fun k => by simpa using h k
  exact mat_ext fun a => by simpa using LinearMap.congr_fun e a

theorem eig_indep (U : WD x n) : iSupIndep (eig U) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s
  induction s using Finset.induction_on with
  | empty => intro v _ _ i hi; simp at hi
  | insert μ0 s hμ0 ih =>
    intro v hv hsum
    have hw : ∀ w : x.W, ∑ μ ∈ s, ((μ w : ℂ) - (μ0 w : ℂ)) • v μ = 0 := by
      intro w
      have e1 : ∀ μ ∈ insert μ0 s, U.ρ w *ᵥ v μ = (μ w : ℂ) • v μ := fun μ hμ => mem_eig.1 (hv μ hμ) w
      have h1 : ∑ μ ∈ insert μ0 s, (μ w : ℂ) • v μ = 0 := by
        rw [← Finset.sum_congr rfl e1, ← Matrix.mulVec_sum, hsum, Matrix.mulVec_zero]
      rw [Finset.sum_insert hμ0] at h1 hsum
      have h0 : v μ0 = -∑ μ ∈ s, v μ := eq_neg_of_add_eq_zero_left hsum
      rw [h0, smul_neg] at h1
      simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [sub_eq_add_neg, add_comm]
      exact h1
    have hs : ∀ μ ∈ s, v μ = 0 := by
      intro μ hμ
      have hne : μ ≠ μ0 := fun h => hμ0 (h ▸ hμ)
      obtain ⟨w, hw'⟩ : ∃ w, μ w ≠ μ0 w := by
        by_contra h
        push_neg at h
        exact hne (MonoidHom.ext h)
      have := ih (fun ν => ((ν w : ℂ) - (μ0 w : ℂ)) • v ν)
        (fun ν hν => (eig U ν).smul_mem _ (hv ν (Finset.mem_insert_of_mem hν))) (hw w) μ hμ
      rcases smul_eq_zero.1 this with h | h
      · exact absurd (Units.val_injective (sub_eq_zero.1 h)) hw'
      · exact h
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [Finset.sum_insert hμ0, Finset.sum_eq_zero hs, add_zero] at hsum
      exact hsum
    · exact hs i hi

theorem mul_apply_fin_one₃ (A B : LocalCorrespondence.Mat 1) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_one]

theorem mulVec11 (A : LocalCorrespondence.Mat 1) (b : Fin 1 → ℂ) : A *ᵥ b = A 0 0 • b := by
  funext k
  fin_cases k
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_one]

theorem pow_apply_fin_one₆ (A : LocalCorrespondence.Mat 1) (k : ℕ) : (A ^ k) 0 0 = A 0 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_apply_fin_one₃, ih, pow_succ]

theorem monodromy_eq_zero_of_rank_one (U : WD x 1) : U.N = 0 := by
  obtain ⟨k, hk⟩ := U.nil
  have h : U.N 0 0 ^ k = 0 := by rw [← pow_apply_fin_one₆, hk]; rfl
  have h0 : U.N 0 0 = 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp at h
    · exact (pow_eq_zero_iff (Nat.pos_iff_ne_zero.1 hk')).1 h
  ext i l
  fin_cases i; fin_cases l
  simpa using h0

def chr (U : WD x 1) : x.W →* ℂˣ where
  toFun w := ⟨U.ρ w 0 0, U.ρ w⁻¹ 0 0, by rw [← mul_apply_fin_one₃, ← map_mul, mul_inv_cancel, map_one]; simp,
    by rw [← mul_apply_fin_one₃, ← map_mul, inv_mul_cancel, map_one]; simp⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [map_mul, mul_apply_fin_one₃]

theorem chr_val (U : WD x 1) (w : x.W) : ((chr U w : ℂˣ) : ℂ) = U.ρ w 0 0 := rfl

theorem chr_open (U : WD x 1) : IsOpen {w | chr U w = 1} := by
  have e : {w | chr U w = 1} = {w | U.ρ w = 1} := by
    ext w
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      have h' : U.ρ w 0 0 = 1 := by rw [← chr_val, h]; rfl
      ext i k
      fin_cases i; fin_cases k
      simpa using h'
    · intro h
      apply Units.ext
      rw [chr_val, h]
      simp
  rw [e]
  exact U.smooth

end ArtinGaloisProofs.locFin
