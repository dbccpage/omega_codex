import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SphericalLineInert
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.KirillovFormInvariance

theorem ev_conj {x : LocalCorrespondence.LF} {n : ℕ} (f : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (fun g => conj (f g)) M = conj (LocalCorrespondence.ev f M) := by
  unfold LocalCorrespondence.ev; split_ifs <;> simp

theorem iwasawaIntegral_conj {x : LocalCorrespondence.LF} {m : ℕ} (D : LocalCorrespondence.Ms x) (f : x.G m → ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ D (fun g => conj (f g)) = conj (LocalCorrespondence.iwasawaIntegral₂ D f) := by
  unfold LocalCorrespondence.iwasawaIntegral₂
  rw [starRingEnd_apply, tsum_star]
  congr 1; funext a
  rw [← starRingEnd_apply]
  simp only [ev_conj, integral_conj, map_mul, map_prod, map_zpow₀, Complex.conj_natCast]

theorem hermitian_kir_swap_eq_conj {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
    {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : ArtinGalois.EllipticWhittakerLocal.QL G) {m : ℕ} (X Y : Q.x.G (m + 1) → ℂ) :
    Q.kirillovProduct₂ Y X = conj (Q.kirillovProduct₂ X Y) := by
  unfold ArtinGalois.EllipticWhittakerLocal.QL.kirillovProduct₂
  rw [← iwasawaIntegral_conj]
  congr 1; funext h
  simp [mul_comm]

end ArtinGaloisProofs.KirillovFormInvariance
