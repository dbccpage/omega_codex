import Gln.ArtinConjecture.GaloisFields.Statements.SymmetricSpaceMinors.QuadraticConjugation

set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.LowerMinorVanishing
open ArtinGalois.KA

variable {F k : Type} [Field F] [Field k] [Algebra F k] {N : ℕ}

def lr (v : Matrix (Fin N) (Fin N) k) (r : ℕ) (hr : r ≤ N) : Matrix (Fin r) (Fin r) k :=
  of fun i j => v ⟨N - r + i.val, by omega⟩ ⟨N - r + j.val, by omega⟩

def ul (v : Matrix (Fin N) (Fin N) k) (r : ℕ) (hr : r ≤ N) : Matrix (Fin r) (Fin r) k :=
  of fun i j => v ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

def ll (v : Matrix (Fin N) (Fin N) k) (r : ℕ) (hr : r ≤ N) : Matrix (Fin r) (Fin r) k :=
  of fun i j => v ⟨N - r + i.val, by omega⟩ ⟨j.val, by omega⟩

theorem unitri_upper {u : Matrix (Fin N) (Fin N) k} (hu : IsUpperUnitriangular₆ u) : u.BlockTriangular id :=
  fun i j h => hu.2 i j h

theorem unitri_inv {u v : Matrix (Fin N) (Fin N) k} (hu : IsUpperUnitriangular₆ u) (h : v * u = 1) : IsUpperUnitriangular₆ v := by
  have : Invertible u := invertibleOfLeftInverse u v h
  have hv : v.BlockTriangular id := by
    rw [← inv_eq_left_inv h]
    exact blockTriangular_inv_of_blockTriangular (unitri_upper hu)
  refine ⟨fun i => ?_, fun i j hij => hv hij⟩
  have h1 : (v * u) i i = 1 := by rw [h, one_apply_eq]
  rw [mul_apply, Finset.sum_eq_single i] at h1
  · rwa [hu.1, mul_one] at h1
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with hl | hl
    · rw [hv (by simpa using hl), zero_mul]
    · rw [hu.2 l i hl, mul_zero]
  · simp

theorem unitri_bar (c : Conj F k) {u : Matrix (Fin N) (Fin N) k} (hu : IsUpperUnitriangular₆ u) : IsUpperUnitriangular₆ (bar c u) :=
  ⟨fun i => by simp [bar, hu.1 i], fun i j h => by simp [bar, hu.2 i j h]⟩

theorem det_upperLeft_unitriangular {u : Matrix (Fin N) (Fin N) k} (hu : IsUpperUnitriangular₆ u) (r : ℕ) (hr : r ≤ N) : (ul u r hr).det = 1 := by
  rw [det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => hu.1 _
  · exact fun i j h => hu.2 _ _ h

theorem det_lr {u : Matrix (Fin N) (Fin N) k} (hu : IsUpperUnitriangular₆ u) (r : ℕ) (hr : r ≤ N) : (lr u r hr).det = 1 := by
  rw [det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => hu.1 _
  · intro i j h
    apply hu.2
    show N - r + j.val < N - r + i.val
    have : j.val < i.val := h
    omega

theorem ll_unitri_mul {v : Matrix (Fin N) (Fin N) k} (hv : IsUpperUnitriangular₆ v) (M : Matrix (Fin N) (Fin N) k)
    (r : ℕ) (hr : r ≤ N) : ll (v * M) r hr = lr v r hr * ll M r hr := by
  ext i j
  simp only [ll, lr, mul_apply, of_apply]
  symm
  refine Finset.sum_of_injOn (fun l : Fin r => (⟨N - r + l.val, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro a _ b _ hab
    simp only [Fin.ext_iff] at hab
    exact Fin.ext (by omega)
  · intro a _; simp
  · intro l _ hl
    have hl' : l.val < N - r := by
      by_contra hc
      exact hl ⟨⟨l.val - (N - r), by omega⟩, by simp, by simp only [Fin.ext_iff]; omega⟩
    rw [hv.2 _ l (show l.val < N - r + i.val by omega), zero_mul]
  · intros; rfl

theorem ll_mul_unitri {w : Matrix (Fin N) (Fin N) k} (hw : IsUpperUnitriangular₆ w) (M : Matrix (Fin N) (Fin N) k)
    (r : ℕ) (hr : r ≤ N) : ll (M * w) r hr = ll M r hr * ul w r hr := by
  ext i j
  simp only [ll, ul, mul_apply, of_apply]
  symm
  refine Finset.sum_of_injOn (fun l : Fin r => (⟨l.val, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro a _ b _ hab
    simp only [Fin.ext_iff] at hab
    exact Fin.ext (by omega)
  · intro a _; simp
  · intro l _ hl
    have hl' : r ≤ l.val := by
      by_contra hc
      exact hl ⟨⟨l.val, by omega⟩, by simp, rfl⟩
    rw [hw.2 l _ (show j.val < l.val by omega), mul_zero]
  · intros; rfl

theorem lowMinor_act {v w : Matrix (Fin N) (Fin N) k} (hv : IsUpperUnitriangular₆ v) (hw : IsUpperUnitriangular₆ w)
    (M : Matrix (Fin N) (Fin N) k) (z : k) (r : ℕ) (hr : r ≤ N) :
    lowMinor (z • (v * M * w)) r hr = z ^ r * lowMinor M r hr := by
  show (ll (z • (v * M * w)) r hr).det = z ^ r * (ll M r hr).det
  have e : ll (z • (v * M * w)) r hr = z • ll (v * M * w) r hr := rfl
  rw [e, det_smul, Fintype.card_fin, ll_mul_unitri hw, ll_unitri_mul hv, det_mul, det_mul, det_lr hv, det_upperLeft_unitriangular hw]
  ring

theorem ll_sCirc_eq_bar (c : Conj F k) (r : ℕ) (hN : 2 * r < N) (a : Matrix (Fin r) (Fin r) k) :
    ll (sCirc c N r a) r (by omega) = bar c a := by
  ext i j
  simp only [ll, sCirc, of_apply]
  rw [dif_neg (by omega), dif_pos (by omega)]
  congr 1
  exact Fin.ext (by simp)

theorem det_bar (c : Conj F k) {r : ℕ} (a : Matrix (Fin r) (Fin r) k) : (bar c a).det = c.σ a.det :=
  (c.σ.toRingEquiv.toRingHom.map_det a).symm

theorem lowMinor_sCirc_zero (c : Conj F k) {r r' : ℕ} (a : Matrix (Fin r) (Fin r) k) (h : r < r')
    (h' : 2 * r' < N) : lowMinor (sCirc c N r a) r' (by omega) = 0 := by
  apply det_eq_zero_of_row_eq_zero (⟨r' - r - 1, by omega⟩ : Fin r')
  intro j
  simp only [sCirc, of_apply]
  rw [dif_neg (by omega), dif_neg (by omega), if_neg]
  rintro ⟨_, _, he⟩
  simp only [Fin.ext_iff] at he
  omega

end ArtinGaloisProofs.LowerMinorVanishing

namespace ArtinGalois.KA
open ArtinGaloisProofs.LowerMinorVanishing

theorem relevantOrbitMinorIndex_holds : RelevantOrbitMinorIndex := by
  intro F k _ _ _ c N r _ _ hN a ha u v z hu huv hz
  have hv := unitri_inv hu huv
  have hw := unitri_bar c hu
  refine ⟨?_, fun r' h h' => ?_⟩
  · rw [lowMinor_act hv hw]
    refine mul_ne_zero (pow_ne_zero _ ?_) ?_
    · intro h0
      simp [h0] at hz
    · show (ll (sCirc c N r a) r (by omega)).det ≠ 0
      rw [ll_sCirc_eq_bar c r hN, det_bar]
      simpa using ha.ne_zero
  · rw [lowMinor_act hv hw, lowMinor_sCirc_zero c a h h', mul_zero]

end ArtinGalois.KA
