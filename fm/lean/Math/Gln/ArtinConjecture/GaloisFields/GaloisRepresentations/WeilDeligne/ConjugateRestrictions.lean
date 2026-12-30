import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.UnramifiedExtensions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.CharacterComparison
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilGroupInducedCharacters
open ArtinGalois.Par ArtinGalois.EL
open LocalCorrespondence (WD)

section fin
variable {x y : LocalCorrespondence.LF} {n : ℕ}

theorem deg_eq_toAdd_weilDegreeHom (w : x.W) : LocalCorrespondence.LF.deg w = Multiplicative.toAdd (weilDegreeHom₁₄ x w) := rfl

theorem deg_mul (a b : x.W) : LocalCorrespondence.LF.deg (a * b) = LocalCorrespondence.LF.deg a + LocalCorrespondence.LF.deg b := by
  rw [deg_eq_toAdd_weilDegreeHom, deg_eq_toAdd_weilDegreeHom, deg_eq_toAdd_weilDegreeHom, map_mul, toAdd_mul]

theorem deg_inv (a : x.W) : LocalCorrespondence.LF.deg a⁻¹ = -LocalCorrespondence.LF.deg a := by
  rw [deg_eq_toAdd_weilDegreeHom, deg_eq_toAdd_weilDegreeHom, map_inv, toAdd_inv]

theorem deg_pow (a : x.W) (k : ℕ) : LocalCorrespondence.LF.deg (a ^ k) = k * LocalCorrespondence.LF.deg a := by
  rw [deg_eq_toAdd_weilDegreeHom, deg_eq_toAdd_weilDegreeHom, map_pow, toAdd_pow, nsmul_eq_mul]

instance (f : ℕ) : (DegreeDivisibleSubgroup₂ x f).Normal := by
  unfold DegreeDivisibleSubgroup₂
  have : (AddSubgroup.toSubgroup (AddSubgroup.zmultiples (f : ℤ))).Normal := Subgroup.normal_of_isMulCommutative _
  exact Subgroup.Normal.comap this _

theorem Wf_mono {f N : ℕ} (h : f ∣ N) : DegreeDivisibleSubgroup₂ x N ≤ DegreeDivisibleSubgroup₂ x f := fun w hw => by
  rw [mem_Wf] at hw ⊢
  exact dvd_trans (Int.natCast_dvd_natCast.2 h) hw

theorem res_conj (hL : LocalCorrespondence.LLC) {e : LocalCorrespondence.Ext x y} {V : WD x n} {R : WD y n} (hr : WD.IsRes e V R) :
    ∃ X : GL (Fin n) ℂ, ∀ u, R.ρ u = X.val * V.ρ (iota hL e u) * X⁻¹.val := by
  obtain ⟨X, -, hX⟩ := hr
  refine ⟨X, fun u => ?_⟩
  rw [← hX u _ (im_iota hL e u), Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

theorem res_tr (hL : LocalCorrespondence.LLC) {e : LocalCorrespondence.Ext x y} {V : WD x n} {R : WD y n} (hr : WD.IsRes e V R) (u : y.W) :
    R.tr u = V.tr (iota hL e u) := by
  obtain ⟨X, hX⟩ := res_conj hL hr
  rw [LocalCorrespondence.WD.tr, LocalCorrespondence.WD.tr, hX, Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

theorem res_comm (hL : LocalCorrespondence.LLC) {e : LocalCorrespondence.Ext x y} {V : WD x n} {R : WD y n} (hr : WD.IsRes e V R) (a b : y.W)
    (h : V.ρ (iota hL e a) * V.ρ (iota hL e b) = V.ρ (iota hL e b) * V.ρ (iota hL e a)) :
    R.ρ a * R.ρ b = R.ρ b * R.ρ a := by
  obtain ⟨X, hX⟩ := res_conj hL hr
  have hc : X⁻¹.val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [hX, hX]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc X⁻¹.val X.val, hc, Matrix.one_mul, ← Matrix.mul_assoc X⁻¹.val X.val, hc, Matrix.one_mul,
    ← Matrix.mul_assoc (V.ρ _) (V.ρ _), h, Matrix.mul_assoc]

theorem res_comm' (hL : LocalCorrespondence.LLC) {e : LocalCorrespondence.Ext x y} {V : WD x n} {R : WD y n} (hr : WD.IsRes e V R) (a b : y.W)
    (h : R.ρ a * R.ρ b = R.ρ b * R.ρ a) :
    V.ρ (iota hL e a) * V.ρ (iota hL e b) = V.ρ (iota hL e b) * V.ρ (iota hL e a) := by
  obtain ⟨X, hX⟩ := res_conj hL hr
  have hc : X⁻¹.val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hc' : X.val * X⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hV : ∀ u, V.ρ (iota hL e u) = X⁻¹.val * R.ρ u * X.val := fun u => by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.one_mul, Matrix.mul_assoc, hc, Matrix.mul_one]
  rw [hV, hV]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc X.val X⁻¹.val, hc', Matrix.one_mul, ← Matrix.mul_assoc X.val X⁻¹.val, hc', Matrix.one_mul,
    ← Matrix.mul_assoc (R.ρ _) (R.ρ _), h, Matrix.mul_assoc]

theorem solve {δ c : ℤ} {N' : ℕ} (hN : 0 < N') (hcop : Int.gcd δ N' = 1) : ∃ a : ℕ, (N' : ℤ) ∣ c - a * δ := by
  have hb := Int.gcd_eq_gcd_ab δ N'
  rw [hcop, Nat.cast_one] at hb
  set s := Int.gcdA δ N'
  set t := Int.gcdB δ N'
  refine ⟨((s * c) % (N' : ℤ)).toNat, ?_⟩
  rw [tn hN]
  have e1 : c - (s * c) % (N' : ℤ) * δ = (N' : ℤ) * (c * t) + (N' : ℤ) * ((s * c) / N' * δ) := by
    rw [Int.emod_def]
    linear_combination c * hb
  rw [e1]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)

end fin
end ArtinGaloisProofs.WeilGroupInducedCharacters
