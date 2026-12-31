import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.Basic

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem re_inert_comm (s t : RingAut CC) (hs : ∀ a, ‖s a‖ = ‖a‖) (ht : ∀ a, ‖t a‖ = ‖a‖)
    (hI : Inert s) : Inert (s * t * s⁻¹ * t⁻¹) := by
  intro w hw
  change ‖s (t (s.symm (t.symm w))) - w‖ < 1
  set w1 := t.symm w with hw1d
  have htw1 : t w1 = w := RingEquiv.apply_symm_apply t w
  have hn1 : ‖w1‖ ≤ 1 := by rw [← ht, htw1]; exact hw
  set w2 := s.symm w1 with hw2d
  have hsw2 : s w2 = w1 := RingEquiv.apply_symm_apply s w1
  have hd1 : ‖w2 - w1‖ < 1 := by
    rw [← hs, map_sub, hsw2, norm_sub_rev]
    exact hI w1 hn1
  have hd2 : ‖t w2 - w‖ < 1 := by
    have e : t w2 - w = t (w2 - w1) := by rw [map_sub, htw1]
    rw [e, ht]; exact hd1
  have hn2 : ‖t w2‖ ≤ 1 := by
    rw [ht, ← hs, hsw2]; exact hn1
  have hd3 := hI _ hn2
  have e : s (t w2) - w = (s (t w2) - t w2) + (t w2 - w) := by ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hd3 hd2)

variable {p : ℕ} [Fact p.Prime]

theorem re_lin {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ} (io : ℂ_[p] →+* CC)
    (M : ι → Fin h → ℂ_[p]) (hM : ∀ v : Fin h → ℂ_[p], (∀ j, ∑ i, M j i * v i = 0) → v = 0)
    (e : Fin h → CC) (he : ∀ j, ∑ i, io (M j i) * e i = 0) : e = 0 := by
  let f := Matrix.mulVecLin (Matrix.of M)
  have hinj : LinearMap.ker f = ⊥ := by
    rw [Matrix.ker_mulVecLin_eq_bot_iff]
    intro v hv
    apply hM v
    intro j
    have := congrFun hv j
    simpa [Matrix.mulVec, dotProduct] using this
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hinj
  have hf : LinearMap.toMatrix' f = Matrix.of M := LinearMap.toMatrix'.apply_symm_apply (Matrix.of M)
  have hNM : LinearMap.toMatrix' g * Matrix.of M = 1 := by
    have := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, hf] at this
  have hmap : (LinearMap.toMatrix' g).map io * (Matrix.of M).map io = 1 := by
    rw [← Matrix.map_mul, hNM, Matrix.map_one io (map_zero io) (map_one io)]
  have hMe : Matrix.mulVec ((Matrix.of M).map io) e = 0 := by
    funext j
    simpa [Matrix.mulVec, dotProduct] using he j
  calc e = Matrix.mulVec (1 : Matrix (Fin h) (Fin h) CC) e := (Matrix.one_mulVec e).symm
    _ = Matrix.mulVec ((LinearMap.toMatrix' g).map io * (Matrix.of M).map io) e := by rw [hmap]
    _ = Matrix.mulVec ((LinearMap.toMatrix' g).map io) (Matrix.mulVec ((Matrix.of M).map io) e) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hMe, Matrix.mulVec_zero]

variable {S : gaussFieldSetting p CC}

theorem cocycle_apply_one_eq_zero₂ {A : GaussFieldArithmeticForm S} {res : isometricAutFixing A.H →* A.U} {h : ℕ} {ρ : Rep A.U h}
    {P : isometricAutFixing A.H → Fin h → ℤ_[p]} (hP : Coc A res ρ P) : P 1 = 0 := by
  have h1 := hP.1 1 1
  simpa using h1

theorem re_conj {A : GaussFieldArithmeticForm S} {res : isometricAutFixing A.H →* A.U} {h : ℕ} {ρ : Rep A.U h}
    {P : isometricAutFixing A.H → Fin h → ℤ_[p]} (hP : Coc A res ρ P)
    (hk : ∀ σ : isometricAutFixing A.H, res σ = 1 ↔ ∀ a ∈ S.FF, σ.1 a = a)
    (s t : isometricAutFixing A.H) (ht : ∀ a ∈ S.FF, t.1 a = a) :
    P (s * t * s⁻¹) = ρ (res s) (P t) := by
  have hrt : res t = 1 := (hk t).2 ht
  have h0 : P s + ρ (res s) (P s⁻¹) = 0 := by
    have := hP.1 s s⁻¹
    rw [mul_inv_cancel, cocycle_apply_one_eq_zero₂ hP] at this
    exact this.symm
  rw [hP.1, hP.1, map_mul, hrt, mul_one]
  rw [add_right_comm, h0, zero_add]

end

end AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

end
