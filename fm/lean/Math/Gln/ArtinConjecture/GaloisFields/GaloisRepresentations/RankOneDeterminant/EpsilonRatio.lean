import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.InducedDeterminant
import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.TwistsSumsInductions
import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.WeilNormUnderExtension
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MonomialFamilies.VirtualDeterminants
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField
noncomputable section
namespace ArtinGaloisProofs.DeterminantRankOneFamily
open LocalCorrespondence (WD LF Ext Ms)

theorem shift_unique {x : LF} (D : Ms x) {b c : x.K} (h : ∀ y, D.ψ (b * y) = D.ψ (c * y)) : b = c := by
  by_contra hbc
  have hs : b - c ≠ 0 := sub_ne_zero.2 hbc
  apply D.ne
  ext z
  have h1 : D.ψ ((b - c) * ((b - c)⁻¹ * z)) = 1 := by
    rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, h]
    exact mul_inv_cancel _
  rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul] at h1
  simp [h1]

theorem exists_additiveCharacter_shift (hS : LocalCorrespondence.LocalDataNonempty) {x : LF} (D : Ms x) (b : x.K) (hb : b ≠ 0) :
    ∃ D' : Ms x, ∀ y, D'.ψ y = D.ψ (b * y) := by
  have hf : ⇑(D.ψ.mulShift b) = fun y => D.ψ (b * y) := funext fun y => AddChar.mulShift_apply
  obtain ⟨D', hD'⟩ := (hS.1 x).2.1 (D.ψ.mulShift b)
    (by rw [hf]; exact D.cont.comp (continuous_const.mul continuous_id)) (by
      intro h
      apply D.ne
      ext z
      have := congrArg (fun χ : AddChar x.K Circle => χ (b⁻¹ * z)) h
      have h2 : D.ψ z = 1 := by simpa [AddChar.mulShift_apply, ← mul_assoc, mul_inv_cancel₀ hb] using this
      simp [h2])
  exact ⟨D', fun y => by rw [hD', AddChar.mulShift_apply]⟩

theorem cpow_q_ne (x : LF) (z : ℂ) : (x.q : ℂ) ^ z ≠ 0 := fun h =>
  LocalCorrespondence.LocalFieldBasicFacts.q_ne x ((Complex.cpow_eq_zero_iff _ _).1 h).1

theorem trace_mul_norm_zero {x : LF} {n : ℕ} (V : WD x n) : V.tr * LocalCorrespondence.LF.nrm (0 : ℂ) = V.tr := by
  funext w; simp [LocalCorrespondence.LF.nrm]

theorem eps_ratio {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hPsi : ArtinGalois.DeligneLocalConstants.EpsPsi)
    (hMono : ArtinGalois.DeligneLocalConstants.EpsMono) {x : LF} (D D2 : Ms x) (c : x.K) (hc : ∀ y, D2.ψ y = D.ψ (c * y))
    (w : x.W) (hw : (a x w : x.K) = c) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) {n : ℕ} (V : WD x n) :
    ε x D2.ψ V.tr = (V.ρ w).det * (x.q : ℂ) ^ ((LocalCorrespondence.LF.deg w : ℂ) * n * (0 - 1 / 2)) * ε x D.ψ V.tr := by
  obtain ⟨β, hβ, hf⟩ := hPsi a ε r hL x D D2
  have hβc : (β : x.K) = c := shift_unique D (fun y => by rw [← hβ, hc])
  have e1 := hf w n V Φ 0 (Units.ext (hw.trans hβc.symm)) hΦ
  obtain ⟨⟨b0, f0, hb0, hfe⟩, -⟩ := hMono a ε r hL x D n V Φ hΦ
  have hne : V.eps ε Φ D.ψ 0 ≠ 0 := by
    rw [hfe]; exact mul_ne_zero hb0 (cpow_q_ne x _)
  unfold LocalCorrespondence.WD.eps at e1 hne
  rw [trace_mul_norm_zero] at e1 hne
  exact mul_right_cancel₀ (right_ne_zero_of_mul hne) (by rw [e1]; ring)

theorem det_ind_core {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hS : LocalCorrespondence.LocalDataNonempty)
    (hPsi : ArtinGalois.DeligneLocalConstants.EpsPsi) (hMono : ArtinGalois.DeligneLocalConstants.EpsMono) {x y : LF} (e : Ext x y) {n n1 m m1 : ℕ}
    (hm : m = m1) (V : WD y m) (T : WD y m1) (W : WD x n) (W1 : WD x n1) (hT : ∀ g, T.ρ g = 1)
    (hV : WD.IsInd (fun _ : Unit => e) (fun _ => V) W) (hT' : WD.IsInd (fun _ : Unit => e) (fun _ => T) W1)
    (w : x.W) (w' : y.W) (hw : (a y w' : y.K) = e.f (a x w)) :
    (W.ρ w).det = (W1.ρ w).det * (V.ρ w').det := by
  subst hm
  have hn : n = n1 := by rw [hV.1, hT'.1]
  subst hn
  obtain ⟨⟨D⟩, -, Φ, hΦ⟩ := hS.1 x
  obtain ⟨-, -, Φ', hΦ'⟩ := hS.1 y
  have hb : ((a x w : x.Kˣ) : x.K) ≠ 0 := Units.ne_zero _
  obtain ⟨Db, hDb⟩ := exists_additiveCharacter_shift hS D _ hb
  obtain ⟨D', hD'⟩ := ArtinGaloisProofs.InducedConductorBound.psi_ex hS e D
  obtain ⟨Db', hDb'⟩ := ArtinGaloisProofs.InducedConductorBound.psi_ex hS e Db
  have htr : ∀ z : y.K, e.tr (e.f (a x w) * z) = (a x w : x.K) * e.tr z := by
    intro z
    let _ := e.f.toAlgebra
    show Algebra.trace x.K y.K (algebraMap x.K y.K (a x w) * z) = (a x w : x.K) * Algebra.trace x.K y.K z
    rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  have hDb'2 : ∀ z, Db'.ψ z = D'.ψ (e.f (a x w) * z) := fun z => by rw [hDb', hDb, hD', htr]
  have ex := fun (k : ℕ) (U : WD x k) => eps_ratio hL hPsi hMono D Db _ hDb w rfl Φ hΦ U
  have ey := fun (k : ℕ) (U : WD y k) => eps_ratio hL hPsi hMono D' Db' _ hDb'2 w' hw Φ' hΦ' U
  have i1 := hL.2.1.ind x y e D D' m n V T W W1 hD' hV hT'
  have i2 := hL.2.1.ind x y e Db Db' m n V T W W1 hDb' hV hT'
  rw [ex n W, ex n W1, ey m V, ey m T, hT, Matrix.det_one] at i2
  have n1 := hL.2.1.ne x D n W
  have n2 := hL.2.1.ne y D' m T
  have hq1 := cpow_q_ne x ((LocalCorrespondence.LF.deg w : ℂ) * n * (0 - 1 / 2))
  have hq2 := cpow_q_ne y ((LocalCorrespondence.LF.deg w' : ℂ) * m * (0 - 1 / 2))
  have key : ((W.ρ w).det - (W1.ρ w).det * (V.ρ w').det) *
      ((x.q : ℂ) ^ ((LocalCorrespondence.LF.deg w : ℂ) * n * (0 - 1 / 2)) * (y.q : ℂ) ^ ((LocalCorrespondence.LF.deg w' : ℂ) * m * (0 - 1 / 2)) *
        (ε x D.ψ W.tr * ε y D'.ψ T.tr)) = 0 := by
    linear_combination i2 - (W1.ρ w).det * (V.ρ w').det * (x.q : ℂ) ^ ((LocalCorrespondence.LF.deg w : ℂ) * n * (0 - 1 / 2)) *
      (y.q : ℂ) ^ ((LocalCorrespondence.LF.deg w' : ℂ) * m * (0 - 1 / 2)) * i1
  rcases mul_eq_zero.1 key with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero (mul_ne_zero hq1 hq2) (mul_ne_zero n1 n2))

end ArtinGaloisProofs.DeterminantRankOneFamily
