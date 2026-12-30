import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.InducedCharacterStatements
set_option autoImplicit false
open NumberField
namespace ArtinGaloisProofs.DeterminantOfInduction
open LocalCorrespondence

theorem mul_uniq {x : LF} (D : Ms x) {b c : x.K} (h : ∀ z, D.ψ (b * z) = D.ψ (c * z)) : b = c := by
  by_contra hne
  apply D.ne
  refine AddChar.ext _ _ fun t => ?_
  have hbc : b - c ≠ 0 := sub_ne_zero.2 hne
  have h2 := h (t / (b - c))
  have e1 : b * (t / (b - c)) - c * (t / (b - c)) = t := by field_simp
  rw [AddChar.one_apply, ← e1, AddChar.map_sub_eq_div, h2, div_self']

theorem exists_addChar_mul_left {x : LF} (D : Ms x) (c : x.K) (hc : c ≠ 0) (hSan : LocalDataNonempty) :
    ∃ D2 : Ms x, ∀ z, D2.ψ z = D.ψ (c * z) := by
  let ψ : AddChar x.K Circle := D.ψ.compAddMonoidHom (AddMonoidHom.mulLeft c)
  have hψ : (⇑ψ) = fun z => D.ψ (c * z) := rfl
  have hcont : Continuous ψ := by rw [hψ]; exact D.cont.comp (continuous_const.mul continuous_id)
  have hne : ψ ≠ 1 := by
    intro h; apply D.ne; refine AddChar.ext _ _ fun t => ?_
    have h3 := congrArg (fun f : AddChar x.K Circle => f (c⁻¹ * t)) h
    simp only [hψ, AddChar.one_apply] at h3
    rw [mul_inv_cancel_left₀ hc] at h3
    rw [h3, AddChar.one_apply]
  obtain ⟨D2, h2⟩ := (hSan.1 x).2.1 ψ hcont hne
  exact ⟨D2, fun z => by rw [h2]; rfl⟩

set_option linter.style.haveILetI false in
theorem tr_mul {x y : LF} (e : Ext x y) (c : x.K) (z : y.K) : e.tr (e.f c * z) = c * e.tr z := by
  letI := e.f.toAlgebra
  show Algebra.trace x.K y.K (e.f c * z) = c * Algebra.trace x.K y.K z
  rw [show e.f c * z = c • z from (Algebra.smul_def c z).symm, LinearMap.map_smul, smul_eq_mul]

set_option linter.style.haveILetI false in
theorem compat {x y : LF} (e : Ext x y) (hd : 0 < e.deg) (D : Ms x) (hSan : LocalDataNonempty) :
    ∃ D' : Ms y, ∀ b, D'.ψ b = D.ψ (e.tr b) := by
  letI := e.f.toAlgebra
  have hfr : 0 < Module.finrank x.K y.K := hd
  haveI : Module.Finite x.K y.K := Module.finite_of_finrank_pos hfr
  haveI : ContinuousSMul x.K y.K := ⟨by
    have h5 : (fun p : x.K × y.K => p.1 • p.2) = fun p => e.f p.1 * p.2 := by
      funext p; rw [Algebra.smul_def]; rfl
    rw [h5]; exact (e.cont.comp continuous_fst).mul continuous_snd⟩
  let T : y.K →ₗ[x.K] x.K := Algebra.trace x.K y.K
  have hT : Continuous T := LinearMap.continuous_of_finiteDimensional T
  let ψ : AddChar y.K Circle := D.ψ.compAddMonoidHom T.toAddMonoidHom
  have hψ : (⇑ψ) = fun z => D.ψ (T z) := rfl
  have hc : Continuous ψ := by rw [hψ]; exact D.cont.comp hT
  have hne : ψ ≠ 1 := by
    intro h
    apply D.ne
    refine AddChar.ext _ _ fun c => ?_
    have hn : (Module.finrank x.K y.K : x.K) ≠ 0 := Nat.cast_ne_zero.2 hfr.ne'
    have h1 : T (algebraMap x.K y.K (c / Module.finrank x.K y.K)) = c := by
      simp only [T, Algebra.trace_algebraMap, nsmul_eq_mul]; field_simp
    have h3 := congrArg (fun f : AddChar y.K Circle => f (algebraMap x.K y.K (c / Module.finrank x.K y.K))) h
    simp only [hψ, AddChar.one_apply, h1] at h3
    rw [h3, AddChar.one_apply]
  obtain ⟨D', hD'⟩ := (hSan.1 y).2.1 ψ hc hne
  exact ⟨D', fun b => by rw [hD']; rfl⟩

theorem eps_split {x : LF} {n : ℕ} (V : WD x n) (ε : EpsilonFactorFunction) (Φ : x.W) :
    ∃ X : ℂ, ∀ ψ, V.eps ε Φ ψ 0 = ε x ψ V.tr * X := by
  have h : V.tr * LF.nrm 0 = V.tr := by funext w; simp [LF.nrm]
  refine ⟨LocalCorrespondence.detOn (-(x.q : ℂ) ^ (-(0 : ℂ)) • V.ρ Φ) V.inv / LocalCorrespondence.detOn (-(x.q : ℂ) ^ (-(0 : ℂ)) • V.ρ Φ) V.inertiaInvariantsKerMonodromy,
    fun ψ => ?_⟩
  unfold WD.eps
  rw [h]

theorem step {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (hPsi : ArtinGalois.DeligneLocalConstants.EpsPsi) (hMono : ArtinGalois.DeligneLocalConstants.EpsMono)
    (hSan : LocalDataNonempty) {x : LF} (D D2 : Ms x) (w : x.W) (h : ∀ z, D2.ψ z = D.ψ ((a x w : x.K) * z)) {n : ℕ} (V : WD x n) :
    ε x D2.ψ V.tr = (V.ρ w).det * (x.q : ℂ) ^ ((LF.deg w : ℂ) * n * (0 - 1 / 2)) * ε x D.ψ V.tr := by
  obtain ⟨b, hb, hf⟩ := hPsi a ε r hL x D D2
  have hab : a x w = b := Units.ext (mul_uniq D fun z => (h z).symm.trans (hb z))
  obtain ⟨Φ, hΦ⟩ := (hSan.1 x).2.2
  have e1 := hf w n V Φ 0 hab hΦ
  obtain ⟨X, hX⟩ := eps_split V ε Φ
  have hne : V.eps ε Φ D.ψ 0 ≠ 0 := by
    obtain ⟨⟨c, f, hc, hcf⟩, -⟩ := hMono a ε r hL x D n V Φ hΦ
    rw [hcf 0]; simp [hc]
  rw [hX] at hne
  rw [hX, hX] at e1
  apply mul_right_cancel₀ (right_ne_zero_of_mul hne)
  rw [e1]; ring

theorem q_ne {x : LF} : (x.q : ℂ) ≠ 0 := by
  rw [Nat.cast_ne_zero]; unfold LF.q
  rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot

theorem trick {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (hPsi : ArtinGalois.DeligneLocalConstants.EpsPsi) (hMono : ArtinGalois.DeligneLocalConstants.EpsMono)
    (hSan : LocalDataNonempty) {x y : LF} (e : Ext x y) (hd : 0 < e.deg) {m n : ℕ} (V V1 : WD y m) (U U1 : WD x n)
    (h1 : ∀ g, V1.ρ g = 1) (hU : WD.IsInd (fun _ : Unit => e) (fun _ => V) U)
    (hU1 : WD.IsInd (fun _ : Unit => e) (fun _ => V1) U1) (w : x.W) (w' : y.W)
    (hw : (a y w' : y.K) = e.f (a x w)) : (U.ρ w).det = (U1.ρ w).det * (V.ρ w').det := by
  obtain ⟨D⟩ := (hSan.1 x).1
  obtain ⟨D', hD'⟩ := compat e hd D hSan
  obtain ⟨D2, hD2⟩ := exists_addChar_mul_left D (a x w : x.K) (Units.ne_zero _) hSan
  obtain ⟨D2', hD2'⟩ := compat e hd D2 hSan
  have hy : ∀ z, D2'.ψ z = D'.ψ ((a y w' : y.K) * z) := fun z => by
    rw [hD2', hD2, hD', hw, tr_mul]
  have hE := hL.2.1
  have i1 := hE.ind x y e D D' m n V V1 U U1 hD' hU hU1
  have i2 := hE.ind x y e D2 D2' m n V V1 U U1 hD2' hU hU1
  rw [step hL hPsi hMono hSan D D2 w hD2 U, step hL hPsi hMono hSan D D2 w hD2 U1,
    step hL hPsi hMono hSan D' D2' w' hy V, step hL hPsi hMono hSan D' D2' w' hy V1, h1 w', Matrix.det_one] at i2
  have nU1 := hE.ne x D n U1
  have nV := hE.ne y D' m V
  have hQ : (x.q : ℂ) ^ ((LF.deg w : ℂ) * n * (0 - 1 / 2)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => q_ne h.1
  have hQ' : (y.q : ℂ) ^ ((LF.deg w' : ℂ) * m * (0 - 1 / 2)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => q_ne h.1
  have key : ((U.ρ w).det - (U1.ρ w).det * (V.ρ w').det) * ((x.q : ℂ) ^ ((LF.deg w : ℂ) * n * (0 - 1 / 2)) *
      (y.q : ℂ) ^ ((LF.deg w' : ℂ) * m * (0 - 1 / 2)) * (ε x D.ψ U1.tr * ε y D'.ψ V.tr)) = 0 := by
    linear_combination i2 - (U.ρ w).det * (x.q : ℂ) ^ ((LF.deg w : ℂ) * n * (0 - 1 / 2)) *
      (y.q : ℂ) ^ ((LF.deg w' : ℂ) * m * (0 - 1 / 2)) * i1
  rcases mul_eq_zero.1 key with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero (mul_ne_zero hQ hQ') (mul_ne_zero nU1 nV))
end ArtinGaloisProofs.DeterminantOfInduction
