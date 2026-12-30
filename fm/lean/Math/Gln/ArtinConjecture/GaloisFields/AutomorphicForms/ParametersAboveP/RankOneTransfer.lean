import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.SumOfCharactersStatement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedDeterminant.SatakeParameter
set_option autoImplicit false
open NumberField Filter
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.ConjugatePlaceSatake
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open LocalCorrespondence (lf WD)

theorem m_ext {R : Type*} {M N : Matrix (Fin 1) (Fin 1) R} (h : M 0 0 = N 0 0) : M = N := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact h

theorem m_mul (M N : Matrix (Fin 1) (Fin 1) ℂ) : (M * N) 0 0 = M 0 0 * N 0 0 := by
  simp [Matrix.mul_apply]

theorem n_zero {x : LocalCorrespondence.LF} (V : WD x 1) : V.N = 0 := ArtinGaloisProofs.UnramifiedSatakeFrobenius.nil_one V.nil

theorem u_ne {X : GL (Fin 1) ℂ} : (X.val 0 0) ≠ 0 := by
  intro h
  have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) X.mul_inv
  simp only [m_mul, h, zero_mul, Matrix.one_apply_eq] at this
  exact zero_ne_one this

theorem res1 {x y : LocalCorrespondence.LF} {e : LocalCorrespondence.Ext x y} {V : WD x 1} {U : WD y 1} (h : WD.IsRes e V U) {w' : y.W} {w : x.W}
    (hw : e.Im w' w) : U.ρ w' 0 0 = V.ρ w 0 0 := by
  obtain ⟨X, -, hX⟩ := h
  have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) (hX w' w hw)
  simp only [m_mul] at this
  rw [mul_comm (X.val 0 0)] at this
  exact mul_right_cancel₀ u_ne this

theorem res1_of {x y : LocalCorrespondence.LF} {e : LocalCorrespondence.Ext x y} {V : WD x 1} {U : WD y 1}
    (h : ∀ w' w, e.Im w' w → U.ρ w' 0 0 = V.ρ w 0 0) : WD.IsRes e V U := by
  refine ⟨1, by rw [n_zero U, n_zero V]; simp, fun w' w hw => ?_⟩
  simp only [Units.val_one, Matrix.mul_one, Matrix.one_mul]
  exact m_ext (h w' w hw)

theorem mul_eq_one_of_isDual_rank_one {x : LocalCorrespondence.LF} {V U : WD x 1} (h : WD.IsDual V U) (w : x.W) : V.ρ w 0 0 * U.ρ w 0 0 = 1 := by
  obtain ⟨X, -, hX⟩ := h
  have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) (hX w)
  simp only [m_mul, Matrix.transpose_apply] at this
  have e : V.ρ w 0 0 * U.ρ w 0 0 * X.val 0 0 = 1 * X.val 0 0 := by linear_combination this
  exact mul_right_cancel₀ u_ne e

theorem iso1 {x : LocalCorrespondence.LF} {V U : WD x 1} (h : WD.Iso V U) (w : x.W) : U.ρ w 0 0 = V.ρ w 0 0 := by
  obtain ⟨X, -, hX⟩ := h
  have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) (hX w)
  simp only [m_mul] at this
  rw [mul_comm (X.val 0 0)] at this
  exact mul_right_cancel₀ u_ne this

theorem iso_eq {x : LocalCorrespondence.LF} {V U : WD x 1} (h : WD.Iso V U) : V = U := by
  have hρ : V.ρ = U.ρ := MonoidHom.ext fun w => m_ext (iso1 h w).symm
  have hN : V.N = U.N := by rw [n_zero V, n_zero U]
  cases V
  cases U
  cases hρ
  cases hN
  rfl

section
variable {K : Fld} [NumberField K] {n : ℕ}

theorem loc_tr {φ φ' : RamanujanSelberg.G K n → ℂ} (h' : ArtinGalois.Aut.Sph φ') (e : ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ' a → RamanujanSelberg.Sat u φ a)
    {v : RamanujanSelberg.Pl K} {σ : LocalCorrespondence.Irr (lf v) n} (h : ArtinGalois.Aut.Loc v φ σ) : ArtinGalois.Aut.Loc v φ' σ := by
  obtain ⟨-, T, hT, hπ, hc⟩ := h
  refine ⟨h', T, hT, hπ, fun y hy => ⟨(hc y hy).1, ?_⟩⟩
  filter_upwards [e, (hc y hy).2] with u h1 h2 a ha using h2 a (h1 a ha)

theorem local_parameter_of_eventually_satake {φ φ' : RamanujanSelberg.G K n → ℂ} (h' : ArtinGalois.Aut.Sph φ') (e : ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ' a → RamanujanSelberg.Sat u φ a)
    {r : LocalCorrespondence.Rec} {v : RamanujanSelberg.Pl K} {V : WD (lf v) n} (h : ArtinGalois.Aut.HasFiniteLocalParameter r v φ V) : ArtinGalois.Aut.HasFiniteLocalParameter r v φ' V := by
  obtain ⟨σ, hl, hi⟩ := h
  exact ⟨σ, loc_tr h' e hl, hi⟩

theorem isWeilDeligneAwayFromP_of_belongs {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {χ : RamanujanSelberg.G K 1 → ℂ} {hχ : RamanujanSelberg.IsCuspForm χ} {ρ : Rep p 1}
    (hb : ArtinGalois.Aut.Belongs ι ⟨1, one_pos, χ, hχ⟩ ρ) {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r)
    {w : RamanujanSelberg.Pl K} {V : WD (lf w) 1} {i : Qb →+* (lf w).Kb} (hp : (p : 𝓞 K) ∉ w.asIdeal)
    (hV : ArtinGalois.Aut.HasFiniteLocalParameter r w χ V) (hi : RegularReciprocity.St.Over w i) : RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0 := by
  obtain ⟨σ, hl, hiso⟩ := hV
  have := (hb.2.2.2 ar ε r hL w σ i hl hi).1 hp
  rwa [iso_eq hiso] at this

end
end ArtinGaloisProofs.ConjugatePlaceSatake
