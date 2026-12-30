import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorCharacters
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ModuloQMinusOne.OrbitsConvolution
set_option autoImplicit false
open LocalCorrespondence Representation NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.RankOneCharacterFiniteness

theorem q_gt_nat (x : LocalCorrespondence.LF) : 1 < x.q := by
  have := HeightOneSpectrum.one_lt_absNorm x.v
  unfold LocalCorrespondence.LF.q
  exact this

theorem q_gt (x : LocalCorrespondence.LF) : (1 : ℝ) < x.q := by exact_mod_cast q_gt_nat x

theorem matrix_fin_one_ext₃ {R : Type} {A B : Matrix (Fin 1) (Fin 1) R} (h : A 0 0 = B 0 0) : A = B := by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact h

theorem matrix_fin_one_mul_apply₇ {R : Type} [CommRing R] (A B : Matrix (Fin 1) (Fin 1) R) (i j : Fin 1) : (A * B) i j = A i j * B i j := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [Matrix.mul_apply]

theorem generalLinearGroup_fin_one_comm {R : Type} [CommRing R] (g k : GL (Fin 1) R) : g * k = k * g := by
  ext i j; simp only [Units.val_mul]; rw [matrix_fin_one_mul_apply₇, matrix_fin_one_mul_apply₇, mul_comm]

theorem scalarMatrix_rankOne_val {R : Type} [CommRing R] (t : Rˣ) (i j : Fin 1) : (RamanujanSelberg.blockScalarDiagonal 1 t : GL (Fin 1) R).val i j = t := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [RamanujanSelberg.blockScalarDiagonal]

variable {x : LocalCorrespondence.LF}

theorem N_zero (V : WD x 1) : V.N = 0 := by
  obtain ⟨k, hk⟩ := V.nil
  have h := congrArg Matrix.det hk
  rw [Matrix.det_pow, Matrix.det_zero] at h
  have h2 := pow_eq_zero_iff'.mp h
  rw [Matrix.det_unique] at h2
  exact matrix_fin_one_ext₃ (by simpa using h2.1)

theorem iso_eq (V U : WD x 1) (h : V.Iso U) : V = U := by
  obtain ⟨X, -, hρ⟩ := h
  have hX : X.val 0 0 ≠ 0 := by
    have := (Matrix.GeneralLinearGroup.det X).ne_zero
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_unique] at this
    exact this
  have h1 : V.ρ = U.ρ := by
    ext w i j
    have e := congrArg (fun m => m 0 0) (hρ w)
    simp only [matrix_fin_one_mul_apply₇] at e
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rw [mul_comm (X.val 0 0)] at e
    exact (mul_right_cancel₀ hX e).symm
  have h2 : V.N = U.N := by rw [N_zero V, N_zero U]
  cases V; cases U
  simp only at h1 h2
  subst h1; subst h2; rfl

theorem nontriv (σ : LocalCorrespondence.Irr x 1) : ∃ a : σ.V, a ≠ 0 := by
  have := σ.irr
  by_contra hc
  push Not at hc
  apply (bot_ne_top : (⊥ : Subrepresentation σ.π) ≠ ⊤)
  apply SetLike.ext
  intro v
  rw [hc v]
  exact ⟨fun _ => trivial, fun _ => (⊥ : Subrepresentation σ.π).toSubmodule.zero_mem⟩

theorem generic (σ : LocalCorrespondence.Irr x 1) : σ.Generic := by
  intro ψ _ _
  obtain ⟨a, ha⟩ := nontriv σ
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Module.Dual ℂ σ.V, Λ a ≠ 0 := by
    by_contra h; push Not at h
    exact ha ((Module.forall_dual_apply_eq_zero_iff ℂ a).mp h)
  refine ⟨fun g => Λ (σ.π g a), ⟨Λ, a, ?_, rfl⟩, ?_⟩
  · intro u _ hu b
    have : u = 1 := by
      apply Matrix.GeneralLinearGroup.ext; intro i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      show u.val 0 0 = (1 : GL (Fin 1) x.K).val 0 0
      rw [hu 0]; simp
    subst this
    simp
  · intro h
    have := congrFun h 1
    simp at this
    exact hΛ this

theorem fixed_top (σ : LocalCorrespondence.Irr x 1) (l : ℕ) (h : WeilDeligneDictionary.fixed σ l ≠ ⊥) : WeilDeligneDictionary.fixed σ l = ⊤ := by
  have := σ.irr
  let S : Subrepresentation σ.π := ⟨WeilDeligneDictionary.fixed σ l, fun g v hv => by
    simp only [WeilDeligneDictionary.fixed, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
      sub_eq_zero] at hv ⊢
    intro k hk
    rw [← Module.End.mul_apply, ← map_mul, generalLinearGroup_fin_one_comm, map_mul, Module.End.mul_apply, hv k hk]⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top S with hS | hS
  · exact absurd (congrArg Subrepresentation.toSubmodule hS) h
  · exact congrArg Subrepresentation.toSubmodule hS

end ArtinGaloisProofs.RankOneCharacterFiniteness
