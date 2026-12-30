import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.SplitPeriodLinearity
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerKernelExpansion
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem f_surj {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (h : e.deg = 1) : Function.Surjective e.f := by
  let _ := e.f.toAlgebra
  have h1 : Module.finrank x.K y.K = 1 := h
  intro b
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : y.K) one_ne_zero).1 h1 b
  refine ⟨c, ?_⟩
  rw [← hc, Algebra.smul_def, mul_one]
  rfl

theorem up_surj {G : Glob F k} (Q : QS G) {m : ℕ} : Function.Surjective (Q.up (m := m)) := by
  intro g
  let eq : (LocalCorrespondence.lf Q.v).K ≃+* (LocalCorrespondence.lf Q.w).K := RingEquiv.ofBijective Q.e.f ⟨Q.e.f.injective, f_surj Q.e Q.deg1⟩
  refine ⟨Matrix.GeneralLinearGroup.map eq.symm.toRingHom g, ?_⟩
  refine Units.ext (Matrix.ext fun i j => ?_)
  show Q.e.f (eq.symm (g.val i j)) = g.val i j
  exact eq.apply_symm_apply (g.val i j)

theorem ev_val {x : LocalCorrespondence.LF} {n : ℕ} (W : x.G n → ℂ) (A : x.G n) : LocalCorrespondence.ev W A.val = W A := by
  have h : A.val.det ≠ 0 := (Matrix.isUnits_det_units A).ne_zero
  unfold LocalCorrespondence.ev
  rw [dif_pos h]
  exact congrArg W (Units.ext rfl)

theorem whittaker_rightTranslate_mem {x : LocalCorrespondence.LF} {n : ℕ} {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ}
    (hW : W ∈ σ.Wh ψ) (X : x.G n) : (fun a => W (a * X)) ∈ σ.Wh ψ := by
  obtain ⟨Λ, b, hΛ, rfl⟩ := hW
  exact ⟨Λ, σ.π X b, hΛ, funext fun a => by simp only [map_mul, Module.End.mul_apply]⟩

theorem local_key {G : Glob F k} (Q : QS G) {m : ℕ} (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1))
    (hD : Q.Dist σ₁ σ₂) (hL : ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalDistinguished.PerLin Q σ₁ σ₂) {W₁ W₂ : Q.x.G (m + 1) → ℂ}
    (h1 : W₁ ∈ σ₁.Wh Q.D.ψ) (h2 : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹) (T : Q.x.G (m + 1)) :
    ∃ a₀ : σ₁.V, ∀ l : List (ℂ × Q.x.G (m + 1)), (l.map fun p => p.1 • σ₁.π p.2 a₀).sum = 0 →
      ∀ M : Q.x.G (m + 1), (l.map fun p => p.1 * Q.SplitTestFunctionOfWhittaker W₁ W₂ (T * p.2⁻¹ * M).val).sum = 0 := by
  obtain ⟨Λ, a₁, hΛ, rfl⟩ := h1
  refine ⟨σ₁.π T⁻¹ a₁, fun l hl M => ?_⟩
  let Wb : σ₁.V → Q.x.G (m + 1) → ℂ := fun b a => Λ (σ₁.π a b)
  have hWbm : ∀ b, Wb b ∈ σ₁.Wh Q.D.ψ := fun b => ⟨Λ, b, hΛ, rfl⟩
  let W₂M : Q.x.G (m + 1) → ℂ := fun a => W₂ (a * M)
  have hW₂M : W₂M ∈ σ₂.Wh Q.D.ψ⁻¹ := whittaker_rightTranslate_mem h2 M
  let Gf : σ₁.V → ℂ := fun b => Q.per (Wb b) W₂M
  have hlin : ∀ b b' (c : ℂ), Gf (b + c • b') = Gf b + c * Gf b' := by
    intro b b' c
    have e : Wb (b + c • b') = Wb b + c • Wb b' := by
      funext a
      simp only [Wb, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    show Q.per (Wb (b + c • b')) W₂M = _
    rw [e]
    exact (hL _ (hWbm b) _ (hWbm b') _ hW₂M _ hW₂M c).1
  have h0 : Gf 0 = 0 := by
    have h := hlin 0 0 1
    rw [one_smul, add_zero, one_mul] at h
    linear_combination -h
  have hsum : ∀ l : List (ℂ × Q.x.G (m + 1)), Gf ((l.map fun p => p.1 • σ₁.π p.2 (σ₁.π T⁻¹ a₁)).sum) =
      (l.map fun p => p.1 * Gf (σ₁.π p.2 (σ₁.π T⁻¹ a₁))).sum := by
    intro l
    induction l with
    | nil => simpa using h0
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [add_comm, hlin, ih, add_comm]
  have hterm : ∀ g : Q.x.G (m + 1), Q.SplitTestFunctionOfWhittaker (fun g => Λ (σ₁.π g a₁)) W₂ (T * g⁻¹ * M).val =
      Gf (σ₁.π g (σ₁.π T⁻¹ a₁)) := by
    intro g
    obtain ⟨h, hh⟩ := up_surj Q (g * T⁻¹)
    have hX := whittaker_rightTranslate_mem h2 (T * g⁻¹ * M)
    have hd := hD _ (hWbm a₁) _ hX h
    have e1 : (fun a : Q.x.G (m + 1) => LocalCorrespondence.ev W₂ (a.val * (T * g⁻¹ * M).val)) = fun a => W₂ (a * (T * g⁻¹ * M)) :=
      funext fun a => by rw [← Units.val_mul, ev_val]
    show Q.per (fun g => Λ (σ₁.π g a₁)) (fun a => LocalCorrespondence.ev W₂ (a.val * (T * g⁻¹ * M).val)) = Q.per (Wb _) W₂M
    rw [e1]
    refine hd.symm.trans ?_
    rw [hh]
    congr 1
    · funext a
      simp only [Wb, map_mul, Module.End.mul_apply]
    · funext a
      show W₂ (a * (g * T⁻¹) * (T * g⁻¹ * M)) = W₂ (a * M)
      congr 1
      group
  have e2 : (l.map fun p => p.1 * Q.SplitTestFunctionOfWhittaker (fun g => Λ (σ₁.π g a₁)) W₂ (T * p.2⁻¹ * M).val) =
      l.map fun p => p.1 * Gf (σ₁.π p.2 (σ₁.π T⁻¹ a₁)) :=
    List.map_congr_left fun p _ => by rw [hterm]
  rw [e2, ← hsum, hl, h0]

end ArtinGaloisProofs.WhittakerKernelExpansion
