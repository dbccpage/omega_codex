import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.DiagonalMinorBounds
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity ArtinGalois.AutomorphicAnalyticInputs
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)

section hkphi
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
variable {Q : QS G} {n : ℕ} {t : GL (Fin (2 * n + 1)) Q.x.K} {c : ℂ} {ω : Q.x.Kˣ →* ℂˣ}

theorem val_mul_sandwich_mul_val {N : ℕ} {K : Type} [Field K] (X Y Z W : GL (Fin N) K) (s : Matrix (Fin N) (Fin N) K) :
    X.val * (Y.val * s * Z.val) * W.val = (X * Y).val * s * (Z * W).val := by
  simp only [Units.val_mul, Matrix.mul_assoc]

variable (Q n t c ω) in
def HeckeTermFunction (s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) :
    GL (Fin (2 * n + 1)) (Q.w.adicCompletion k) × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k) → ℂ :=
  fun x => conjugateMaximalCompactTestFunction Q n t c ω ((x.1 * t⁻¹).val⁻¹ * s * (x.2 * t⁻¹).val)

theorem phiNu_eq (J : ℕ) (cc : Fin J → ℂ) (l : Fin J → List (Bool × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k)))
    (s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) :
    phiNu Q n t (conjugateMaximalCompactTestFunction Q n t c ω) J cc l s = ∑ j, cc j * Fold (w := Q.w) (l j) (HeckeTermFunction Q n t c ω s) (t, t) := rfl

theorem fs_rk (hω : IsUnramifiedLocalCharacter ω) (s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) :
    IsRightIntegralInvariantPair (w := Q.w) (HeckeTermFunction Q n t c ω s) := by
  intro y₁ y₂ κ hκ
  constructor
  · show conjugateMaximalCompactTestFunction Q n t c ω (((y₁ * κ) * t⁻¹).val⁻¹ * s * (y₂ * t⁻¹).val) =
      conjugateMaximalCompactTestFunction Q n t c ω ((y₁ * t⁻¹).val⁻¹ * s * (y₂ * t⁻¹).val)
    have e : ((y₁ * κ) * t⁻¹).val⁻¹ * s * (y₂ * t⁻¹).val =
        (t * κ * t⁻¹).val⁻¹ * ((y₁ * t⁻¹).val⁻¹ * s * (y₂ * t⁻¹).val) * (t * 1 * t⁻¹).val := by
      simp only [← Matrix.coe_units_inv]
      rw [val_mul_sandwich_mul_val]
      congr 2 <;> group
    rw [e]; exact basicFunction_conj_integralGL_invariant hω _ κ 1 hκ (one_mem _)
  · show conjugateMaximalCompactTestFunction Q n t c ω ((y₁ * t⁻¹).val⁻¹ * s * ((y₂ * κ) * t⁻¹).val) =
      conjugateMaximalCompactTestFunction Q n t c ω ((y₁ * t⁻¹).val⁻¹ * s * (y₂ * t⁻¹).val)
    have e : (y₁ * t⁻¹).val⁻¹ * s * ((y₂ * κ) * t⁻¹).val =
        (t * 1 * t⁻¹).val⁻¹ * ((y₁ * t⁻¹).val⁻¹ * s * (y₂ * t⁻¹).val) * (t * κ * t⁻¹).val := by
      simp only [← Matrix.coe_units_inv]
      rw [val_mul_sandwich_mul_val]
      congr 2 <;> group
    rw [e]; exact basicFunction_conj_integralGL_invariant hω _ 1 κ (one_mem _) hκ

theorem fs_left (s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K)
    (h₁ h₂ : GL (Fin (2 * n + 1)) (Q.w.adicCompletion k))
    (x : GL (Fin (2 * n + 1)) (Q.w.adicCompletion k) × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k)) :
    HeckeTermFunction Q n t c ω (h₁.val⁻¹ * s * h₂.val) x = HeckeTermFunction Q n t c ω s (h₁ * x.1, h₂ * x.2) := by
  show conjugateMaximalCompactTestFunction Q n t c ω ((x.1 * t⁻¹).val⁻¹ * (h₁.val⁻¹ * s * h₂.val) * (x.2 * t⁻¹).val) =
    conjugateMaximalCompactTestFunction Q n t c ω (((h₁ * x.1) * t⁻¹).val⁻¹ * s * ((h₂ * x.2) * t⁻¹).val)
  congr 1
  simp only [← Matrix.coe_units_inv]
  rw [val_mul_sandwich_mul_val]
  congr 2 <;> group

theorem phiNu_inv (hω : IsUnramifiedLocalCharacter ω) (J : ℕ) (cc : Fin J → ℂ)
    (l : Fin J → List (Bool × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k)))
    (h₁ h₂ : GL (Fin (2 * n + 1)) Q.x.K) (hk₁ : t⁻¹ * h₁ * t ∈ RamanujanSelberg.KO Q.w (2 * n + 1))
    (hk₂ : t⁻¹ * h₂ * t ∈ RamanujanSelberg.KO Q.w (2 * n + 1)) (s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) :
    phiNu Q n t (conjugateMaximalCompactTestFunction Q n t c ω) J cc l (h₁.val⁻¹ * s * h₂.val) = phiNu Q n t (conjugateMaximalCompactTestFunction Q n t c ω) J cc l s := by
  rw [phiNu_eq, phiNu_eq]
  refine Finset.sum_congr rfl fun j _ => congrArg (cc j * ·) ?_
  have e : HeckeTermFunction Q n t c ω (h₁.val⁻¹ * s * h₂.val) = fun x => HeckeTermFunction Q n t c ω s (h₁ * x.1, h₂ * x.2) :=
    funext (fs_left s h₁ h₂)
  have e1 : h₁ * t = t * (t⁻¹ * h₁ * t) := by group
  have e2 : h₂ * t = t * (t⁻¹ * h₂ * t) := by group
  have hr := fold_rk (w := Q.w) (fs_rk (Q := Q) (n := n) (t := t) (c := c) hω s) (l j)
  calc Fold (w := Q.w) (l j) (HeckeTermFunction Q n t c ω (h₁.val⁻¹ * s * h₂.val)) (t, t)
      = Fold (w := Q.w) (l j) (fun x => HeckeTermFunction Q n t c ω s (h₁ * x.1, h₂ * x.2)) (t, t) := by rw [e]
    _ = Fold (w := Q.w) (l j) (HeckeTermFunction Q n t c ω s) (h₁ * t, h₂ * t) := fold_left (w := Q.w) _ h₁ h₂ (l j) (t, t)
    _ = Fold (w := Q.w) (l j) (HeckeTermFunction Q n t c ω s) (t * (t⁻¹ * h₁ * t), t * (t⁻¹ * h₂ * t)) := by rw [← e1, ← e2]
    _ = Fold (w := Q.w) (l j) (HeckeTermFunction Q n t c ω s) (t, t * (t⁻¹ * h₂ * t)) := (hr _ _ _ hk₁).1
    _ = Fold (w := Q.w) (l j) (HeckeTermFunction Q n t c ω s) (t, t) := (hr _ _ _ hk₂).2

theorem phiNu_smul (hω : IsUnramifiedLocalCharacter ω) (J : ℕ) (cc : Fin J → ℂ)
    (l : Fin J → List (Bool × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k)))
    (z : Q.x.Kˣ) (s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) :
    phiNu Q n t (conjugateMaximalCompactTestFunction Q n t c ω) J cc l ((z : Q.x.K) • s) = ω z * phiNu Q n t (conjugateMaximalCompactTestFunction Q n t c ω) J cc l s := by
  rw [phiNu_eq, phiNu_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : HeckeTermFunction Q n t c ω ((z : Q.x.K) • s) = fun x => (ω z : ℂ) * HeckeTermFunction Q n t c ω s x := by
    funext x
    show conjugateMaximalCompactTestFunction Q n t c ω ((x.1 * t⁻¹).val⁻¹ * ((z : Q.x.K) • s) * (x.2 * t⁻¹).val) = _
    rw [Matrix.mul_smul, Matrix.smul_mul, basicFunction_smul hω]
    rfl
  rw [e, fold_smul (fs_rk (Q := Q) (n := n) (t := t) (c := c) hω s)]
  ring

theorem phiNu_supp (hω : IsUnramifiedLocalCharacter ω) (J : ℕ) (cc : Fin J → ℂ)
    (l : Fin J → List (Bool × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k)))
    (s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) (h : phiNu Q n t (conjugateMaximalCompactTestFunction Q n t c ω) J cc l s ≠ 0) :
    ∃ j, ∃ a ∈ Paths (w := Q.w) (l j), ∃ z : Q.x.Kˣ, ∃ κ : GL (Fin (2 * n + 1)) Q.x.K, κ ∈ RamanujanSelberg.KO Q.w (2 * n + 1) ∧
      s = (z : Q.x.K) • (t * a.1 * κ * (a.2⁻¹ * t⁻¹)).val := by
  rw [phiNu_eq] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨a, ha, ha0⟩ := fold_supp (fs_rk (Q := Q) (n := n) (t := t) (c := c) hω s) (l j) (t, t) (right_ne_zero_of_mul hj)
  obtain ⟨z, hz⟩ := exists_congruent_of_basicFunction_ne_zero ha0
  obtain ⟨κ, hκ, eκ⟩ := exists_mem_KO_val_eq_of_CongO_zero hz
  refine ⟨j, a, ha, z, κ, hκ, ?_⟩
  have key : (t * a.1 * κ * (a.2⁻¹ * t⁻¹)).val = (z : Q.x.K)⁻¹ • s := by
    set B₁ : GL (Fin (2 * n + 1)) Q.x.K := (t * a.1) * t⁻¹
    set B₂ : GL (Fin (2 * n + 1)) Q.x.K := (t * a.2) * t⁻¹
    have eκ' : κ.val = (z : Q.x.K)⁻¹ • ((t⁻¹).val * (B₁.val⁻¹ * s * B₂.val) * t.val) := eκ
    have h1 : (t⁻¹).val * (B₁.val⁻¹ * s * B₂.val) * t.val = (t⁻¹ * B₁⁻¹).val * s * (B₂ * t).val := by
      rw [← Matrix.coe_units_inv, val_mul_sandwich_mul_val]
    have h2 : (t * a.1).val * ((t⁻¹ * B₁⁻¹).val * s * (B₂ * t).val) * (a.2⁻¹ * t⁻¹).val =
        ((t * a.1) * (t⁻¹ * B₁⁻¹)).val * s * ((B₂ * t) * (a.2⁻¹ * t⁻¹)).val := val_mul_sandwich_mul_val _ _ _ _ _
    have g1 : (t * a.1) * (t⁻¹ * B₁⁻¹) = 1 := by simp only [B₁]; group
    have g2 : (B₂ * t) * (a.2⁻¹ * t⁻¹) = 1 := by simp only [B₂]; group
    calc (t * a.1 * κ * (a.2⁻¹ * t⁻¹)).val = (t * a.1).val * κ.val * (a.2⁻¹ * t⁻¹).val := by
          simp only [Units.val_mul]
      _ = (t * a.1).val * ((z : Q.x.K)⁻¹ • ((t⁻¹).val * (B₁.val⁻¹ * s * B₂.val) * t.val)) *
          (a.2⁻¹ * t⁻¹).val := by rw [eκ']
      _ = (z : Q.x.K)⁻¹ • ((t * a.1).val * ((t⁻¹).val * (B₁.val⁻¹ * s * B₂.val) * t.val) *
          (a.2⁻¹ * t⁻¹).val) := by rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = (z : Q.x.K)⁻¹ • s := by rw [h1, h2, g1, g2]; simp
  rw [key, smul_smul, mul_inv_cancel₀ z.ne_zero, one_smul]
end hkphi
end ArtinGaloisProofs.SplitUnramifiedTestFunctions
