import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamSquareZero.LieDerivative
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DeRhamDifferentialSquare

variable {L W : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup W] [Module ℂ W]
variable (b : L →ₗ[ℂ] L →ₗ[ℂ] L) (a : L →ₗ[ℂ] W →ₗ[ℂ] W)

theorem curry_sub {n : ℕ} (φ ψ : L [⋀^Fin (n + 1)]→ₗ[ℂ] W) (Y : L) :
    (φ - ψ).curryLeft Y = φ.curryLeft Y - ψ.curryLeft Y := by
  ext; simp [AlternatingMap.curryLeft_apply_apply]

theorem curryLeft_differential_eq_lieDerivative_sub (n : ℕ) (ω : L [⋀^Fin (n + 1)]→ₗ[ℂ] W) (Z : L) :
    (dd b a (n + 1) ω).curryLeft Z = LL b a Z (n + 1) ω - dd b a n (ω.curryLeft Z) := by
  simp [LL]

theorem C2 (hb : ∀ X Y, b X Y = -b Y X) (n : ℕ) (ω : L [⋀^Fin (n + 1)]→ₗ[ℂ] W) (Y Z : L) :
    (LL b a Y (n + 1) ω).curryLeft Z = LL b a Y n (ω.curryLeft Z) - ω.curryLeft (b Y Z) := by
  ext X
  rw [AlternatingMap.curryLeft_apply_apply, LL_succ_eq_sub_alternating_sum b a hb, Fin.sum_univ_succ]
  rw [AlternatingMap.sub_apply]
  simp only [AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]
  cases n with
  | zero =>
    simp only [LL, AlternatingMap.constOfIsEmpty_apply, Fin.sum_univ_zero, add_zero, Fin.cons_zero,
      Fin.removeNth_zero, Fin.tail_cons, Fin.val_zero, pow_zero, one_smul, Matrix.vecCons]
    have hX : X = ![] := Subsingleton.elim _ _
    subst hX
    rfl
  | succ n =>
    rw [LL_succ_eq_sub_alternating_sum b a hb]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.removeNth_zero, Fin.tail_cons, removeNth_cons_succ,
      swap01 ω (b Y _) Z, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
      smul_neg, neg_neg, AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]
    abel

theorem C3 (hb : ∀ X Y, b X Y = -b Y X) (hJ : ∀ X Y Z, b (b X Y) Z + b (b Y Z) X + b (b Z X) Y = 0)
    (hA : ∀ X Y w, a X (a Y w) - a Y (a X w) = a (b X Y) w) :
    ∀ (n : ℕ) (ω : L [⋀^Fin n]→ₗ[ℂ] W) (Y Z : L),
      LL b a Y n (LL b a Z n ω) - LL b a Z n (LL b a Y n ω) = LL b a (b Y Z) n ω := by
  intro n
  induction n with
  | zero => intro ω Y Z; ext X; simp [LL, hA]
  | succ n ih =>
    intro ω Y Z
    apply ext_curry
    intro V
    simp only [curry_sub, C2 b a hb, lieDerivative_sub]
    have h1 := ih (ω.curryLeft V) Y Z
    have hj : b Z (b Y V) - b Y (b Z V) = -b (b Y Z) V := by
      have := hJ Y Z V
      rw [hb Z (b Y V), hb Y (b Z V), hb Y V, map_neg, LinearMap.neg_apply]
      rw [← sub_eq_zero]; rw [← this]; abel
    have h2 : ω.curryLeft (b Z (b Y V)) = ω.curryLeft (b Y (b Z V)) - ω.curryLeft (b (b Y Z) V) := by
      rw [← map_sub]; congr 1; rw [sub_eq_iff_eq_add] at hj; rw [hj]; abel
    rw [eq_add_of_sub_eq h1, h2]
    abel

theorem C4 (hb : ∀ X Y, b X Y = -b Y X) (hJ : ∀ X Y Z, b (b X Y) Z + b (b Y Z) X + b (b Z X) Y = 0)
    (hA : ∀ X Y w, a X (a Y w) - a Y (a X w) = a (b X Y) w) :
    ∀ (n : ℕ) (ω : L [⋀^Fin n]→ₗ[ℂ] W) (Y : L), LL b a Y (n + 1) (dd b a n ω) = dd b a n (LL b a Y n ω) := by
  intro n
  induction n with
  | zero =>
    intro ω Y
    ext X
    have hw : ω (Fin.tail X) = ω ![] := congrArg ω (Subsingleton.elim _ _)
    rw [LL_succ_eq_sub_alternating_sum b a hb]
    simp [dd_apply_eq_chevalleyEilenberg b a hb, ce, pr, LL, hw]
    rw [← hA]; abel
  | succ n ih =>
    intro ω Y
    apply ext_curry
    intro Z
    simp only [C2 b a hb, curryLeft_differential_eq_lieDerivative_sub, lieDerivative_sub, differential_sub₂, ih]
    have h3 := C3 b a hb hJ hA (n + 1) ω Y Z
    rw [← h3]
    abel

theorem differential_differential_eq_zero (hb : ∀ X Y, b X Y = -b Y X) (hJ : ∀ X Y Z, b (b X Y) Z + b (b Y Z) X + b (b Z X) Y = 0)
    (hA : ∀ X Y w, a X (a Y w) - a Y (a X w) = a (b X Y) w) :
    ∀ (n : ℕ) (ω : L [⋀^Fin n]→ₗ[ℂ] W), dd b a (n + 1) (dd b a n ω) = 0 := by
  intro n
  induction n with
  | zero =>
    intro ω
    apply ext_curry
    intro Y
    have h0 : (dd b a 0 ω).curryLeft Y = LL b a Y 0 ω := by
      ext X
      rw [AlternatingMap.curryLeft_apply_apply, dd_apply_eq_chevalleyEilenberg b a hb]
      simp [ce, pr, LL]
      congr 2
      exact Subsingleton.elim _ _
    rw [curryLeft_differential_eq_lieDerivative_sub, h0, C4 b a hb hJ hA 0 ω Y, sub_self, AlternatingMap.curryLeft_zero, LinearMap.zero_apply]
  | succ n ih =>
    intro ω
    apply ext_curry
    intro Y
    rw [curryLeft_differential_eq_lieDerivative_sub, curryLeft_differential_eq_lieDerivative_sub, differential_sub₂, ih, C4 b a hb hJ hA (n + 1) ω Y, AlternatingMap.curryLeft_zero,
      LinearMap.zero_apply]
    abel

end ArtinGaloisProofs.DeRhamDifferentialSquare
