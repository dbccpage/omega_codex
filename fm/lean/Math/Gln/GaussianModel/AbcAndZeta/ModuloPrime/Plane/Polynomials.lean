import Gln.ForMathlib.Polynomial.ProjectiveLine.JetMatrix
later_mathlib

open Function Matrix ParabolicBundle Polynomial OnePoint
open MvPolynomial (bind₁ polar isHomogeneous_X_pow)

def ModP.linearFormThrough {R : Type} [Ring R] (s : OnePoint R) (b a : R) : R × R :=
  s.elim (b, a) fun s => (a, b - s * a)

namespace MvPolynomial

variable {R ι : Type*} [CommRing R] {P : MvPolynomial ι R} {u v w : ι → R} {i j k : ℕ}

theorem polar_comm : polar v j (polar w k P) = polar w k (polar v j P) := by
  have swap_coeff (p : (MvPolynomial ι R)[X][X]) :
      ((Bivariate.swap p).coeff k).coeff j = (p.coeff j).coeff k := by
    induction p using Polynomial.induction_on' with
    | add => simp [*]
    | monomial n f =>
      obtain rfl | ne := eq_or_ne j n
      · simp [Bivariate.swap_monomial, -map_pow]
      · simp [Bivariate.swap_monomial, ne, ne.symm, -map_pow]
  let plane (v w : ι → R) : MvPolynomial ι R →ₐ[R] (MvPolynomial ι R)[X][X] :=
    onLine (fun i => .C (X i) + v i • .X) w
  have twice (v w j k) : polar v j (polar w k P) = ((plane v w P).coeff k).coeff j := by
    rw [← aeval_polar]
    rfl
  have swap : (Bivariate.swap.toAlgHom.restrictScalars R).comp (plane w v) = plane v w :=
    algHom_ext (by simp [plane, Bivariate.swap_apply, Algebra.smul_def, add_right_comm])
  rw [twice, twice, ← swap_coeff, ← swap]
  rfl

theorem IsHomogeneous.eval_polar_polar [Finite ι] (hP : P.IsHomogeneous (i + j + k)) :
    eval u (.polar v j (.polar w k P)) = eval w (.polar u i (.polar v j P)) := by
  have value {u i} {P : MvPolynomial ι R} (hP : P.IsHomogeneous i) : C (eval u P) = .polar u i P :=
    (hP.coeff_onLine X u).symm
  apply C_injective ι
  rw [value (i := i) (.polar (.polar (by convert hP using 1; omega))),
    value (i := k) (.polar (.polar (by convert hP using 1; omega))), polar_comm (v := w),
    polar_comm (v := w)]

end MvPolynomial

namespace ModP.Plane

section Incidence

variable (R : Type) [Ring R]

abbrev Line := OnePoint R ⊕ R × R

abbrev Point := OnePoint (OnePoint R × R)

variable {R} (Q : Point R) (t : OnePoint R)

def Point.through : Line R :=
  Q.elim (.inl t) fun Q => t.elim (.inl Q.1) (.inr <| linearFormThrough Q.1 Q.2 ·)

def Point.position : OnePoint R := Q.elim ∞ fun Q => t.elim Q.2 fun _ => Q.1

theorem injective_position_through :
    Injective fun φ : Point R × OnePoint R => (φ.1.position φ.2, φ.1.through φ.2) := by
  simp +contextual [Injective, OnePoint.forall, Point.through, Point.position, linearFormThrough]

theorem Point.injective_through : Injective Q.through := by
  revert Q
  simp +contextual [Injective, OnePoint.forall, Point.through, linearFormThrough]

variable {F : Type} [Field F]

theorem Point.eq_of_through_eq {Q Q' : Point F} {s s' t t' : OnePoint F} (ne : s ≠ t)
    (first : Q.through s = Q'.through s') (second : Q.through t = Q'.through t') : Q = Q' := by
  revert Q Q' s s' t t'
  simp +contextual [OnePoint.forall, Point.through, linearFormThrough]
  grind

theorem Point.exists_through_eq (l l' : Line F) :
    ∃ (Q : Point F) (s s' : OnePoint F), Q.through s = l ∧ Q.through s' = l' := by
  have cross (a b a' b' : F) : a' = a ∨ ∃ s, b' + s * a' = b + s * a :=
    (eq_or_ne a' a).imp_right fun ne => ⟨(b - b') / (a' - a), by grind⟩
  revert l l'
  simpa [OnePoint.forall, OnePoint.exists, Point.through, linearFormThrough, sub_eq_iff_eq_add]
    using cross

end Incidence

variable {K : Type} [Field K] {n d : ℕ} (s t : OnePoint K)

abbrev Exponent (n : ℕ) := Σ e : Fin (n + 1), Fin (e + 1)

variable (K) in
noncomputable def Exponent.monomial (m : Exponent n) : MvPolynomial (Fin 3) K :=
  .X 0 ^ (m.2 : ℕ) * .X 1 ^ (m.1 - m.2 : ℕ) * .X 2 ^ (n - m.1)

theorem Exponent.isHomogeneous_monomial (m : Exponent n) : (m.monomial K).IsHomogeneous n :=
  (show m.2.1 + (m.1.1 - m.2.1) + (n - m.1.1) = n by omega).subst
    (((isHomogeneous_X_pow ..).mul (isHomogeneous_X_pow ..)).mul (isHomogeneous_X_pow ..))

variable (K) in
structure Frame where
  line : Matrix (Fin 3) (Fin 2) K
  C : Fin 3 → K

variable {W : Type*} [AddCommGroup W] [Module K W] (G : Exponent n → W)

namespace Frame

variable (P : Frame K)

def lineAt : Fin 2 → Fin 3 → K := (P.line * (frame s).1)ᵀ

variable (n d) in
noncomputable def slice : Matrix (Fin (d + 1)) (Exponent n) K := coeffMatrix _ fun m =>
  bind₁ P.line.toMvPolynomial (polar P.C (n - d) (m.monomial K))

theorem moduleJet_slice (le : d ≤ n) (j : ℕ) : moduleJet s ((P.slice n d).onTuples W G) j = ∑ m,
    (polar (P.lineAt s 0) j (polar P.C (n - d) (m.monomial K))).eval (P.lineAt s 1) • G m := by
  let Φ (m : Exponent n) := polar P.C (n - d) (m.monomial K)
  have degree (m) : (Φ m).IsHomogeneous d := .polar (by simpa [le] using m.isHomogeneous_monomial)
  have isSection (m) : IsSection (d + 1) (bind₁ P.line.toMvPolynomial (Φ m)) :=
    ⟨d, rfl, by simpa using (degree m).aeval _ P.line.toMvPolynomial_isHomogeneous⟩
  have jet (m) : jetAt (frame s) j (bind₁ P.line.toMvPolynomial (Φ m)) =
      (polar (P.lineAt s 0) j (Φ m)).eval (P.lineAt s 1) := by
    rw [jetAt_frame, localExpansion, expansion_bind₁]
    exact (MvPolynomial.aeval_polar _).symm
  rw [moduleJet, ← onTuples_mul, jetRow, slice, formRows_mul_coeffMatrix _ isSection]
  simp only [onTuples_apply, of_apply, jet, Φ]

end Frame

local notation "γ" => ParabolicBundle.frame

def Line.frame : Line K → Frame K :=
  Sum.elim (fun s => ⟨!![0, γ s 0 1; 0, γ s 1 1; 1, 0], ![γ s 0 0, γ s 1 0, 0]⟩)
    fun w => ⟨!![1, 0; 0, 1; w.1, w.2], ![0, 0, 1]⟩

def Point.frame (Q : Point K) : Frame K :=
  Q.elim (Line.frame (.inr 0)) fun (s, b) =>
    ⟨!![0, γ s 0 0; 0, γ s 1 0; 1, 0], ![γ s 0 1, γ s 1 1, b]⟩

theorem slice_origin (e : Fin (n + 1)) :
    (Point.frame ∞).slice n e = selectionMatrix K (⟨e, ·⟩) := by
  ext k ⟨e', i⟩
  have entry : (Point.frame ∞).slice n e k ⟨e', i⟩ =
      ((.C (X ^ i.1) * X ^ (n - e') : K[X][X]).coeff (n - e)).coeff k := by
    rw [Frame.slice, coeffMatrix, of_apply, jetAt, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      expansion_bind₁, expansion, MvPolynomial.onLine, MvPolynomial.aeval_polar]
    simp [Point.frame, Line.frame, Exponent.monomial]
  rw [entry, coeff_C_mul_X_pow]
  obtain rfl | ne := eq_or_ne e' e
  · simp [selectionMatrix, Fin.ext_iff, eq_comm]
  · simp [selectionMatrix, ne, show n - e ≠ n - e' by omega]

theorem Point.frame_eq_lineAt : ∀ (Q : Point K) (t),
    let P := Q.frame
    let ℓ := (Q.through t).frame
    P.C = ℓ.lineAt (Q.position t) 1 ∧ P.lineAt t 1 = ℓ.lineAt (Q.position t) 0 ∧
      P.lineAt t 0 = ℓ.C := by
  intro Q t
  induction Q using OnePoint.rec with
  | infty =>
    cases t <;> simp [through, position, frame, Line.frame, Frame.lineAt, val_frame, funext_iff,
      Fin.forall_fin_succ]
  | coe Q =>
    obtain ⟨s, b⟩ := Q
    cases s <;> cases t <;> simp [through, position, frame, Line.frame, Frame.lineAt, val_frame,
      funext_iff, Fin.forall_fin_succ, linearFormThrough, mul_comm]

open Plane.Frame

theorem jet_slice_point_eq_jet_slice_line (Q : Point K) (d e i j : ℕ)
    (degrees : i + j = d ∧ e + j = n ∧ d ≤ n := by grind) :
    moduleJet t ((Q.frame.slice n d).onTuples W G) j =
      moduleJet (Q.position t) (((Q.through t).frame.slice n e).onTuples W G) i := by
  obtain ⟨point_eq, along_eq, across_eq⟩ := Q.frame_eq_lineAt t
  rw [moduleJet_slice _ _ _ (by omega), moduleJet_slice _ _ _ (by omega), ← point_eq, ← along_eq,
    ← across_eq, show n - e = j by omega]
  refine Finset.sum_congr rfl fun m _ => congrArg (· • G m) ?_
  exact MvPolynomial.IsHomogeneous.eval_polar_polar (by convert! m.isHomogeneous_monomial using 1; omega)

noncomputable abbrev raySlice (e : ℕ) : Fin (e + 1) → W :=
  ((Line.frame (.inl t)).slice n e).onTuples W G

theorem jet_raySlice_eq_of_axes {t t' : OnePoint K} (axes : s(t, t') = s(.some 0, ∞))
    (e e' i j : ℕ) (degrees : e + j = n ∧ e' + i = n ∧ i ≤ e := by omega) :
    moduleJet (∞ : OnePoint K) (raySlice t G e) i =
      moduleJet (∞ : OnePoint K) (raySlice t' G e') j := by
  let ℓ (t : OnePoint K) := Line.frame (.inl t)
  obtain ⟨origin, along, across⟩ : (ℓ t).lineAt ∞ 1 = (ℓ t').lineAt ∞ 1 ∧
      (ℓ t).lineAt ∞ 0 = (ℓ t').C ∧ (ℓ t).C = (ℓ t').lineAt ∞ 0 := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 axes <;>
      simp [ℓ, Line.frame, lineAt, val_frame, funext_iff, Fin.forall_fin_succ]
  rw [moduleJet_slice _ _ _ (by omega), moduleJet_slice _ _ _ (by omega), show n - e = j by omega,
    show n - e' = i by omega, origin, along, across]
  simp only [ℓ, MvPolynomial.polar_comm (j := i)]

end ModP.Plane
