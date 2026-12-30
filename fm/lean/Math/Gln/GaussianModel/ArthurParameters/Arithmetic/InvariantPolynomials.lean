import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.GroupScheme
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section
namespace ArthurParameters.Arithmetic
open Matrix Chevalley
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable {r : ℕ}

theorem exists_det_ne_zero {X : Type} {f : Fin r → X → ℤ} (li : LinearIndependent ℤ f) : ∃ z : Fin r → X, (of fun i j => f i (z j)).det ≠ 0 := by
  induction r with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ r ih =>
    obtain ⟨z, ne⟩ := ih (li.comp _ (Fin.succ_injective r))
    contrapose! ne
    have := Fintype.linearIndependent_iff.1 li (fun i => (-1) ^ i.1 * (of fun k j => f (i.succAbove k) (z j)).det) (funext fun x => by
      have := ne (Fin.cons x z)
      rw [det_succ_column_zero] at this
      simpa [submatrix, mul_right_comm] using this) 0
    simpa using this

abbrev Poly (n : Type) := MvPolynomial (n × n) ℤ

def shift (h : Matrix n n ℤ) : Poly n →ₗ[ℤ] Poly n :=
  (MvPolynomial.aeval fun p : n × n => (intMap (Poly n) h * generic n) p.1 p.2).toLinearMap

theorem ev_shift (h x : Matrix n n ℤ) (P) : ev x (shift h P) = ev (h * x) P := by
  rw [show shift h P = ev (intMap _ h * generic n) P from rfl, map_ev, Matrix.map_mul, map_generic]; congr 3; ext; simp

theorem poly_ext {P Q : Poly n} (h : ∀ x : Matrix n n ℤ, ev x P = ev x Q) : P = Q := MvPolynomial.funext fun x => h (of fun a b => x (a, b))

theorem exists_stable : ∃ (r : ℕ) (f : Fin r → Poly n), LinearIndependent ℤ f ∧ Ideal.span (.range f) = G.ideal ∧
    ∀ h ∈ G.points ℤ, ∀ i, shift h.1 (f i) ∈ Submodule.span ℤ (.range f) := by
  obtain ⟨s, gen⟩ := IsNoetherian.noetherian G.ideal
  choose J _ p q e using fun P : s => exists_comul P.1
  let W := Submodule.span ℤ {Q | ∃ h ∈ G.points ℤ, ∃ P : s, shift h.1 P.1 = Q}
  have : Module.Finite ℤ W := .of_fg <| (Submodule.fg_span (Set.finite_range (Sigma.uncurry q))).of_le <| Submodule.span_le.2 <| by
    rintro _ ⟨h, -, P, rfl⟩
    rw [show shift h.1 P.1 = ∑ j, ev h.1 (p P j) • q P j from poly_ext fun x => by simp [ev_shift, e]]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨P, j⟩, rfl⟩)
  let b := Module.finBasis ℤ W
  have span : Submodule.span ℤ (.range (W.subtype ∘ b)) = W := by rw [Set.range_comp, ← Submodule.map_span]; simp
  refine ⟨_, W.subtype ∘ b, b.linearIndependent.map' _ W.ker_subtype, ?_, fun h m i => ?_⟩
  · rw [Ideal.span, ← Submodule.span_span_of_tower ℤ, span, Submodule.span_span_of_tower]
    refine le_antisymm (Submodule.span_le.2 ?_) (gen.ge.trans (Submodule.span_mono fun P m => ⟨1, one_mem _, ⟨P, m⟩, poly_ext (by simp [ev_shift])⟩))
    rintro _ ⟨h, m, P, rfl⟩ x k
    rw [ev_shift, ← Units.val_mul]
    exact G.mem_scheme.1 (G.points_le_scheme (mul_mem m k)) P.1 (gen.le (Submodule.subset_span P.2))
  · rw [span]
    refine (Submodule.span_le (p := W.comap (shift h.1))).2 ?_ (b i).2
    rintro _ ⟨k, l, P, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    exact Submodule.subset_span ⟨_, mul_mem l m, P, poly_ext (by simp [ev_shift, mul_assoc])⟩

variable (f : Fin r → Poly n) (φ : R →+* S)

def wedge (x : Matrix n n R) (y : Fin r → Matrix n n R) : R := (of fun i j => ev (x * y j) (f i)).det

theorem map_wedge (x y) : φ (wedge f x y) = wedge f (x.map φ) fun j => (y j).map φ := by
  rw [wedge, RingHom.map_det, wedge]; congr 1; ext; simp [map_ev]

def plucker (x : Matrix n n R) : MvPolynomial (Fin r × n × n) R := wedge f (x.map MvPolynomial.C) (fun j => of fun a b => .X (j, a, b)) ^ 2

theorem eval_plucker (x) (y : Fin r → Matrix n n S) :
    MvPolynomial.eval₂Hom φ (fun p => y p.1 p.2.1 p.2.2) (plucker f x) = wedge f (x.map φ) y ^ 2 := by
  rw [plucker, map_pow, map_wedge]; congr 2 <;> ext <;> simp

theorem map_plucker (x) : (plucker f x).map φ = plucker f (x.map φ) := by
  rw [plucker, map_pow, map_wedge, plucker]; congr 2 <;> [ext a b : 2; ext j a b : 3] <;> simp

theorem ev_coeff (x : Matrix n n R) (m) : ev x ((plucker f (generic n)).coeff m) = (plucker f x).coeff m := by
  rw [← MvPolynomial.coeff_map, map_plucker, map_generic]

variable {f} in
theorem wedge_eq {x x' : Matrix n n R} (e : plucker f x = plucker f x') (y) : wedge f (x.map φ) y ^ 2 = wedge f (x'.map φ) y ^ 2 := by
  rw [← eval_plucker, e, eval_plucker]

variable {f} in
theorem plucker_mul {g h : Matrix n n R} (e : plucker f g = plucker f h) (x) : plucker f (g * x) = plucker f (h * x) := by
  have {S : Type} [CommRing S] (g x : Matrix n n S) (y) : wedge f (g * x) y = wedge f g fun j => x * y j := by simp only [wedge, mul_assoc]
  rw [plucker, plucker, Matrix.map_mul, Matrix.map_mul, this, this, wedge_eq _ e]

attribute [local irreducible] plucker in
theorem exists_invariants : ∃ s : Finset (Poly n), (∀ P ∈ s, ∀ (R : Type) [CommRing R], ∀ g ∈ G.scheme R, ∀ x, ev (g.1 * x) P = ev x P) ∧
    ∀ (K : Type) [Field K] [CharZero K] (g x : GL n K), (∀ P ∈ s, ev (g * x).1 P = ev x.1 P) → g ∈ G.scheme K := by
  obtain ⟨r, f, li, gen, stable⟩ := exists_stable G
  obtain ⟨z, ne⟩ := exists_det_ne_zero (f := fun i (x : Matrix n n ℤ) => ev x (f i)) <|
    Fintype.linearIndependent_iff.2 fun c e => Fintype.linearIndependent_iff.1 li c (poly_ext fun x => by simpa using congrFun e x)
  have char (h) (m : h ∈ G.points ℤ) : ∃ d, ∀ x y, wedge f (h.1 * x) y = d * wedge f x y := by
    choose a e using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (stable h m i)
    refine ⟨(of a).det, fun x y => ?_⟩
    rw [wedge, wedge, ← det_mul]; congr 1; ext i j
    rw [of_apply, mul_assoc, ← ev_shift, ← e]; simp [mul_apply]
  have int (h) (m : h ∈ G.points ℤ) : plucker f h.1 = plucker f 1 := MvPolynomial.funext fun y => by
    obtain ⟨⟨d, p⟩, d', q⟩ := And.intro (char h m) (char _ (inv_mem m))
    have : d ^ 2 = 1 := Int.isUnit_sq (.of_mul_eq_one d' (mul_right_cancel₀ (b := wedge f 1 z) (by simpa [wedge] using ne) (by rw [mul_assoc, ← q, ← p]; simp)))
    have e (x) := eval_plucker f (.id ℤ) x fun j => of fun a b => y (j, a, b)
    exact (e _).trans (.trans (by rw [RingHom.coe_id, map_id, map_id, ← mul_one h.1, p, mul_pow, this, one_mul]) (e _).symm)
  refine ⟨(plucker f (generic n)).coeffs, fun P m R _ g mg x => ?_, fun K _ _ g x h => ?_⟩
  · have : plucker f g.1 = plucker f 1 := MvPolynomial.ext _ _ fun m => by
      have e (g : GL n R) (mg) := G.mem_scheme.1 (mg : g ∈ _) ((plucker f (generic n)).coeff m - ((plucker f 1).coeff m : ℤ)) fun h k => by simp [ev_coeff, int h k]
      simpa [ev_coeff] using (e g mg).trans (e 1 (one_mem _)).symm
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 m
    rw [ev_coeff, ev_coeff, plucker_mul this, one_mul]
  have e : plucker f (g * x).1 = plucker f x.1 := MvPolynomial.ext _ _ fun m => by
    rw [← ev_coeff, ← ev_coeff f x.1]
    by_cases o : (plucker f (generic n)).coeff m = 0
    exacts [by simp [o], h _ (MvPolynomial.coeff_mem_coeffs m o)]
  let M := of fun i j => ev (intMap K (z j)) (f i)
  have d : M.det ≠ 0 := by
    convert (Int.cast_ne_zero (α := K)).2 ne
    rw [Int.cast_det]; congr 1; ext; exact (map_ev (Int.castRingHom K) _ _).symm
  have : M.cramer (fun i => ev g.1 (f i)) = 0 := funext fun j => by
    have := wedge_eq (.id K) e (Function.update (fun k => (g * x)⁻¹.1 * intMap K (z k)) j x⁻¹.1)
    rw [show wedge f (x.1.map (RingHom.id K)) _ = 0 from det_eq_zero_of_column_eq_zero j fun i => by
      simpa using G.mem_scheme.1 (one_mem (G.scheme K)) _ (gen.le (Ideal.subset_span ⟨i, rfl⟩)), zero_pow two_ne_zero, sq_eq_zero_iff] at this
    refine .trans ?_ this
    rw [cramer_apply, wedge]; congr 1; ext i k
    by_cases o : k = j <;> simp [o, M, mul_assoc, -Matrix.coe_units_inv]
  have := this ▸ M.mulVec_cramer fun i => ev g.1 (f i)
  exact G.mem_scheme.2 (gen.ge.trans (c := RingHom.ker (ev g.1)) (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simpa [d] using congrFun this i)))

end ArthurParameters.Arithmetic
