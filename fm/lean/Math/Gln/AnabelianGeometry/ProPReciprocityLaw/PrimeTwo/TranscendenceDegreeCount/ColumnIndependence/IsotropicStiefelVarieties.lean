import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Symplectic.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Columns
open Filter Matrix Topology ProP.Family ProP.Count
open ProP.Reduction.Rosati (transpose_riemannForm riemannForm_mul_riemannForm)

variable {g r : ℕ} {E : Type}

def IsIsotropic (I : Matrix (Fin (g + g)) (Fin r) ℂ) : Prop := Iᵀ * riemannForm ℂ g * I = 0

section witt
variable {I : Matrix (Fin (g + g)) (Fin r) ℂ} {p : Matrix (Fin r) (Fin (g + g)) ℂ}

lemma mul_mul_of_mul_eq {a b c d : ℕ} {A : Matrix (Fin a) (Fin b) ℂ} {B : Matrix (Fin b) (Fin c) ℂ} {C}
    (h : A * B = C) (X : Matrix (Fin c) (Fin d) ℂ) : A * (B * X) = C * X := by
  rw [← h, Matrix.mul_assoc]

lemma IsIsotropic.mul_mul (h : IsIsotropic I) {d : ℕ} (X : Matrix (Fin r) (Fin d) ℂ) :
    Iᵀ * (riemannForm ℂ g * (I * X)) = 0 := by
  rw [← Matrix.mul_assoc, mul_mul_of_mul_eq h, Matrix.zero_mul]

lemma IsIsotropic.exists_dual (h : IsIsotropic I) (hp : p * I = 1) :
    ∃ q : Matrix (Fin (g + g)) (Fin r) ℂ, IsIsotropic q ∧ qᵀ * I = 1 := by
  have hp' : Iᵀ * pᵀ = 1 := by simpa using congrArg transpose hp
  have zero : Iᵀ * (riemannForm ℂ g * I) = 0 := (Matrix.mul_assoc ..).symm.trans h
  refine ⟨pᵀ + (2⁻¹ : ℂ) • (riemannForm ℂ g * I * p * riemannForm ℂ g * pᵀ), ?_, ?_⟩
  · simp [IsIsotropic, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, transpose_riemannForm, h.mul_mul, hp',
      mul_mul_of_mul_eq hp, mul_mul_of_mul_eq (riemannForm_mul_riemannForm (g := g) ℂ), riemannForm_mul_riemannForm]
    module
  · simp [Matrix.add_mul, Matrix.mul_assoc, transpose_riemannForm, zero, hp]

theorem IsIsotropic.exists_symplectic (h : IsIsotropic I) (hp : p * I = 1) {A : Mat r ℂ} (hA : IsUnit A) :
    ∃ u : Mat (g + g) ℂ, HasMultiplier u 1 ∧ u * I = I * A := by
  obtain ⟨q, hq, one⟩ := h.exists_dual hp
  obtain ⟨B, hB⟩ := hA.exists_left_inv
  have one' : Iᵀ * q = 1 := by simpa using congrArg transpose one
  have hB' : Aᵀ * Bᵀ = 1 := by simpa using congrArg transpose hB
  have zero : Iᵀ * (riemannForm ℂ g * I) = 0 := (Matrix.mul_assoc ..).symm.trans h
  refine ⟨1 + I * (A - 1) * qᵀ - riemannForm ℂ g * q * (Bᵀ - 1) * Iᵀ * riemannForm ℂ g, ?_, ?_⟩
  · simp [HasMultiplier, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      transpose_riemannForm, h.mul_mul, hq.mul_mul, mul_mul_of_mul_eq one, mul_mul_of_mul_eq one',
      mul_mul_of_mul_eq hB, mul_mul_of_mul_eq hB', mul_mul_of_mul_eq (riemannForm_mul_riemannForm (g := g) ℂ),
      riemannForm_mul_riemannForm]
    abel
  · simp [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, one, zero]

end witt

section transvections
variable {k : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (x : Fin k × Option (Fin (g + g)) → R)

def symplecticTransvectionProduct : Mat (g + g) R :=
  (List.ofFn fun a => symplecticTransvection (fun b => x (a, some b)) (x (a, none))).prod

lemma map_symplecticTransvectionProduct (f : R →+* R') :
    (symplecticTransvectionProduct x).map f = symplecticTransvectionProduct fun w => f (x w) := by
  rw [symplecticTransvectionProduct, ← RingHom.mapMatrix_apply, map_list_prod, List.map_ofFn]
  simp only [symplecticTransvectionProduct, Function.comp_def, RingHom.mapMatrix_apply, map_symplecticTransvection]

lemma hasMultiplier_symplecticTransvectionProduct : HasMultiplier (symplecticTransvectionProduct x) 1 :=
  List.prod_induction (HasMultiplier · 1) (fun _ _ h h' => by simpa using h.mul h') .one
    (List.forall_mem_ofFn_iff.2 fun _ => hasMultiplier_symplecticTransvection _ _)

end transvections

variable (g E) in
abbrev SymplecticTuple := {u : E → Mat (g + g) ℤ // ∀ e, HasMultiplier (u e) 1}

def entries {m n k : Type} (X : E → Matrix m n k) (w : E × m × n) : k := X w.1 w.2.1 w.2.2

def orbit (I : E → Matrix (Fin (g + g)) (Fin r) ℂ) (u : SymplecticTuple g E) : E × Fin (g + g) × Fin r → ℂ :=
  entries fun e => (u.1 e).map (Int.cast : ℤ → ℂ) * I e

def zariskiClosure {U W : Type} (o : U → W → ℂ) : Set (W → ℂ) :=
  {x | ∀ F : MvPolynomial W ℂ, (∀ u, F.eval (o u) = 0) → F.eval x = 0}

variable {h : E → Mat (g + g) ℂ}

open MvPolynomial in
theorem symplectic_mul_mem_zariskiClosure_orbit (hh : ∀ e, HasMultiplier (h e) 1) (I : E → Matrix (Fin (g + g)) (Fin r) ℂ) :
    (entries fun e => h e * I e) ∈ zariskiClosure (orbit I) := fun F hF => by
  obtain ⟨k, hk⟩ := transvectionsGenerate g
  choose v a product using fun e => hk ℂ (h e) (hh e)
  obtain ⟨G, hG⟩ : ∃ G : MvPolynomial (E × Fin k × Option (Fin (g + g))) ℂ, ∀ x,
      eval x G = eval (entries fun e => (symplecticTransvectionProduct fun w => x (e, w)) * I e) F := by
    refine ⟨bind₁ (fun z => ∑ b, symplecticTransvectionProduct (fun w => X (z.1, w)) z.2.1 b * C (I z.1 b z.2.2)) F,
      fun x => (aeval_bind₁ x _ F).trans (congrArg (eval · F) (_root_.funext fun z => ?_))⟩
    have := map_symplecticTransvectionProduct (fun w => X (z.1, w)) (eval x)
    simp only [eval_X] at this
    simp [entries, ← this, Matrix.mul_apply]
  obtain rfl : G = 0 := funext_set (fun _ => Set.range (Int.cast : ℤ → ℂ))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective) fun x hx => by
    choose y hy using fun w => hx w trivial
    rw [hG, map_zero, ← hF ⟨_, fun e => hasMultiplier_symplecticTransvectionProduct fun w => y (e, w)⟩]
    simp only [orbit, ← hy]
    congr! 4 with e
    exact congrArg (· * I e) (map_symplecticTransvectionProduct _ (Int.castRingHom ℂ)).symm
  simp only [product]
  exact (hG fun w => w.2.2.elim (a w.1 w.2.1) (v w.1 w.2.1)).symm.trans (map_zero _)

theorem mul_mul_mem_zariskiClosure [Finite E] {Ω : Mat g ℂ} {R : E → Summand Ω r}
    (hR : ∀ e, IsIsotropic (R e).incl) (hh : ∀ e, HasMultiplier (h e) 1) (A : E → Mat r ℂ) :
    (entries fun e => h e * (R e).incl * A e) ∈ zariskiClosure (orbit fun e => (R e).incl) := fun F hF => by
  let f (t : ℂ) := F.eval (entries fun e => h e * (R e).incl * (t • 1 + A e))
  have continuous : Continuous f := F.continuous_eval.comp (continuous_pi fun w =>
    Continuous.matrix_elem (by fun_prop) _ _)
  have zero : f =ᶠ[cofinite] fun _ => 0 := by
    filter_upwards [eventually_all.2 fun e => (-A e).finite_spectrum.eventually_cofinite_notMem] with t ht
    choose u hu moves using fun e => (hR e).exists_symplectic (R e).proj_mul_incl (spectrum.notMem_iff.1 (ht e))
    have := symplectic_mul_mem_zariskiClosure_orbit (h := fun e => h e * u e) (fun e => by simpa using (hh e).mul (hu e))
      (fun e => (R e).incl) F hF
    simp only [Matrix.mul_assoc, moves, sub_neg_eq_add, Algebra.algebraMap_eq_smul_one] at this
    simp only [f, Matrix.mul_assoc, this]
  simpa [f] using tendsto_nhds_unique_of_eventuallyEq ((continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds (zero.filter_mono (nhdsNE_le_cofinite 0))

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Columns
