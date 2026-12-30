import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms

open NumberField IsDedekindDomain Matrix RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.GodementJacquet.TotallyRealIwasawaDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section gen
variable {R : Type} [CommRing R] {n : ℕ}

theorem dg_mul_dg₂ (t t' : Fin n → Rˣ) : dg t * dg t' = dg (fun j => t j * t' j) := by
  apply Units.ext
  show diagonal (fun i => (t i : R)) * diagonal (fun i => (t' i : R)) = diagonal fun i => ((t i * t' i : Rˣ) : R)
  rw [diagonal_mul_diagonal]; rfl

theorem dg_const_one : dg (fun _ : Fin n => (1 : Rˣ)) = 1 := by
  apply Units.ext
  show diagonal (fun _ => ((1 : Rˣ) : R)) = 1
  rw [Units.val_one, diagonal_one]

theorem generalLinearGroup_map_dg {R' : Type} [CommRing R'] (f : R →+* R') (t : Fin n → Rˣ) :
    GeneralLinearGroup.map f (dg t) = dg (fun j => Units.map f.toMonoidHom (t j)) := by
  apply Units.ext
  show (diagonal fun i => (t i : R)).map f = diagonal fun i => f (t i : R)
  rw [diagonal_map (map_zero f)]

theorem uni_conj (t : Fin n → Rˣ) {y : GL (Fin n) R} (hy : Uni y) : Uni (dg t * y * (dg t)⁻¹) := by
  intro a b hab
  show (diagonal (fun i => (t i : R)) * y.val * diagonal fun i => ((t i)⁻¹ : Rˣ).val) a b = _
  rw [mul_diagonal, diagonal_mul, hy a b hab]
  split_ifs with h
  · subst h; simp
  · simp

theorem uni_mul (hm : MatApi R n) {y y' : GL (Fin n) R} (hy : Uni y) (hy' : Uni y') : Uni (y * y') :=
  ((hm.z0 _).2.1).2 ((hm.zs 0).2.1 _ _ (((hm.z0 _).2.1).1 hy) (((hm.z0 _).2.1).1 hy'))

theorem tinv_one_eq_one : transposeInverse₃ (1 : GL (Fin n) R) = 1 := by
  apply Units.ext
  show (1 : Matrix (Fin n) (Fin n) R)ᵀ = 1
  exact transpose_one

theorem tinv_inv_eq_inv_tinv₂ (hw : InverseTransposeLongWeylRules) (x : GL (Fin n) R) : transposeInverse₃ x⁻¹ = (transposeInverse₃ x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← ((hw R n).1 x x⁻¹).1, mul_inv_cancel, tinv_one_eq_one]

theorem bn_sum_norm_entries (g : GL (Fin n) ℝ) : HasEntriesBoundedBy (∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) g := fun a b => by
  have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)
  exact ⟨by linarith [norm_nonneg (g.inv a b)], by linarith [norm_nonneg (g.val a b)]⟩

end gen

section inf
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def pw (w : {w : InfinitePlace k // w.IsReal}) : EE k →+* ℝ := (Pi.evalRingHom (fun _ => ℝ) w).comp (RingHom.fst _ _)

variable [IsEmpty {w : InfinitePlace k // w.IsComplex}]

theorem mixedSpace_ext_of_real_components {x y : EE k} (h : ∀ w, x.1 w = y.1 w) : x = y :=
  Prod.ext (funext h) (Subsingleton.elim (α := {w : InfinitePlace k // w.IsComplex} → ℂ) _ _)

theorem gl_ext {g h : GL (Fin n) (EE k)} (H : ∀ w, GeneralLinearGroup.map (pw w) g = GeneralLinearGroup.map (pw w) h) :
    g = h := by
  refine Units.ext (Matrix.ext fun a b => mixedSpace_ext_of_real_components fun w => ?_)
  exact congrArg (fun x : GL (Fin n) ℝ => x.val a b) (H w)

def glue (A : {w : InfinitePlace k // w.IsReal} → GL (Fin n) ℝ) : GL (Fin n) (EE k) where
  val := of fun a b => ((fun w => (A w).val a b), 0)
  inv := of fun a b => ((fun w => (A w).inv a b), 0)
  val_inv := by
    refine Matrix.ext fun a b => mixedSpace_ext_of_real_components fun w => ?_
    have := congrArg (fun x : Matrix (Fin n) (Fin n) ℝ => x a b) (A w).val_inv
    simp only [mul_apply] at this
    simp only [mul_apply, Prod.fst_sum, Finset.sum_apply, of_apply, Prod.fst_mul, Pi.mul_apply, this]
    simp only [one_apply]; split_ifs <;> rfl
  inv_val := by
    refine Matrix.ext fun a b => mixedSpace_ext_of_real_components fun w => ?_
    have := congrArg (fun x : Matrix (Fin n) (Fin n) ℝ => x a b) (A w).inv_val
    simp only [mul_apply] at this
    simp only [mul_apply, Prod.fst_sum, Finset.sum_apply, of_apply, Prod.fst_mul, Pi.mul_apply, this]
    simp only [one_apply]; split_ifs <;> rfl

theorem glue_map (A : {w : InfinitePlace k // w.IsReal} → GL (Fin n) ℝ) (w) :
    GeneralLinearGroup.map (pw w) (glue A) = A w := by
  apply Units.ext; ext a b
  show (pw w) ((glue A).val a b) = (A w).val a b
  rfl

def unitOfRealComponents (t : {w : InfinitePlace k // w.IsReal} → ℝˣ) : (EE k)ˣ where
  val := ((fun w => (t w : ℝ)), 1)
  inv := ((fun w => ((t w)⁻¹ : ℝˣ).val), 1)
  val_inv := Prod.ext (funext fun w => (t w).mul_inv) (Subsingleton.elim (α := {w : InfinitePlace k // w.IsComplex} → ℂ) _ _)
  inv_val := Prod.ext (funext fun w => (t w).inv_mul) (Subsingleton.elim (α := {w : InfinitePlace k // w.IsComplex} → ℂ) _ _)

theorem exists_iwasawa_infinite_places (hr : St_r2) (hw : InverseTransposeLongWeylRules) (e : GL (Fin n) (EE k)) : ∃ (y : GL (Fin n) (EE k)) (t : Fin n → (EE k)ˣ)
    (x : GL (Fin n) (EE k)), Uni y ∧ transposeInverse₃ x = x ∧ e = y * dg t * x := by
  have H : ∀ w, ∃ (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (x : GL (Fin n) ℝ), Uni y ∧ transposeInverse₃ x = x ∧
      GeneralLinearGroup.map (pw w) e = y * dg t * x := fun w => by
    obtain ⟨y, t, x, h1, h2, h3, -⟩ := (hr n).2.2 (GeneralLinearGroup.map (pw w) e) _ (bn_sum_norm_entries _)
    exact ⟨y, t, x, h1, h2, h3⟩
  choose y t x h1 h2 h3 using H
  refine ⟨glue y, fun j => unitOfRealComponents fun w => t w j, glue x, ?_, ?_, ?_⟩
  · intro a b hab
    refine mixedSpace_ext_of_real_components fun w => ?_
    show (y w).val a b = _
    rw [h1 w a b hab]; split_ifs <;> rfl
  · apply gl_ext; intro w
    rw [((hw (EE k) n).2.2.2.2.2 ℝ (pw w)).2, glue_map, h2 w]
  · apply gl_ext; intro w
    rw [map_mul, map_mul, glue_map, glue_map, generalLinearGroup_map_dg, h3 w]
    congr 2

end inf
end GeneralLinearForms.GodementJacquet.TotallyRealIwasawaDecomposition
