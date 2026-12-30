import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.ScalarMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

namespace GeneralLinearForms.Proofs₂.AsaiLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem diagonalGL_one_eq_one {R : Type} [CommRing R] {n : ℕ} : (dg (1 : Fin n → Rˣ) : GL (Fin n) R) = 1 := Units.ext (by simp [dg])
theorem diagonalGL_zpow_zero {R : Type} [CommRing R] {n : ℕ} (ϖ : Rˣ) : (dg (fun j : Fin n => ϖ ^ ((0 : Fin n → ℤ) j)) : GL (Fin n) R) = 1 := by
  simp only [Pi.zero_apply, zpow_zero]; exact diagonalGL_one_eq_one
theorem lastEntry_zero₂ {n : ℕ} : lastEntry (0 : Fin n → ℤ) = 0 := by simp [lastEntry]
theorem prod_zpow' {Gp : Type} [CommGroup Gp] {ι : Type} (s : Finset ι) (x : Gp) (l : ι → ℤ) :
    ∏ i ∈ s, x ^ l i = x ^ ∑ i ∈ s, l i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, _root_.zpow_add, ih]
theorem map_diagonalGL_zpow {R R' : Type} [CommRing R] [CommRing R'] {n : ℕ} (M : MatApi R n) (f : R →+* R') (ϖ : Rˣ) (l : Fin n → ℤ) :
    GeneralLinearGroup.map f (dg fun j => ϖ ^ l j) = dg fun j => (Units.map f.toMonoidHom ϖ) ^ l j := by
  rw [(M.map R' f).2.2.1]
  congr 1; funext j; rw [map_zpow]

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] (X : Ext k k') {n : ℕ}

theorem unif_loc (w : Pl k') (v : Pl k) (h : w.under (𝓞 k) = v) (he : w.asIdeal.ramificationIdx (𝓞 k) = 1)
    (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) : Unif w (Units.map (X.loc w v h).toMonoidHom ϖ) := by
  show Valued.v ((X.loc w v h) ϖ.val) = _
  rw [X.val, he, pow_one]; exact hϖ

theorem localComponent_extensionEmbedding_finiteEmbedding (hM : St_mat) (E : ExtensionEmbeddingProperties X (le_refl n)) (C : AdelicGLComponentProperties k n) (v : Pl k) (y : GL (Fin n) (v.adicCompletion k)) (x : Pl k') :
    (∀ h : x.under (𝓞 k) = v, gv x (X.j le_rfl (finitePlaceEmbedding v y)) = GeneralLinearGroup.map (X.loc x v h) y) ∧
    (x.under (𝓞 k) ≠ v → gv x (X.j le_rfl (finitePlaceEmbedding v y)) = 1) := by
  constructor
  · intro h
    rw [E.fin x v h, (C.jF v y).2.1, (hM _ n).reductionTheoryField1.1]
  · intro h
    rw [E.fin x _ rfl, (C.jF v y).2.2 _ h, map_one, map_one]
theorem infiniteComponent_extensionEmbedding_finiteEmbedding (E : ExtensionEmbeddingProperties X (le_refl n)) (C : AdelicGLComponentProperties k n) (v : Pl k) (y : GL (Fin n) (v.adicCompletion k)) :
    glInfiniteComponent (X.j le_rfl (finitePlaceEmbedding v y)) = 1 := by
  rw [E.inf, (C.jF v y).1, map_one, map_one]

theorem j_inert (hM : St_mat) (E : ExtensionEmbeddingProperties X (le_refl n)) (C : AdelicGLComponentProperties k n) (C' : AdelicGLComponentProperties k' n) (v : Pl k) (w : Pl k')
    (hw : ∀ x : Pl k', x.under (𝓞 k) = v ↔ x = w) (y : GL (Fin n) (v.adicCompletion k)) :
    X.j le_rfl (finitePlaceEmbedding v y) = finitePlaceEmbedding w (GeneralLinearGroup.map (X.loc w v ((hw w).2 rfl)) y) := by
  refine C'.ext _ _ ?_ fun x => ?_
  · rw [infiniteComponent_extensionEmbedding_finiteEmbedding X E C, (C'.jF w _).1]
  · by_cases hx : x = w
    · subst hx
      rw [(localComponent_extensionEmbedding_finiteEmbedding X hM E C v y x).1 _, (C'.jF x _).2.1]
    · rw [(localComponent_extensionEmbedding_finiteEmbedding X hM E C v y x).2 (fun h => hx ((hw x).1 h)), (C'.jF w _).2.2 x hx]

theorem j_split (hM : St_mat) (E : ExtensionEmbeddingProperties X (le_refl n)) (C : AdelicGLComponentProperties k n) (C' : AdelicGLComponentProperties k' n) (v : Pl k) (w w' : Pl k') (hne : w ≠ w')
    (hw : ∀ x : Pl k', x.under (𝓞 k) = v ↔ x = w ∨ x = w') (y : GL (Fin n) (v.adicCompletion k)) :
    X.j le_rfl (finitePlaceEmbedding v y) = finitePlaceEmbedding w (GeneralLinearGroup.map (X.loc w v ((hw w).2 (Or.inl rfl))) y) *
      finitePlaceEmbedding w' (GeneralLinearGroup.map (X.loc w' v ((hw w').2 (Or.inr rfl))) y) := by
  refine C'.ext _ _ ?_ fun x => ?_
  · rw [infiniteComponent_extensionEmbedding_finiteEmbedding X E C, map_mul, (C'.jF w _).1, (C'.jF w' _).1, one_mul]
  · rw [map_mul]
    by_cases hx : x = w
    · subst hx
      rw [(localComponent_extensionEmbedding_finiteEmbedding X hM E C v y x).1 _, (C'.jF x _).2.1, (C'.jF w' _).2.2 x hne, mul_one]
    · by_cases hx' : x = w'
      · subst hx'
        rw [(localComponent_extensionEmbedding_finiteEmbedding X hM E C v y x).1 _, (C'.jF x _).2.1, (C'.jF w _).2.2 x hx, one_mul]
      · rw [(localComponent_extensionEmbedding_finiteEmbedding X hM E C v y x).2 (fun h => ((hw x).1 h).elim hx hx'), (C'.jF w _).2.2 x hx, (C'.jF w' _).2.2 x hx', one_mul]
end

theorem character_det_diagonalGL_uniformizer_zpow (hP : TwistsAndConjugates.UniformiserAndDetCompatibility) (hM : St_mat) {k : Type} [Field k] [NumberField k] {n : ℕ} (v : Pl k) (χ : (Ad k)ˣ →* ℂ) (e : ℂ)
    (h : IsUnramifiedWithValueAt χ v e) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (l : Fin n → ℤ) :
    χ (GeneralLinearGroup.det (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) : G k n)) = e ^ ∑ j, l j := by
  have h1 := (hP k n v).2.1 (dg fun j => ϖ ^ l j)
  have h2 : GeneralLinearGroup.det (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) : G k n) =
      GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 (GeneralLinearGroup.det (dg fun j => ϖ ^ l j))) : G k 1) := by
    rw [← h1, GeneralLinearForms.Proofs₂.TwistCentralCharacter.det_dia_one₃]
  rw [h2]
  apply h
  rw [(hM _ n).dg.2.1, prod_zpow', Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul]
  simp

end GeneralLinearForms.Proofs₂.AsaiLocalFactors
