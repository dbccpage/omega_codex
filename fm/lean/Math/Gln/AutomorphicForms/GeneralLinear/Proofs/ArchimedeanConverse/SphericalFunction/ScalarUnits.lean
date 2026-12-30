import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.HeckeTranslateVanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.DominatedSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.SphericalCompactInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.Proofs₂.BandIdentityComparison

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem partialScalar_mul₃ {R : Type} [CommRing R] (i : ℕ) (a b : Rˣ) : (blockScalarDiagonal i (a * b) : GL (Fin n) R) = blockScalarDiagonal i a * blockScalarDiagonal i b := by
  apply Units.ext
  show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp

theorem partialScalar_one₃ {R : Type} [CommRing R] (i : ℕ) : (blockScalarDiagonal i (1 : Rˣ) : GL (Fin n) R) = 1 := by
  apply Units.ext
  show Matrix.diagonal _ = (1 : Matrix (Fin n) (Fin n) R)
  rw [← diagonal_one]; congr 1; funext i; split_ifs <;> simp

theorem map_partialScalar₂ {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (n i : ℕ) (a : Rˣ) :
    GeneralLinearGroup.map f (blockScalarDiagonal i a : GL (Fin n) R) = blockScalarDiagonal i (Units.map f.toMonoidHom a) := by
  refine Units.ext (Matrix.ext fun p r => ?_)
  change f ((Matrix.diagonal fun c : Fin n => if c.val < i then (a : R) else 1) p r) = (Matrix.diagonal fun c : Fin n => if c.val < i then f a else 1) p r
  by_cases h : p = r
  · subst h; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]; split_ifs <;> simp
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero]

theorem unif_ex (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

theorem spherical_mul_right_of_mem_integralGL (hc : AdelicGLComponentProperties k n) (hb : AdeleComponentProperties k) {c : ℤ} {S : Finset (Pl k)} {a : Sys k} {sh : G k n → ℂ} (h : IsSphericalWhittakerOff c S a sh)
    (κ g : G k n) (hκ : ∀ v ∉ S, gv v κ ∈ KO v n) : sh (g * κ) = sh g := by
  have hl : Lev ((↑S : Set (Pl k))ᶜ) 1 sh := by
    refine hc.lev _ 1 sh h.cont fun v hv y g hy => ?_
    obtain ⟨h1, h2, h3⟩ := hy
    have hy' : y = finitePlaceEmbedding v (gv v y) := by
      refine hc.ext _ _ ?_ fun w => ?_
      · rw [(hc.jF v _).1]
        exact Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h1))
      · by_cases hw : w = v
        · subst hw; rw [(hc.jF _ _).2.1]
        · rw [(hc.jF v _).2.2 w hw]; exact h2 w (by simpa using hw)
    rw [hy']; exact (h.sat v (by simpa using hv)).1.2.1 _ (h3 v).1 g
  have hf : ∀ v, (if v ∈ S then 1 else gv v κ) ∈ KO v n := by
    intro v; split_ifs with hv
    · exact one_mem _
    · exact hκ v hv
  obtain ⟨κ', e1, e2⟩ := hc.ex 1 (fun v => if v ∈ S then 1 else gv v κ) (Filter.Eventually.of_forall hf)
  have e3 : sh (g * κ) = sh (g * κ') := h.dep _ _ fun v hv => by rw [map_mul, map_mul, e2, if_neg hv]
  rw [e3]
  refine hl κ' g ⟨by rw [e1]; simp, fun v hv => ?_, fun v => ⟨by rw [e2]; exact hf v, fun i j => ?_⟩⟩
  · rw [e2, if_pos (by simpa using hv)]
  · have hk := ((hc.ko v _).1 (by rw [e2]; exact hf v : gv v κ' ∈ KO v n) i j).1
    rw [Units.val_one, map_one, norm_one, Matrix.sub_apply, sub_eq_add_neg]
    refine (((hb.nrm v _).2.2 _).2).trans (max_le hk ?_)
    rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp

theorem scalar_mem_integralGL_of_valued_eq_one (hc : AdelicGLComponentProperties k n) (hb : AdeleComponentProperties k) (v : Pl k) (u : (v.adicCompletion k)ˣ) (hu : Valued.v u.val = 1) :
    (blockScalarDiagonal n u : GL (Fin n) (v.adicCompletion k)) ∈ KO v n := by
  have h1 : ‖u.val‖ = 1 := by
    have := ((hb.nrm v u.val).2.1 0).1 (by simpa using hu)
    simpa using this
  have h2 : ‖(↑u⁻¹ : v.adicCompletion k)‖ = 1 := by rw [Units.val_inv_eq_inv_val, norm_inv, h1, inv_one]
  refine (hc.ko v _).2 fun i j => ?_
  show ‖Matrix.diagonal _ i j‖ ≤ 1 ∧ ‖Matrix.diagonal _ i j‖ ≤ 1
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs <;> simp [h1]

end GeneralLinearForms.Proofs₂.SphericalCompactInvariance
