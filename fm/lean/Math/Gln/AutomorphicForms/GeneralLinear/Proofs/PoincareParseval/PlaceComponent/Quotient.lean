import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParsevalPlaceComponent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

variable {k : Type} [Field k] [NumberField k] {K : Type} [NormedField K] (P : AdelicFactorPlace k K) {n : ℕ}

def ρ : Ad k →+* Ad k ⧸ Ideal.span {P.s 1} := Ideal.Quotient.mk _
def ρG : G k n →* GL (Fin n) (Ad k ⧸ Ideal.span {P.s 1}) := GeneralLinearGroup.map (ρ P)
theorem es (y : Ad k) : P.s 1 * y = P.s (P.p y) := by rw [P.sp, one_mul]
theorem ρs (x : K) : ρ P (P.s x) = 0 := by
  refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton'.2 ⟨P.s x, ?_⟩)
  rw [mul_comm, es, P.ps]
theorem adele_ext_of_component_and_quotient {x y : Ad k} (h : P.p x = P.p y) (h' : ρ P x = ρ P y) : x = y := by
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h')
  have h1 : P.p z = 0 := by
    have := congrArg P.p hz
    rwa [map_mul, P.ps, mul_one, map_sub, h, sub_self] at this
  rw [mul_comm, es, h1, map_zero] at hz
  exact sub_eq_zero.1 hz.symm
theorem πv (g : G k n) (a b) : (P.π g).val a b = P.p (g.val a b) := rfl
theorem ρv (g : G k n) (a b) : (ρG P g).val a b = ρ P (g.val a b) := rfl
theorem placeEmbedding_val_apply (x : GL (Fin n) K) (a b) : (P.j x : G k n).val a b = (1 : Matrix (Fin n) (Fin n) (Ad k)) a b + P.s ((x.val - 1) a b) := rfl
theorem ext {g h : G k n} (h1 : P.π g = P.π h) (h2 : ρG P g = ρG P h) : g = h := by
  ext a b
  refine adele_ext_of_component_and_quotient P ?_ ?_
  · rw [← πv, ← πv, h1]
  · rw [← ρv, ← ρv, h2]
theorem pj (x : GL (Fin n) K) : P.π (P.j x) = x := by
  ext a b
  rw [πv, placeEmbedding_val_apply, map_add, P.ps, Matrix.sub_apply, one_apply, one_apply]
  split_ifs <;> simp
theorem ρj (x : GL (Fin n) K) : ρG P (P.j x) = 1 := by
  ext a b
  rw [ρv, placeEmbedding_val_apply, map_add, ρs, add_zero, Units.val_one, one_apply, one_apply]
  split_ifs <;> simp
theorem πoff (h : G k n) : P.π (P.off h) = 1 := by simp [AdelicFactorPlace.off, pj]
theorem ρoff (h : G k n) : ρG P (P.off h) = ρG P h := by simp [AdelicFactorPlace.off, ρj]
theorem cont_j : Continuous (P.j (n := n)) := by
  unfold AdelicFactorPlace.j emb
  refine Continuous.units_map _ ?_
  show Continuous fun g : Matrix (Fin n) (Fin n) K => (1 + (g - 1).map P.s : Matrix (Fin n) (Fin n) (Ad k))
  exact continuous_const.add ((continuous_id.sub continuous_const).matrix_map P.cs)
theorem cont_π : Continuous (P.π (n := n)) := by
  unfold AdelicFactorPlace.π GeneralLinearGroup.map
  refine Continuous.units_map _ ?_
  exact continuous_id.matrix_map P.cp
theorem sup_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (g : GL (Fin n) R) : sup 0 (GeneralLinearGroup.map f g) = f (sup 0 g) := by
  simp only [SymmetricFunctions.sup, map_sum, apply_ite f, map_zero]; rfl
theorem sup_one {R : Type} [CommRing R] : sup 0 (1 : GL (Fin n) R) = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · rw [Units.val_one, one_apply_ne]; rintro rfl; omega
  · rfl
theorem uni_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {g : GL (Fin n) R} (h : Uni g) : Uni (GeneralLinearGroup.map f g) := by
  intro a b hab
  show f (g.val a b) = _
  rw [h a b hab]; split_ifs <;> simp
theorem uni_one {R : Type} [CommRing R] : Uni (1 : GL (Fin n) R) := fun a b _ => by rw [Units.val_one, one_apply]
theorem uni_of {g : G k n} (h1 : Uni (P.π g)) (h2 : Uni (ρG P g)) : Uni g := by
  intro a b hab
  refine adele_ext_of_component_and_quotient P ?_ ?_
  · rw [← πv, h1 a b hab]; split_ifs <;> simp
  · rw [← ρv, h2 a b hab]; split_ifs <;> simp
theorem det_scalar_rank_one₂ {R : Type} [CommRing R] (t : Rˣ) : GeneralLinearGroup.det (blockScalarDiagonal 1 t : GL (Fin 1) R) = t := by
  ext; simp [blockScalarDiagonal]
theorem pι (t : Kˣ) : Units.map P.p.toMonoidHom (P.ι t) = t := by
  have := GeneralLinearGroup.map_det P.p (P.j (blockScalarDiagonal 1 t : GL (Fin 1) K))
  rw [show GeneralLinearGroup.map P.p (P.j (blockScalarDiagonal 1 t : GL (Fin 1) K)) = _ from pj P _, det_scalar_rank_one₂] at this
  exact this.symm
theorem ρι (t : Kˣ) : Units.map (ρ P).toMonoidHom (P.ι t) = 1 := by
  have := GeneralLinearGroup.map_det (ρ P) (P.j (blockScalarDiagonal 1 t : GL (Fin 1) K))
  rw [show GeneralLinearGroup.map (ρ P) (P.j (blockScalarDiagonal 1 t : GL (Fin 1) K)) = _ from ρj P _, MonoidHom.map_one] at this
  exact this.symm
theorem idele_ext_of_component_and_quotient {x y : (Ad k)ˣ} (h : Units.map P.p.toMonoidHom x = Units.map P.p.toMonoidHom y) (h' : Units.map (ρ P).toMonoidHom x = Units.map (ρ P).toMonoidHom y) : x = y :=
  Units.ext (adele_ext_of_component_and_quotient P (congrArg Units.val h) (congrArg Units.val h'))
theorem diagonalGL_const_one₂ {R : Type} [CommRing R] : (dg fun _ : Fin n => (1 : Rˣ)) = 1 := by
  ext a b; simp [dg]

end GeneralLinearForms.Proofs₂.PoincareParsevalPlaceComponent
