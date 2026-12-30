import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.JointEigenvector
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.Eigenfunctionals.RightAction
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.IwasawaEntryBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaIwahoriVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.EigenfunctionalExtension GeneralLinearForms.Proofs₂.TorusLaurentExpansion

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem iwahori_mul_mem (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {x y : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ IwahoriSet₃ v n) (hy : y ∈ IwahoriSet₃ v n) : x * y ∈ IwahoriSet₃ v n := by
  refine ⟨mul_mem hx.1 hy.1, fun a b hab => ?_⟩
  rw [Units.val_mul, Matrix.mul_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun c _ => (lt_one_iff Bs _).1 ?_
  have x1 := ((C.ko v x).1 hx.1 a c).1
  have y1 := ((C.ko v y).1 hy.1 c b).1
  rw [norm_mul]
  rcases lt_or_ge c a with h | h
  · have := (lt_one_iff Bs _).2 (hx.2 a c h)
    nlinarith [norm_nonneg (x.val a c), norm_nonneg (y.val c b)]
  · have := (lt_one_iff Bs _).2 (hy.2 c b (hab.trans_le h))
    nlinarith [norm_nonneg (x.val a c), norm_nonneg (y.val c b)]

theorem lowerUnipotent_inv_mem_iwahori (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hm : MatApi (v.adicCompletion k) n) {l : GL (Fin n) (v.adicCompletion k)} {t : v.adicCompletion k} (ht : ‖t‖ < 1)
    (h1 : l ∈ KO v n) (h2 : Uni (transposeInverse₃ l)) (h3 : ∀ a b : Fin n, b < a → ‖l.val a b‖ ≤ ‖t‖) : l⁻¹ ∈ IwahoriSet₃ v n := by
  refine ⟨inv_mem h1, fun a b hab => (lt_one_iff Bs _).1 (lt_of_le_of_lt ?_ ht)⟩
  have e : (l * l⁻¹).val a b = 0 := by rw [mul_inv_cancel, Units.val_one, Matrix.one_apply_ne hab.ne']
  rw [Units.val_mul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), low_val hm h2 a a le_rfl, if_pos rfl, one_mul] at e
  rw [eq_neg_of_add_eq_zero_left e, norm_neg]
  refine norm_sum_le_adicCompletion₂ Bs v _ _ (norm_nonneg _) fun c hc => ?_
  have y1 := ((C.ko v _).1 (inv_mem h1) c b).1
  rw [norm_mul]
  rcases lt_or_ge c a with h | h
  · exact (mul_le_mul (h3 a c h) y1 (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  · rw [low_val hm h2 a c h, if_neg (Finset.ne_of_mem_erase hc).symm]; simp

theorem mem_iwahori_of_unipotent {y : GL (Fin n) (v.adicCompletion k)} (h1 : y ∈ KO v n) (h2 : Uni y) : y ∈ IwahoriSet₃ v n :=
  ⟨h1, fun a b hab => by rw [h2 a b hab.le, if_neg hab.ne']; simp⟩

theorem exists_lower_entries_norm_le_of_mem_iwahori {x : GL (Fin n) (v.adicCompletion k)} (Bs : AdeleComponentProperties k) (hx : x ∈ IwahoriSet₃ v n) : ∃ t : v.adicCompletion k, ‖t‖ < 1 ∧ ∀ a b : Fin n, b < a → ‖x.val a b‖ ≤ ‖t‖ := by
  rcases (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).eq_empty_or_nonempty with e | e
  · exact ⟨0, by simp, fun a b hab => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (a, b), hab⟩) (by rw [e]; simp)⟩
  · obtain ⟨p, p1, p2⟩ := Finset.exists_max_image _ (fun p : Fin n × Fin n => ‖x.val p.1 p.2‖) e
    exact ⟨x.val p.1 p.2, (lt_one_iff Bs _).2 (hx.2 _ _ (Finset.mem_filter.1 p1).2), fun a b hab => p2 (a, b) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩)⟩

theorem iwahori_factorisation (hg1 : IwahoriForms.St_g1) (Bs : AdeleComponentProperties k) {x : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ IwahoriSet₃ v n) :
    ∃ (t : v.adicCompletion k) (y : GL (Fin n) (v.adicCompletion k)) (d : Fin n → (v.adicCompletion k)ˣ) (l : GL (Fin n) (v.adicCompletion k)), ‖t‖ < 1 ∧ y ∈ KO v n ∧ Uni y ∧
      (∀ i, ‖(d i : v.adicCompletion k)‖ = 1) ∧ l ∈ KO v n ∧ Uni (transposeInverse₃ l) ∧ (∀ a b : Fin n, b < a → ‖l.val a b‖ ≤ ‖t‖) ∧ x = y * dg d * l := by
  obtain ⟨t, t1, t2⟩ := exists_lower_entries_norm_le_of_mem_iwahori Bs hx
  obtain ⟨y, d, l, h⟩ := hg1 k v n t x t1 hx.1 t2
  exact ⟨t, y, d, l, t1, h⟩

theorem iwahori_inv_mem (hg1 : IwahoriForms.St_g1) (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hm : MatApi (v.adicCompletion k) n) {x : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ IwahoriSet₃ v n) : x⁻¹ ∈ IwahoriSet₃ v n := by
  obtain ⟨t, y, d, l, t1, y1, y2, d1, l1, l2, l3, rfl⟩ := iwahori_factorisation hg1 Bs hx
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev]
  refine iwahori_mul_mem Bs C (lowerUnipotent_inv_mem_iwahori Bs C hm t1 l1 l2 l3) (iwahori_mul_mem Bs C ?_ (mem_iwahori_of_unipotent (inv_mem y1) (uni_inv hm y2)))
  rw [← diagonalHom_apply₂, ← map_inv, diagonalHom_apply₂]
  exact diagonal_mem_iwahoriSet_of_norm_eq_one C _ fun i => by rw [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, d1, inv_one]

theorem mul_mem_iwahori_iff_left (hg1 : IwahoriForms.St_g1) (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hm : MatApi (v.adicCompletion k) n) {p x : GL (Fin n) (v.adicCompletion k)} (hp : p ∈ IwahoriSet₃ v n) :
    p * x ∈ IwahoriSet₃ v n ↔ x ∈ IwahoriSet₃ v n :=
  ⟨fun h => by simpa using iwahori_mul_mem Bs C (iwahori_inv_mem hg1 Bs C hm hp) h, iwahori_mul_mem Bs C hp⟩

theorem mul_mem_iwahori_iff_right (hg1 : IwahoriForms.St_g1) (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hm : MatApi (v.adicCompletion k) n) {p x : GL (Fin n) (v.adicCompletion k)} (hp : p ∈ IwahoriSet₃ v n) :
    x * p ∈ IwahoriSet₃ v n ↔ x ∈ IwahoriSet₃ v n :=
  ⟨fun h => by simpa using iwahori_mul_mem Bs C h (iwahori_inv_mem hg1 Bs C hm hp), fun h => iwahori_mul_mem Bs C h hp⟩

theorem mem_iwahori_of_mem_congruence (Bs : AdeleComponentProperties k) {t : v.adicCompletion k} (ht : ‖t‖ < 1) {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v n t) : κ ∈ IwahoriSet₃ v n :=
  ⟨hκ.1, fun a b hab => (lt_one_iff Bs _).1 (by
    have := hκ.2 a b
    rw [Matrix.sub_apply, Matrix.one_apply_ne hab.ne', sub_zero] at this
    exact this.trans_lt ht)⟩

end GeneralLinearForms.Proofs₂.GammaIwahoriVectors
