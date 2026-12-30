import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.FoxKernel.CoefficientFiltration
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.AlgebraicIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.MarkedCuspVector
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h R : ℕ} {ab : F → Fin h → ℤ_[p]}
  {D : F → Fin R → padicIntMvPowerSeries p h} (hab : ∀ i, IsHom p V fun y => ab y i)
  (hD : ∀ v ∈ V, ∀ y ∈ V, D (v * y) = D v + th p (ab v) • D y)
include hab hD

theorem foxDerivation_one_eq_zero₂ : D 1 = 0 := by
  have := hD 1 V.one_mem 1 V.one_mem
  rw [mul_one, abelianCoords_one hab, binomialMonomial_zero, one_smul] at this
  exact add_eq_left.mp this.symm

theorem foxDerivative_commutator₂ (a b : V) : ab (a * b * a⁻¹ * b⁻¹ : V) = 0 ∧
    D (a * b * a⁻¹ * b⁻¹ : V) = (1 - th p (ab b)) • D a + (th p (ab a) - 1) • D b := by
  have e : ((a * b * a⁻¹ * b⁻¹ : V) : F) * ((b : F) * a) = a * b := by simp [mul_assoc]
  generalize a * b * a⁻¹ * b⁻¹ = c at e
  have h1 := abelianCoords_mul hab c.2 (V.mul_mem b.2 a.2)
  rw [e, abelianCoords_mul hab a.2 b.2, abelianCoords_mul hab b.2 a.2, add_comm (ab b), right_eq_add] at h1
  have h2 := hD _ c.2 _ (V.mul_mem b.2 a.2)
  rw [e, h1, binomialMonomial_zero, one_smul, hD _ a.2 _ b.2, hD _ b.2 _ a.2] at h2
  refine ⟨h1, ?_⟩
  rw [sub_smul, sub_smul, one_smul, one_smul]
  linear_combination -h2

theorem foxDerivation_list_prod_of_ab_eq_zero (l : List V) (hl : ∀ v ∈ l, ab (v : F) = 0) :
    ab (l.prod : V) = 0 ∧ D (l.prod : V) = (l.map fun v : V => D v).sum := by
  induction l with
  | nil => exact ⟨abelianCoords_one hab, foxDerivation_one_eq_zero₂ hab hD⟩
  | cons v l ih =>
    obtain ⟨h1, h2⟩ := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
    have h3 := hl v List.mem_cons_self
    rw [List.prod_cons, Subgroup.coe_mul, abelianCoords_mul hab v.2 l.prod.2, hD _ v.2 _ l.prod.2, h1, h2, h3, binomialMonomial_zero,
      one_smul, List.map_cons, List.sum_cons]
    exact ⟨add_zero _, rfl⟩

theorem foxDerivation_cusp_eq_sum_of_rel {g : ℕ} {α β : Fin g → V} {y : Fin 1 → V} (hr : rel α β y = 1) :
    D (y 0) = ∑ i, ((th p (ab (β i)) - 1) • D (α i) + (1 - th p (ab (α i))) • D (β i)) := by
  obtain ⟨h1, h2⟩ := foxDerivation_list_prod_of_ab_eq_zero hab hD (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹) fun v hv => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
    exact (foxDerivative_commutator₂ hab hD _ _).1
  have h3 := congrArg (fun v : V => D v) hr
  simp only [rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at h3
  rw [Subgroup.coe_mul, hD _ (Subtype.prop _) _ (Subtype.prop _), h1, h2, binomialMonomial_zero, one_smul, Subgroup.coe_one,
    foxDerivation_one_eq_zero₂ hab hD, List.map_ofFn, List.sum_ofFn] at h3
  rw [eq_neg_of_add_eq_zero_right h3, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, (foxDerivative_commutator₂ hab hD _ _).2, neg_add, ← neg_smul, ← neg_smul, neg_sub, neg_sub]
end

theorem eq_zero_of_sum_theta_mul_theta_eq_zero {m n : ℕ} (G : L0.GaussField₂ p (m + n)) (x : Fin m → Fin n → ℂ_[p])
    (hx : ∑ j, ∑ l, G.θ (Fin.castAdd n j) * G.θ (Fin.natAdd m l) * G.io (x j l) = 0) (j : Fin m) (l : Fin n) :
    x j l = 0 := by
  classical
  let P : MvPolynomial (Fin (m + n)) ℂ_[p] :=
    ∑ j, ∑ l, MvPolynomial.X (Fin.castAdd n j) * MvPolynomial.X (Fin.natAdd m l) * MvPolynomial.C (x j l)
  have h1 : P = 0 := (injective_iff_map_eq_zero _).1 (PointsSpecialisationsForms.Lv.gaussField_theta_algebraicIndependent G) P (by
    simp only [P, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    exact hx)
  have h2 := congrArg (MvPolynomial.eval (Fin.append (Pi.single j (1 : ℂ_[p])) (Pi.single l 1))) h1
  simpa [P, Pi.single_apply] using h2

theorem sum_insert_zero_indicator_sub_mul {ι B A K : Type} [Fintype ι] [DecidableEq B] [Zero B] [CommRing A] [CommRing K] (ε : A) (δ : ι → B) (r : ι)
    (φ : A →+* K) (f : B → K) : ∑ a ∈ insert 0 (Finset.univ.image δ),
      φ (ε * ((if a = δ r then 1 else 0) - if a = 0 then 1 else 0)) * f a = φ ε * (f (δ r) - f 0) := by
  simp only [map_mul, map_sub, apply_ite φ, map_one, map_zero, mul_assoc, ← Finset.mul_sum, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  rw [if_pos (by simp), if_pos (by simp)]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.MarkedCuspVector
