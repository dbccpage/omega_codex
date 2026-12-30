import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.GroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.ArithmeticFormsBasic

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem continuous_zc_genusZero : Continuous (GaussFieldAbelConverse.zc p) :=
  (AddMonoidHomClass.isometry_of_norm (GaussFieldAbelConverse.zc p) AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂).continuous

theorem zc_injective_genusZero : Function.Injective (GaussFieldAbelConverse.zc p) :=
  (AddMonoidHomClass.isometry_of_norm (GaussFieldAbelConverse.zc p) AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂).injective

theorem additive_map_list_ofFn_prod {G A : Type} [Group G] [AddCommMonoid A] (f : G → A) (hf : ∀ a b, f (a * b) = f a + f b)
    (h1 : f 1 = 0) {n : ℕ} (g : Fin n → G) : f (List.ofFn g).prod = ∑ i, f (g i) := by
  induction n with
  | zero => simp [h1]
  | succ n ih => rw [List.ofFn_succ, List.prod_cons, hf, ih, Fin.sum_univ_succ]

theorem map_one_eq_zero_of_map_mul_eq_add {G A : Type} [Group G] [AddCommGroup A] (f : G → A) (hf : ∀ a b, f (a * b) = f a + f b) :
    f 1 = 0 := by
  have h := hf 1 1
  rw [mul_one] at h
  exact (add_eq_left.mp h.symm)

theorem additive_map_conj {G A : Type} [Group G] [AddCommGroup A] (f : G → A) (hf : ∀ a b, f (a * b) = f a + f b)
    (t a : G) : f (t * a * t⁻¹) = f a := by
  have h := hf t t⁻¹
  rw [mul_inv_cancel, map_one_eq_zero_of_map_mul_eq_add f hf] at h
  rw [hf, hf]
  calc f t + f a + f t⁻¹ = (f t + f t⁻¹) + f a := by abel
    _ = f a := by rw [← h, zero_add]

variable {G : Type} [Group G] [TopologicalSpace G]

theorem continuous_hom_comp_ofAdd_eq_zc_mul {φ : G → ℂ_[p]} (hc : Continuous φ) (hf : ∀ a b, φ (a * b) = φ a + φ b)
    (E : Multiplicative ℤ_[p] →* G) (hE : Continuous E) (a : ℤ_[p]) :
    φ (E (Multiplicative.ofAdd a)) = GaussFieldAbelConverse.zc p a * φ (E (Multiplicative.ofAdd 1)) := by
  have h1 := map_one_eq_zero_of_map_mul_eq_add φ hf
  have c1 : Continuous fun a : ℤ_[p] => φ (E (Multiplicative.ofAdd a)) := hc.comp (hE.comp continuous_ofAdd)
  have c2 : Continuous fun a : ℤ_[p] => GaussFieldAbelConverse.zc p a * φ (E (Multiplicative.ofAdd 1)) :=
    continuous_zc_genusZero.mul continuous_const
  refine PadicInt.denseRange_natCast.induction_on a (isClosed_eq c1 c2) fun k => ?_
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    push_cast
    rw [ofAdd_add, map_mul, hf, ih, (GaussFieldAbelConverse.zc p).map_add, (GaussFieldAbelConverse.zc p).map_one]
    ring

theorem continuous_hom_comp_ofAdd_eq_mul {l : G → ℤ_[p]} (hc : Continuous l) (hf : ∀ a b, l (a * b) = l a + l b)
    (E : Multiplicative ℤ_[p] →* G) (hE : Continuous E) (a : ℤ_[p]) :
    l (E (Multiplicative.ofAdd a)) = a * l (E (Multiplicative.ofAdd 1)) := by
  have h1 := map_one_eq_zero_of_map_mul_eq_add l hf
  have c1 : Continuous fun a : ℤ_[p] => l (E (Multiplicative.ofAdd a)) := hc.comp (hE.comp continuous_ofAdd)
  have c2 : Continuous fun a : ℤ_[p] => a * l (E (Multiplicative.ofAdd 1)) :=
    continuous_id.mul continuous_const
  refine PadicInt.denseRange_natCast.induction_on a (isClosed_eq c1 c2) fun k => ?_
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    push_cast
    rw [ofAdd_add, map_mul, hf, ih]
    ring

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas
