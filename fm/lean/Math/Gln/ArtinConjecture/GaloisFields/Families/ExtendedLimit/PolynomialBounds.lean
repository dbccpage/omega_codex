import Gln.ArtinConjecture.GaloisFields.Families.ExtendedLimit.HeckeValueLimits
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial Topology
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.UnramifiedIwasawaPoints
open ArtinGalois.Fam ArtinGalois.Fam.UnramifiedIwasawaPoints

theorem norm_le_one_of_root {p : ℕ} [Fact p.Prime] (d : ℕ) (c : ℕ → ℂ_[p]) (z : ℂ_[p])
    (hc : ∀ i < d, ‖c i‖ ≤ 1) (h : z ^ d + ∑ i ∈ Finset.range d, c i * z ^ i = 0) : ‖z‖ ≤ 1 := by
  by_contra hz
  rw [not_le] at hz
  cases d with
  | zero => simp at h
  | succ d =>
    have hs : ‖∑ i ∈ Finset.range (d + 1), c i * z ^ i‖ ≤ ‖z‖ ^ d := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [norm_mul, norm_pow]
      calc ‖c i‖ * ‖z‖ ^ i ≤ 1 * ‖z‖ ^ d := by
            refine mul_le_mul (hc i hi') (pow_le_pow_right₀ hz.le (by omega)) (by positivity) zero_le_one
        _ = ‖z‖ ^ d := one_mul _
    have he : z ^ (d + 1) = -∑ i ∈ Finset.range (d + 1), c i * z ^ i := eq_neg_of_add_eq_zero_left h
    have : ‖z‖ ^ (d + 1) ≤ ‖z‖ ^ d := by rw [← norm_pow, he, norm_neg]; exact hs
    have h2 : ‖z‖ ^ d < ‖z‖ ^ (d + 1) := pow_lt_pow_right₀ hz (Nat.lt_succ_self d)
    linarith

theorem iwLim_mul_const {O G : Type} [CommRing O] [CommGroup G] [TopologicalSpace G] {p : ℕ}
    {x : ℕ → ArtinSoluble.Iwasawa O G} {y : ArtinSoluble.Iwasawa O G} (h : IsIwasawaUltralimit p x y) (a : ArtinSoluble.Iwasawa O G) :
    IsIwasawaUltralimit p (fun n => x n * a) (y * a) := by
  intro U k
  filter_upwards [h U k] with n hn
  rw [← sub_mul, map_mul]
  exact Ideal.mul_mem_right _ _ hn

variable [CanP]

theorem limit_eval (hIw : PIw) (hO : CoefficientRingProperties) (hS : WeightRingProperties) {B : Base} {D : Datum B} {c' : Coef B}
    {x : WeightIwasawaAlgebra D c' →+* Ql B.p} (hx : IsFiniteOrderCharacterPoint x) (N : ℕ) {pn : ℕ → (WeightIwasawaAlgebra D c')[X]} {p : (WeightIwasawaAlgebra D c')[X]}
    (hpn : ∀ᶠ n in NatHyperfilter₂, (pn n).natDegree < N) (hp : p.natDegree < N)
    (hc : ∀ i, IsIwasawaUltralimit B.p (fun n => (pn n).coeff i) (p.coeff i)) {a : ℕ → Ql B.p} {a0 : Ql B.p}
    (ha : ArtinSoluble.Ultra.HasLim (fun n => algebraMap (Ql B.p) ℂ_[B.p] (a n)) (cstQ B.p a0)) :
    ArtinSoluble.Ultra.HasLim (fun n => algebraMap (Ql B.p) ℂ_[B.p] ((pn n).eval₂ x (a n))) (cstQ B.p (p.eval₂ x a0)) := by
  have key := hasLim_sum_pow N (c := fun n i => algebraMap (Ql B.p) ℂ_[B.p] (x ((pn n).coeff i)))
    (cl := fun i => cstQ B.p (x (p.coeff i))) (fun i _ => (hIw hO hS B D c').2.2.2.2.1 _ _ (hc i) x hx) ha
  rw [eval₂_eq_sum_range' x hp, map_sum]
  simp only [map_mul, map_pow]
  refine key.congr (hpn.mono fun n hn => ?_)
  rw [eval₂_eq_sum_range' x hn, map_sum]
  simp only [map_mul, map_pow]

end ArtinGaloisProofs.UnramifiedIwasawaPoints
