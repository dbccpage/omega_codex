import Gln.GaussianModel.Cohomology.Variety.SmoothDivisors
import Gln.GaussianModel.Cohomology.Variety.Points
import Gln.GaussianModel.Cohomology.Variety.Components
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ProjectiveSpace
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ClosedSubscheme

noncomputable section
namespace GaussianCohomology
open RamanujanBound Variety MvPolynomial WeierstrassCurve.Projective

variable {k : Type} [Field k] (W : WeierstrassCurve k)

theorem _root_.RamanujanBound.Variety.Coords.degree_pt {X : Variety k} [X.Projective] (v : X.Coords k) : v.pt.degree = 1 := by
  obtain ⟨h, hh⟩ := Projective.exists_polarises (X := X)
  obtain ⟨n, good⟩ := (hh.eventually_good v.pt.sheaf 0).exists
  refine le_antisymm ?_ (Point.degree_pos v.isMax_pt)
  rw [← Point.h_sheaf v.isMax_pt, good.h_zero, ← Module.finrank_self k]
  refine LinearMap.finrank_le_finrank_of_injective (f := (Ideal.Quotient.liftₐ v.pt.ideal v.eval (v.mem_zeros.1 (X.mem_zeros.2 le_rfl))).toLinearMap ∘ₗ Submodule.subtype _)
    ((injective_iff_map_eq_zero _).2 ?_)
  rintro ⟨_, a, m, rfl⟩ z
  exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ((v.mem_pt m).2 z))

namespace Cubic

theorem mem_deg {p : MvPolynomial (Fin 3) k} {n : ℕ} (h : p.IsHomogeneous n) : p ∈ (space k (Fin 3)).deg (n : ℤ) := fun d m => by
  simp [← h m, Finsupp.weight_apply, Finsupp.sum]

def form : (space k (Fin 3)).Form := ⟨(3 : ℤ), W.toProjective.polynomial, mem_deg (n := 3) <| by
  have x := isHomogeneous_X (σ := Fin 3) k
  exact ((((x 1).pow 2).mul (x 2)).add ((((x 0).C_mul _).mul (x 1)).mul (x 2)) |>.add (((x 1).C_mul _).mul ((x 2).pow 2))).sub <|
    (((x 0).pow 3).add ((((x 0).pow 2).C_mul _).mul (x 2))).add (((x 0).C_mul _).mul ((x 2).pow 2)) |>.add (((x 2).pow 3).C_mul _)⟩

end Cubic

abbrev cubic : Variety k := (space k (Fin 3)).cut (.span {(Cubic.form W).val})

namespace Cubic

def res : MvPolynomial (Fin 3) k →ₐ[k] (cubic W).A := ((space k (Fin 3)).cutMap _).alg

theorem res_surjective : Function.Surjective (res W) := Ideal.Quotient.mk_surjective

theorem res_eq_zero {p} : res W p = 0 ↔ W.toProjective.polynomial ∣ p := Ideal.Quotient.eq_zero_iff_dvd (R := MvPolynomial (Fin 3) k) ..

@[simps] def coord (i : Fin 3) : (cubic W).Form := ⟨(1 : ℤ), res W (X i), _, mem_deg (isHomogeneous_X k i), rfl⟩

theorem irr_le {P : Ideal (MvPolynomial (Fin 3) k)} : (space k (Fin 3)).irr ≤ P ↔ ∀ i, X i ∈ P :=
  show ∏ _ : Unit, Ideal.span (X '' .univ) ≤ P ↔ _ by simp [Ideal.span_le, Set.range_subset_iff]

theorem exists_coord (x : (cubic W).Point) : ∃ i, res W (X i) ∉ x.ideal :=
  not_forall.1 ((irr_le (P := x.ideal.comap (res W))).not.1 (((space k (Fin 3)).cutMap _).irr_not_le x))

def originCoords : (cubic W).Coords k where
  eval := Ideal.Quotient.liftₐ (.span {W.toProjective.polynomial}) (aeval ![0, 1, 0])
    ((Ideal.span_singleton_le_iff_mem (RingHom.ker (aeval (R := k) (S₁ := k) ![0, 1, 0]))).2 equation_zero)
  relevant l := one_ne_zero ((aeval_X (R := k) ![0, (1 : k), 0] 1).symm.trans (irr_le.1 (Ideal.map_le_iff_le_comap.1 l) 1))

@[simp] theorem originCoords_res (p) : (originCoords W).eval (res W p) = aeval ![0, 1, 0] p := rfl

def origin : (cubic W).Point := (originCoords W).pt

theorem isMax_origin : IsMax (origin W) := Coords.isMax_pt _

theorem degree_origin : (origin W).degree = 1 := Coords.degree_pt _

theorem origin_ideal : (origin W).ideal = .span {res W (X 0), res W (X 2)} := by
  have ge : .span {res W (X 0), res W (X 2)} ≤ (origin W).ideal :=
    Ideal.span_le.2 (Set.pair_subset ((Coords.mem_pt _ (coord W 0).mem).2 (by simp)) ((Coords.mem_pt _ (coord W 2).mem).2 (by simp)))
  refine le_antisymm (le_of_forms fun s m => ?_) ge
  obtain ⟨n, p, h, e⟩ : ∃ (n : ℤ) (p : MvPolynomial (Fin 3) k), p.IsWeightedHomogeneous (fun _ => 1) n ∧ res W p = s.val := ⟨_, s.mem⟩
  obtain ⟨c, q⟩ : ∃ c : k, res W (p - C c * X 1 ^ n.toNat) ∈ Ideal.span {res W (X 0), res W (X 2)} := by
    clear e
    induction h using IsWeightedHomogeneous.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b => obtain ⟨a, p⟩ := a; obtain ⟨b, q⟩ := b; exact ⟨a + b, by convert add_mem p q using 1; simp; ring⟩
    | monomial d c w =>
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three, ← w, Finsupp.weight_eq_sum, Fin.sum_univ_three]
      obtain _ | a := d 0
      · obtain _ | b := d 2
        exacts [⟨c, by simp⟩, ⟨0, Ideal.mem_span_pair.2 ⟨0, res W (C c * X 1 ^ d 1 * X 2 ^ b), by simp; ring⟩⟩]
      exact ⟨0, Ideal.mem_span_pair.2 ⟨res W (C c * X 0 ^ a * X 1 ^ d 1 * X 2 ^ d 2), 0, by simp; ring⟩⟩
  rw [map_sub, e] at q
  obtain rfl : c = 0 := by simpa using (originCoords W).mem_zeros.1 ((cubic W).mem_zeros.2 le_rfl) _ ((Submodule.sub_mem_iff_right _ m).1 (ge q))
  simpa using q

theorem eq_origin {x : (cubic W).Point} (m : res W (X 2) ∈ x.ideal) : x = origin W := by
  refine (isMax_origin W).eq_of_ge ((origin_ideal W).trans_le (Ideal.span_le.2 (Set.pair_subset ?_ m)))
  have := congrArg (Ideal.Quotient.mk x.ideal) ((res_eq_zero W).2 dvd_rfl)
  rw [SetLike.mem_coe]
  rw [← Ideal.Quotient.eq_zero_iff_mem] at m ⊢
  simpa [polynomial, m] using this

variable [W.IsElliptic]

theorem exists_pderiv (x : (space k (Fin 3)).Point) (m : (form W).val ∈ x.ideal) : ∃ i, pderiv i W.toProjective.polynomial ∉ x.ideal := by
  by_contra! c
  obtain ⟨L, _, _, v, e⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (v : MvPolynomial (Fin 3) k →ₐ[k] L), ∀ a : MvPolynomial (Fin 3) k, a ∈ x.ideal ↔ v a = 0 :=
    ⟨_, _, _, x.coords.eval, fun a : (space k (Fin 3)).A => (Ideal.algebraMap_residueField_eq_zero (I := x.ideal) (x := a)).symm⟩
  have ev (p) : eval (v ∘ X) (p.map (algebraMap k L)) = v p := by rw [eval_map, ← aeval_def, ← aeval_unique]
  have d (i) : eval (v ∘ X) (pderiv i (W.toProjective.map (algebraMap k L)).polynomial) = 0 := by
    rw [map_polynomial, pderiv_map, ev]
    exact (e _).1 (c i)
  have eq : (W.toProjective.map (algebraMap k L)).Equation (v ∘ X) := by rw [Equation, map_polynomial, ev]; exact (e _).1 m
  by_cases z : (v ∘ X) 2 = 0
  · have a := X_eq_zero_of_Z_eq_zero eq z
    have b : (v ∘ X) 1 = 0 := by simpa [-Function.comp_apply, a, z] using (eval_polynomialZ _).symm.trans (d 2)
    exact x.relevant (irr_le.2 fun i => (e _).2 (by fin_cases i; exacts [a, b, z]))
  · obtain n | n | n := ((nonsingular_of_Z_ne_zero z).2 (WeierstrassCurve.Affine.equation_iff_nonsingular.1 ((equation_of_Z_ne_zero z).1 eq))).2 <;> exact n (d _)

theorem transversal : (form W).Transversal := fun x m =>
  have ⟨i, n⟩ := exists_pderiv W x m
  ⟨⟨(-1 : ℤ), pderiv (R := k) i, fun {g a} h => IsWeightedHomogeneous.pderiv (w := fun _ => (1 : ℤ)) (φ := a) h (neg_add_cancel_right (G := ℤ) g 1)⟩, n⟩

instance : (cubic W).IsSmooth := (transversal W).isSmooth

theorem pureDim : (cubic W).PureDim 1 := (transversal W).pureDim (pureDim_space_fin k 2)

theorem z_ne_zero (x : (cubic W).Point) : algebraMap _ x.Ring (res W (X 2)) ≠ 0 := fun z => by
  obtain ⟨y, l, m⟩ := x.exists_isMin_le
  obtain rfl := eq_origin W ((Point.mem_isMin_iff m l).2 (by simpa using (IsLocalization.map_eq_zero_iff x.ideal.primeCompl ..).1 z))
  exact one_ne_zero ((pureDim W _ m).symm.trans (Point.dim_eq_zero.2 (isMax_origin W)))

theorem _root_.RamanujanBound.Variety.IsAdditive.quot_span {X : Variety k} [X.Projective] {B : Type*} [AddCommGroup B] {l : X.Mod → B} (hl : IsAdditive .univ l) (s : X.Form)
    (i : X.InjOn .univ (LinearMap.lsmul X.A X.A s.val)) : l (X.O.quot (Ideal.span {s.val})) = l X.O - l (X.O.twist (-s.deg)) :=
  eq_sub_of_add_eq' (hl.of_exactOn (U := X.O.twist (-s.deg)) X.O.onUniv ⟨LinearMap.lsmul X.A X.A s.val, fun m => X.mul_mem s.mem m⟩ (X.O.toQuot (Ideal.span {s.val})) i
    (.of_exact fun _ => (Submodule.Quotient.mk_eq_zero _).trans (Ideal.mem_span_singleton.trans (exists_congr fun _ => eq_comm)))
    (.of_surjective (Submodule.mkQ_surjective _))).symm

theorem euler (n : ℤ) : (cubic W).O.euler n = 3 * n := by
  have e := (Jacobian.additive_euler (X := space k (Fin 3)).twist n).quot_span (form W) (transversal W).injOn
  simp only [Mod.euler_twist, zero_add] at e
  have c (m : ℤ) : 2 * (space k (Fin 3)).O.euler m = (m + 2) * (m + 1) := by
    have := Ring.descPochhammer_eq_factorial_smul_choose (m + 2) 2
    rw [space_euler k (r := 2) (by simp)]
    simp [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub] at this ⊢
    linarith
  have : 2 * (space k (Fin 3)).O.euler (n + -3 : ℤ) = _ := c _
  exact ((euler_cut ..).trans e).trans (show (space k (Fin 3)).O.euler n - (space k (Fin 3)).O.euler (n + -3 : ℤ) = _ by linarith [c n])

end Cubic
end GaussianCohomology
