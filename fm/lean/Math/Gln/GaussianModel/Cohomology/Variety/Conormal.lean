import Gln.GaussianModel.Cohomology.Variety.Cubic
import Gln.GaussianModel.Cohomology.Variety.DiagonalSelfIntersection

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct

variable {k : Type} [Field k] {X : Variety k}

def VectorField.normal (D : X.VectorField) : X.A ⊗[k] X.A →ₗ[k] X.A := TensorProduct.lift ((LinearMap.mul k X.A).compl₂ D.val.toLinearMap)

theorem VectorField.normal_mul (D : X.VectorField) (p q : X.A ⊗[k] X.A) :
    D.normal (p * q) = Algebra.TensorProduct.productMap (.id k X.A) (.id k X.A) p * D.normal q +
      D.normal p * Algebra.TensorProduct.productMap (.id k X.A) (.id k X.A) q := by
  induction p using TensorProduct.inductionOn with
  | add _ _ a b => simp only [add_mul, map_add, a, b]; ring
  | tmul =>
    induction q using TensorProduct.inductionOn with
    | add _ _ a b => simp only [mul_add, map_add, a, b]; ring
    | tmul => simp [normal]; ring

theorem VectorField.exists_conormal (D : X.VectorField) : ∃ u : X.diagConormal ⟶ X.O.twist D.deg,
    (∀ g, ∀ a ∈ X.deg g, ∀ b ∈ X.deg g, a * D.val b - b * D.val a ∈ u.hom.range) ∧
    ∀ (I : Ideal X.A) (s : X.A), (∀ g, ∃ c, ∀ b ∈ X.deg g, s * D.val b + c * b ∈ I) → ∀ v, s * u.hom v ∈ I := by
  let Δ := (Map.id X).pair (.id X)
  let n : (X.prod X).O.sub Δ.imageIdeal →ₛₗ[Δ.ring] X.A := ⟨⟨fun p => D.normal p.1, fun p q => D.normal.map_add p.1 q.1⟩,
    fun p q => (D.normal_mul p q.1).trans (add_eq_left.2 (mul_eq_zero_of_right _ (Δ.imageIdeal_eq_zero q.2)))⟩
  obtain ⟨u, e⟩ : ∃ u : X.diagConormal ⟶ X.O.twist D.deg, ∀ p : Δ.imageIdeal, u.hom (Δ.toPull _ p) = D.normal p.1 :=
    ⟨Δ.pullDesc _ (X.O.twist D.deg) n fun g p m => prod_induction (C := fun p => D.normal p ∈ X.deg (g.1 + g.2 + D.deg)) (x := p.1) m
      (fun _ a _ b => X.mul_mem a (D.mem b)) fun _ _ => ((X.deg _).comap D.normal).add_mem, fun p => one_smul X.A (D.normal p.1)⟩
  refine ⟨u, fun g a ha b hb => ?_, fun I s H v => ?_⟩
  · have m : (a ⊗ₜ b - b ⊗ₜ a : X.A ⊗[k] X.A) ∈ (X.prod X).deg (g, g) :=
      Submodule.sub_mem (.map₂ (TensorProduct.mk k X.A X.A) _ _) (Submodule.apply_mem_map₂ _ ha hb) (Submodule.apply_mem_map₂ _ hb ha)
    exact ⟨_, (e ⟨_, (Δ.mem_imageIdeal m).2 (show Algebra.TensorProduct.productMap (.id k X.A) (.id k X.A) (a ⊗ₜ b - b ⊗ₜ a) = 0 by simp [mul_comm])⟩).trans
      (D.normal.map_sub (a ⊗ₜ b) (b ⊗ₜ a))⟩
  refine (Δ.univ_toPull _).induction (fun p => ?_) (fun _ _ a b => by rw [map_add, mul_add]; exact add_mem a b)
    (fun c _ a => by rw [map_smul, mul_smul_comm]; exact I.mul_mem_left c a) v
  have (g) {q : X.A ⊗[k] X.A} (m : q ∈ (X.prod X).deg g) (z : Algebra.TensorProduct.productMap (.id k X.A) (.id k X.A) q = 0) : s * D.normal q ∈ I := by
    obtain ⟨c, H⟩ := H g.2
    simpa [z] using prod_induction (C := fun q => s * D.normal q + c * Algebra.TensorProduct.productMap (.id k X.A) (.id k X.A) q ∈ I) m
      (fun a _ b h => by convert I.mul_mem_left a (H b h) using 1; simp [normal]; ring) fun _ _ a b => by convert add_mem a b using 1; simp only [map_add]; ring
  rw [e, ← (X.prod X).O.sum_proj p.1]
  exact Submodule.sum_mem ((I.restrictScalars k).comap (s • D.normal)) fun g _ =>
    this g ((X.prod X).O.proj_mem g p.1) (Δ.imageIdeal_eq_zero ((X.prod X).O.proj_mem_of_mem (S := Δ.imageIdeal) p.2 g))

theorem BundleOfRank.injOn_of_ne [X.Projective] [X.IsSmooth] {N : X.Mod} (b : X.BundleOfRank N 1) (u : N →ₗ[X.A] X.A)
    (h : ∀ x : X.Point, ∃ v, algebraMap X.A x.Ring (u v) ≠ 0) : X.InjOn .univ u := injOn_iff.2 fun x _ w z => by
  have := b.finite
  obtain ⟨s, n, ⟨F⟩⟩ := b.rank x ▸ b.flat.exists_frame (Set.mem_univ x)
  have e (v) : F.coord 0 v • F.vec 0 = s.val • v := by simpa using F.sum_coord v
  obtain ⟨v, ne⟩ := h x
  have r : algebraMap X.A x.Ring (u (F.vec 0)) ≠ 0 := fun z => by
    simpa [z, ne, (x.isUnit_ring_iff.2 n).ne_zero] using congr(algebraMap X.A x.Ring (u $(e v)))
  obtain ⟨c, q⟩ := (IsLocalization.map_eq_zero_iff x.ideal.primeCompl x.Ring (F.coord 0 w)).1 (by simpa [z, r] using congr(algebraMap X.A x.Ring (u $(e w))))
  exact ⟨c * s.val, x.isPrime.mul_notMem c.2 n, by rw [mul_smul, ← e, smul_smul, q, zero_smul]⟩

theorem injOn_of_ne_zero [X.Projective] [X.IsSmooth] {a : X.A} (h : ∀ x : X.Point, algebraMap X.A x.Ring a ≠ 0) : X.InjOn .univ (LinearMap.lsmul X.A X.A a) :=
  BundleOfRank.injOn_of_ne (N := X.O) bundleOfRank_ring _ fun x => ⟨1, by simpa using h x⟩

theorem IsAdditive.eq_of_image [X.Projective] [X.IsSmooth] {B : Type*} [AddCommGroup B] {l : X.Mod → B} (hl : IsAdditive .univ l) {N : X.Mod}
    (b : X.BundleOfRank N 1) (s : X.Form) (ne : ∀ x : X.Point, algebraMap X.A x.Ring s.val ≠ 0) (u : N ⟶ X.O.twist s.deg)
    (ge : ∀ x : X.Point, ∃ c ∉ x.ideal, c * s.val ∈ u.hom.range) (le : ∀ (x : X.Point) v, ∃ c ∉ x.ideal, c * u.hom v ∈ Ideal.span {s.val}) : l N = l X.O := by
  have := b.finite
  have inj := b.injOn_of_ne u.hom fun x => have ⟨c, n, v, q⟩ := ge x
    ⟨v, by rw [q, map_mul]; exact mul_ne_zero (x.isUnit_ring_iff.2 n).ne_zero (ne x)⟩
  rw [← hl.image_of_injOn N.onUniv u inj, ← hl.image_of_injOn X.O.onUniv (X.O.mul s) (injOn_of_ne_zero ne)]
  refine hl.sub_congr (Mod.onUniv _) ?_ ?_ <;> rintro x _ ⟨v, rfl⟩
  · exact (le x v).imp fun c e => ⟨e.1, (Ideal.mem_span_singleton.1 e.2).imp fun _ => Eq.symm⟩
  · obtain ⟨c, n, m⟩ := ge x
    exact ⟨c, n, Set.mem_of_eq_of_mem (show c * (s.val * v) = v * (c * s.val) by ring) (u.hom.range.smul_mem v m)⟩

end RamanujanBound.Variety

namespace GaussianCohomology.Cubic
open RamanujanBound Variety MvPolynomial WeierstrassCurve.Projective

variable {k : Type} [Field k] (W : WeierstrassCurve k)

def bracket : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k) := W.toProjective.polynomialY • pderiv 0 - W.toProjective.polynomialX • pderiv 1

theorem bracket_apply (p) : bracket W p = W.toProjective.polynomialY * pderiv 0 p - W.toProjective.polynomialX * pderiv 1 p := rfl

theorem exists_vectorField : ∃ D : (cubic W).VectorField, D.deg = (coord W 2).deg ∧ ∀ p, D.val (res W p) = res W (bracket W p) := by
  have z (p) (h : res W p = 0) : res W (bracket W p) = 0 := by
    obtain ⟨q, rfl⟩ := (res_eq_zero W).1 h
    exact (res_eq_zero W).2 ⟨bracket W q, by
      rw [Derivation.leibniz, show bracket W W.toProjective.polynomial = 0 from sub_eq_zero.2 (mul_comm W.toProjective.polynomialY _), smul_zero, add_zero]; rfl⟩
  have e := Derivation.liftOfSurjective_apply (res_surjective W) z
  refine ⟨⟨(1 : ℤ), .liftOfSurjective (res_surjective W) z, ?_⟩, rfl, e⟩
  have (n : ℤ) (p : MvPolynomial (Fin 3) k) (h : p.IsWeightedHomogeneous (fun _ => 1) n) (i j) :
      (pderiv i W.toProjective.polynomial * pderiv j p).IsWeightedHomogeneous (fun _ => 1) (n + 1) := by
    have F : W.toProjective.polynomial.IsWeightedHomogeneous (fun _ => 1) (3 : ℤ) := (form W).mem
    convert (F.pderiv (i := i) (n' := 2) rfl).mul (h.pderiv (i := j) (sub_add_cancel n 1)) using 1; ring
  rintro n _ ⟨p, h, rfl⟩
  exact ⟨_, (weightedHomogeneousSubmodule k (fun _ : Fin 3 => (1 : ℤ)) _).sub_mem (this n p h 1 0) (this n p h 0 1), (e p).symm⟩

theorem euler_identity {p : MvPolynomial (Fin 3) k} {n : ℤ} (h : p.IsWeightedHomogeneous (fun _ => 1) n) :
    X 0 * pderiv 0 p + X 1 * pderiv 1 p + X 2 * pderiv 2 p = (n.toNat : MvPolynomial (Fin 3) k) * p := by
  simpa [Fin.sum_univ_three] using IsHomogeneous.sum_X_mul_pderiv (φ := p) (n := n.toNat) fun d m => by
    have := h m
    simp [Finsupp.weight_eq_sum, Fin.sum_univ_three] at this ⊢; omega

theorem euler_form : X 0 * W.toProjective.polynomialX + X 1 * W.toProjective.polynomialY + X 2 * W.toProjective.polynomialZ =
    (3 : MvPolynomial (Fin 3) k) * W.toProjective.polynomial := euler_identity (n := 3) (form W).mem

theorem y_mul_bracket {p : MvPolynomial (Fin 3) k} {n : ℤ} (h : p.IsWeightedHomogeneous (fun _ => 1) n) :
    X 1 * bracket W p + W.toProjective.polynomialX * (n.toNat : MvPolynomial (Fin 3) k) * p =
      X 2 * (W.toProjective.polynomialX * pderiv 2 p - W.toProjective.polynomialZ * pderiv 0 p) + W.toProjective.polynomial * (3 * pderiv 0 p) := by
  rw [bracket_apply]
  linear_combination pderiv 0 p * euler_form W - W.toProjective.polynomialX * euler_identity h

variable [W.IsElliptic]

theorem exists_conormal_map : ∃ u : (cubic W).diagConormal ⟶ (cubic W).O.twist (coord W 2).deg,
    (∀ x : (cubic W).Point, ∃ c ∉ x.ideal, c * res W (X 2) ∈ u.hom.range) ∧ ∀ v, res W (X 1) * u.hom v ∈ Ideal.span {res W (X 2)} := by
  obtain ⟨D, deg, e⟩ := exists_vectorField W
  obtain ⟨u, ge, le⟩ := D.exists_conormal
  have a (x : (cubic W).Point) : ∃ c ∉ x.ideal, c * res W (X 2) ∈ u.hom.range := by
    have m (i j) := ge _ _ (coord W i).mem _ (coord W j).mem
    simp only [coord_val, e, bracket_apply] at m
    obtain ⟨i, n⟩ : ∃ i, res W (pderiv i W.toProjective.polynomial) ∉ x.ideal := by
      obtain ⟨i, n⟩ := exists_pderiv W _ (((space k (Fin 3)).range_pt_cut _).le ⟨x, rfl⟩ (Ideal.mem_span_singleton_self _))
      exact ⟨i, fun m => n (((space k (Fin 3)).ideal_pt_cut _ x).ge m)⟩
    refine ⟨_, n, ?_⟩
    fin_cases i
    · convert m 1 2 using 1; simp [polynomialX, mul_comm]
    · convert m 2 0 using 1; simp [polynomialY, mul_comm]
    · convert m 0 1 using 1
      have := congrArg (res W) (euler_form W)
      simp [(res_eq_zero W).2 dvd_rfl, polynomialZ] at this ⊢
      linear_combination this
  rw [← deg]
  refine ⟨u, a, le _ _ fun n => ⟨res W (W.toProjective.polynomialX * (Int.toNat n : MvPolynomial (Fin 3) k)), fun b h => ?_⟩⟩
  obtain ⟨p, h, rfl⟩ : ∃ p : MvPolynomial (Fin 3) k, p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) n ∧ res W p = b := h
  rw [e, ← map_mul, ← map_mul, ← map_add, y_mul_bracket W h, map_add, map_mul, (res_eq_zero W).2 (dvd_mul_right ..), add_zero]
  exact Ideal.mem_span_singleton.2 (dvd_mul_right ..)

theorem injOn_z : (cubic W).InjOn .univ (LinearMap.lsmul (cubic W).A (cubic W).A (coord W 2).val) := injOn_of_ne_zero (z_ne_zero W)

theorem diagConormal_eq {B : Type*} [AddCommGroup B] {l : (cubic W).Mod → B} (hl : IsAdditive .univ l) : l (cubic W).diagConormal = l (cubic W).O := by
  obtain ⟨u, a, b⟩ := exists_conormal_map W
  refine hl.eq_of_image (pureDim W).bundle_diagConormal (coord W 2) (z_ne_zero W) u a fun x v => ?_
  by_cases m : res W (X 2) ∈ x.ideal
  · exact ⟨_, eq_origin W m ▸ (Coords.mem_pt _ (coord W 1).mem).not.2 (by simp), b v⟩
  · exact ⟨_, m, Ideal.mem_span_singleton.2 (dvd_mul_right ..)⟩

end GaussianCohomology.Cubic
