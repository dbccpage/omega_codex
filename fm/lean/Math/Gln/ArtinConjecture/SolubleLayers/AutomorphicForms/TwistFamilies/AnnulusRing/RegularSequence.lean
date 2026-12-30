import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.AnnulusCohomology.NullClasses
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies.AnnulusRing
open PadicHodge (Ainf Fl)
open ArtinGalois.AinfAnnulus (Q Pre)
open scoped TensorProduct Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {A B : Type} [CommRing A] [CommRing B]

def Seq (a b : A) : Prop := (∀ x, a * x = 0 → x = 0) ∧ ∀ x, a ∣ b * x → a ∣ x

theorem Seq.swap {a b x : A} (h : Seq a b) : b ∣ a * x → b ∣ x := fun ⟨y, e⟩ => by
  obtain ⟨z, rfl⟩ := h.2 y ⟨x, e.symm⟩
  exact ⟨z, sub_eq_zero.1 (h.1 _ (by linear_combination e))⟩

theorem seq_quot [IsDomain A] [IsDomain B] (f : A →+* B) (s : Function.Surjective f) {a b F : A} (k : ∀ x, a ∣ x ↔ f x = 0) (a0 : a ≠ 0) (F0 : f F ≠ 0)
    (h : ∀ x, f F ∣ f b * x → f F ∣ x) : Seq (Ideal.Quotient.mk (.span {F}) a) (Ideal.Quotient.mk _ b) := by
  simp only [Seq, dvd_def, Ideal.Quotient.mk_surjective.forall, Ideal.Quotient.mk_surjective.exists, ← map_mul, Ideal.Quotient.eq_zero_iff_dvd,
    Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨fun x => Seq.swap ⟨by simp [a0], by simp [k, F0]⟩, fun x ⟨y, z, e⟩ => ?_⟩
  obtain ⟨w, e⟩ := s.exists.1 (h (f x) ⟨f z, by simpa [(k a).1 dvd_rfl] using congrArg f e⟩)
  obtain ⟨c, e⟩ := (k (x - F * w)).2 (by simp [e])
  exact ⟨c, w, by linear_combination e⟩

open MvPolynomial in
theorem seq_ann [IsDomain A] [IsDomain B] (f : A →+* B) (s : Function.Surjective f) (k : ∀ x, f x = 0 ↔ (p : A) ∣ x) (p0 : (p : A) ≠ 0) (u : A) (u0 : f u ≠ 0)
    (I : Ideal (MvPolynomial (Fin 2) A)) (e : I = .span {.X 0 * .X 1 - .C (u ^ (p - 1))}) : Seq (p : _ ⧸ I) (algebraMap A _ u * Ideal.Quotient.mk I (.X 0)) := by
  rw [← map_natCast (algebraMap A (MvPolynomial (Fin 2) A ⧸ I)) p, ← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap, ← map_mul, algebraMap_eq]
  subst e
  have nd : ¬ MvPolynomial.X 0 ∣ (.X 0 * .X 1 - .C u ^ (p - 1) : MvPolynomial (Fin 2) A).map f := fun h => by simpa [u0] using map_dvd constantCoeff h
  refine seq_quot (MvPolynomial.map f) (map_surjective _ s) (C_dvd_iff_map_hom_eq_zero _ _ k) (C_ne_zero.2 p0) ?_ ?_ <;>
    simp only [map_sub, map_mul, map_pow, map_X, map_C, mul_assoc] at nd ⊢
  · exact fun e => nd (e ▸ dvd_zero _)
  refine fun x h => Seq.swap ⟨by simp, fun x h => (X_prime.dvd_or_dvd h).resolve_left nd⟩ (Seq.swap ⟨by simp [u0], fun x h => ?_⟩ h)
  rw [sub_mul, dvd_sub_left ((dvd_pow_self _ (Nat.sub_ne_zero_of_lt hp.out.one_lt)).mul_right _), C_dvd_iff_dvd_coeff] at h
  exact (C_dvd_iff_dvd_coeff _ _).2 fun i => by simpa only [mul_assoc, coeff_X_mul] using h (.single 0 1 + (.single 1 1 + i))

theorem seq_Q : Seq (p : Q p) (ArtinGalois.AinfAnnulus.X p) :=
  seq_ann (A := Ainf p) (B := Fl p) WittVector.constantCoeff (WittVector.constantCoeff_surjective p)
    (fun a => (WittVector.mem_span_p_iff_coeff_zero_eq_zero a).symm.trans Ideal.mem_span_singleton) (WittVector.p_nonzero p (Fl p)) (ArtinGalois.AinfAnnulus.u p)
    (fun e : PadicHodge.pb p = 0 => by simpa [e, PadicHodge.untilt_zero, eq_comm, hp.out.ne_zero] using congrArg Subtype.val (PadicHodge.fl1 (p := p)).pb) (ArtinGalois.AinfAnnulus.rel p) rfl

theorem Seq.flat [Algebra ℤ_[p] A] [Algebra ℤ_[p] B] [Module.Flat ℤ_[p] A] {a b : B} (h : Seq a b) : Seq (1 ⊗ₜ a : A ⊗[ℤ_[p]] B) (1 ⊗ₜ b) := by
  have e (a : B) (x) : (LinearMap.mulLeft ℤ_[p] a).lTensor A x = 1 ⊗ₜ a * x := by induction x <;> simp [*, mul_add]
  have ex (b : B) (h : ∀ x, a ∣ b * x → a ∣ x) (x) : (Ideal.Quotient.mkₐ ℤ_[p] (.span {a})).toLinearMap.lTensor A (1 ⊗ₜ b * x) = 0 ↔ 1 ⊗ₜ a ∣ x := by
    simpa only [LinearMap.lTensor_comp_apply, e, Set.mem_range, dvd_def, eq_comm (a := x)] using Module.Flat.lTensor_exact A (f := .mulLeft ℤ_[p] a)
      (g := (Ideal.Quotient.mkₐ ℤ_[p] (.span {a})).toLinearMap ∘ₗ .mulLeft _ b)
      (fun x => (Ideal.Quotient.eq_zero_iff_dvd a (b * x)).trans (.trans ⟨h x, (·.mul_left _)⟩ (exists_congr fun _ => eq_comm))) x
  exact ⟨fun x z => Module.Flat.lTensor_preserves_injective_linearMap (.mulLeft ℤ_[p] a) ((injective_iff_map_eq_zero _).2 h.1) (by rwa [map_zero, e]),
    fun x z => (ex b h.2 x).1 (by simpa only [← Algebra.TensorProduct.one_def, one_mul] using (ex 1 (by simp) _).2 z)⟩

open Algebra.TensorProduct (includeRight includeLeft productMap) in
theorem reg_tensor [Algebra ℤ_[p][X] A] [Algebra ℤ_[p][X] B] [IsDomain A] (inj : Function.Injective ((algebraMap ℤ_[p][X] A).comp Polynomial.C))
    (d : algebraMap ℤ_[p][X] A .X ∣ p) (h : Seq (p : B) (algebraMap ℤ_[p][X] B .X)) (x : A ⊗[ℤ_[p][X]] B) (z : algebraMap ℤ_[p][X] A .X ⊗ₜ 1 * x = 0) : x = 0 := by
  let _ := ((algebraMap ℤ_[p][X] A).comp Polynomial.C).toAlgebra
  let _ := ((algebraMap ℤ_[p][X] B).comp Polynomial.C).toAlgebra
  have : IsScalarTower ℤ_[p] ℤ_[p][X] A := .of_algebraMap_eq' rfl
  have : IsScalarTower ℤ_[p] ℤ_[p][X] B := .of_algebraMap_eq' rfl
  have := (faithfulSMul_iff_algebraMap_injective ℤ_[p] A).2 inj
  replace h := h.flat (p := p) (A := A)
  let a : A ⊗[ℤ_[p]] B := algebraMap ℤ_[p][X] A .X ⊗ₜ 1
  set b : A ⊗[ℤ_[p]] B := 1 ⊗ₜ algebraMap ℤ_[p][X] B .X
  obtain ⟨w, e⟩ : a ∣ p := map_dvd Algebra.TensorProduct.includeLeftRingHom d
  rw [← Algebra.TensorProduct.natCast_def', e] at h
  have s : Seq a (b - a) := ⟨fun x e => h.1 x (by linear_combination w * e), fun x ⟨y, e⟩ =>
    Exists.imp (fun c e => sub_eq_zero.1 (h.1 _ (by linear_combination a * e))) (h.2 (w * x) ⟨x + y, by linear_combination w * e⟩)⟩
  let f : A ⊗[ℤ_[p]] B →ₐ[ℤ_[p]] A ⊗[ℤ_[p][X]] B := productMap includeLeft (includeRight.restrictScalars _)
  have ft (x y) : f (x ⊗ₜ y) = x ⊗ₜ y := by simp [f]
  let q := Ideal.Quotient.mkₐ ℤ_[p][X] (.span {b - a})
  let g := productMap (q.comp includeLeft) (B := B) ⟨q.toRingHom.comp includeRight.toRingHom, RingHom.congr_fun
    (show (q.toRingHom.comp includeRight.toRingHom).comp (algebraMap ℤ_[p][X] B) = algebraMap _ _ from
      Polynomial.ringHom_ext (fun c => congrArg q (includeRight.commutes c)) (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self (b - a))))⟩
  have gf (x) : g (f x) = q x := x.inductionOn (fun x y => by rw [ft]; exact (map_mul q (x ⊗ₜ 1) (1 ⊗ₜ y)).symm.trans (congrArg q (by simp)))
    fun _ _ a b => by simp only [map_add, a, b]
  obtain ⟨x, rfl⟩ : ∃ y, f y = x := x.inductionOn (fun x y => ⟨_, ft x y⟩) fun _ _ => f.range.add_mem
  obtain ⟨y, rfl⟩ := s.swap ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 ((gf (a * x)).symm.trans (by rw [map_mul f, ft, z, map_zero])))
  rw [map_mul, map_sub, ft, ft, Algebra.TensorProduct.tmul_one_eq_one_tmul, sub_self, zero_mul]

theorem reg_complete {a : A} (h : ∀ x, a * x = 0 → x = 0) (x : AdicCompletion (.span {a}) A) (z : algebraMap A _ a * x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  ext n
  have := congrArg (AdicCompletion.evalₐ _ (n + 1)) z
  rw [map_mul, AlgHom.commutes, AdicCompletion.evalₐ_mk, map_zero, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  refine .trans (x.2 n.le_succ) ((Submodule.Quotient.mk_eq_zero _).2 ?_)
  simp only [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact Exists.imp (fun c e => sub_eq_zero.1 (h _ (by linear_combination e))) this

end ArtinSoluble.X.CohomologyInFamilies.AnnulusRing
