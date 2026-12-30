import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Characters.Homogeneous
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.RankInduction.DeepChamber
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Chamber.VandermondeAlternant
set_option autoImplicit false
open Filter Topology MonoidAlgebra
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.BasedRingCharacters
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing Br
open Polynomial
variable {n : ℕ} {B : Br} (L : B.Lat n)
theorem gq {c : WeightLaurentPolynomials n} (h : ∀ w : CoordinatePermutations n, (gl n).act w c = c) : ∃ q r, L.Ψ q ≠ 0 ∧ L.Ψ r = c * L.Ψ q := by
  obtain ⟨a, x, y⟩ := (L.val.and (deep0.congr L.val c)).exists
  refine ⟨_, shA (fun a => B.b (L.io a)) a c, L.gn.ne (L.io a), mul_left_cancel₀ gl_alt.2.1 ?_⟩
  rw [map_shiftAction, y, shiftAction_addHom_monomial, x, mul_left_comm, L.hj, L.hj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [← mul_assoc, map_mul, h, mul_smul_comm, mul_comm]
theorem act_monomial_eq (w : CoordinatePermutations n) (η) : (gl n).act w (tm η) = tm (η ∘ w.symm) := act_monomial₂ (y := gl n) w η
def DeterminingPolynomial (n : ℕ) : (WeightLaurentPolynomials n)[X] := ∏ j, (X - C (tv j))
abbrev DeterminingCoefficients (n : ℕ) : Finset (WeightLaurentPolynomials n) := insert (tm (-1)) (DeterminingPolynomial n).coeffs
theorem act_eq_of_mem_coefficients {c} (m : c ∈ DeterminingCoefficients n) (w : CoordinatePermutations n) : (gl n).act w c = c := by
  obtain rfl | m := Finset.mem_insert.1 m
  · exact act_monomial_eq ..
  obtain ⟨k, -, rfl⟩ := mem_coeffs_iff.1 m
  rw [← Polynomial.coeff_map, DeterminingPolynomial, Polynomial.map_prod]
  refine congrArg (Polynomial.coeff · k) (Fintype.prod_equiv w _ _ fun j => ?_)
  rw [Polynomial.map_sub, map_X, map_C]
  exact congrArg (X - C ·) ((act_monomial_eq w _).trans (congrArg tm (funext fun i => by simp [Pi.single_apply, Equiv.symm_apply_eq])))
theorem intg (R : Subring (WeightLaurentPolynomials n)) (h : ∀ c ∈ DeterminingCoefficients n, c ∈ R) : Algebra.IsIntegral R (WeightLaurentPolynomials n) := by
  have a : ∀ i, IsIntegral R (tm (e1 i)) := fun i => ⟨(DeterminingPolynomial n).toSubring R fun c m => h c (Finset.mem_insert_of_mem m), (monic_toSubring ..).2 (monic_prod_X_sub_C ..), by
    erw [eval₂_eq_eval_map, map_toSubring, DeterminingPolynomial, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [tv, e1])⟩
  have b : ∀ s : Finset (Fin n), IsIntegral R (tm (∑ j ∈ s, e1 j)) := fun s => Finset.sum_induction _ (fun η => IsIntegral R (tm η)) (fun _ _ p q => monomial_add_weight _ _ ▸ p.mul q) isIntegral_one fun i _ => a i
  refine ⟨laurent_induction (xn_ind isIntegral_one fun η i p => ⟨monomial_add_weight _ _ ▸ p.mul (a i), ?_⟩) (fun _ _ => .add) fun k _ p => p.zsmul k⟩
  rw [show η - e1 i = η + -1 + ∑ j ∈ Finset.univ.erase i, e1 j by rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), show ∑ j, e1 j = (1 : WeightLattice n) from Finset.univ_sum_single _]; abel, monomial_add_weight, monomial_add_weight]
  exact (p.mul (isIntegral_algebraMap (x := (⟨_, h _ (Finset.mem_insert_self ..)⟩ : R)))).mul (b _)
theorem box {ι : Type} (H : ι → WeightLattice n → ℂ) (e : ι → WeightLaurentPolynomials n →+* ℂ) (h : ∀ c ∈ DeterminingCoefficients n, ∀ᶠ a in deep n, ∀ p, shA (H p) a c = e p c * H p a) :
    ∃ (S : Finset (WeightLaurentPolynomials n)) (z : WeightLattice n), ∀ p, ((∀ s ∈ S, shA (H p) z s = 0) → ∀ᶠ a in deep n, H p a = 0) ∧ ((∀ᶠ a in deep n, H p a = 0) → H p z = 0) := by
  let R : Subring (WeightLaurentPolynomials n) :=
    { carrier := {c | ∀ s, ∀ᶠ a in deep n, ∀ p, shA (H p) a (c * s) = e p c * shA (H p) a s}
      mul_mem' := fun x y s => ((x _).and (y s)).mono fun a u p => by rw [mul_assoc, u.1, u.2, map_mul, mul_assoc]
      one_mem' := fun s => by simp
      add_mem' := fun x y s => ((x s).and (y s)).mono fun a u p => by rw [add_mul, map_add, u.1, u.2, map_add, add_mul]
      zero_mem' := fun s => by simp
      neg_mem' := fun x s => (x s).mono fun a u p => by rw [neg_mul, map_neg, u, map_neg, neg_mul] }
  have := intg R fun c m s => (deep0.all (h c m) _).mono fun a u p => by
    rw [mul_comm, shiftAction_mul, shiftAction_congr (G := fun a => e p c * H p a) fun ν o => u ν o p]; exact (map_shiftAction _ (AddMonoidHom.mulLeft (e p c)) ..).symm
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℤ R (WeightLaurentPolynomials n)
  obtain ⟨S, s⟩ := (Algebra.IsIntegral.finite (R := R) (A := WeightLaurentPolynomials n)).1
  let Z := fun a => {p | ∀ s ∈ S, shA (H p) a s = 0}
  have k : ∀ f, ∀ᶠ a in deep n, ∀ p ∈ Z a, shA (H p) a f = 0 := fun f => Submodule.span_induction (p := fun f _ => ∀ᶠ a in deep n, ∀ p ∈ Z a, shA (H p) a f = 0) (fun f m => .of_forall fun a p o => o f m) (by simp)
    (fun _ _ _ _ x y => (x.and y).mono fun a u p o => by rw [map_add, u.1 p o, u.2 p o, add_zero]) (fun c f _ x => (x.and (c.2 f)).mono fun a u p o => (u.2 p).trans (by rw [u.1 p o, mul_zero])) (s.ge trivial)
  have l : ∀ ν, ∀ᶠ a in deep n, Z a ⊆ Z (a + ν) := fun ν => ((eventually_all_finset S).2 fun s _ => k (tm ν * s)).mono fun a u p o s m => (shiftAction_monomial_mul ..).symm.trans (u s m p o)
  obtain ⟨t, u⟩ := deep_const n Z (eventually_all.2 fun i => ((l (e1 i)).and (deep_add (e1 i) (l (-e1 i)))).mono fun a y => (by simpa using y.2 : Z (a + e1 i) ⊆ Z a).antisymm y.1)
  obtain ⟨z, rfl, y⟩ := (u.and (k 1)).exists
  refine ⟨S, z, fun p => ⟨fun o => (u.and (k 1)).mono fun a x => (shiftAction_one ..).symm.trans (x.2 p (x.1.ge o)), fun o => ?_⟩⟩
  obtain ⟨a, x, w⟩ := (u.and ((eventually_all_finset S).2 fun s _ => deep0.congr (G := fun _ => 0) o s)).exists
  exact (shiftAction_one ..).symm.trans (y p (x.le fun s m => (w s m).trans (by simp [← sh_eq, sh])))
theorem fg : ∃ (T : Finset B.A) (δ : B.A), L.Ψ δ ≠ 0 ∧ ∀ (χ : B.A →+* ℂ) (e : WeightLaurentPolynomials n →+* ℂ), χ δ ≠ 0 → (∀ r ∈ T, χ r = e (L.Ψ r)) → ∀ r, χ r = e (L.Ψ r) := by
  choose! q r x y using fun c (m : c ∈ DeterminingCoefficients n) => gq L (act_eq_of_mem_coefficients m)
  let F := fun a => B.b (L.io a)
  have g : ∀ t, ∀ᶠ a in deep n, t * F a = shA F a (L.Ψ t) := L.hs.2
  obtain ⟨S, z, h⟩ := box (ι := {p : (B.A →+ ℂ) × (WeightLaurentPolynomials n →+* ℂ) // ∀ c ∈ DeterminingCoefficients n, ∃ k ≠ 0, ∀ t, p.1 (q c * t) = k * p.1 t ∧ p.1 (r c * t) = k * (p.2 c * p.1 t)}) (fun p a => p.1.1 (F a)) (·.1.2) fun c m =>
    ((g (r c)).and (deep0.congr (g (q c)) c)).mono fun a u p => by
      obtain ⟨k, o, v⟩ := p.2 c m
      refine mul_left_cancel₀ o ?_
      rw [← (v _).2, u.1, y c m, shiftAction_mul, ← u.2, ← map_shiftAction F p.1.1, ← (v _).1]
      exact congrArg _ (map_shiftAction F (AddMonoidHom.mulLeft (q c)) ..)
  refine ⟨(DeterminingCoefficients n).image q ∪ (DeterminingCoefficients n).image r ∪ S.image (shA F z), (∏ c ∈ DeterminingCoefficients n, q c) * F z, ?_, fun χ e o v t => by_contra fun d => ?_⟩
  · rw [map_mul, map_prod]; exact mul_ne_zero (Finset.prod_ne_zero_iff.2 x) (L.gn.ne _)
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at o
  simp only [Finset.forall_mem_union, Finset.forall_mem_image] at v
  have i := (h ⟨(χ.toAddMonoidHom - (e.comp L.Ψ).toAddMonoidHom, e), fun c m => ⟨_, o.1 c m, fun t => by simp [v.1.1 m, v.1.2 m, y c m]; constructor <;> ring⟩⟩).1 fun s m => by
    rw [← map_shiftAction F]; exact sub_eq_zero.2 (v.2 m)
  replace i : ∀ᶠ a in deep n, χ (F a) = (e.comp L.Ψ) (F a) := i.mono fun a => sub_eq_zero.1
  refine o.2 ((h ⟨(χ.toAddMonoidHom, e), fun c m => ⟨_, o.1 c m, fun t => by simp [v.1.1 m, v.1.2 m, y c m]; ring⟩⟩).2 (((g t).and (i.and (deep0.congr i (L.Ψ t)))).mono fun a u => ?_))
  have := u.2.2
  rw [← map_shiftAction F χ, ← map_shiftAction F (e.comp L.Ψ), ← u.1, map_mul, map_mul, ← u.2.1] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left d
end UnramifiedPlaces.BasedRingRigidity.BasedRingCharacters
