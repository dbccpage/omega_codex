import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.Alternant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity
open Matrix Cartan Finset
variable {ι A R : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Ring R] [Algebra ℂ R]

structure IsBernstein (θ : A →ₐ[ℂ] R) (S : ι → R) (e : R) (u : ℂ) (σ : ι → A →ₐ[ℂ] A) (y : ι → A) : Prop where
  rel (i p) : ∃ r, p - σ i p = (1 - y i) * r ∧ S i * θ p = θ (σ i p) * S i + (1 - u) • θ r
  left (i) : S i * e = e
  right (i) : e * S i = e
  idem : e * e = e
  mem : e ∈ Algebra.adjoin ℂ (Set.range S)
  inj (p) : θ p * e = 0 → p = 0
  ne (i c) : y i ≠ algebraMap ℂ A c
  inv (i) : y i * σ i (y i) = 1
  invol (i) : Function.Involutive (σ i)

namespace IsBernstein
section
variable {θ : A →ₐ[ℂ] R} {S : ι → R} {e : R} {u : ℂ} {σ : ι → A →ₐ[ℂ] A} {y : ι → A} (B : IsBernstein θ S e u σ y)
include B

theorem cancel {p q} (h : θ p * e = θ q * e) : p = q := sub_eq_zero.1 (B.inj _ (by simp [sub_mul, h]))

theorem step (i p) : ∃ t, S i * (θ p * e) = θ t * e ∧ (1 - y i) * (t - p) = (y i - algebraMap ℂ A u) * (p - σ i p) := by
  obtain ⟨r, a, b⟩ := B.rel i p
  refine ⟨σ i p + (1 - u) • r, by rw [← mul_assoc, b]; simp [add_mul, mul_assoc, B.left], ?_⟩
  rw [Algebra.smul_def, map_sub, map_one]
  linear_combination (algebraMap ℂ A u - 1) * a

theorem stable {h} (m : h ∈ Algebra.adjoin ℂ (Set.range S)) : ∀ p, ∃ t, h * (θ p * e) = θ t * e := by
  induction m using Algebra.adjoin_induction with
  | mem _ m => obtain ⟨i, rfl⟩ := m; exact fun p => (B.step i p).imp fun _ => And.left
  | algebraMap c => exact fun p => ⟨algebraMap ℂ A c * p, by simp [mul_assoc]⟩
  | add _ _ _ _ a b => choose s a using a; choose t b using b; exact fun p => ⟨s p + t p, by simp [add_mul, a, b]⟩
  | mul _ _ _ _ a b => choose s a using a; choose t b using b; exact fun p => ⟨s (t p), by rw [mul_assoc, b, a]⟩

theorem sub_ne (i) : 1 - y i ≠ 0 := sub_ne_zero.2 (by simpa using (B.ne i 1).symm)

theorem exists_symm (p) : ∃ t, (∀ i, σ i t = t) ∧ e * (θ p * e) = θ t * e := by
  obtain ⟨t, h⟩ := B.stable B.mem p
  refine ⟨t, fun i => ?_, h⟩
  obtain ⟨s, a, b⟩ := B.step i t
  obtain rfl : s = t := B.cancel (by rw [← a, ← h, ← mul_assoc, B.left])
  exact .symm (by simpa [sub_eq_zero, B.ne] using b)

theorem commute {t} (h : ∀ i, σ i t = t) : Commute (θ t) e :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute B.mem <| Set.forall_mem_range.2 fun i => by
    obtain ⟨r, a, b⟩ := B.rel i t
    obtain rfl : r = 0 := by simpa [h, B.sub_ne] using a
    exact Eq.symm (by simpa [h] using b)

theorem functional (i p) : e * (θ ((y i - algebraMap ℂ A u) * (p + σ i (y i) * σ i p)) * e) = 0 := by
  obtain ⟨t, a, b⟩ := B.step i ((1 - y i) * p)
  have : (y i - algebraMap ℂ A u) * (p + σ i (y i) * σ i p) = t - (1 - y i) * p := mul_left_cancel₀ (B.sub_ne i) (by
    rw [b, map_mul, map_sub, map_one]; linear_combination (algebraMap ℂ A u - y i) * σ i p * B.inv i)
  rw [this, map_sub, sub_mul, mul_sub, ← a, ← mul_assoc, B.right, sub_self]

theorem exists_symbol : ∃ sym : R →ₗ[ℂ] A → FractionRing A, ∀ h p t, h * (θ p * e) = θ t * e → sym h p = algebraMap A _ t := by
  obtain ⟨out, h⟩ := (LinearMap.mulRight ℂ e ∘ₗ θ.toLinearMap).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 B.inj)
  exact ⟨.pi fun p => (IsScalarTower.toAlgHom ℂ A _).toLinearMap ∘ₗ out ∘ₗ .mulRight ℂ (θ p * e), fun _ p t k =>
    congrArg (algebraMap A _) ((congrArg out k).trans congr($h t))⟩

variable {J W : Type} [Fintype J] [Fintype W] {T : J → R} (span : Submodule.span ℂ (Set.range T) = (Algebra.adjoin ℂ (Set.range S)).toSubmodule)
include span

theorem exists_sum {h} (m : h ∈ Algebra.adjoin ℂ (Set.range S)) (p) : ∃ c : J → A, h * θ p = ∑ j, θ (c j) * T j := by
  let N := (∑ j, LinearMap.mulRight ℂ (T j) ∘ₗ θ.toLinearMap ∘ₗ .proj (φ := fun _ : J => A) j).range
  have base (p) {k} (m : k ∈ Algebra.adjoin ℂ (Set.range S)) : θ p * k ∈ N := by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (span.ge m)
    exact ⟨(c · • p), by simp [Finset.mul_sum]⟩
  suffices ∀ x ∈ N, h * x ∈ N from (this _ (base p (one_mem _))).imp fun c e => by simpa using e.symm
  induction m using Algebra.adjoin_induction with
  | algebraMap c => exact fun x m => Algebra.smul_def c x ▸ N.smul_mem c m
  | add _ _ _ _ a b => exact fun x m => by rw [add_mul]; exact add_mem (a x m) (b x m)
  | mul _ _ _ _ a b => exact fun x m => by rw [mul_assoc]; exact a _ (b x m)
  | mem _ m =>
    obtain ⟨i, rfl⟩ := m
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.sum_apply, Finset.mul_sum]
    refine sum_mem fun j _ => show S i * (θ (c j) * T j) ∈ N from ?_
    obtain ⟨r, -, b⟩ := B.rel i (c j)
    have m : T j ∈ Algebra.adjoin ℂ (Set.range S) := span.le (Submodule.subset_span ⟨j, rfl⟩)
    rw [← mul_assoc, b, add_mul, mul_assoc, ← map_smul]
    exact add_mem (base _ (mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) m)) (base _ m)

theorem exists_coeffs (ε : W → A →ₐ[ℂ] A) (inj : ε.Injective) (card : Fintype.card J ≤ Fintype.card W)
    (gen : ∀ w, ε w ∈ Submonoid.closure (Set.range σ)) : ∃ c : W → FractionRing A,
      (∀ p t, e * (θ p * e) = θ t * e → algebraMap A _ t = ∑ w, c w * algebraMap A _ (ε w p)) ∧
      ∀ c : J → A, (∀ p, (∑ j, θ (c j) * T j) * (θ p * e) = 0) → c = 0 := by
  obtain ⟨sym, spec⟩ := B.exists_symbol
  choose t ht using fun j => B.stable (span.le (Submodule.subset_span ⟨j, rfl⟩))
  have sum (c : J → A) (p) : (∑ j, θ (c j) * T j) * (θ p * e) = θ (∑ j, c j * t j p) * e := by simp [Finset.sum_mul, mul_assoc, ht]
  have val (c : J → A) : sym (∑ j, θ (c j) * T j) = ∑ j, algebraMap A (FractionRing A) (c j) • sym (T j) := by
    ext p; rw [spec _ _ _ (sum c p)]; simp [spec _ _ _ (ht _ p), Algebra.smul_def]
  let f (w) : A → FractionRing A := fun p => algebraMap A _ (ε w p)
  have le : Submodule.span (FractionRing A) (Set.range f) ≤ .span _ (Set.range fun j => sym (T j)) := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun w => ?_)
    obtain ⟨d, ne, c, h⟩ : ∃ d ≠ 0, ∃ c : J → A, ∀ p, (∑ j, θ (c j) * T j) * (θ p * e) = θ (d * ε w p) * e := by
      refine Submonoid.closure_induction_left (motive := fun (ε : A →ₐ[ℂ] A) _ => ∃ d ≠ 0, ∃ c : J → A, ∀ p, (∑ j, θ (c j) * T j) * (θ p * e) = θ (d * ε p) * e) ?_ ?_ (gen w)
      · exact ⟨1, one_ne_zero, (B.exists_sum span (one_mem _) 1).imp fun c h p => by simp [← h]⟩
      rintro _ ⟨i, rfl⟩ ε - ⟨d, ne, c, h⟩
      choose r _ rel using B.rel i
      choose k hk using fun j => B.exists_sum span (mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (show T j ∈ Algebra.adjoin ℂ _ from span.le (Submodule.subset_span ⟨j, rfl⟩))) 1
      refine ⟨(algebraMap ℂ A u - y i) * σ i d, mul_ne_zero (sub_ne_zero.2 (B.ne _ _).symm) ((map_ne_zero_iff _ (B.invol i).injective).2 ne),
        fun l => (1 - y i) * (∑ j, σ i (c j) * k j l + (1 - u) • r (c l)) - (1 - u) • c l, fun p => ?_⟩
      obtain ⟨s, a, b⟩ := B.step i (d * ε p)
      have : ∑ l, θ (∑ j, σ i (c j) * k j l + (1 - u) • r (c l)) * T l = S i * ∑ j, θ (c j) * T j := by
        simp only [map_add, add_mul, sum_add_distrib, map_sum, Finset.sum_mul, map_mul, mul_assoc]
        rw [sum_comm, Finset.mul_sum]
        simp only [← Finset.mul_sum _ _ (θ _), ← hk]
        simp [← mul_assoc, rel, add_mul, sum_add_distrib]
      simp only [map_sub θ (_ * _), sub_mul (α := R), map_mul θ (1 - _), mul_assoc (θ _), sum_sub_distrib, ← Finset.mul_sum, this, map_smul, smul_mul_assoc, ← smul_sum]
      rw [mul_assoc, h, a, ← mul_assoc, ← smul_mul_assoc, ← sub_mul, ← map_mul, ← map_smul, ← map_sub]
      refine congrArg (θ · * e) ?_
      simp only [Algebra.smul_def, map_sub, map_one, map_mul, AlgHom.mul_apply] at b ⊢
      linear_combination b
    refine (Submodule.smul_mem_iff _ ((IsFractionRing.to_map_eq_zero_iff (K := FractionRing A)).not.2 ne)).1 ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, (val c).symm.trans ?_⟩)
    exact funext fun p => (spec _ _ _ (h p)).trans (map_mul ..)
  have free : LinearIndependent (FractionRing A) f := (linearIndependent_monoidHom A (FractionRing A)).comp
    (fun w => ((algebraMap A _).comp (ε w).toRingHom).toMonoidHom) fun a b h => inj (AlgHom.ext fun p => IsFractionRing.injective A (FractionRing A) congr($h p))
  have := FiniteDimensional.span_of_finite (FractionRing A) (Set.finite_range fun j => sym (T j))
  have rank := finrank_span_eq_card free
  have eq := Submodule.eq_of_le_of_finrank_le le ((finrank_range_le_card _).trans (card.trans rank.ge))
  have free : LinearIndependent (FractionRing A) fun j => sym (T j) := linearIndependent_iff_card_le_finrank_span.2 (by rwa [Set.finrank, ← eq, rank])
  obtain ⟨k, h⟩ := B.exists_sum span B.mem 1
  rw [map_one, mul_one] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (eq.ge ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, (val k).symm⟩))
  refine ⟨c, fun p t k => by rw [← spec _ _ _ k, h, ← hc]; simp [f], fun c z => funext fun j => (IsFractionRing.to_map_eq_zero_iff (K := FractionRing A)).1 ?_⟩
  exact Fintype.linearIndependent_iff.1 free _ ((val c).symm.trans (funext fun p => (spec _ _ 0 (by simp [z])).trans (map_zero _))) j

end

theorem kato_identity [Fintype ι] [DecidableEq ι] {C : Cartan ι} {θ : Poly ι →ₐ[ℂ] R} {S : ι → R} {e u} (B : IsBernstein θ S e u (fun i => act (C.s i)) fun i => X (-C.A i))
    {J : Type} [Fintype J] {T : J → R} (span : Submodule.span ℂ (Set.range T) = (Algebra.adjoin ℂ (Set.range S)).toSubmodule)
    (card : Fintype.card J ≤ Fintype.card C.Weyl) : ∃ (c : ℂ) (s : Finset (Poly ι × Poly ι)), θ (numer C u) = ∑ x ∈ s, θ (c • x.1) * (e * θ x.2) := by
  have inj : Function.Injective (act (C := C)) := fun v w h => Weyl.ext fun μ => by simpa using congr(($h (X μ)).coeff (w.wt μ))
  obtain ⟨σ, val, faithful⟩ := B.exists_coeffs span act inj card fun w => by
    induction w using Weyl.induction with
    | one => exact Set.mem_of_eq_of_mem (AlgHom.ext act_one) (Submonoid.one_mem _)
    | step i w m => exact Set.mem_of_eq_of_mem (AlgHom.ext (act_mul _ _)) (Submonoid.mul_mem _ (Submonoid.subset_closure ⟨i, rfl⟩) m)
  have into := IsFractionRing.injective (Poly ι) (FractionRing (Poly ι))
  generalize algebraMap (Poly ι) (FractionRing (Poly ι)) = φ at val into
  have free : LinearIndependent (FractionRing (Poly ι)) fun (w : C.Weyl) p => φ (act w p) := (linearIndependent_monoidHom (Poly ι) _).comp
    (fun w : C.Weyl => (φ.comp (act w).toRingHom).toMonoidHom) fun a b h => inj (AlgHom.ext fun p => into congr($h p))
  have rel (i w) : σ w * φ (act w (X (-C.A i) - algebraMap ℂ _ u)) + σ (w * C.s i) * φ (act w (1 - u • X (-C.A i))) = 0 := by
    refine Fintype.linearIndependent_iff.1 free (fun w => σ w * φ (act w (X (-C.A i) - algebraMap ℂ _ u)) + σ (w * C.s i) * φ (act w (1 - u • X (-C.A i)))) (funext fun p => ?_) w
    have h := val _ 0 ((B.functional i p).trans (by simp))
    have : (X (-C.A i) - algebraMap ℂ _ u) * (act (C.s i) (X (-C.A i)) * act (C.s i) p) = act (C.s i) ((1 - u • X (-C.A i)) * p) := by
      rw [map_mul, map_sub, map_one, map_smul, Algebra.smul_def, ← B.inv i]; ring
    rw [mul_add, this, map_zero] at h
    simp only [map_add, mul_add, sum_add_distrib, ← act_mul] at h
    rw [← Equiv.sum_comp (.mulRight (C.s i)) fun w => σ w * φ (act (w * C.s i) _)] at h
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc, map_mul, Equiv.coe_mulRight, Root.refl_mul_self, mul_one] using! h.symm
  have key (w : C.Weyl) : φ (numer C u) * σ w = σ 1 * φ (sign w • act w (numer C u)) := by
    induction w using Weyl.pos_induction with
    | one => simp [mul_comm]
    | step w i _ ih =>
      have ne : φ (act w (1 - u • X (-C.A i))) ≠ 0 := (map_ne_zero_iff _ into).2 fun h => by
        simpa [show C.A i ≠ 0 from (C.simple i).wt_ne_zero] using congr(($h).coeff 0)
      have := congr(φ (act w $(act_numer (C := C) i u)))
      simp only [map_mul, map_zsmul, sign_mul, sign_s, act_mul] at this ih ⊢
      simp only [zsmul_eq_mul] at ih ⊢
      refine mul_right_cancel₀ ne ?_
      push_cast
      linear_combination φ (numer C u) * rel i w + σ 1 * sign w * this - φ (act w (X (-C.A i) - algebraMap ℂ _ u)) * ih
  obtain ⟨c, alt⟩ := exists_alternant C u
  have one : φ (numer C u) = σ 1 * φ (c • jacobian C) := by
    have : 1 = ∑ w, σ w := by simpa using val 1 1 (by simp [B.idem])
    simp only [← alt, map_sum, Finset.mul_sum, ← key]
    rw [← Finset.mul_sum, ← this, mul_one]
  obtain ⟨k, diag, off⟩ := exists_kernel C
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset k
  choose t ht using B.stable B.mem
  choose a ha using B.exists_sum span B.mem
  obtain ⟨b, hb⟩ := B.exists_sum span (one_mem _) (numer C u)
  have diff : θ (numer C u) - ∑ x ∈ s, θ (c • x.1) * (e * θ x.2) = ∑ j, θ ((b - ∑ x ∈ s, fun j => c • x.1 * a x.2 j) j) * T j := by
    rw [one_mul] at hb
    simp only [ha, hb, Finset.mul_sum, Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib, Finset.sum_apply, map_sum, map_mul, Finset.sum_mul, mul_assoc]
    rw [sum_comm]
  refine ⟨c, s, sub_eq_zero.1 ?_⟩
  rw [diff, faithful (b - _) fun p => ?_]
  · simp
  have : ∑ x ∈ s, c • x.1 * t (x.2 * p) = numer C u * p := into <| calc
    _ = ∑ w, σ w * φ (c • graph w k * act w p) := by
      simp only [hs, map_sum, graph_tmul, smul_sum, ← smul_mul_assoc, map_mul, val _ _ (ht _), Finset.sum_mul, Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Fintype.sum_eq_single 1 fun w ne => by simp [off w ne], diag, act_one, map_mul, map_mul, one, mul_assoc]
  rw [← diff, sub_mul, sub_eq_zero, ← mul_assoc, ← map_mul, ← this, map_sum, Finset.sum_mul, Finset.sum_mul]
  exact sum_congr rfl fun x _ => by rw [map_mul, mul_assoc, ← ht]; simp only [map_mul, mul_assoc]

end IsBernstein
end ArthurParameters.Change.KatoIdentity
