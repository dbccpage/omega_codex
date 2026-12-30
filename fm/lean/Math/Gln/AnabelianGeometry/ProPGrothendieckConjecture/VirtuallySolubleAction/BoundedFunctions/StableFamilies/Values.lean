import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Regularity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Trace

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Submodule TensorProduct
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical
variable {R C J M : Type} [CommRing R] [Field C] [Fintype J] [AddCommGroup M] [Module R M] (e : R →+* C)
theorem exists_retraction_common_denominator : ∃ ρ : C →+ C, (∀ r a, ρ (e r * a) = e r * ρ a) ∧ ρ 1 = 1 ∧ ∀ (I : Type) [Fintype I] (a : I → C), ∃ (d : R) (y : I → R), e d ≠ 0 ∧ ∀ i, e d * ρ (a i) = e (y i) := by
  let k := Subfield.closure (Set.range e)
  obtain ⟨ρ, h⟩ := (Algebra.linearMap k C).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  refine ⟨k.subtype.toAddMonoidHom.comp ρ.toAddMonoidHom, fun r a => congrArg Subtype.val (ρ.map_smul ⟨e r, Subfield.subset_closure ⟨r, rfl⟩⟩ a), congrArg Subtype.val (LinearMap.congr_fun h 1), fun I _ a => ?_⟩
  have : ∀ x : k, ∃ z y, e z ≠ 0 ∧ e z * x = e y := fun x => by
    obtain ⟨_, m, _, n, o⟩ := Subfield.mem_closure_iff.1 x.2
    obtain ⟨y, rfl⟩ := (Subring.closure_le (t := e.range)).2 subset_rfl m
    obtain ⟨z, rfl⟩ := (Subring.closure_le (t := e.range)).2 subset_rfl n
    by_cases u : e z = 0
    exacts [⟨1, 0, by simp, by simp [← o, u]⟩, ⟨z, y, u, by rw [← o, mul_div_cancel₀ _ u]⟩]
  choose z y a1 a2 using fun i => this (ρ (a i))
  choose c hc using fun i => Finset.dvd_prod_of_mem z (Finset.mem_univ i)
  exact ⟨∏ i, z i, fun i => y i * c i, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => a1 i, fun i => by rw [hc i, map_mul, map_mul, ← a2, mul_right_comm]; rfl⟩
theorem exists_generators_up_to_denominator (T : Set (J → R)) : ∃ (n : ℕ) (m L : Fin n → J → R) (d : R), e d ≠ 0 ∧ (∀ i, m i ∈ T) ∧ ∀ s ∈ T, ∀ j, e (d * s j - ∑ i, (L i ⬝ᵥ s) * m i j) = 0 := by
  obtain ⟨ρ, r1, r2, r3⟩ := exists_retraction_common_denominator e
  obtain ⟨f, a, b, c⟩ := exists_fun_fin_finrank_span_eq C ((e ∘ ·) '' T)
  choose m m1 m2 using a
  obtain ⟨L, h⟩ := (Fintype.linearCombination C f).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun g o => funext (Fintype.linearIndependent_iff.1 c g o))
  obtain ⟨d, y, d0, hy⟩ := r3 _ fun z : _ × J => L (Pi.single z.2 1) z.1
  refine ⟨_, m, fun i j => y (i, j), d, d0, m1, fun s o j => ?_⟩
  obtain ⟨w, hw⟩ := (mem_span_range_iff_exists_fun C).1 (b.ge (subset_span ⟨s, o, rfl⟩))
  replace hw : ∑ i, w i • f i = e ∘ s := hw
  have q : w = ∑ l, e (s l) • L (Pi.single l 1) := by
    rw [← show L (∑ i, w i • f i) = w from LinearMap.congr_fun h w, hw, pi_eq_sum_univ' (e ∘ s), map_sum]
    exact Finset.sum_congr rfl fun l _ => L.map_smul _ _
  have t : e (s j) = ∑ i, ∑ l, e (s l * m i j) * ρ (L (Pi.single l 1) i) := by
    rw [← mul_one (e (s j)), ← r2, ← r1, mul_one, ← show _ = e (s j) from congrFun hw j, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← r1, ← map_sum, ← m2, q]
    congr 1
    simp [Finset.sum_mul, mul_right_comm, r2]
  simp only [map_sub, map_mul, map_sum, dotProduct, ← hy]
  rw [t, sub_eq_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
variable {e} {f : R} (hk : ∀ r, e r = 0 ↔ f ∣ r)
include hk
theorem exists_map_eq_sum_dotProduct_mul (v : M →ₗ[R] J → R) (h : ∀ s w, v s = f • w → ∃ t, s = f • t) : ∃ (n : ℕ) (m : Fin n → M) (L : Fin n → J → C), ∀ (g : M →ₗ[R] R) s, e (g s) = ∑ i, (L i ⬝ᵥ e ∘ v s) * e (g (m i)) := by
  obtain ⟨n, m', L, d, d0, a, b⟩ := exists_generators_up_to_denominator e (Set.range v)
  choose m hm using a
  refine ⟨n, m, fun i => (e d)⁻¹ • e ∘ L i, fun g s => ?_⟩
  choose w hw using fun j => (hk _).1 (b _ ⟨s, rfl⟩ j)
  obtain ⟨t, ht⟩ := h (d • s - ∑ i, (L i ⬝ᵥ v s) • m i) w (funext fun j => by simpa [hm] using hw j)
  have := congrArg (e ∘ g) ht
  simp only [Function.comp, map_sub, map_smul, map_sum, smul_eq_mul, map_mul, (hk f).2 dvd_rfl, zero_mul, sub_eq_zero, RingHom.map_dotProduct] at this
  simp only [smul_dotProduct, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  exact (eq_inv_mul_iff_mul_eq₀ d0).2 this
theorem exists_bilinear_dotProduct_eq_tmul {N P : Type} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] (u : M →ₗ[R] J → R) (v : N →ₗ[R] J → R) (w : P →ₗ[R] J → R) (hu : ∀ s w, u s = f • w → ∃ t, s = f • t)
    (hv : ∀ s w, v s = f • w → ∃ t, s = f • t) (hw : ∀ s z, w s = f • z → ∃ t, s = f • t) (g : M ⊗[R] N ⊗[R] P →ₗ[R] R) :
    ∃ B : (J → C) →ₗ[C] (J → C) →ₗ[C] J → C, ∀ s t l, e ∘ w l ⬝ᵥ B (e ∘ u s) (e ∘ v t) = e (g (s ⊗ₜ t ⊗ₜ l)) := by
  obtain ⟨_, a, A, ha⟩ := exists_map_eq_sum_dotProduct_mul hk u hu
  obtain ⟨_, b, B, hb⟩ := exists_map_eq_sum_dotProduct_mul hk v hv
  obtain ⟨_, c, D, hc⟩ := exists_map_eq_sum_dotProduct_mul hk w hw
  refine ⟨∑ i, ∑ j, ∑ k, (dotProductBilin C C (A i)).smulRight ((dotProductBilin C C (B j)).smulRight (e (g (a i ⊗ₜ b j ⊗ₜ c k)) • D k)), fun s t l => ?_⟩
  rw [show e (g (s ⊗ₜ t ⊗ₜ l)) = _ from ha (g ∘ₗ (mk R _ _).flip l ∘ₗ (mk R _ _).flip t) s]
  simp only [LinearMap.sum_apply, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show e ((g ∘ₗ (mk R _ _).flip l ∘ₗ (mk R _ _).flip t) (a i)) = _ from hb (g ∘ₗ (mk R _ _).flip l ∘ₗ mk R _ _ (a i)) t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show e ((g ∘ₗ (mk R _ _).flip l ∘ₗ mk R _ _ (a i)) (b j)) = _ from hc (g ∘ₗ mk R _ _ (a i ⊗ₜ b j)) l, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [dotProduct_comm (D k), mul_comm]
omit hk
theorem exists_linearMap_eq_mul_of_no_pole [IsDomain R] [UniqueFactorizationMonoid R] [Module.Finite R M] {e₀ : R →+* C} (i₀ : Function.Injective e₀) (t : M →+ C) (ht : ∀ r m, t (r • m) = e₀ r * t m)
    (H : ∀ f, Prime f → e f = 0 → ∀ g : M →ₗ[R] R, (∀ m r, t m = e₀ r → f ∣ g m) → ∀ m, f ∣ g m) : ∃ (d : R) (g : M →ₗ[R] R), e d ≠ 0 ∧ ∀ m r, t m = e₀ r → g m = d * r := by
  have key : ∀ d : R, d ≠ 0 → ∀ (c : R) (g : M →ₗ[R] R), e c ≠ 0 → (∀ m r, t m = e₀ r → g m = d * c * r) → ∃ (d : R) (g : M →ₗ[R] R), e d ≠ 0 ∧ ∀ m r, t m = e₀ r → g m = d * r := fun d => by
    induction d using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun o => absurd rfl o
    | h₂ x hx => exact fun _ c s a b => ⟨_, s, by rw [map_mul]; exact mul_ne_zero (hx.map e).ne_zero a, b⟩
    | h₃ a f a0 pf ih =>
      intro _ c g o b
      by_cases z : e f = 0
      · choose g' hg using H f pf z g fun m r h => by rw [b m r h, mul_assoc, mul_assoc]; exact dvd_mul_right _ _
        exact ih a0 c ⟨⟨g', fun x y => mul_left_cancel₀ pf.ne_zero (by rw [mul_add, ← hg, ← hg, ← hg, map_add])⟩, fun r x => mul_left_cancel₀ pf.ne_zero (by
          rw [← hg, map_smul, hg]; exact mul_left_comm _ _ _)⟩ o fun m r h => mul_left_cancel₀ pf.ne_zero ((hg m).symm.trans (by rw [b m r h]; ring))
      · exact ih a0 (f * c) g (by rw [map_mul]; exact mul_ne_zero z o) fun m r h => by rw [b m r h]; ring
  obtain ⟨ρ, r1, r2, r3⟩ := exists_retraction_common_denominator e₀
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
  obtain ⟨d, y, d0, hy⟩ := r3 _ fun i => t (s i)
  have : ∀ m, ∃ z, e₀ z = e₀ d * ρ (t m) := fun m => by
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun R).1 (hs.ge (mem_top (x := m)))
    exact ⟨∑ i, c i * y i, by simp only [map_sum, map_mul, ht, r1, ← hy, Finset.mul_sum, mul_left_comm]⟩
  choose g hg using this
  exact key d (by rintro rfl; exact d0 (map_zero _)) 1 ⟨⟨g, fun a b => i₀ (by simp [hg, mul_add])⟩, fun r a => i₀ (by simp [hg, ht, r1, mul_left_comm])⟩ (by simp) fun m r h =>
    i₀ ((hg m).trans (by rw [h, ← mul_one (e₀ r), r1, r2]; simp))
theorem koszul_form_map_eq_zero_of_boundary {h : ℕ} (h2 : 2 ≤ h) {ξ : Fin h ⊕ Fin h → R} (q : IsRegularInEveryOrder ξ) (z : ∀ i, e (ξ i) = 0) (v : M →ₗ[R] Fin h ⊕ Fin h → R) (i : Function.Injective v) (s : ∀ w, mu ξ w = 0 → ∃ a, v a = w) (g : M →ₗ[R] R) {a} (o : v a = ξ) : e (g a) = 0 := by
  have m1 : ∀ i r, IR.kaPhi ξ (Pi.single (.inl i) r) = -(ξ (.inr i) * r) := fun i r => by simp [IR.koszulMap_eq_mu, mu, Pi.single_apply]
  have m2 : ∀ i r, IR.kaPhi ξ (Pi.single (.inr i) r) = ξ (.inl i) * r := fun i r => by simp [IR.koszulMap_eq_mu, mu, Pi.single_apply]
  choose u hu using fun i => s (Pi.single (.inl i) (ξ (.inl i)) + Pi.single (.inr i) (ξ (.inr i))) (by rw [← IR.koszulMap_eq_mu, map_add, m1, m2]; ring)
  obtain rfl : a = ∑ i, u i := i (by simp only [o, map_sum, hu]; rw [Finset.sum_add_distrib, ← Fintype.sum_sum_type fun i => Pi.single i (ξ i), Finset.univ_sum_single])
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : Nontrivial (Fin h) := Fin.nontrivial_iff_two_le.2 h2
  obtain ⟨j, n⟩ := exists_ne k
  obtain ⟨b, hb⟩ := s (Pi.single (.inl k) (ξ (.inl j)) + Pi.single (.inr j) (ξ (.inr k))) (by rw [← IR.koszulMap_eq_mu, map_add, m1, m2]; ring)
  obtain ⟨c, hc⟩ := s (Pi.single (.inr k) (ξ (.inl j)) - Pi.single (.inr j) (ξ (.inl k))) (by rw [← IR.koszulMap_eq_mu, map_sub, m2, m2]; ring)
  have t : ξ (.inl j) • u k = ξ (.inl k) • b + ξ (.inr k) • c := i (by
    simp only [map_add, map_smul, hu, hb, hc, smul_add, smul_sub, ← Pi.single_smul, smul_eq_mul, mul_comm]; abel)
  refine (Ideal.span_le (I := RingHom.ker e)).2 (by rintro _ ⟨l, -, rfl⟩; exact z l) (q {.inl k, .inr k} (.inl j) (by simp [n]) _ ?_)
  rw [mul_comm, ← smul_eq_mul, ← map_smul, t, map_add, map_smul, map_smul]
  exact add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, .inl rfl, rfl⟩)) (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, .inr rfl, rfl⟩))
def valuesSemilinearMap (e : R →+* C) {X : Type} (W : Submodule R (X → R)) : W →ₛₗ[e] X → C := ⟨⟨fun s => e ∘ s, fun _ _ => funext fun _ => map_add e _ _⟩, fun _ _ => funext fun _ => map_mul e _ _⟩
theorem exists_semilinear_tensor_functional (e : R →+* C) {X : Type} (A W : Submodule R (X → R)) (L : Submodule R (J → R)) (S : (X → C) →ₗ[C] (X → C) →ₗ[C] X → C) (x : J → X) :
    ∃ t : A ⊗[R] W ⊗[R] L →+ C, (∀ r m, t (r • m) = e r * t m) ∧ ∀ a w l, t (a ⊗ₜ w ⊗ₜ l) = e ∘ l ⬝ᵥ S (e ∘ a) (e ∘ w) ∘ x :=
  let t := lift ((dotProductBilin C C).flip ∘ₗ LinearMap.funLeft C C x ∘ₗ lift S) ∘ₛₗ TensorProduct.map (TensorProduct.map (valuesSemilinearMap e A) (valuesSemilinearMap e W)) (valuesSemilinearMap e L)
  ⟨t.toAddMonoidHom, fun r m => t.map_smulₛₗ r m, fun _ _ _ => rfl⟩
end ProPGrothendieck.VirtuallySolubleAction
