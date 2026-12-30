import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Constituents.MatrixRingKernel

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module Submodule Function MonoidAlgebra
open scoped Classical
theorem c0_gram {R A C : Type} [CommRing R] [IsDomain R] [AddCommGroup A] [Module R A] [Field C] {e : R →+* C} (i : Injective e) (β : A →ₗ[R] A →ₗ[R] R) (F : Submodule C (A → C)) [FiniteDimensional C F] (h : ∀ x, e ∘ β x ∈ F) :
    ∃ Δ ≠ 0, ∃ (n : ℕ) (u v : Fin n → A), ∀ x y, Δ * β x y = ∑ i, β x (v i) * β (u i) y := by
  induction r : finrank C F using Nat.strong_induction_on generalizing β F with | _ r ih
  subst r
  by_cases z : ∀ x y, β x y = 0
  · exact ⟨1, one_ne_zero, 0, 0, 0, by simp [z]⟩
  push Not at z
  obtain ⟨a, b, z⟩ := z
  obtain ⟨Δ, d, n, u, v, k⟩ := ih _ (finrank_lt_finrank_of_lt ((inf_lt_left (b := LinearMap.ker (LinearMap.proj b : (A → C) →ₗ[C] C))).2 fun l => z (i (Eq.trans (by exact l (h a)) (map_zero e).symm)))) (β a b • β - (β.flip b).smulRight (β a))
    (F ⊓ LinearMap.ker (LinearMap.proj b : _ →ₗ[C] C)) (fun x => ⟨Set.mem_of_eq_of_mem (by ext; simp) (sub_mem (smul_mem _ (e (β a b)) (h x)) (smul_mem _ (e (β x b)) (h a))), by simp [mul_comm]⟩) rfl
  refine ⟨Δ * β a b, mul_ne_zero d z, n + 1, Fin.cons a fun i => β a b • u i - β (u i) b • a, Fin.cons (Δ • b) fun i => β a b • v i - β a (v i) • b, fun x y => ?_⟩
  have := k x y
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.flip_apply, smul_eq_mul, mul_comm (β x b)] at this ⊢
  linear_combination this
theorem isNilpotent_of_trace_mul_adjoin_eq_zero {K W : Type} [Field K] [CharZero K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] {x : End K W} (h : ∀ a ∈ Algebra.adjoin K {x}, LinearMap.trace K W (x * a) = 0) : IsNilpotent x := by
  have : IsArtinianRing (Algebra.adjoin K {x}) := IsArtinianRing.of_finite K _
  let y : Algebra.adjoin K {x} := ⟨x, Algebra.self_mem_adjoin_singleton K x⟩
  obtain ⟨m, u, e⟩ := IsArtinian.exists_pow_succ_smul_dvd y (1 : Algebra.adjoin K {x})
  simp only [smul_eq_mul, mul_one, Nat.succ_eq_add_one] at e
  have k : ∀ j, y ^ m * (y * u) ^ j = y ^ m := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← mul_assoc, ih, ← mul_assoc, ← pow_succ, e]
  have id : IsIdempotentElem ((y * u) ^ (m + 1)) := by
    have := k (m + 1)
    rw [IsIdempotentElem]
    linear_combination (y * u ^ (m + 1)) * this
  have z := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (id.map (Algebra.adjoin K {x}).val) (by
    rw [pow_succ', mul_assoc]
    exact h _ (u * (y * u) ^ m).2)
  exact ⟨m, congrArg Subtype.val ((k (m + 1)).symm.trans (by rw [show (y * u) ^ (m + 1) = 0 from Subtype.ext z, mul_zero]))⟩
variable {R S C Γ ι Λ : Type} [CommRing R] [CommRing S] [Field C] [Monoid Γ] [Fintype ι] (t : Γ → R) (e : R →+* S)
def c0L : MonoidAlgebra R Γ →ₗ[R] R := Finsupp.linearCombination R t ∘ₗ (coeffLinearEquiv R).toLinearMap
omit [Monoid Γ] in
theorem linearExtension_single_eq_mul (g a) : c0L t (single g a) = a * t g := Finsupp.linearCombination_single ..
theorem c0_lm (x) : c0L (e ∘ t) (mapRingHom Γ e x) = e (c0L t x) := by
  induction x using induction_linear with
  | zero => simp
  | add _ _ a b => simp only [map_add, a, b]
  | single => simp [linearExtension_single_eq_mul]
theorem mapRingHom_smul (a : R) (x) : mapRingHom Γ e (a • x) = e a • mapRingHom Γ e x := by ext; simp
omit [Monoid Γ] in
theorem c0_s1 : span R (Set.range fun g : Γ => single g (1 : R)) = ⊤ := eq_top_iff.2 fun x _ => by
  induction x using induction_linear with
  | zero => simp
  | add _ _ a b => exact add_mem (a trivial) (b trivial)
  | single g a => simpa using smul_mem (span R (Set.range fun g : Γ => single g (1 : R))) a (subset_span ⟨g, rfl⟩)
theorem span_range_mapRingHom_eq_top : span S (Set.range (mapRingHom Γ e)) = ⊤ := eq_top_iff.2 (c0_s1.ge.trans (span_mono (by rintro _ ⟨g, rfl⟩; exact ⟨single g 1, by simp⟩)))
variable {t} {Δ : R} {u v : ι → MonoidAlgebra R Γ}
theorem c0_tr (h : ∀ g k, t (g * k) = t (k * g)) (x y) : c0L t (x * y) = c0L t (y * x) :=
  LinearMap.congr_fun₂ (LinearMap.ext_on_range c0_s1 (f := (LinearMap.mul R _).compr₂ (c0L t)) (g := ((LinearMap.mul R _).compr₂ (c0L t)).flip) fun a => LinearMap.ext_on_range c0_s1 fun b => by
    simp [single_mul_single, linearExtension_single_eq_mul, h a]) x y
variable (q : isDualFamily (c0L t) Δ u v)
include q
theorem isDualFamily_mapRingHom : isDualFamily (c0L (e ∘ t)) (e Δ) (mapRingHom Γ e ∘ u) (mapRingHom Γ e ∘ v) := fun x y => by
  simpa using LinearMap.congr_fun₂ (LinearMap.ext_on_range (span_range_mapRingHom_eq_top e) (f := e Δ • (LinearMap.mul S _).compr₂ (c0L (e ∘ t)))
    (g := ∑ i, (c0L (e ∘ t) ∘ₗ LinearMap.mulRight S (mapRingHom Γ e (v i))).smulRight (c0L (e ∘ t) ∘ₗ LinearMap.mulLeft S (mapRingHom Γ e (u i)))) fun a => LinearMap.ext_on_range (span_range_mapRingHom_eq_top e) fun b => by
      simp [← map_mul, c0_lm, q a b]) x y
open TrivSqZeroExt in
theorem snd_form_mul_eq_zero_of_mem_fst_radical (w : R →+* DualNumber C) (n : (w Δ).fst ≠ 0) {a b} (ha : ∀ x, c0L (fst ∘ w ∘ t) (a * x) = 0) (hb : ∀ x, c0L (fst ∘ w ∘ t) (x * b) = 0) : c0L (snd ∘ w ∘ t) (a * b) = 0 := by
  have f x : (c0L (w ∘ t) x).fst = c0L (fst ∘ w ∘ t) (mapRingHom Γ (fstHom C C C).toRingHom x) := (c0_lm _ (fstHom C C C).toRingHom x).symm
  have g x : mapRingHom Γ (fstHom C C C).toRingHom (mapRingHom Γ (inlHom C C) x) = x := by ext; simp
  have s x : (c0L (w ∘ t) (mapRingHom Γ (inlHom C C) x)).snd = c0L (snd ∘ w ∘ t) x := by
    induction x using induction_linear with
    | zero => simp
    | add _ _ a b => simp only [map_add, snd_add, a, b]
    | single => simp [linearExtension_single_eq_mul]
  have := congrArg snd (isDualFamily_mapRingHom w q (mapRingHom Γ (inlHom C C) a) (mapRingHom Γ (inlHom C C) b))
  rw [← map_mul, DualNumber.snd_mul, s, snd_sum] at this
  simpa [DualNumber.snd_mul, f, map_mul, g, ha, hb, n, -AlgHom.toRingHom_eq_coe] using this
theorem c0_alg [IsDomain R] [IsNoetherianRing R] (d0 : Δ ≠ 0) (δ : Λ → Γ → R) (τ : Prop) : ∃ d ≠ 0, Δ ∣ d ∧ ∃ I : Set (MonoidAlgebra R Γ), (∀ a, ∀ s ∈ I, a * s ∈ I) ∧ ∀ e : R →+* C, e d ≠ 0 → ∀ F,
    c0H (c0L (e ∘ t)) (fun j => c0L (e ∘ δ j)) F → ∀ P ∈ F, (∀ s ∈ mapRingHom Γ e '' I, s ∈ P) ↔ (hasRankAtLeastTwo (fun j => c0L (e ∘ δ j)) F P ↔ ¬ τ) := by
  suffices ∃ d ≠ 0, Δ ∣ d ∧ ∃ I : Set (MonoidAlgebra R Γ), ∀ e : R →+* C, e d ≠ 0 → ∀ F,
      c0H (c0L (e ∘ t)) (fun j => c0L (e ∘ δ j)) F → ∀ P ∈ F, (∀ s ∈ mapRingHom Γ e '' I, s ∈ P) ↔ (hasRankAtLeastTwo (fun j => c0L (e ∘ δ j)) F P ↔ ¬ τ) by
    obtain ⟨d, a, b, I, h⟩ := this
    refine ⟨d, a, b, {s | ∃ a, ∃ r ∈ I, s = a * r}, by rintro a _ ⟨b, r, m, rfl⟩; exact ⟨_, r, m, (mul_assoc ..).symm⟩, fun e n F H P m => .trans ?_ (h e n F H P m)⟩
    simp only [Set.forall_mem_image]
    exact ⟨fun k s o => k ⟨1, s, o, (one_mul s).symm⟩, by rintro k _ ⟨a, s, o, rfl⟩; exact map_mul (mapRingHom Γ e) .. ▸ (c0_tw (H.gd P m) (k o) _).1⟩
  obtain ⟨I, h⟩ : ∃ I : Set (MonoidAlgebra R Γ), ∀ e : R →+* C, e Δ ≠ 0 → ∀ F,
      c0H (c0L (e ∘ t)) (fun j => c0L (e ∘ δ j)) F → ∀ P ∈ F, (∀ s ∈ mapRingHom Γ e '' I, s ∈ P) ↔ ¬ hasRankAtLeastTwo (fun j => c0L (e ∘ δ j)) F P := by
    refine ⟨{x | ∃ j k z z' r s t, c0m (c0L (δ j)) (c0L (δ k)) u v z z' r s t = x}, fun e n F H P m => .trans ?_ (forall_minor_mem_iff_not_hasRankAtLeastTwo H n (isDualFamily_mapRingHom e q) m (span_range_mapRingHom_eq_top e))⟩
    have E j k z z' r s t : mapRingHom Γ e (c0m (c0L (δ j)) (c0L (δ k)) u v z z' r s t) = c0m (c0L (e ∘ δ j)) (c0L (e ∘ δ k)) (mapRingHom Γ e ∘ u) (mapRingHom Γ e ∘ v) (mapRingHom Γ e z) (mapRingHom Γ e z')
        (mapRingHom Γ e r) (mapRingHom Γ e s) (mapRingHom Γ e t) := by simp only [c0m, map_sum, mapRingHom_smul, map_sub, map_mul, ← c0_lm, comp_apply]
    simp only [Set.forall_mem_image, ← E]
    exact ⟨fun k _ _ _ _ _ _ _ => k ⟨_, _, _, _, _, _, _, rfl⟩, by rintro k _ ⟨_, _, _, _, _, _, _, rfl⟩; apply k⟩
  by_cases τ
  · exact ⟨Δ, d0, dvd_rfl, I, by simpa only [‹τ›, not_true, iff_false] using h⟩
  obtain ⟨d, d1, k⟩ := valueSpan_inf_ker_off_hypersurface (C := C) ⊤ (LinearMap.pi fun j : I × _ × _ => c0L t ∘ₗ LinearMap.mulRight R (j.2.1 * j.1.1 * j.2.2) ∘ₗ Fintype.linearCombination R u)
  generalize (_ ⊓ _ : Submodule R (ι → R)) = K at k
  refine ⟨Δ * d, mul_ne_zero d0 d1, ⟨d, rfl⟩, Fintype.linearCombination R u '' K, fun e n F H P m => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at n
  have E c : mapRingHom Γ e (Fintype.linearCombination R u c) = Fintype.linearCombination C (mapRingHom Γ e ∘ u) (e ∘ c) := by simp [Fintype.linearCombination_apply, mapRingHom_smul]
  replace k := k e n.2 (LinearMap.pi fun j : I × _ × _ => c0L (e ∘ t) ∘ₗ LinearMap.mulRight C (mapRingHom Γ e (j.2.1 * j.1.1 * j.2.2)) ∘ₗ Fintype.linearCombination C (mapRingHom Γ e ∘ u)) fun c _ => funext fun j => by
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, comp_apply, ← E, ← map_mul, c0_lm]
  rw [show vs e ⊤ = ⊤ from eq_top_iff.2 ((Pi.basisFun C ι).span_eq.ge.trans (span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, trivial, funext fun j => by simp [Pi.single_apply, apply_ite e]⟩))), top_inf_eq] at k
  rw [iff_true_right ‹¬ τ›, ← not_not (a := hasRankAtLeastTwo _ _ _), ← h e n.1 F H P m, ← mem_of_trace_vanishes_iff_not_forall_mem H n.1 (isDualFamily_mapRingHom e q) m (span_range_mapRingHom_eq_top e)]
  refine .trans (b := vs e K ≤ P.comap (Fintype.linearCombination C (mapRingHom Γ e ∘ u))) ?_ (k ▸ forall_congr' fun c => imp_congr_left ?_)
  · simp only [Set.forall_mem_image, E, vs, span_le, Set.image_subset_iff]
    rfl
  · simp [funext_iff, Fintype.linearCombination_apply, Finset.sum_mul, mul_assoc]
end ProPGrothendieck.VirtuallySolubleAction
