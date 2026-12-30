import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.BoundaryHecke
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.StageRings
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Theta
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.KatzOperator
open Sh _root_.ArtinAllFields.Cx Ch Sh.PatchedKunneth.Bd
variable {p : ℕ} [Fact p.Prime] (n n' : ℕ) [NeZero n] [NeZero n'] {K W : Type} [Field K] [NumberField K] [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] {X : Side p K} (κ : X.KroneckerData W)

theorem lin_zeta {R A V : Type} [CommRing R] [CommRing A] [Algebra ℤ_[p] R] [Algebra ℤ_[p] A] [AddCommGroup V] [Module A V] (φ : R →+* A) {S T} {c : Ker n n K R} {la}
    (h : X.IsStdZ T c la) (le : S ⊆ T) (π : Submodule A (GA K n → V)) {𝒜} (su : X.IsSupp S 𝒜) :
    ((Oper.zeta X S T c la).push φ S).lin π 𝒜 = X.zeta T (φ ∘ c ·) (φ ∘ la) _ ∧ ∀ r : R, ((r • Oper.zeta X S T c la).push φ S).lin π 𝒜 = φ r • X.zeta T (φ ∘ c ·) (φ ∘ la) _ := by
  have e (r : R) (Z : Oper n R X S) : (r • Z).push φ S = φ r • Z.push φ S := by
    rw [Algebra.smul_def, Algebra.smul_def, ← Oper.push_algebraMap φ le_rfl]; exact (Oper.pushHom φ le_rfl).map_mul _ _
  refine ⟨?_, fun r => ?_⟩
  · rw [Oper.zeta_push h le φ le_rfl, lin_eq _ _ su, Oper.chainMap_zeta_of_isStd (ExactFreeChains.isStdZ_map h φ) le]
  · rw [e, Oper.zeta_push h le φ le_rfl, lin_eq _ _ su, map_smul, Oper.chainMap_zeta_of_isStd (ExactFreeChains.isStdZ_map h φ) le]; rfl

theorem move {A M M' P : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M'] [AddCommGroup P] [Module A P] {t : M →ₗ[A] M'}
    {f : ℕ → Module.End A M} {f' : ℕ → Module.End A M'} (h : ∀ a, f' a ∘ₗ t = t ∘ₗ f a) (g : ℕ → Module.End A P) (r : A) (len z) :
    (∑ a ∈ Finset.range len, TensorProduct.map (r • f' a) (g a)) (t.rTensor P z) = t.rTensor P ((r • ∑ a : Fin len, TensorProduct.map (f a) (g a)) z) := by
  simp [Finset.sum_range, TensorProduct.map_smul_left, Finset.smul_sum, h]

theorem hasBd_katz : ∃ (w : Wˣ) (u : Bool → ℤ_[p]ˣ), ∀ b (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Algebra W R], IsNilpotent (p : R) → ∀ S T, IsLev p T → S ⊆ T →
    ∀ len (la : (Af K)ˣ → R) (la₁ la₂ : ℕ → (Af K)ˣ → R), IsClassFn T la → (∀ a, IsClassFn T (la₁ a) ∧ IsClassFn T (la₂ a)) →
    (∀ x y, la (x * y) = ∑ a ∈ Finset.range len, la₁ a x * la₂ a y) → ∀ 𝒵₁ 𝒵₂, (Oper.zeta X S T (StageRingComparison.ker (n + n') R κ) la).HasBd b 𝒵₁ 𝒵₂ len
      (fun a => algebraMap W R ((u b).val • w.val) • Oper.zeta X S T (StageRingComparison.ker n R κ) (la₁ a)) fun a => Oper.zeta X S T (StageRingComparison.ker n' R κ) (la₂ a) := by
  obtain ⟨w, u, H⟩ := EF.Op.Bd.boundary_katz n n' κ
  have un : IsUnit (IsLocalRing.residue W w) := (H _ (Ideal.Quotient.mkₐ ℤ_[p] (IsLocalRing.maximalIdeal W))
    ⟨1, (pow_one _).trans (Ideal.Quotient.eq_zero_iff_mem.2 ((IsCoef.maximalIdeal_eq (O := W)).ge (Ideal.mem_span_singleton_self _)))⟩).1
  obtain ⟨w, rfl⟩ := un.of_map
  refine ⟨w, u, ?_⟩
  rintro b R _ _ _ nil S T lev le len la la₁ la₂ cl cls sum _ _ A V V₁ V₂ _ _ _ _ _ _ _ _ φ π σ μ π₀ π₁ π₂ _ st pr rfl t - - e i F hF
  have su (E) : X.IsSupp S (X.allow S (Face.types n n' E)) := X.isSupp_allow st.lev
  have su₀ : X.IsSupp S ∅ := fun _ h => h.elim
  have z (N) [NeZero N] {la} (h : IsClassFn T la) : X.IsStdZ T (StageRingComparison.ker N R κ) la := Side.isStdZ lev nil (StageRingComparison.isKernel κ nil) h
  rw [(lin_zeta _ φ (z _ cl) le π (su _)).1] at hF
  obtain rfl : F = X.zeta T (φ ∘ StageRingComparison.ker _ R κ ·) (φ ∘ la) _ := cancel <| hF.trans <| by
    have := (ExactFreeChains.isStdZ_map (z _ cl) φ).natural ((Side.IsPair.rel π _ _ (su ∅) (su {b})).mono le lev.finite isLv_congruence_group) (ExactFreeChains.isOrd le lev ⟨V, π, _, su {b}⟩) le (φ := fun f => f 1)
    rw [show locOp S (fun f : GA K (n + n') → V => f 1) = id by ext; simp [locOp]] at this
    exact this (isMap_in π _) (isMap_in π _)
  let ψ : W →ₐ[ℤ_[p]] A := ⟨φ.comp (algebraMap W R), EndMap.map_padic st.nil _⟩
  have h := (H A ψ st.nil).2 b V V₁ V₂ π σ μ π₁ π₂ S T st pr lev le (Fin len) (φ ∘ la) (fun a => φ ∘ la₁ a) (fun a => φ ∘ la₂ a) (Pat.cls_comp cl φ)
    (fun a => ⟨Pat.cls_comp (cls a).1 φ, Pat.cls_comp (cls a).2 φ⟩) fun x y => by simp [sum, Finset.sum_range]
  have ce (f : Aˣ → A) : IsClassFn T fun x => f (eps p .univ A x ^ n') := Pat.cls_mono (Pat.cls_comp st.isClassFn_tw f) le lev.finite
  have tw (a) : X.zeta T (φ ∘ StageRingComparison.ker n R κ ·) (φ ∘ la₁ a) (Face.low X S π₀) ∘ₗ (Face.low X S π₁).map _ id (Face.tw n' A X) =
      (Face.low X S π₁).map _ id (Face.tw n' A X) ∘ₗ X.zeta T (φ ∘ StageRingComparison.ker n R κ ·) (fun x => (eps p .univ A x⁻¹ : A) ^ n' * φ (la₁ a x)) _ := by
    have c : IsClassFn T fun x => (eps p .univ A x⁻¹ : A) ^ n' * φ (la₁ a x) := by
      simpa only [MonoidHom.map_inv, ← Units.val_pow_eq_pow_val, inv_pow] using Pat.cls_comp₂ (ce fun u => u⁻¹.val) (cls a).1 (· * φ ·)
    have := X.zeta_twist (χ := (Units.coeHom A).comp (eps p .univ A ^ n')) (Side.isStdZ lev st.nil (ExactFreeChains.isStdZ_map (z n cl) φ).ker c) (ExactFreeChains.isOrd le lev ⟨V₁, π₀, ∅, su₀⟩)
      (ExactFreeChains.isOrd le lev ⟨V₁, π₁, ∅, su₀⟩) (ce Units.val) (Face.isMap_tw st.isClassFn_tw fun _ m => t.1 m)
    rwa [show (fun x => (eps p .univ A x⁻¹ : A) ^ n' * φ (la₁ a x)) * ⇑((Units.coeHom A).comp (eps p .univ A ^ n')) = φ ∘ la₁ a from funext fun x => by
      change _ * _ * (eps p .univ A x : A) ^ n' = _
      rw [mul_right_comm, ← mul_pow, MonoidHom.map_inv, Units.inv_mul, one_pow, one_mul]; rfl] at this
  simp only [fun a => (lin_zeta n φ (z _ (cls a).1) le π₀ su₀).2, fun a => (lin_zeta n' φ (z _ (cls a).2) le π₂ su₀).1]
  rw [show φ (algebraMap W R ((u b).val • w.val)) = (u b).val • ψ w from map_smul ψ _ _]
  exact ((h.left (Face.isEquiv_tw (X := X) (π₂ := π₂) st.isClassFn_tw t).1).cast (add_zero _)).trans
    (.of_eq fun x => (move tw (fun a => X.zeta T (φ ∘ StageRingComparison.ker n' R κ ·) (φ ∘ la₂ a) _) _ _ _).symm)

end ArtinAllFields.EF.MC.MainConjecturePropagation.KatzOperator
