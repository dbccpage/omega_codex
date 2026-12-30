import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Measures
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.MultilinearForms
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Measure
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.Proj
open Filter Topology
open Mix (𝕌)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {𝒞 ι : Type} [CommGroup 𝒞] [TopologicalSpace 𝒞] [IsFiniteZpModule p 𝒞] [Fintype ι] [DecidableEq ι]
  {𝒢 N : ι → Type} [∀ i, CommGroup (𝒢 i)] [∀ i, TopologicalSpace (𝒢 i)] [∀ i, NormedAddCommGroup (N i)] [∀ i, NormedSpace ℂ_[p] (N i)]

theorem exists_expansion {φ : 𝒞 → ℂ_[p]} (h : IsLocallyConstant φ) : ∃ (t : Finset (Rec.Char p 𝒞)) (c : Rec.Char p 𝒞 → ℂ_[p]),
    (∀ x, φ x = ∑ θ ∈ t, c θ * θ.toC x) ∧ ∀ θ ∈ t, IsOfFinOrder θ ∧ ∀ g l, (∀ x, φ (g * x) = l * φ x) → θ.toC g = l := by
  obtain ⟨c, s, e⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ_[p] (v := fun θ : Rec.Char p 𝒞 => ⇑θ.toC)
    (s := {θ | IsOfFinOrder θ})).1 (mem_of_chars _ (fun θ f _ => by exact Submodule.subset_span ⟨θ, f, rfl⟩) h)
  replace e : ∀ x, φ x = ∑ θ ∈ c.support, c θ * θ.toC x := by simp [← e, Finsupp.linearCombination_apply, Finsupp.sum]
  refine ⟨c.support, c, e, fun θ m => ⟨s m, fun g l k => mul_left_cancel₀ (Finsupp.mem_support_iff.1 m) ?_⟩⟩
  refine linearIndependent_iff'ₛ.1 ((linearIndependent_monoidHom 𝒞 ℂ_[p]).comp (Rec.Char.toC (p := p))
    fun _ _ e => Rec.IwasawaFamilies.toC_ext (DFunLike.congr_fun e)) _ (fun θ => c θ * θ.toC g) (fun θ => c θ * l) (funext fun x => ?_) θ m
  simpa [e, Finset.mul_sum, mul_assoc, mul_left_comm l] using k x

structure IsSlice (inc : ∀ i, 𝒢 i →ₜ* 𝒞) (ret : ∀ i, C(𝒞, 𝒢 i)) (s : ∀ i, 𝒢 i →ₜ* 𝒢 i) (r : C(𝒞, 𝒞)) : Prop where
  r1 : ∀ i a x, ret i (inc i a * x) = a * ret i x
  r0 : ∀ i j a x, i ≠ j → ret i (inc j a * x) = ret i x
  idem : ∀ i g, s i (s i g) = s i g
  eq : ∀ x, r x = (∏ i, inc i (s i (ret i x)))⁻¹ * x

namespace IsSlice
variable {inc : ∀ i, 𝒢 i →ₜ* 𝒞} {ret : ∀ i, C(𝒞, 𝒢 i)} {s : ∀ i, 𝒢 i →ₜ* 𝒢 i} {r : C(𝒞, 𝒞)} (h : IsSlice inc ret s r)
include h

theorem prod_inc {A : Type} [CommMonoid A] (f : ∀ i, 𝒢 i → A) (m : ∀ i a b, f i (a * b) = f i a * f i b) (j a x) :
    ∏ i, f i (ret i (inc j a * x)) = f j a * ∏ i, f i (ret i x) := by
  simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), h.r1, m, mul_assoc]
  congr 2; exact Finset.prod_congr rfl fun i n => by rw [h.r0 _ _ _ _ (Finset.ne_of_mem_erase n)]

theorem r_inc (j a x) : r (inc j a * x) = inc j ((s j a)⁻¹ * a) * r x := by
  rw [h.eq, h.prod_inc (fun i g => inc i (s i g)) (by simp), h.eq, map_mul, map_inv, mul_inv, mul_mul_mul_comm]

theorem ret_r (i x) : s i (ret i (r x)) = 1 := by
  rw [h.eq, ← Finset.prod_inv_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← map_inv, mul_assoc, h.r1,
    Finset.prod_induction (fun j => (inc j (s j (ret j x)))⁻¹) (fun y => ∀ x, ret i (y * x) = ret i x)
      (fun a b u v x => by rw [mul_assoc, u, v]) (by simp) (s := Finset.univ.erase i)
      fun j n x => by rw [← map_inv, h.r0 _ _ _ _ (Finset.ne_of_mem_erase n).symm]]
  simp [h.idem]

variable {R : ∀ i, N i → N i → Prop} {w : ∀ i, Rec.Char p (𝒢 i) → ℤ → N i}
  (d : ∀ i, Dense (Submodule.span ℂ_[p] {α | ∃ (θ : Rec.Char p (𝒢 i)) (j : ℤ), IsLocallyConstant θ.toC ∧ ∀ θ' : Rec.Char p (𝒢 i),
    (∀ g, θ'.toC (s i g) = θ.toC (s i g)) → ∃ c : ℂ_[p], R i α (c • w i θ' j)} : Set (N i)))
  (Λ : C(𝒞, ℂ_[p]) →L[ℂ_[p]] ContinuousMultilinearMap ℂ_[p] N (𝕌 p))
  (c1 : ∀ (φ ψ : C(𝒞, ℂ_[p])) α, (∀ x, φ (r x) = ψ (r x)) → Λ φ α = Λ ψ α)
  (c2 : ∀ φ (α β : ∀ i, N i), (∀ i, R i (α i) (β i)) → Λ φ α = Λ φ β) (η : Rec.Char p 𝒞)
include d c1 c2

theorem vanish (z : ∀ θ, IsOfFinOrder θ → ∀ j : ι → ℤ, Λ (fn (η * θ)) (fun i => w i (θ.comp (inc i)) (j i)) = 0) (χ) :
    ∀ α, Λ (fn χ) α = 0 := by
  refine multi_eq_zero _ d fun α m => ?_
  choose θ j lc hθ using m
  refine clm_eq_zero ((ContinuousMultilinearMap.apply ℂ_[p] N (𝕌 p) α).comp Λ) η ((mul_left_surjective η).forall.2 fun ξ f => ?_) χ
  rw [mul_div_cancel_left] at f
  have lξ : IsLocallyConstant ξ.toC := (Z.isLocallyConstant_of_ker (χ := ξ.toMonoidHom)
    ⟨⟨ξ.toMonoidHom.ker, (Mix.PointsOnArcs.of_fin f).1⟩, fun _ => id⟩).comp fun u => algebraMap _ ℂ_[p] u.val
  obtain ⟨t, c, e, ht⟩ := exists_expansion (φ := fun x => (∏ i, (θ i).toC (s i (ret i x))) * ξ.toC (r x))
    (.mul ((congrArg IsLocallyConstant (Finset.prod_fn .univ fun i x => (θ i).toC (s i (ret i x)))).mp <|
      Finset.prod_induction (fun i x => (θ i).toC (s i (ret i x))) IsLocallyConstant (fun _ _ a b => a.mul b) .one
      fun i _ => (lc i).comp_continuous ((map_continuous (s i)).comp (ret i).continuous)) (lξ.comp_continuous r.continuous))
  refine (c1 _ (∑ θ ∈ t, c θ • fn (η * θ)) α fun x => ?_).trans ?_
  · have := e (r x)
    simp only [h.eq (r x), h.ret_r, map_one, Finset.prod_const_one, inv_one, one_mul] at this
    simp [this, Finset.mul_sum, mul_left_comm]
  rw [map_sum, ContinuousMultilinearMap.sum_apply]
  refine Finset.sum_eq_zero fun θ' m => ?_
  choose b hb using fun i => hθ i (θ'.comp (inc i)) fun g => (ht θ' m).2 (inc i (s i g)) _ fun x => by
    rw [h.prod_inc (fun i g => (θ i).toC (s i g)) (by simp), h.r_inc, h.idem]; simp [mul_assoc]
  rw [c2 _ _ _ hb, ContinuousMultilinearMap.map_smul_univ, Λ.map_smul, ContinuousMultilinearMap.smul_apply, z _ (ht θ' m).1,
    smul_zero, smul_zero]

theorem invariant (S : ∀ i, N i →L[ℂ_[p]] N i) (hS : ∀ i α β, R i α β → R i (S i α) (S i β)) {i₀} {π : 𝒢 i₀} (hπ : s i₀ π = 1)
    (z : ∀ θ, IsOfFinOrder θ → ∀ j : ι → ℤ, (η * θ).toC (inc i₀ π) • Λ (fn (η * θ)) (fun i => S i (w i (θ.comp (inc i)) (j i))) =
      Λ (fn (η * θ)) fun i => w i (θ.comp (inc i)) (j i)) (χ : Rec.Char p 𝒞) (α : ∀ i, N i) :
    χ.toC (inc i₀ π) • Λ (fn χ) (fun i => S i (α i)) = Λ (fn χ) α := by
  obtain ⟨Λ', e⟩ := exists_diff Λ (ContinuousMap.compCLM ℂ_[p] ℂ_[p] (.mulLeft (inc i₀ π))) S
  have k : ∀ (χ : Rec.Char p 𝒞) α, Λ' (fn χ) α = 0 ↔ χ.toC (inc i₀ π) • Λ (fn χ) (fun i => S i (α i)) = Λ (fn χ) α := fun χ α => by
    rw [e, sub_eq_zero, show ContinuousMap.compCLM ℂ_[p] ℂ_[p] (.mulLeft (inc i₀ π)) (fn χ) = χ.toC (inc i₀ π) • fn χ by ext; simp,
      Λ.map_smul, ContinuousMultilinearMap.smul_apply]
  refine (k ..).1 (h.vanish d Λ' (fun φ ψ α q => ?_) (fun φ α β q => ?_) η (fun θ f j => (k ..).2 (z θ f j)) χ α)
  · rw [e, e, c1 _ _ α q, sub_left_inj]
    exact c1 _ _ _ fun x => by simpa [h.r_inc, hπ] using q (inc i₀ π * x)
  · rw [e, e, c2 _ _ _ q, c2 _ _ _ fun i => hS i _ _ (q i)]

end IsSlice
end ArtinSoluble.C.Zeta.Flip.Proj
