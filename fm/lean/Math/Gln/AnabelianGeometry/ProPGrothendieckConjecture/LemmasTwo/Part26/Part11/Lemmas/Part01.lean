import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part33

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Module Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)} {𝓘 : Set (Set P)}
theorem exists_marked_layer_conj_representation (x : IsGaloisExtensionByGroup j π) (hI : ∀ e : E, ∀ x ∈ ⋃₀ 𝓘, e * j x * e⁻¹ ∈ j '' ⋃₀ 𝓘) (O : OpenSubgroup P) : ∃ (N : Subgroup E) (Δ : Subgroup N) (_ : Δ.Normal) (H : Submodule ℂ_[p] (O → ℂ_[p])) (ϖ : N ⧸ Δ → κ → κ) (η : N ⧸ Δ →* End ℂ_[p] H),
    (∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) ∧ (∀ e, e ∈ Δ ↔ ∃ x : O, j x = e.1) ∧ (H : Set (O → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ 𝓘} ∧ (∀ e : N, ϖ e = π e) ∧
    ∀ (e : N) (l : H) (x y : O), j y = e * j x * e.1⁻¹ → (η e l).1 y = l.1 x := by
  obtain ⟨ac, ks, kc⟩ := k_act x
  have inj := x.2.1
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have c0 : ∀ e, (∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) ↔ ∀ x ∈ O, ac e x ∈ O := fun e => ⟨fun h x m => by
    obtain ⟨y, k⟩ := h ⟨x, m⟩
    rw [← ks] at k
    exact inj k ▸ y.2, fun h x => ⟨⟨_, h x x.2⟩, ks e x⟩⟩
  let N : Subgroup E :=
    { carrier := {e | ∀ x ∈ O, ac e x ∈ O}
      mul_mem' := fun a b x m => by rw [map_mul]; exact a _ (b x m)
      one_mem' := fun x m => by simpa using m
      inv_mem' := fun a => by rw [Set.mem_ofPred, map_inv]; exact mulAut_inv_mem_of_finite_index O.toSubgroup O.toSubgroup.index_ne_zero_of_finite _ a }
  let Δ : Subgroup N := (O.toSubgroup.map j).subgroupOf N
  have hΔ : ∀ e, e ∈ Δ ↔ ∃ x : O, j x = e.1 := fun e => ⟨fun ⟨x, m, k⟩ => ⟨⟨x, m⟩, k⟩, fun ⟨x, k⟩ => ⟨x, x.2, k⟩⟩
  have nΔ : Δ.Normal := ⟨fun e m a => (hΔ _).2 (by
    obtain ⟨x, k⟩ := (hΔ _).1 m
    exact ⟨⟨_, a.2 x x.2⟩, by rw [ks, k]; rfl⟩)⟩
  let c : N → O → O := fun e x => ⟨ac e.1 x.1, e.2 x x.2⟩
  let H := additiveMapsSubmodule p {x : O | x.1 ∈ ⋃₀ 𝓘}
  have hc : ∀ e, ∀ l ∈ H, LinearMap.funLeft ℂ_[p] ℂ_[p] (c e) l ∈ H := fun e l m =>
    ⟨m.1.comp (Continuous.subtype_mk (kc.comp (continuous_const.prodMk continuous_subtype_val)) _), fun x y => by
      show l (c e (x * y)) = l (c e x) + l (c e y)
      rw [← m.2.1]; exact congrArg l (Subtype.ext (map_mul _ _ _)), fun x k => m.2.2 _ (by
      obtain ⟨z, a, b⟩ := hI e.1 x.1 k
      rw [← ks] at b
      show ac e.1 x.1 ∈ ⋃₀ 𝓘
      exact inj b ▸ a)⟩
  have ci : ∀ (e : N) (y : O), j (c e⁻¹ y) = e.1⁻¹ * j y * e.1 := fun e y => by
    show j (ac (e.1)⁻¹ y.1) = _
    rw [ks, inv_inv]
  let η₀ : N →* End ℂ_[p] H :=
    { toFun := fun e => (LinearMap.funLeft _ _ (c e⁻¹)).restrict (hc e⁻¹)
      map_one' := LinearMap.ext fun l => Subtype.ext (funext fun x => congrArg l.1 (Subtype.ext (by simp [c])))
      map_mul' := fun a b => LinearMap.ext fun l => Subtype.ext (funext fun x => congrArg l.1 (Subtype.ext (by simp [c, map_mul]))) }
  refine ⟨N, Δ, nΔ, H, fun q => QuotientGroup.lift Δ (π.comp N.subtype) (fun e m => ?_) q, QuotientGroup.lift Δ η₀ fun e m => ?_, fun e => (c0 e).symm, hΔ, rfl, fun e => rfl, fun e l x y k => ?_⟩
  · obtain ⟨y, k⟩ := (hΔ e).1 m
    exact x.2.2.2.2.ge ⟨y, k⟩
  · obtain ⟨x, k⟩ := (hΔ e).1 m
    refine LinearMap.ext fun l => Subtype.ext (funext fun y => ?_)
    show l.1 (c e⁻¹ y) = l.1 y
    rw [show c e⁻¹ y = x⁻¹ * y * x⁻¹⁻¹ from Subtype.ext (inj ((ci e y).trans (by simp [← k])))]
    exact conj_invariant_of_hasTopPowerWeightCofinally l.2 _ _
  · show l.1 (c e⁻¹ y) = l.1 x
    exact congrArg l.1 (Subtype.ext (inj ((ci e y).trans (by simp [k, mul_assoc]))))
theorem hc_insert_one {G : Type} [Group G] [TopologicalSpace G] (S : Set G) : AbsoluteGenusZero.PadicComplexHoms p (insert 1 S) = AbsoluteGenusZero.PadicComplexHoms p S :=
  Set.ext fun _ => ⟨fun h => ⟨h.1, h.2.1, fun x m => h.2.2 x (Set.mem_insert_of_mem _ m)⟩, fun h => ⟨h.1, h.2.1, fun x m => m.elim (fun e => e ▸ lq_one h) (h.2.2 x)⟩⟩
theorem map_eq_zero_of_mem_closure_subgroup_closure {G Q : Type} [Group G] [TopologicalSpace G] [T2Space G] [Group Q] [TopologicalSpace Q] [CompactSpace Q] (ι : Q →* G) (ιc : Continuous ι) (ιi : Injective ι) (A : Set G)
    (hA : ∀ u ∈ A, ∃ x, ι x = u) {l : Q → ℂ_[p]} (h : l ∈ AbsoluteGenusZero.PadicComplexHoms p (ι ⁻¹' A)) {x : Q} (m : ι x ∈ closure (Subgroup.closure A : Set G)) : l x = 0 := by
  let Z : Subgroup Q :=
    { carrier := {x | l x = 0}
      mul_mem' := fun {a b} ha hb => by rw [Set.mem_ofPred, h.2.1, show l a = 0 from ha, show l b = 0 from hb, add_zero]
      one_mem' := lq_one h
      inv_mem' := fun {a} ha => by rw [Set.mem_ofPred, lq_inv h, show l a = 0 from ha, neg_zero] }
  have cZ : IsClosed (Z : Set Q) := isClosed_singleton.preimage h.1
  have cM : IsClosed ((Z.map ι : Subgroup G) : Set G) := by rw [Subgroup.coe_map]; exact (cZ.isCompact.image ιc).isClosed
  obtain ⟨z, hz, e⟩ := closure_minimal ((Subgroup.closure_le (Z.map ι)).2 fun u hu => by
    obtain ⟨y, rfl⟩ := hA u hu
    exact ⟨y, h.2.2 y hu, rfl⟩) cM m
  exact ιi e ▸ hz
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
