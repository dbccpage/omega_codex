import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.DualBases
import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
namespace ArtinAllFields.CyclicPatchedModules.TangentVariation
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev Function Gal EisensteinContinuation₃ WildCollision
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {v : S.primes} (β : Bases v) {r s : ℕ}

theorem rank_le {D Γ : Type} [Group D] [TopologicalSpace D] [CompactSpace D] [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (φ : D →ₜ* Γ) (su : Surjective φ)
    (l : Fin r → D →ₜ* Multiplicative ℤ_[p]) (g : Fin r → D) (dual : ∀ i k, l i (g k) = .ofAdd (if i = k then 1 else 0)) (tors : ∀ d, IsOfFinOrder (φ d) → ∀ i, l i d = 1)
    (a : Fin s → Γ) (gen : ∀ M : Subgroup Γ, IsClosed (M : Set Γ) → (∀ x, IsOfFinOrder x → x ∈ M) → (∀ k, a k ∈ M) → ∀ x, x ∈ M) : r ≤ s := by
  obtain ⟨a, rfl⟩ := su.comp_left a
  let A : Matrix (Fin r) (Fin s) ℤ_[p] := .of fun i k => (l i (a k)).toAdd
  let η : D →* Multiplicative (Fin r → ℤ_[p]) := .mk' (fun d => .ofAdd fun i => (l i d).toAdd) fun _ _ => funext fun i => map_mul (l i) _ _
  have cl : IsClosed {d | (fun i => (l i d).toAdd) ∈ Set.range A.mulVec} :=
    (isCompact_range (continuous_const.matrix_mulVec continuous_id)).isClosed.preimage (continuous_pi fun i => continuous_toAdd.comp (l i).continuous)
  have this (k) : ∃ x, ∀ i, A.mulVec x i = if i = k then 1 else 0 := by
    obtain ⟨d, ⟨x, hx⟩, e⟩ := gen (((LinearMap.range A.mulVecLin).toAddSubgroup.toSubgroup.comap η).map φ.toMonoidHom) (cl.isCompact.image φ.continuous).isClosed
      (su.forall.2 fun d h => ⟨d, ⟨0, A.mulVec_zero.trans (funext fun i => (tors d h i).symm)⟩, rfl⟩) (fun k => ⟨a k, ⟨_, A.mulVec_single_one k⟩, rfl⟩) (φ (g k))
    refine ⟨x, fun i => (congrFun hx i).trans ?_⟩
    have := tors (d / g k) (by rw [map_div, ← e]; simp) i
    rwa [map_div, div_eq_one, dual] at this
  choose x hx using this
  simpa [show A * (Matrix.of (swap x) : Matrix (Fin s) (Fin r) ℤ_[p]) = 1 from Matrix.ext fun i k => hx k i] using (A.rank_mul_le_left (.of (swap x))).trans A.rank_le_width

theorem deg_le (f1 : F.F1) (wild : Wild v.1) : v.1.place.locDeg F.G + 1 ≤ β.h := by
  obtain ⟨B⟩ := nonempty_locBasis f1 wild
  let ι : v.1.D →ₜ* Dec v.1 := ⟨.mk' (fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩) fun _ _ => rfl, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  refine rank_le (ArtinSoluble.toCl v.1.D .univ) (toCl_surjective _ _) (fun i => (B.l i).comp ι) (fun k => ⟨(B.g k).1, (B.g k).2, (B.g k).1.2⟩) B.dual
    (fun d h => (B.tors (ι d)).1 ⟨d.2.1, show IsOfFinOrder (cl v.1.D .univ d) by rwa [cl, dif_pos d.2]⟩) (fun i => S.proj v (S.part {v} (β.u i))) fun M c t m x => ?_
  exact S.proj_incl v x ▸ β.gen (M.comap (S.proj v).toMonoidHom) (c.preimage (S.proj v).continuous) (fun _ h => t _ (MonoidHom.isOfFinOrder _ h)) m x

theorem exists_derivative_not_mem_of_good {Λ U : Type} [CommRing Λ] {S : Eis Λ U} {𝔤} (h : S.Good 𝔤) : ∃ a, S.dL a ∉ 𝔤 := by
  by_contra! k
  obtain ⟨a, b, h⟩ := h.indep
  exact h (sub_mem (𝔤.mul_mem_right _ (k a)) (𝔤.mul_mem_right _ (k b)))

end ArtinAllFields.CyclicPatchedModules.TangentVariation
