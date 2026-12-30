import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models
import Gln.AnabelianGeometry.Foundations.Curves.Models.DivisorStatements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace AntiInvariantDescent

variable {k Ω Fk : Type} [Field k] [Field Ω] [Algebra k Ω] [Field Fk] [Algebra k Fk]

theorem mem_functionsOver_iff_exists (M : CurveModelData k Ω Fk) (hM : M.ok) (f : M.C.F) :
    f ∈ M.C.FunctionSubfieldOver (k0 k k Ω) ↔ ∃ z, M.j z = f := by
  rw [hM.2.2.2.2.1]
  rfl

theorem desc (M : CurveModelData k Ω Fk) (hM : M.ok) (γ : M.C.F ≃ₐ[Ω] M.C.F) (hγ : γ ∈ RationalAutomorphisms k M.C) :
    ∃ ω : Fk ≃ₐ[k] Fk, ∀ z, M.j (ω z) = γ (M.j z) := by
  have hex : ∀ z, ∃ z₁, M.j z₁ = γ (M.j z) := fun z =>
    (mem_functionsOver_iff_exists M hM _).1 ((hγ _).1 ((mem_functionsOver_iff_exists M hM _).2 ⟨z, rfl⟩))
  have hex' : ∀ z, ∃ z₁, M.j z₁ = γ.symm (M.j z) := fun z =>
    (mem_functionsOver_iff_exists M hM _).1 ((hγ _).2 (by rw [γ.apply_symm_apply]; exact (mem_functionsOver_iff_exists M hM _).2 ⟨z, rfl⟩))
  choose f hf using hex
  choose f' hf' using hex'
  have hj := M.j.injective
  refine ⟨AlgEquiv.ofRingEquiv (f := {
    toFun := f, invFun := f',
    left_inv := fun z => hj (by rw [hf', hf, γ.symm_apply_apply]),
    right_inv := fun z => hj (by rw [hf, hf', γ.apply_symm_apply]),
    map_mul' := fun x y => hj (by rw [hf, map_mul, map_mul, map_mul, hf, hf]),
    map_add' := fun x y => hj (by rw [hf, map_add, map_add, map_add, hf, hf]) }) ?_, ?_⟩
  · intro c
    apply hj
    change M.j (f (algebraMap k Fk c)) = M.j (algebraMap k Fk c)
    rw [hf, hM.2.2.1 c, γ.commutes]
  · intro z
    exact hf z

theorem place_push (M : CurveModelData k Ω Fk) (hM : M.ok) (γ : M.C.F ≃ₐ[Ω] M.C.F) (ω : Fk ≃ₐ[k] Fk)
    (hω : ∀ z, M.j (ω z) = γ (M.j z)) (v : B.HPlace k Fk) :
    M.e (B.HPlace.push (kaA ω) v) = B.HPlace.push (ka γ) (M.e v) := by
  have he := hM.2.2.2.2.2.1
  have hv : (M.e v).1.comap M.j = v.1 := (he v (M.e v)).1 rfl
  have hr : (γ.symm.toRingEquiv.toRingHom).comp M.j = M.j.comp ω.symm.toRingEquiv.toRingHom := by
    ext z
    have := hω (ω.symm z)
    rw [ω.apply_symm_apply] at this
    change γ.symm (M.j z) = M.j (ω.symm z)
    rw [this, γ.symm_apply_apply]
  refine ((he (B.HPlace.push (kaA ω) v) (B.HPlace.push (ka γ) (M.e v))).2 ?_).symm
  change ((M.e v).1.comap (ka γ).σ.symm.toRingHom).comap M.j =
    v.1.comap (kaA ω).σ.symm.toRingHom
  rw [ValuationSubring.comap_comap, ← hv, ValuationSubring.comap_comap]
  congr 1

theorem md_push_eq_push_md (M : CurveModelData k Ω Fk) (hM : M.ok) (γ : M.C.F ≃ₐ[Ω] M.C.F) (ω : Fk ≃ₐ[k] Fk)
    (hω : ∀ z, M.j (ω z) = γ (M.j z)) (D : B.HDiv k Fk) :
    M.md (B.HDiv.push (kaA ω) D) = B.HDiv.push (ka γ) (M.md D) := by
  unfold CurveModelData.md B.HDiv.push
  simp only [Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext v
  exact place_push M hM γ ω hω v

theorem anti_desc (hB2 : B2) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) (M : CurveModelData k Ω Fk) (hM : M.ok)
    (γ : M.C.F ≃ₐ[Ω] M.C.F) (ω : Fk ≃ₐ[k] Fk) (hω : ∀ z, M.j (ω z) = γ (M.j z)) (X : B.HDiv k Fk)
    (h : B.HDiv.push (ka γ) (M.md X) + M.md X ∈ B.Prin Ω M.C.F) :
    B.Pic.push (kaA ω) (QuotientAddGroup.mk X) = -(QuotientAddGroup.mk X : B.Pic k Fk) := by
  have h1 : M.md (B.HDiv.push (kaA ω) X + X) ∈ B.Prin Ω M.C.F := by
    have e : M.md (B.HDiv.push (kaA ω) X + X) = M.md (B.HDiv.push (kaA ω) X) + M.md X :=
      (Finsupp.mapDomain.addMonoidHom M.e).map_add _ _
    rw [e, md_push_eq_push_md M hM γ ω hω]
    exact h
  have h2 := hB2 p k Ω hp hU Fk M hM _ h1
  change QuotientAddGroup.mk (B.HDiv.push (kaA ω) X) = _
  rw [eq_neg_iff_add_eq_zero, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
  exact h2

end AntiInvariantDescent

end PadicSections.G.Mv
