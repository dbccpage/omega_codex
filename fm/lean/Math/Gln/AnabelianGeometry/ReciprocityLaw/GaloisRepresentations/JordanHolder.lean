import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
open Matrix Module

variable {K : Type} [Field K] [NumberField K] {ℓ m n N : ℕ} [Fact ℓ.Prime]

namespace Series

theorem charpoly_eq_mul {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] (V : Submodule k M) (f : M →ₗ[k] M) (h : V ≤ V.comap f) :
    f.charpoly = (f.restrict (p := V) (q := V) h).charpoly * (V.mapQ V f h).charpoly := by
  let a := finBasis k V
  let c := finBasis k (M ⧸ V)
  let b := a.sumQuot c
  suffices LinearMap.toMatrix b b f = fromBlocks (LinearMap.toMatrix a a (f.restrict h))
      (LinearMap.toMatrix b b f).toBlocks₁₂ 0 (LinearMap.toMatrix c c (V.mapQ V f h)) by
    rw [← f.charpoly_toMatrix b, this, charpoly_fromBlocks_zero₂₁, LinearMap.charpoly_toMatrix,
      LinearMap.charpoly_toMatrix]
  ext (i | i) (j | j)
  · simp only [b, Basis.sumQuot_inl, fromBlocks_apply₁₁, LinearMap.toMatrix_apply]
    apply Basis.sumQuot_repr_inl_of_mem
  · rfl
  · simp only [b, Basis.sumQuot_inl, fromBlocks_apply₂₁, LinearMap.toMatrix_apply]
    exact Basis.sumQuot_repr_inr_of_mem a c _ (h (a j).2) i
  · simp only [b, LinearMap.toMatrix_apply, Basis.sumQuot_repr_inr, fromBlocks_apply₂₂]
    rw [← Basis.sumQuot_inr a c j]
    rfl

def toRepresentation (t : AbelianCuspForms.Rep K ℓ N) :
    Representation (PadicAlgCl ℓ) (GaloisGroup K) (Fin N → PadicAlgCl ℓ) where
  toFun σ := (t σ).val.mulVecLin
  map_one' := LinearMap.ext fun x => by simp
  map_mul' σ τ := LinearMap.ext fun x => by simp

theorem continuous_coefficient (t : AbelianCuspForms.Rep K ℓ N) (x : Fin N → PadicAlgCl ℓ)
    (φ : Dual (PadicAlgCl ℓ) (Fin N → PadicAlgCl ℓ)) : Continuous fun σ => φ ((t σ).val *ᵥ x) :=
  φ.continuous_on_pi.comp ((Units.continuous_val.comp (map_continuous t)).matrix_mulVec continuous_const)

theorem exists_coordinates {M : Type*} [AddCommGroup M] [Module (PadicAlgCl ℓ) M]
    [FiniteDimensional (PadicAlgCl ℓ) M] (ρ : Representation (PadicAlgCl ℓ) (GaloisGroup K) M)
    (hn : finrank (PadicAlgCl ℓ) M = n)
    (hρ : ∀ (x : M) (φ : Dual (PadicAlgCl ℓ) M), Continuous fun σ => φ (ρ σ x)) :
    ∃ (s : AbelianCuspForms.Rep K ℓ n) (e : M ≃ₗ[PadicAlgCl ℓ] (Fin n → PadicAlgCl ℓ)),
      (∀ σ x, e (ρ σ x) = (s σ).val *ᵥ e x) ∧ ∀ σ, (s σ).val.charpoly = (ρ σ).charpoly := by
  let b := finBasisOfFinrankEq (PadicAlgCl ℓ) M hn
  let f : GaloisGroup K →* Matrix (Fin n) (Fin n) (PadicAlgCl ℓ) :=
    { toFun σ := LinearMap.toMatrix b b (ρ σ)
      map_one' := by simp
      map_mul' σ τ := by rw [map_mul, LinearMap.toMatrix_mul] }
  have hf : Continuous f := continuous_matrix fun i j =>
    (hρ (b j) (b.coord i)).congr fun σ => (LinearMap.toMatrix_apply b b (ρ σ) i j).symm
  exact ⟨⟨f.toHomUnits, Units.continuous_iff.2 ⟨hf, hf.comp continuous_inv⟩⟩, b.equivFun,
    fun σ x => (LinearMap.toMatrix_mulVec_repr b b (ρ σ) x).symm,
    fun σ => (ρ σ).charpoly_toMatrix b⟩

theorem isSubquotient_refl (t : AbelianCuspForms.Rep K ℓ N) : IsSubquotient t t :=
  ⟨⊤, .id, fun _ _ _ => trivial, Submodule.map_id _, fun _ _ _ => rfl⟩

theorem isSubquotient_trans {r : AbelianCuspForms.Rep K ℓ m} {s : AbelianCuspForms.Rep K ℓ n}
    {t : AbelianCuspForms.Rep K ℓ N} (hr : IsSubquotient r s) (hs : IsSubquotient s t) :
    IsSubquotient r t := by
  obtain ⟨W, p, hW, hp, hpr⟩ := hr
  obtain ⟨V, q, hV, hq, hqs⟩ := hs
  refine ⟨V ⊓ W.comap q, p ∘ₗ q, fun σ x hx => ⟨hV σ x hx.1, ?_⟩, ?_, fun σ x hx => ?_⟩
  · change q _ ∈ W
    rw [hqs σ x hx.1]
    exact hW σ _ hx.2
  · rw [Submodule.map_comp, ← Submodule.map_inf_eq_map_inf_comap, hq, top_inf_eq, hp]
  · rw [LinearMap.comp_apply, hqs σ x hx.1]
    exact hpr σ _ hx.2

theorem eq_one_of_isSubquotient {s : AbelianCuspForms.Rep K ℓ n} {t : AbelianCuspForms.Rep K ℓ N}
    (h : IsSubquotient s t) {σ : GaloisGroup K} (hσ : t σ = 1) : s σ = 1 := by
  obtain ⟨V, p, -, hp, hps⟩ := h
  refine Units.ext (ext_iff_mulVec.2 fun y => ?_)
  obtain ⟨x, hx, rfl⟩ : y ∈ V.map p := hp ▸ Submodule.mem_top
  simp [← hps σ x hx, hσ]

theorem exists_sub_quotient (t : AbelianCuspForms.Rep K ℓ N)
    {V : Submodule (PadicAlgCl ℓ) (Fin N → PadicAlgCl ℓ)} (hV : AbelianCuspForms.Stable t V) :
    ∃ (s : AbelianCuspForms.Rep K ℓ (finrank (PadicAlgCl ℓ) V))
      (q : AbelianCuspForms.Rep K ℓ (N - finrank (PadicAlgCl ℓ) V)), IsSubquotient s t ∧ IsSubquotient q t ∧
      ∀ σ, (t σ).val.charpoly = (s σ).val.charpoly * (q σ).val.charpoly := by
  have h (σ) : V ≤ V.comap (toRepresentation t σ) := hV σ
  obtain ⟨s, e, he, hs⟩ := exists_coordinates ((toRepresentation t).subrepresentation V h) rfl
    fun x φ => by
      obtain ⟨ψ, rfl⟩ := LinearMap.exists_extend φ
      exact continuous_coefficient t x ψ
  obtain ⟨q, f, hf, hq⟩ := exists_coordinates (n := N - finrank (PadicAlgCl ℓ) V)
    ((toRepresentation t).quotient V h) (by simp [Submodule.finrank_quotient]) fun x φ => by
      obtain ⟨x, rfl⟩ := V.mkQ_surjective x
      exact continuous_coefficient t x (φ ∘ₗ V.mkQ)
  obtain ⟨p, hp⟩ := e.toLinearMap.exists_extend
  replace hp (x) (hx : x ∈ V) : p x = e ⟨x, hx⟩ := LinearMap.congr_fun hp ⟨x, hx⟩
  refine ⟨s, q, ⟨V, p, hV, ?_, fun σ x hx => ?_⟩,
    ⟨⊤, f.toLinearMap ∘ₗ V.mkQ, fun _ _ _ => trivial, ?_, fun σ x _ => hf σ (V.mkQ x)⟩, fun σ => ?_⟩
  · exact eq_top_iff.2 fun y _ => ⟨_, (e.symm y).2, (hp _ _).trans (e.apply_symm_apply y)⟩
  · rw [hp x hx, hp _ (hV σ x hx)]
    exact he σ ⟨x, hx⟩
  · rw [Submodule.map_top, LinearMap.range_eq_top]
    exact f.surjective.comp V.mkQ_surjective
  · rw [hs, hq, ← charpoly_mulVecLin]
    exact charpoly_eq_mul V _ (h σ)

theorem exists_factors (t : AbelianCuspForms.Rep K ℓ N) : ∃ L : List (Σ n, AbelianCuspForms.Rep K ℓ n),
    (∀ s ∈ L, AbelianCuspForms.Irreducible s.2 ∧ IsSubquotient s.2 t) ∧
    ∀ σ, (t σ).val.charpoly = (L.map fun s => (s.2 σ).val.charpoly).prod := by
  induction N using Nat.strong_induction_on with | _ N ih => ?_
  obtain rfl | hN := N.eq_zero_or_pos
  · exact ⟨[], by simp, by simp⟩
  by_cases ht : ∀ V, AbelianCuspForms.Stable t V → V = ⊥ ∨ V = ⊤
  · exact ⟨[⟨N, t⟩], List.forall_mem_singleton.2 ⟨⟨hN, ht⟩, isSubquotient_refl t⟩, by simp⟩
  push Not at ht
  obtain ⟨V, hV, hbot, htop⟩ := ht
  obtain ⟨s, q, hs, hq, h⟩ := exists_sub_quotient t hV
  obtain ⟨L, hL, hLs⟩ := ih _ (by simpa using Submodule.finrank_lt htop) s
  obtain ⟨M, hM, hMq⟩ := ih _ (Nat.sub_lt hN (Submodule.one_le_finrank_iff.2 hbot)) q
  refine ⟨L ++ M, List.forall_mem_append.2 ⟨?_, ?_⟩, fun σ => ?_⟩
  · exact fun r hr => ⟨(hL r hr).1, isSubquotient_trans (hL r hr).2 hs⟩
  · exact fun r hr => ⟨(hM r hr).1, isSubquotient_trans (hM r hr).2 hq⟩
  · rw [h, hLs, hMq, List.map_append, List.prod_append]

end Series

theorem jordanHolder : JordanHolder := by
  intro K _ _ ℓ N _ t
  obtain ⟨L, hL, h⟩ := Series.exists_factors t
  exact ⟨L.length, fun i => L[i].1, fun i => L[i].2, fun i => hL _ (List.getElem_mem _),
    fun σ => (h σ).trans (Fin.prod_univ_fun_getElem L _).symm⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
