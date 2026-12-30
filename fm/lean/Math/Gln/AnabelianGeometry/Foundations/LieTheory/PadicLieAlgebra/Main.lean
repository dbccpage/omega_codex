import Gln.AnabelianGeometry.Foundations.LieTheory.PadicLieAlgebra.SL2Brackets
import Gln.AnabelianGeometry.Foundations.LieTheory.PadicLieAlgebra.InvariantIdeal
import Gln.AnabelianGeometry.Foundations.LieTheory.TraceForm.DerivedSeries
import Gln.AnabelianGeometry.Foundations.LieTheory.TraceForm.PerfectLieAlgebra

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Module LinearMap Matrix

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem lieProjectionObstructionFinite_holds : LieProjectionObstructionFinite := by
  unfold LieProjectionObstructionFinite
  intro p _ F F0 _ _ _ _ _ n gg pr hE hF K' hK S1 S2
  have hKinv : ∀ k ∈ K', ∀ X : gg, ∃ hX : (↑(k⁻¹) : Matrix (Fin n) (Fin n) F) * X * (k : Matrix (Fin n) (Fin n) F) ∈ gg,
      pr ⟨_, hX⟩ = pr X := by
    intro k hk X
    obtain ⟨Y, hY⟩ := exists_conj_eq_of_conj_stable gg k (fun X => (hK k hk X).fst) X
    have hYv := eq_inv_mul_mul_of_conj_eq k _ _ hY
    refine ⟨hYv ▸ Y.2, ?_⟩
    have h1 : (⟨_, hYv ▸ Y.2⟩ : gg) = Y := Subtype.ext hYv.symm
    rw [h1, ← (hK k hk Y).snd]
    congr 1
    exact Subtype.ext hY
  let ψg : gg →ₗ[ℚ_[p]] Module.End ℚ_[p] (Fin n → F) :=
    matrixEndRestrictLinear ∘ₗ (gg.incl : gg →ₗ⁅ℚ_[p]⁆ Matrix (Fin n) (Fin n) F).toLinearMap
  have hψg : ∀ Y : gg, ψg Y = matrixEndRestrict (Y : Matrix (Fin n) (Fin n) F) := fun Y => rfl
  have hψinj : Function.Injective ψg := fun Y Z h =>
    Subtype.ext (matrixEndRestrict_inj (K := ℚ_[p]) (by rwa [hψg, hψg] at h))
  let D0 := LinearMap.range ψg
  have hD0 : ∀ x ∈ D0, ∃ Y : gg, matrixEndRestrict (Y : Matrix (Fin n) (Fin n) F) = x := fun x hx => by
    obtain ⟨Y, rfl⟩ := hx; exact ⟨Y, rfl⟩
  have hD0' : ∀ Y : gg, matrixEndRestrict (K := ℚ_[p]) (Y : Matrix (Fin n) (Fin n) F) ∈ D0 := fun Y => ⟨Y, rfl⟩
  have hbracketMem : ∀ a ∈ D0, ∀ b ∈ D0, ⁅a, b⁆ ∈ D0 := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    refine ⟨⁅A, B⁆, ?_⟩
    rw [hψg, hψg, hψg, LieSubalgebra.coe_bracket, matrixEndRestrict_lie]
  obtain ⟨j, hj⟩ := endDerivedSeries_stab D0 hbracketMem
  let P := endDerivedSeries D0 j
  have hPD0 : ∀ x ∈ P, x ∈ D0 := fun x hx => endDerivedSeries_le D0 hbracketMem j hx
  have hPsp : ∀ x ∈ P, x ∈ Submodule.span ℚ_[p] (bracketSet (P : Set (Module.End ℚ_[p] (Fin n → F))) P) :=
    fun x hx => by
      have : x ∈ endDerivedSeries D0 (j + 1) := by rw [hj]; exact hx
      exact this
  have hPlie : ∀ a ∈ P, ∀ b ∈ P, ⁅a, b⁆ ∈ P := by
    intro a ha b hb
    have : ⁅a, b⁆ ∈ endDerivedSeries D0 (j + 1) := Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
    rw [hj] at this
    exact this
  let L : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (Fin n → F)) :=
    { P with lie_mem' := fun {a b} ha hb => hPlie a ha b hb }
  let G : Set ((Fin n → F) ≃ₗ[ℚ_[p]] (Fin n → F)) :=
    {g | ∃ k ∈ K', g = glEquivRestrict k ∨ g = (glEquivRestrict k).symm}
  have hGs : ∀ g ∈ G, g.symm ∈ G := by
    rintro g ⟨k, hk, rfl | rfl⟩
    · exact ⟨k, hk, Or.inr rfl⟩
    · exact ⟨k, hk, Or.inl (LinearEquiv.symm_symm _)⟩
  have hGD0 : ∀ g ∈ G, ∀ x ∈ D0, endConj g x ∈ D0 := by
    rintro g ⟨k, hk, rfl | rfl⟩ _ ⟨Y, rfl⟩
    · rw [hψg, endConj_GE]; exact ⟨⟨_, (hK k hk Y).fst⟩, rfl⟩
    · rw [hψg, endConj_GE_symm]; exact ⟨⟨_, (hKinv k hk Y).fst⟩, rfl⟩
  have hGP : ∀ g ∈ G, ∀ x ∈ P, endConj g x ∈ P := fun g hg => endConj_mem_endDerivedSeries D0 g (hGD0 g hg) j
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual ℚ_[p] F0, ℓ 1 ≠ 0 :=
    Module.Projective.exists_dual_ne_zero ℚ_[p] one_ne_zero
  let ent : Matrix (Fin 2) (Fin 2) F0 →ₗ[ℚ_[p]] F0 :=
    { toFun := fun A => A 0 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let e := LinearEquiv.ofInjective ψg hψinj
  let f0 : D0 →ₗ[ℚ_[p]] ℚ_[p] := ℓ ∘ₗ ent ∘ₗ pr.toLinearMap ∘ₗ e.symm.toLinearMap
  obtain ⟨f, hfe⟩ := LinearMap.exists_extend f0
  have hfψ : ∀ Y : gg, f (matrixEndRestrict (Y : Matrix (Fin n) (Fin n) F)) = ℓ (pr Y 0 1) := by
    intro Y
    have h1 : f (matrixEndRestrict (Y : Matrix (Fin n) (Fin n) F)) = f0 (e Y) := by
      rw [← hfe, LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.ofInjective_apply]
      rfl
    rw [h1]
    show ℓ (ent (pr (e.symm (e Y)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hfG : ∀ g ∈ G, ∀ x ∈ L, f (endConj g x) = f x := by
    rintro g ⟨k, hk, rfl | rfl⟩ x hx
    · obtain ⟨Y, rfl⟩ := hD0 x (hPD0 x hx)
      rw [endConj_GE]
      rw [show matrixEndRestrict (K := ℚ_[p]) ((k : Matrix (Fin n) (Fin n) F) * (Y : Matrix (Fin n) (Fin n) F) * (↑(k⁻¹) : Matrix (Fin n) (Fin n) F)) =
          matrixEndRestrict ((⟨_, (hK k hk Y).fst⟩ : gg) : Matrix (Fin n) (Fin n) F) from rfl, hfψ, hfψ, (hK k hk Y).snd]
    · obtain ⟨Y, rfl⟩ := hD0 x (hPD0 x hx)
      rw [endConj_GE_symm]
      rw [show matrixEndRestrict (K := ℚ_[p]) ((↑(k⁻¹) : Matrix (Fin n) (Fin n) F) * (Y : Matrix (Fin n) (Fin n) F) * (k : Matrix (Fin n) (Fin n) F)) =
          matrixEndRestrict ((⟨_, (hKinv k hk Y).fst⟩ : gg) : Matrix (Fin n) (Fin n) F) from rfl, hfψ, hfψ, (hKinv k hk Y).snd]
  have inv : ∀ i, ∃ E Fm H : gg, matrixEndRestrict (K := ℚ_[p]) (E : Matrix (Fin n) (Fin n) F) ∈ endDerivedSeries D0 i ∧
      matrixEndRestrict (K := ℚ_[p]) (Fm : Matrix (Fin n) (Fin n) F) ∈ endDerivedSeries D0 i ∧
      matrixEndRestrict (K := ℚ_[p]) (H : Matrix (Fin n) (Fin n) F) ∈ endDerivedSeries D0 i ∧
      pr E = !![(0 : F0), 1; 0, 0] ∧ pr Fm = !![(0 : F0), 0; 1, 0] ∧
      pr H = ⁅!![(0 : F0), 1; 0, 0], !![(0 : F0), 0; 1, 0]⁆ := by
    intro i
    induction i with
    | zero =>
      obtain ⟨E, hE'⟩ := hE
      obtain ⟨Fm, hF'⟩ := hF
      exact ⟨E, Fm, ⁅E, Fm⁆, hD0' E, hD0' Fm, hD0' _, hE', hF', by rw [LieHom.map_lie, hE', hF']⟩
    | succ i ih =>
      obtain ⟨E, Fm, H, h1, h2, h3, h4, h5, h6⟩ := ih
      refine ⟨(2 : ℚ_[p])⁻¹ • ⁅H, E⁆, (-(2 : ℚ_[p])⁻¹) • ⁅H, Fm⁆, ⁅E, Fm⁆, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show _ ∈ Submodule.span _ _
        rw [SetLike.val_smul, LieSubalgebra.coe_bracket, matrixEndRestrict_smul₂, matrixEndRestrict_lie]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h3, _, h1, rfl⟩)
      · show _ ∈ Submodule.span _ _
        rw [SetLike.val_smul, LieSubalgebra.coe_bracket, matrixEndRestrict_smul₂, matrixEndRestrict_lie]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h3, _, h2, rfl⟩)
      · show _ ∈ Submodule.span _ _
        rw [LieSubalgebra.coe_bracket, matrixEndRestrict_lie]
        exact Submodule.subset_span ⟨_, h1, _, h2, rfl⟩
      · rw [map_smul, LieHom.map_lie, h6, h4]; exact sl2_bracket_upper_eq p F0
      · rw [map_smul, LieHom.map_lie, h6, h5, neg_smul]; exact sl2_bracket_lower_eq p F0
      · rw [LieHom.map_lie, h4, h5]
  have hf0 : ∃ x ∈ L, f x ≠ 0 := by
    obtain ⟨E, -, -, hEm, -, -, hE4, -, -⟩ := inv j
    refine ⟨_, hEm, ?_⟩
    rw [hfψ, hE4]
    simpa using hℓ
  have H2 : ∀ c ∈ L, (∀ g ∈ G, endConj g c = c) → ∀ x ∈ L, c * x = x * c := by
    intro c hc hfix x hx
    obtain ⟨C, rfl⟩ := hD0 c (hPD0 c hc)
    obtain ⟨X, rfl⟩ := hD0 x (hPD0 x hx)
    have hCk : ∀ k ∈ K', (C : Matrix (Fin n) (Fin n) F) * k = k * C := by
      intro k hk
      have h1 := hfix (glEquivRestrict k) ⟨k, hk, Or.inl rfl⟩
      rw [endConj_GE] at h1
      have h2 := matrixEndRestrict_inj h1
      calc (C : Matrix (Fin n) (Fin n) F) * k = ((k : Matrix (Fin n) (Fin n) F) * C * (↑(k⁻¹) : Matrix (Fin n) (Fin n) F)) * k := by rw [h2]
        _ = k * C := by simp [mul_assoc]
    have := S2 C hCk X
    rw [← matrixEndRestrict_mul, ← matrixEndRestrict_mul, this]
  have H1 : ∀ I : Submodule ℚ_[p] (Module.End ℚ_[p] (Fin n → F)), (∀ x ∈ I, x ∈ L) →
      (∀ a ∈ L, ∀ x ∈ I, ⁅a, x⁆ ∈ I) → (∀ g ∈ G, ∀ x ∈ I, endConj g x ∈ I) →
      (∀ x ∈ I, IsNilpotent x) → ∀ x ∈ I, x = 0 := by
    intro I hIL hIi hIG hnil
    refine engel_conj_stable_ideal gg K' S1 I (fun x hx => ?_) (fun a ha b hb => hIi a (hIL a ha) b hb)
      (fun k hk x hx => hIG _ ⟨k, hk, Or.inr rfl⟩ x hx) hnil
    obtain ⟨Y, hY⟩ := hD0 x (hPD0 x (hIL x hx))
    exact ⟨Y, Y.2, hY⟩
  exact not_invariant_map_of_perfect_lieAlgebra L (fun x hx => hPsp x hx) G hGs (fun g hg x hx => hGP g hg x hx) H1 H2 f hfG hf0

end Hzk
end G
end PadicSections
