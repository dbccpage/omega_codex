import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldIsomorphism.FunctionField

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_continuousMulEquiv_conj_equivOfEq {Lb Ab : Type} [Field Lb] [Field Ab] [Algebra Lb Ab]
    (F E : IntermediateField Lb Ab) (h : F = E) :
    ∃ c : (E ≃ₐ[Lb] E) ≃ₜ* (F ≃ₐ[Lb] F), ∀ σ (x : F),
      c σ x = (IntermediateField.equivOfEq h).symm (σ (IntermediateField.equivOfEq h x)) := by
  subst h
  refine ⟨ContinuousMulEquiv.refl _, fun σ x => ?_⟩
  simp [IntermediateField.equivOfEq_rfl]

theorem constantFieldChange_tail {l n g : ℕ} {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A] {S : Fin n → HPlace k₁ L} {O : ValuationSubring k₁}
    (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (hW1 : ∀ c : k₁, algebraMap L _ (algebraMap k₁ L c) ∈ W ↔ c ∈ O)
    (hW2 : ∀ φ : twT k₁ L A l (Set.range S) ≃+* twT k₁ L A l (Set.range S),
      GrdKeeps O φ → GrdKeeps O φ.symm → W.comap φ.toRingHom = W)
    {K' Lb Ab : Type} [Field K'] [Field Lb] [Field Ab] [Algebra K' Lb] [Algebra Lb Ab]
    (e : IsLocalRing.ResidueField O ≃+* K') (Sb : Fin n → HPlace K' Lb)
    (hC : HR.IsHyperbolicCurveData K' Lb Ab g Sb)
    (r : W →+* twT K' Lb Ab l (Set.range Sb)) (hr1 : Function.Surjective r)
    (hr2 : ∀ a : W, r a = 0 ↔ W.valuation (a : twT k₁ L A l (Set.range S)) < 1)
    (hr3 : ∀ (c : k₁) (hc : c ∈ O) (h : algebraMap L _ (algebraMap k₁ L c) ∈ W),
        r ⟨_, h⟩ = algebraMap Lb _ (algebraMap K' Lb (e (IsLocalRing.residue O ⟨c, hc⟩))))
    (hr4 : ∀ (x : L) (h : algebraMap L _ x ∈ W), ∃ y : Lb, r ⟨_, h⟩ = algebraMap Lb _ y)
    (hr5 : ∀ y : Lb, ∃ (x : L) (h : algebraMap L _ x ∈ W), r ⟨_, h⟩ = algebraMap Lb _ y)
    (be : towerGaloisGroup₂ k₁ L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ K' Lb Ab l (Set.range Sb))
    (hb1 : ∀ (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (a : W) (h : σ a ∈ W), r ⟨σ a, h⟩ = be σ (r a))
    (hb2 : ∀ (i : Fin n) (Wp : towerPlace k₁ L A l (Set.range S)), twOverSet k₁ L {S i} _ Wp.1 →
        ∃ Wq : towerPlace K' Lb Ab l (Set.range Sb), twOverSet K' Lb {Sb i} _ Wq.1 ∧
          (twStab Wp).map be.toMulEquiv.toMonoidHom = twStab Wq) :
    TowerHasGoodReductionAt l n g k₁ L A S O := by
  letI : Algebra (IsLocalRing.ResidueField O) Lb := ((algebraMap K' Lb).comp e.toRingHom).toAlgebra
  have he : ∀ c, algebraMap K' Lb (e c) = algebraMap (IsLocalRing.ResidueField O) Lb c := fun c => rfl
  have hEF : twT (IsLocalRing.ResidueField O) Lb Ab l (Set.range (PlaceOfConstantFieldEquiv e he ∘ Sb)) =
      twT K' Lb Ab l (Set.range Sb) := by
    rw [Set.range_comp]; exact twT_image_placeOfConstantFieldEquiv Ab e he l _
  obtain ⟨c, hc⟩ := exists_continuousMulEquiv_conj_equivOfEq _ _ hEF
  refine ⟨W, hW1, hW2, Lb, Ab, inferInstance, inferInstance, inferInstance, inferInstance,
    PlaceOfConstantFieldEquiv e he ∘ Sb, (isHyperbolicCurveData_iff_of_constantEquiv e he Ab g Sb).2 hC,
    (IntermediateField.equivOfEq hEF).symm.toRingHom.comp r, ?_, ?_, ?_, ?_, ?_, be.trans c, ?_, ?_⟩
  · intro y
    obtain ⟨a, ha⟩ := hr1 (IntermediateField.equivOfEq hEF y)
    refine ⟨a, ?_⟩
    show (IntermediateField.equivOfEq hEF).symm (r a) = y
    rw [ha, AlgEquiv.symm_apply_apply]
  · intro a
    show (IntermediateField.equivOfEq hEF).symm (r a) = 0 ↔ _
    rw [← hr2 a]
    exact map_eq_zero_iff _ (IntermediateField.equivOfEq hEF).symm.injective
  · intro c0 hc0 h
    show (IntermediateField.equivOfEq hEF).symm (r ⟨_, h⟩) = _
    rw [hr3 c0 hc0 h, AlgEquiv.commutes]; rfl
  · intro x h
    obtain ⟨y, hy⟩ := hr4 x h
    refine ⟨y, ?_⟩
    show (IntermediateField.equivOfEq hEF).symm (r ⟨_, h⟩) = _
    rw [hy, AlgEquiv.commutes]
  · intro y
    obtain ⟨x, h, hy⟩ := hr5 y
    refine ⟨x, h, ?_⟩
    show (IntermediateField.equivOfEq hEF).symm (r ⟨_, h⟩) = _
    rw [hy, AlgEquiv.commutes]
  · intro σ a h
    show (IntermediateField.equivOfEq hEF).symm (r ⟨σ a, h⟩) =
      c (be σ) ((IntermediateField.equivOfEq hEF).symm (r a))
    rw [hc, AlgEquiv.apply_symm_apply, hb1]
  · intro i Wp hWp
    obtain ⟨Wq', hov, hst⟩ := hb2 i Wp hWp
    refine ⟨⟨Wq'.1.comap (IntermediateField.equivOfEq hEF).toRingHom, ?_, ?_⟩, ?_, ?_⟩
    · intro htop
      apply Wq'.2.1
      rw [eq_top_iff]; intro x _
      have : (IntermediateField.equivOfEq hEF).symm x ∈
          Wq'.1.comap (IntermediateField.equivOfEq hEF).toRingHom := htop ▸ ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at this
      simpa using this
    · intro c0
      rw [ValuationSubring.mem_comap]
      show IntermediateField.equivOfEq hEF (algebraMap Lb _ (algebraMap _ Lb c0)) ∈ Wq'.1
      rw [AlgEquiv.commutes]; exact Wq'.2.2 (e c0)
    · obtain ⟨V, hV, hVe⟩ := hov
      rw [Set.mem_singleton_iff] at hV; subst hV
      refine ⟨PlaceOfConstantFieldEquiv e he (Sb i), rfl, ?_⟩
      rw [ValuationSubring.comap_comap]
      have : (IntermediateField.equivOfEq hEF).toRingHom.comp
          (algebraMap Lb (twT (IsLocalRing.ResidueField O) Lb Ab l (Set.range (PlaceOfConstantFieldEquiv e he ∘ Sb)))) =
          algebraMap Lb (twT K' Lb Ab l (Set.range Sb)) :=
        RingHom.ext fun y => (IntermediateField.equivOfEq hEF).commutes y
      exact (congrArg (fun f => Wq'.1.comap f) this).trans hVe
    · rw [show (be.trans c).toMulEquiv.toMonoidHom =
        c.toMulEquiv.toMonoidHom.comp be.toMulEquiv.toMonoidHom from rfl, ← Subgroup.map_map, hst]
      ext τ
      rw [Subgroup.mem_map_equiv]
      have hρ : ∀ x, τ x = (IntermediateField.equivOfEq hEF).symm
          (c.toMulEquiv.symm τ (IntermediateField.equivOfEq hEF x)) := by
        intro x
        rw [← hc]
        exact congrArg (fun σ => σ x) (c.toMulEquiv.apply_symm_apply τ).symm
      show (∀ a, c.toMulEquiv.symm τ a ∈ Wq'.1 ↔ a ∈ Wq'.1) ↔
        (∀ b, τ b ∈ Wq'.1.comap (IntermediateField.equivOfEq hEF).toRingHom ↔
          b ∈ Wq'.1.comap (IntermediateField.equivOfEq hEF).toRingHom)
      constructor
      · intro H b
        rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, hρ]
        simpa using H (IntermediateField.equivOfEq hEF b)
      · intro H a
        have := H ((IntermediateField.equivOfEq hEF).symm a)
        rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, hρ] at this
        simpa using this

end G
end PadicSections
