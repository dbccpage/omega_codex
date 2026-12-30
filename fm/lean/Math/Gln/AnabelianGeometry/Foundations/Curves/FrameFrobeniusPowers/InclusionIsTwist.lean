import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.PowerIsomorphism
import Gln.AnabelianGeometry.Foundations.Curves.Models.GenusStatements

noncomputable section

open Classical

namespace PadicSections.G.FrobeniusTwistModel

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.FrobeniusPowerFrame PadicSections.G.FrobeniusPowerStatements PadicSections.G.FrobeniusPowerBijection

theorem gen_top {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {Fk : Type} [Field Fk]
    [Algebra k Fk] (C : Cv k Ω) (hC : C.IsCurveModel) (j : Fk →+* C.F) (e : B.HPlace k Fk → C.CurvePlace₂)
    (hL : ZarhinThetaJacobians.CarriesFunctionFieldToCurve C (k0 k k Ω) C.g j e) (Q : Subfield C.F) (h1 : ∀ z, j z ∈ Q)
    (h2 : ∀ b : Ω, algebraMap Ω C.F b ∈ Q) : Q = ⊤ := by
  have htop : C.FunctionSubfieldOver ⊤ = ⊤ := hC.2.2.2.2.1
  have hFL : C.FunctionSubfieldOver (k0 k k Ω) = j.fieldRange := hL.2.2.1
  refine top_unique ?_
  rw [← htop]
  unfold Cv.FunctionSubfieldOver
  rw [Subfield.closure_le]
  rintro x (hx | ⟨b, -, rfl⟩)
  · have : x ∈ C.FunctionSubfieldOver (k0 k k Ω) := by
      unfold Cv.FunctionSubfieldOver; exact Subfield.subset_closure (Or.inl hx)
    rw [hFL] at this
    obtain ⟨z, rfl⟩ := (RingHom.mem_fieldRange).1 this
    exact h1 z
  · exact h2 b

theorem mem_rng {Ω A B : Type} [Field Ω] [Field A] [Field B] [Algebra Ω A] [Algebra Ω B]
    (J : A →ₐ[Ω] B) (y : B) : y ∈ J.range ↔ y ∈ (J : A →+* B).fieldRange := by
  rw [AlgHom.mem_range, RingHom.mem_fieldRange]; rfl

theorem isTwist_of_eq_map_pow (hEx2 : CurveMapExistence) (p i : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p k k Ω) (C C₁ : Cv k Ω) (hC : C.IsCurveModel) (hC₁ : C₁.IsCurveModel)
    (Fk Fk₁ : Type) [Field Fk] [Field Fk₁] [Algebra k Fk] [Algebra k Fk₁]
    (hF : B.IsFunField k Fk) (hF₁ : B.IsFunField k Fk₁)
    (j : Fk →+* C.F) (e : B.HPlace k Fk → C.CurvePlace₂) (j₁ : Fk₁ →+* C₁.F) (e₁ : B.HPlace k Fk₁ → C₁.CurvePlace₂)
    (hL : ZarhinThetaJacobians.CarriesFunctionFieldToCurve C (k0 k k Ω) C.g j e) (hL₁ : ZarhinThetaJacobians.CarriesFunctionFieldToCurve C₁ (k0 k k Ω) C₁.g j₁ e₁)
    (ε : Fk ≃+* Fk₁) (a : Fk →ₐ[k] Fk₁) (ha : ∀ x : Fk, a x = ε (x ^ p ^ i))
    (J : C.F →ₐ[Ω] C₁.F) (hJ : (J : C.F →+* C₁.F).comp j = j₁.comp (a : Fk →+* Fk₁)) :
    IsFrobeniusTwistMap k p i C C₁ J := by
  obtain ⟨J₀, huniq, hMp, -⟩ := hEx2 p k Ω hp hU C C₁ hC hC₁ C.g C₁.g Fk Fk₁ hF hF₁ j e j₁ e₁ hL hL₁ a
  have hJJ : J = J₀ := (huniq J).1 hJ
  refine ⟨hJJ ▸ hMp, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : CharP C₁.F p := charP_of_injective_algebraMap (algebraMap Ω C₁.F).injective p
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hJz : ∀ z, J (j z) = j₁ (a z) := fun z => RingHom.congr_fun hJ z
  have hq : 0 < p ^ i := pow_pos hp.pos i
  intro x
  rw [mem_rng]
  constructor
  · intro hx
    have hQ : (((iterateFrobenius C₁.F p i).fieldRange).comap (J : C.F →+* C₁.F)) = ⊤ := by
      refine gen_top C hC j e hL _ (fun z => ?_) (fun b => ?_)
      · refine Subfield.mem_comap.2 ((RingHom.mem_fieldRange).2 ⟨j₁ (ε z), ?_⟩)
        change _ = J (j z)
        rw [hJz, ha, map_pow, map_pow, iterateFrobenius_def]
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq b hq
        refine Subfield.mem_comap.2 ((RingHom.mem_fieldRange).2 ⟨algebraMap Ω C₁.F c, ?_⟩)
        change _ = J (algebraMap Ω C.F b)
        rw [J.commutes, iterateFrobenius_def, ← map_pow, hc]
    obtain ⟨y, rfl⟩ := (RingHom.mem_fieldRange).1 hx
    have hy : y ∈ (((iterateFrobenius C₁.F p i).fieldRange).comap (J : C.F →+* C₁.F)) :=
      hQ ▸ Subfield.mem_top y
    obtain ⟨w, hw⟩ := (RingHom.mem_fieldRange).1 (Subfield.mem_comap.1 hy)
    exact ⟨w, by rw [← hw, iterateFrobenius_def]⟩
  · rintro ⟨y, rfl⟩
    have hQ : ((J : C.F →+* C₁.F).fieldRange.comap (iterateFrobenius C₁.F p i)) = ⊤ := by
      refine gen_top C₁ hC₁ j₁ e₁ hL₁ _ (fun z => ?_) (fun b => ?_)
      · refine Subfield.mem_comap.2 ((RingHom.mem_fieldRange).2 ⟨j (ε.symm z), ?_⟩)
        change J (j (ε.symm z)) = _
        rw [hJz, ha, map_pow, RingEquiv.apply_symm_apply, iterateFrobenius_def, map_pow]
      · refine Subfield.mem_comap.2 ((RingHom.mem_fieldRange).2 ⟨algebraMap Ω C.F (b ^ p ^ i), ?_⟩)
        change J (algebraMap Ω C.F (b ^ p ^ i)) = _
        rw [J.commutes, iterateFrobenius_def, map_pow]
    have hy : y ∈ ((J : C.F →+* C₁.F).fieldRange.comap (iterateFrobenius C₁.F p i)) :=
      hQ ▸ Subfield.mem_top y
    simpa [iterateFrobenius_def] using Subfield.mem_comap.1 hy

theorem inclusion_isTwist_of_curveMapExistence (hEx2 : CurveMapExistence) : TwQ := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 _ _ N hN 𝓕 h𝓕 i Zm' hZm' J hJ
  have hp : p.Prime := Fact.out
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hZm, -, -⟩, -, -⟩ := (PadicSections.G.TwistFrame₂.frame_ok_iff_clauses p 𝓕).1 h𝓕
  refine isTwist_of_eq_map_pow hEx2 p i k Ω hp hU2 Zm'.C 𝓕.Zm.C hZm'.2.1.1 hZm.2.1.1 _ _ hZm'.1 hZm.1 Zm'.j Zm'.e
    𝓕.Zm.j 𝓕.Zm.e hZm'.2.2 hZm.2.2 (eQ 𝒯 p i 𝓕.Z).symm _ (fun x => ?_) J hJ
  rw [RingEquiv.eq_symm_apply]
  apply Subtype.ext
  rfl

end PadicSections.G.FrobeniusTwistModel
