import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Models.GenusStatements

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

private theorem gen_top {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {Fk : Type} [Field Fk]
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

private theorem mem_rng {Ω A B : Type} [Field Ω] [Field A] [Field B] [Algebra Ω A] [Algebra Ω B]
    (J : A →ₐ[Ω] B) (y : B) : y ∈ J.range ↔ y ∈ (J : A →+* B).fieldRange := by
  rw [AlgHom.mem_range, RingHom.mem_fieldRange]; rfl

theorem isFrobeniusTwistMap_one (hEx2 : CurveMapExistence) : ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
    ∀ C C₁ : Cv k Ω, C.IsCurveModel → C₁.IsCurveModel →
    ∀ (Fk Fk₁ : Type) [Field Fk] [Field Fk₁] [Algebra k Fk] [Algebra k Fk₁],
      B.IsFunField k Fk → B.IsFunField k Fk₁ →
    ∀ (j : Fk →+* C.F) (e : B.HPlace k Fk → C.CurvePlace₂) (j₁ : Fk₁ →+* C₁.F) (e₁ : B.HPlace k Fk₁ → C₁.CurvePlace₂),
      ZarhinThetaJacobians.CarriesFunctionFieldToCurve C (k0 k k Ω) C.g j e → ZarhinThetaJacobians.CarriesFunctionFieldToCurve C₁ (k0 k k Ω) C₁.g j₁ e₁ →
    ∀ (ε : Fk ≃+* Fk₁) (a : Fk →ₐ[k] Fk₁), (∀ x : Fk, a x = ε (x ^ p)) →
    ∀ J : C.F →ₐ[Ω] C₁.F, (J : C.F →+* C₁.F).comp j = j₁.comp (a : Fk →+* Fk₁) → IsFrobeniusTwistMap k p 1 C C₁ J := by
  intro p k Ω _ _ _ hp hU C C₁ hC hC₁ Fk Fk₁ _ _ _ _ hF hF₁ j e j₁ e₁ hL hL₁ ε a ha J hJ
  obtain ⟨J₀, huniq, hMp, -⟩ := hEx2 p k Ω hp hU C C₁ hC hC₁ C.g C₁.g Fk Fk₁ hF hF₁ j e j₁ e₁ hL hL₁ a
  have hJJ : J = J₀ := (huniq J).1 hJ
  refine ⟨hJJ ▸ hMp, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : CharP C₁.F p := charP_of_injective_algebraMap (algebraMap Ω C₁.F).injective p
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hJz : ∀ z, J (j z) = j₁ (a z) := fun z => RingHom.congr_fun hJ z
  intro x
  rw [pow_one, mem_rng]
  constructor
  · intro hx
    have hQ : (((frobenius C₁.F p).fieldRange).comap (J : C.F →+* C₁.F)) = ⊤ := by
      refine gen_top C hC j e hL _ (fun z => ?_) (fun b => ?_)
      · refine Subfield.mem_comap.2 ((RingHom.mem_fieldRange).2 ⟨j₁ (ε z), ?_⟩)
        change _ = J (j z)
        rw [hJz, ha, map_pow, map_pow, frobenius_def]
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq b hp.pos
        refine Subfield.mem_comap.2 ((RingHom.mem_fieldRange).2 ⟨algebraMap Ω C₁.F c, ?_⟩)
        change _ = J (algebraMap Ω C.F b)
        rw [J.commutes, frobenius_def, ← map_pow, hc]
    obtain ⟨y, rfl⟩ := (RingHom.mem_fieldRange).1 hx
    have hy : y ∈ (((frobenius C₁.F p).fieldRange).comap (J : C.F →+* C₁.F)) := hQ ▸ Subfield.mem_top y
    obtain ⟨w, hw⟩ := (RingHom.mem_fieldRange).1 (Subfield.mem_comap.1 hy)
    exact ⟨w, by rw [← hw, frobenius_def]⟩
  · rintro ⟨y, rfl⟩
    have hQ : ((J : C.F →+* C₁.F).fieldRange.comap (frobenius C₁.F p)) = ⊤ := by
      refine gen_top C₁ hC₁ j₁ e₁ hL₁ _ (fun z => ?_) (fun b => ?_)
      · refine Subfield.mem_comap.2 ((RingHom.mem_fieldRange).2 ⟨j (ε.symm z), ?_⟩)
        change J (j (ε.symm z)) = _
        rw [hJz, ha, map_pow, RingEquiv.apply_symm_apply, frobenius_def, map_pow]
      · refine Subfield.mem_comap.2 ((RingHom.mem_fieldRange).2 ⟨algebraMap Ω C.F (b ^ p), ?_⟩)
        change J (algebraMap Ω C.F (b ^ p)) = _
        rw [J.commutes, frobenius_def, map_pow]
    have hy : y ∈ ((J : C.F →+* C₁.F).fieldRange.comap (frobenius C₁.F p)) := hQ ▸ Subfield.mem_top y
    simpa [frobenius_def] using Subfield.mem_comap.1 hy

theorem isFrobeniusTwistMap_zero (hEx2 : CurveMapExistence) : ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
    ∀ C C₁ : Cv k Ω, C.IsCurveModel → C₁.IsCurveModel →
    ∀ (Fk : Type) [Field Fk] [Algebra k Fk], B.IsFunField k Fk →
    ∀ (j : Fk →+* C.F) (e : B.HPlace k Fk → C.CurvePlace₂) (j₁ : Fk →+* C₁.F) (e₁ : B.HPlace k Fk → C₁.CurvePlace₂),
      ZarhinThetaJacobians.CarriesFunctionFieldToCurve C (k0 k k Ω) C.g j e → ZarhinThetaJacobians.CarriesFunctionFieldToCurve C₁ (k0 k k Ω) C₁.g j₁ e₁ →
    ∀ J : C.F →ₐ[Ω] C₁.F, (J : C.F →+* C₁.F).comp j = j₁ → IsFrobeniusTwistMap k p 0 C C₁ J := by
  intro p k Ω _ _ _ hp hU C C₁ hC hC₁ Fk _ _ hF j e j₁ e₁ hL hL₁ J hJ
  obtain ⟨J₀, huniq, hMp, -⟩ := hEx2 p k Ω hp hU C C₁ hC hC₁ C.g C₁.g Fk Fk hF hF j e j₁ e₁ hL hL₁
    (AlgHom.id k Fk)
  have hJJ : J = J₀ := (huniq J).1 (RingHom.ext fun z => by simpa using RingHom.congr_fun hJ z)
  refine ⟨hJJ ▸ hMp, fun x => ?_⟩
  have hQ : (J : C.F →+* C₁.F).fieldRange = ⊤ := by
    refine gen_top C₁ hC₁ j₁ e₁ hL₁ _ (fun z => ?_) (fun b => ?_)
    · exact (RingHom.mem_fieldRange).2 ⟨j z, RingHom.congr_fun hJ z⟩
    · exact (RingHom.mem_fieldRange).2 ⟨algebraMap Ω C.F b, J.commutes b⟩
  rw [mem_rng, hQ]
  exact ⟨fun _ => ⟨x, by simp⟩, fun _ => Subfield.mem_top x⟩

theorem isFrobeniusTwistMap_comp : ∀ (p i i' : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (C C₁ C₂ : Cv k Ω)
    (J : C.F →ₐ[Ω] C₁.F) (J' : C₁.F →ₐ[Ω] C₂.F),
    IsFrobeniusTwistMap k p i C C₁ J → IsFrobeniusTwistMap k p i' C₁ C₂ J' → IsFrobeniusTwistMap k p (i + i') C C₂ (J'.comp J) := by
  intro p i i' k Ω _ _ _ C C₁ C₂ J J' ⟨hM, hR⟩ ⟨hM', hR'⟩
  refine ⟨?_, ?_⟩
  · intro σ hσ f
    simp only [AlgHom.comp_apply]
    rw [hM σ hσ f, hM' σ hσ (J f)]
  · intro x
    rw [AlgHom.mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨y, hy⟩ := (hR (J z)).1 ((AlgHom.mem_range _).2 ⟨z, rfl⟩)
      obtain ⟨w, hw⟩ := (hR' (J' y)).1 ((AlgHom.mem_range _).2 ⟨y, rfl⟩)
      refine ⟨w, ?_⟩
      rw [AlgHom.comp_apply, hy, map_pow, hw, ← pow_mul, pow_add, mul_comm]
    · rintro ⟨y, rfl⟩
      obtain ⟨u, hu⟩ := (AlgHom.mem_range _).1 ((hR' (y ^ p ^ i')).2 ⟨y, rfl⟩)
      obtain ⟨v, hv⟩ := (AlgHom.mem_range _).1 ((hR (u ^ p ^ i)).2 ⟨u, rfl⟩)
      refine ⟨v, ?_⟩
      rw [AlgHom.comp_apply, hv, map_pow, hu, ← pow_mul, pow_add, mul_comm]


theorem frobeniusTwistComposition_of_curveMapExistence (hEx2 : CurveMapExistence) : FrobeniusTwistComposition₂ := ⟨isFrobeniusTwistMap_one hEx2, isFrobeniusTwistMap_zero hEx2, isFrobeniusTwistMap_comp⟩

end PadicSections.G.Mv
