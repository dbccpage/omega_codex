import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.Clauses
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.SemilinearImage

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem divisorClassFieldThirdClause_of_Ac (hAc : PlaceDivisorThirdStatement) : DivisorClassFieldThirdClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC X hX σ
  obtain ⟨-, -, hAσ⟩ := hAc p K k Ω hp hU C hC
  obtain ⟨hL, -, hfix⟩ := hAσ σ
  set τ := (C.lift σ).σ with hτdef
  have hτ : ∀ (a : Ω) (x : C.F), τ (a • x) = σ.toEquiv a • τ x := by
    intro a x
    rw [Algebra.smul_def, map_mul, (hC.2.2.2.2.2.2.1 σ).1 a, ← Algebra.smul_def]
    rfl
  have hF0 : ∀ f ∈ C.F₀, τ f = f := (hC.2.2.2.2.2.2.1 σ).2
  have hLS : ∀ D : C.Dv, B.LSp (C.gs σ D) = Submodule.span Ω (τ '' (B.LSp D : Set C.F)) := by
    intro D
    apply SetLike.ext'
    rw [SpanImage.img_sub σ.toEquiv τ hτ]
    ext y
    constructor
    · intro hy
      refine ⟨τ.symm y, ((hL D).2.2 (τ.symm y)).2 (by simpa using hy), τ.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      exact ((hL D).2.2 x).1 hx
  have hinf : C.gp σ C.inf = C.inf :=
    hfix ⊥ C.inf hC.2.2.2.2.2.2.2.1 (fun c hc => by
      obtain ⟨c', rfl⟩ := IntermediateField.mem_bot.1 hc
      exact σ.commutes c')
  have hgsN : ∀ N : ℤ, C.gs σ (C.nInf N) = C.nInf N := by
    intro N
    show B.HDiv.push (C.lift σ) (N • Finsupp.single C.inf 1) = N • Finsupp.single C.inf 1
    rw [map_zsmul]
    congr 1
    show Finsupp.mapDomain (B.HPlace.push (C.lift σ)) (Finsupp.single C.inf 1) = _
    rw [Finsupp.mapDomain_single]
    exact congrArg (fun V => Finsupp.single V (1 : ℤ)) hinf
  have hadd : ∀ D₁ D₂ : C.Dv, C.gs σ (D₁ + D₂) = C.gs σ D₁ + C.gs σ D₂ :=
    fun D₁ D₂ => map_add (B.HDiv.push (C.lift σ)) D₁ D₂
  have hsub : ∀ D₁ D₂ : C.Dv, C.gs σ (D₁ - D₂) = C.gs σ D₁ - C.gs σ D₂ :=
    fun D₁ D₂ => map_sub (B.HDiv.push (C.lift σ)) D₁ D₂
  have hrX : C.rX (C.gs σ X) = C.rX X := by
    unfold Cv.rX
    congr 1
    ext r
    simp only [Set.mem_setOf_eq]
    rw [show C.gs σ X + C.nInf r = C.gs σ (X + C.nInf r) by rw [hadd, hgsN], (hL _).2.1]
  have hUX : (C.RiemannRochProductSpace (C.gs σ X) : Set C.F) = τ '' (C.RiemannRochProductSpace X : Set C.F) := by
    unfold Cv.RiemannRochProductSpace
    rw [hrX]
    have e1 : C.gs σ X + C.nInf (C.rX X) = C.gs σ (X + C.nInf (C.rX X)) := by rw [hadd, hgsN]
    have e2 : C.nInf (3 * (C.g : ℤ) - C.rX X) - C.gs σ X =
        C.gs σ (C.nInf (3 * (C.g : ℤ) - C.rX X) - X) := by rw [hsub, hgsN]
    rw [e1, e2, hLS, hLS, ← SpanImage.img_mul σ.toEquiv τ hτ, SpanImage.img_sub σ.toEquiv τ hτ]
  have hFb : ∀ L : IntermediateField K Ω, τ '' C.RationalRiemannRochSpan L = C.RationalRiemannRochSpan (L.map σ.toAlgHom) := by
    intro L
    ext x
    constructor
    · rintro ⟨y, ⟨n, a, b, ha, hb, rfl⟩, rfl⟩
      refine ⟨n, fun i => σ (a i), b, fun i => (IntermediateField.mem_map _).2 ⟨a i, ha i, rfl⟩, hb, ?_⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hτ, hF0 _ (hb i).1]
      rfl
    · rintro ⟨n, c, b, hc, hb, rfl⟩
      choose a ha hac using fun i => (IntermediateField.mem_map _).1 (hc i)
      refine ⟨∑ i, a i • b i, ⟨n, a, b, ha, hb, rfl⟩, ?_⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hτ, hF0 _ (hb i).1, ← hac i]
      rfl
  have hcond : ∀ L : IntermediateField K Ω,
      (C.RiemannRochProductSpace (C.gs σ X) = Submodule.span Ω ((C.RiemannRochProductSpace (C.gs σ X) : Set C.F) ∩ C.RationalRiemannRochSpan (L.map σ.toAlgHom))) ↔
        (C.RiemannRochProductSpace X = Submodule.span Ω ((C.RiemannRochProductSpace X : Set C.F) ∩ C.RationalRiemannRochSpan L)) := by
    intro L
    rw [← SetLike.coe_set_eq (p := C.RiemannRochProductSpace (C.gs σ X)), ← SetLike.coe_set_eq (p := C.RiemannRochProductSpace X), hUX, ← hFb L, ← Set.image_inter τ.injective,
      ← SpanImage.img_span σ.toEquiv τ hτ]
    exact (Set.image_injective.2 τ.injective).eq_iff
  have hX' : C.gs σ X ∈ B.DegreeZeroDivisors Ω C.F := by
    have h0 : X.deg = 0 := hX
    show (C.gs σ X).deg = 0
    rw [(hL X).1, h0]
  have hfl : ∀ Y : C.Dv, Y ∈ B.DegreeZeroDivisors Ω C.F → ∀ L : IntermediateField K Ω,
      (C.fl Y ≤ L ↔ C.RiemannRochProductSpace Y = Submodule.span Ω ((C.RiemannRochProductSpace Y : Set C.F) ∩ C.RationalRiemannRochSpan L)) :=
    fun Y hY L => (curveWithFormSixthStatement_holds p K k Ω hp hU C hC L Y hY).2
  have mm : ∀ M : IntermediateField K Ω, (M.map σ.symm.toAlgHom).map σ.toAlgHom = M := by
    intro M
    ext x
    simp [IntermediateField.mem_map]
  apply le_antisymm
  · exact (hfl _ hX' _).2 ((hcond (C.fl X)).2 ((hfl X hX (C.fl X)).1 le_rfl))
  · have h1 := (hfl _ hX' (C.fl (C.gs σ X))).1 le_rfl
    rw [← mm (C.fl (C.gs σ X))] at h1
    have h2 := (hfl X hX _).2 ((hcond _).1 h1)
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 hx
    obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 (h2 hy)
    rw [← hzy]
    simpa using hz

end PadicSections.G.ThetaVarieties
