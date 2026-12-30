import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
def CoordinatisedFunctionField.pd {k : Type} [Field k] (M : CoordinatisedFunctionField k) (a : M.F) : ℤ := ∑ᶠ P : M.FunctionFieldPlace, max 0 (-ord P a)
section
variable {I C K : Type} [Field C] [Field K] (𝒰 : Ultrafilter I) (κ : (I → C) →+* K)
structure IsBoundedDegreeUltraproduct (M : I → CoordinatisedFunctionField C) (L : CoordinatisedFunctionField K) (f : L.F → ∀ i, (M i).F) : Prop where
  hom : ∀ a b, ∀ᶠ i in 𝒰, f (a + b) i = f a i + f b i ∧ f (a * b) i = f a i * f b i ∧ (f a i = 0 ↔ a = 0)
  cs : ∀ a, ∀ᶠ i in 𝒰, f (L.κ (κ a)) i = (M i).κ (a i) ∧ f L.x i = (M i).x ∧ L.deg ≤ (M i).deg
  bd : ∀ a, ∃ n : ℤ, ∀ᶠ i in 𝒰, (M i).pd (f a i) ≤ n
  sf : ∀ (a : ∀ i, (M i).F) (n : ℤ), (∀ᶠ i in 𝒰, (M i).pd (a i) ≤ n) → ∃ b, ∀ᶠ i in 𝒰, f b i = a i
structure IsUltraproductPlaces (M : I → CoordinatisedFunctionField C) (L : CoordinatisedFunctionField K) (f : L.F → ∀ i, (M i).F) (q : L.FunctionFieldPlace → ∀ i, (M i).FunctionFieldPlace) : Prop where
  dg : ∀ᶠ i in 𝒰, (M i).deg = L.deg
  sq : ∀ P : ∀ i, (M i).FunctionFieldPlace, ∃! Q, ∀ᶠ i in 𝒰, q Q i = P i
  od : ∀ a P, ∀ᶠ i in 𝒰, ord (q P i) (f a i) = ord P a
structure IsNodalCurveUltralimit (X : I → NodalCurve C) (Y : NodalCurve K) (e : ∀ i, Y.V → (X i).V) (f : ∀ v, (Y.C v).F → ∀ i, ((X i).C (e i v)).F) (q : ∀ v, (Y.C v).FunctionFieldPlace → ∀ i, ((X i).C (e i v)).FunctionFieldPlace) : Prop where
  u : ∀ v, U1 𝒰 κ (fun i => (X i).C (e i v)) (Y.C v) (f v) (q v)
  bij : ∀ᶠ i in 𝒰, (e i).Bijective ∧ ∃ r : Y.H ≃ (X i).H, ∀ η, (X i).ι (r η) = r (Y.ι η) ∧ (X i).nd (r η) = ⟨e i (Y.nd η).1, q _ (Y.nd η).2 i⟩
end
def ULr : Prop := ForAllBaseFields fun k _ => ∀ (d : ℕ) (n : ℤ), ∃ N : ℕ, ∀ M : CoordinatisedFunctionField k, M.deg ≤ d → ∀ a : Fin (d + 1) → M.F, (∀ j, M.pd (a j) ≤ n) →
  ∃ c : Fin (d + 1) → Fin N → k, c ≠ 0 ∧ ∑ j, ∑ l, M.κ (c j l) * M.x ^ (l : ℕ) * a j = 0
def ULa : Prop := ForAllUltrafilterHomomorphisms fun I C K _ _ 𝒰 κ => ∀ (M : I → CoordinatisedFunctionField C) (n : ℕ), (∀ i, (M i).deg ≤ n) → ∃ (L : CoordinatisedFunctionField K) (f : _), IsBoundedDegreeUltraproduct 𝒰 κ M L f
def AUa (T : ∀ (I C K : Type) [Field C] [Field K], Ultrafilter I → ((I → C) →+* K) → ∀ (M : I → CoordinatisedFunctionField C) (L : CoordinatisedFunctionField K), (L.F → ∀ i, (M i).F) → Prop) : Prop :=
  ForAllUltrafilterHomomorphisms fun I C K _ _ 𝒰 κ => ∀ (M : I → CoordinatisedFunctionField C) (n : ℕ) L f, (∀ i, (M i).deg ≤ n ∧ gen C (M i).F ≤ n) → IsBoundedDegreeUltraproduct 𝒰 κ M L f → T I C K 𝒰 κ M L f
def ULb : Prop := AUa fun _ _ _ _ _ 𝒰 _ M L f => ∃ q, IsUltraproductPlaces 𝒰 M L f q
def ULc : Prop := AUa fun _ C K _ _ 𝒰 _ _ _ f => ∀ a, ∀ᶠ i in 𝒰, f (dx K _ a) i = dx C _ (f a i)
def ULd : Prop := AUa fun _ C K _ _ 𝒰 κ M L f => ∀ q, IsUltraproductPlaces 𝒰 M L f q → (∀ a, ∀ᶠ i in 𝒰, f (dx K _ a) i = dx C _ (f a i)) → U1 𝒰 κ M L f q
theorem ultraproductFirstStatement_of_parts (a : ULa) (b : ULb) (c : ULc) (d : ULd) : UltraproductFirstStatement := by
  intro C _ _ _ K _ _ _ I 𝒰 κ hk M n hM
  obtain ⟨L, f, h⟩ := a C K I 𝒰 κ hk M n fun i => (hM i).1
  obtain ⟨q, hq⟩ := b C K I 𝒰 κ hk M n L f hM h
  exact ⟨L, f, q, d C K I 𝒰 κ hk M n L f hM h q hq (c C K I 𝒰 κ hk M n L f hM h)⟩
def UltralimitCurveExists : Prop := ForAllUltrafilterHomomorphisms fun I C K _ _ 𝒰 κ => ∀ (X : I → NodalCurve C) (B : I → Finset C) (h n : ℕ), (∀ i, (X i).IsAdmissibleNodalCurve (B i) h ∧ (X i).NodalCurveSizeCondition (B i) n) → ∃ (Y : NodalCurve K) (e : _) (f : _) (q : _), IsNodalCurveUltralimit 𝒰 κ X Y e f q
def UltraproductOfNodalCurves : Prop := ForAllUltrafilterHomomorphisms fun I C K _ _ 𝒰 κ => ∀ (X : I → NodalCurve C) (B : I → Finset C) (h n : ℕ) (Y : NodalCurve K) e f q, (∀ i, (X i).IsAdmissibleNodalCurve (B i) h ∧ (X i).NodalCurveSizeCondition (B i) n) → IsNodalCurveUltralimit 𝒰 κ X Y e f q →
  ∃ (B' : _) (f' : _) (q' : _), IsUltraproductCurve 𝒰 κ X B Y B' f' q' ∧ Y.IsAdmissibleNodalCurve B' h
def UltralimitGroupActionExists : Prop := ForAllUltrafilterHomomorphisms fun I C K _ _ 𝒰 κ => ∀ (X : I → NodalCurve C) (Y : NodalCurve K) e f q, IsNodalCurveUltralimit 𝒰 κ X Y e f q → ∀ (Γ : Type) [Group Γ] [Finite Γ], (∀ i, (X i).Ac Γ) → Nonempty (Y.Ac Γ)
theorem ultraproductCurveStatement_of_ultralimits (a : UltralimitCurveExists) (b : UltraproductOfNodalCurves) (c : UltralimitGroupActionExists) : UltraproductCurveStatement := by
  intro C _ _ _ K _ _ _ I 𝒰 κ hk X B h n hX
  obtain ⟨Y, e, f, q, hY⟩ := a C K I 𝒰 κ hk X B h n hX
  obtain ⟨B', f', q', h1, h2⟩ := b C K I 𝒰 κ hk X B h n Y e f q hX hY
  exact ⟨Y, B', f', q', h1, h2, c C K I 𝒰 κ hk X Y e f q hY⟩
end ProPGrothendieck.NodalCurveReduction
