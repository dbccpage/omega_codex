import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.UltralimitField

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
section
variable {I C₀ C D K : Type} [NormedField C₀] [NormedField C] [NormedField D] [Field K] {h : ℕ} (j : C₀ →+* C) (𝒰 : Ultrafilter I) (l : (I → C) → D)
  (X : I → NodalCurve C₀) (B : I → Finset C₀) (κ : (I → C₀) →+* K) (O : ValuationSubring K) (π : K → D) (Y : NodalCurve K) (B' : Finset K) (f : Y.Fn → ∀ i, (X i).Fn) (q : Y.Pt → ∀ i, (X i).Pt) (ω : Fin h → Y.Fn)
structure IsUltralimitCurveData : Prop where
  uk : UltraproductFieldCondition 𝒰 κ
  rs : IsResidueMap₂ O π
  fn : ∀ a, (κ a ∈ O ↔ Fn 𝒰 a) ∧ (Fn 𝒰 a → π (κ a) = l (j ∘ a))
  ul : IsUltraproductCurve 𝒰 κ X B Y B' f q
  ad : Y.IsAdmissibleNodalCurve B' h
  bs : NodalCurve.FormTupleCondition ω
variable (y : ∀ i, (X i).Pt → Ix h → C) (γ : Fin h → Ix h → D)
structure IsPeriodLimit : Prop where
  li : LinearIndependent D γ
  lf : ∀ (α : Ix h → D) (a : Fin h → K), (∀ m, a m ∈ O ∧ π (a m) = sy (γ m) α) → ∃ α' : I → Ix h → C, (∀ t, Fn 𝒰 (α' · t) ∧ l (α' · t) = α t) ∧ (‖α‖ < 1 → ∀ i, ‖α' i‖ ≤ 1) ∧
    ∀ᶠ i in 𝒰, FunctionVectorRelation j (X i) (B i) (y i) (f (∑ m, a m • ω m) i) (α' i)
  pt : ∀ (U : Y.Sk (sm O) (sm O) B') (r : I → C₀), κ r = U.ρ → (∀ m, U.jt 0 (ω m) ∈ O) → (∀ᶠ i in 𝒰, CoordinatisedFunctionField.LiesOutside (q U.P i).2 (B i)) ∧
    ∀ t, Fn 𝒰 (fun i => j (r i) * y i (q U.P i) t) ∧ l (fun i => j (r i) * y i (q U.P i) t) = cb γ (fun m => π (U.jt 0 (ω m))) t
def ResidueFieldCurves {s : ℕ} (c : Fin s → AffineCurveWithVectorField D h) (N : Finset (Ix h → D)) (J : NodalAuxiliaryType c → Y.Sk (sm O) (sm O) B' → Prop) : Prop := Cv c N ∧ (∀ z : NodalAuxiliaryType c, (c z.1).LiesOnAffineCurve z.2 ↔ ∃ U, J z U) ∧
    (∀ z U, J z U → ∀ e ≤ 1, (∀ j, U.jt e (ω j) ∈ O) ∧ (c z.1).jt z.2 e = cb γ fun j => π (U.jt e (ω j))) ∧ ∀ α (a : Fin h → K), IsGoodVector c N α → (∀ j, a j ∈ O ∧ π (a j) = sy (γ j) α) →
      ∃ (z : Fin (2 * h - 2) → NodalAuxiliaryType c) (U : _ → _), (∀ l, J (z l) (U l)) ∧ (HasOneQuadraticRelationHalfRank fun l => (c (z l).1).jt (z l).2 0) ∧ NodalCurve.SectionFamilyCondition U (∑ j, a j • ω j) fun x y => O.valuation x = O.valuation y
end
def GEa : Prop := AV fun p h C _ _ _ => ∀ (I C₀ D K : Type) [NontriviallyNormedField C₀] [CharZero C₀] [IsAlgClosed C₀] [NormedField D] [Field K] [CharZero K] [IsAlgClosed K] (j : C₀ →+* C) (𝒰 : Ultrafilter I)
  (l : (I → C) → D) (ν : I → ℕ) (X : I → NodalCurve C₀) (B : I → Finset C₀) (y : ∀ i, (X i).Pt → Ix h → C) (Φ : I → _) (b : ℝ) κ O π (Y : NodalCurve K) B' f q (ω : Fin h → Y.Fn), Isometry j → IsStandardPartMap 𝒰 l → Tendsto ν 𝒰 atTop →
  (∀ i, (X i).IsAdmissibleNodalCurve (B i) h ∧ Pf p j (X i) (B i) (y i) (Φ i) b) → IsUltralimitCurveData j 𝒰 l X B κ O π Y B' f q ω → (∀ m, NodalCurve.NodalFunctionCondition B' (· ∈ O) (ω m)) →
  (∃ U : Fin h → Y.Sk (sm O) (sm O) B', (∀ l m, (U l).jt 0 (ω m) ∈ O) ∧ (Matrix.of fun l m => π ((U l).jt 0 (ω m))).det ≠ 0) → ∃ γ, IsPeriodLimit j 𝒰 l X B κ O π Y B' f q ω y γ
def ForallGenericityData (T : ∀ (_ h : ℕ) (I C₀ C D : Type) [NormedField C₀] [NormedField C] [NormedField D] [CharZero D] [Algebra SeriesGrowthTranscendence.Ab D], Ultrafilter I → ((I → C) → D) → ∀ X : I → NodalCurve C₀, (I → Finset C₀) →
    (∀ i, (X i).Pt → Ix h → C) → ((Ix h → SeriesGrowthTranscendence.Ab) → Submodule D (Ix h → D)) → ∀ s, (Fin s → AffineCurveWithVectorField D h) → Finset (Ix h → D) → Prop) : Prop :=
  AV fun p h C _ _ _ => ∀ (I C₀ D K : Type) [NontriviallyNormedField C₀] [CharZero C₀] [IsAlgClosed C₀] [NormedField D] [IsUltrametricDist D] [CharZero D] [IsAlgClosed D] [Algebra SeriesGrowthTranscendence.Ab D] [Field K] [CharZero K] [IsAlgClosed K]
  (j : C₀ →+* C) (𝒰 : Ultrafilter I) (l : (I → C) → D) (ν : I → ℕ) (X : I → NodalCurve C₀) (B : I → Finset C₀) (y : ∀ i, (X i).Pt → Ix h → C) (Φ : I → _) (b : ℝ) κ O π (Y : NodalCurve K) B' f q (ω : Fin h → Y.Fn) γ s (c : Fin s → AffineCurveWithVectorField D h) N J,
  Isometry j → IsStandardPartMap 𝒰 l → Tendsto ν 𝒰 atTop → (∀ x, l (fun _ => algebraMap SeriesGrowthTranscendence.Ab C x) = algebraMap SeriesGrowthTranscendence.Ab D x) → ‖(p : D)‖ = (p : ℝ)⁻¹ → (∀ i, (X i).IsAdmissibleNodalCurve (B i) h ∧ Pf p j (X i) (B i) (y i) (Φ i) b) →
  IsUltralimitCurveData j 𝒰 l X B κ O π Y B' f q ω → IsPeriodLimit j 𝒰 l X B κ O π Y B' f q ω y γ → ResidueFieldCurves O π Y B' ω γ c N J → T p h I C₀ C D 𝒰 l X B y (fun ζ => ls 𝒰 l (Φ · ζ)) s c N
def GEb : Prop := ForallGenericityData fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ψ _ c _ => ∀ v z α, ‖α‖ ≤ 1 → α ≠ 0 → (c v).IsTangentHyperplane z α → ∃ b, HasDoubleZeroRow p α ((c v).jt z 0) Ψ b
def GEc : Prop := ForallGenericityData fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ψ _ c N => ∀ α, ‖α‖ ≤ 1 → IsGoodVector c N α → ∃ n b B, Gd p α Ψ n b B
def GEd : Prop := ForallGenericityData fun _ _ _ _ _ _ _ _ _ _ _ 𝒰 l X B y _ _ c _ => ∀ F F', (∀ i, DoubledVariablePolynomialCondition (X i) (B i) (y i) (F i)) → IsPolynomialLimit 𝒰 l F F' → IsLimitOfChowForms F' (FormZeroSet c)
theorem nodalCurveLimits_of_genericity (a : GEa) (b : GEb) (c : GEc) (d : GEd) : LimitsOfRows → FiniteElementsStatement → UltraproductCurveStatement → ResidueCurvesAndSheets → NodalCurveLimits := by
  intro hL hK hT hG p h C _ _ _ _ hp hn I C₀ D Γ _ _ _ _ _ _ _ j 𝒰 l ν X B y Φ b₀ n hj hd hl hν hA hD hΓ hX
  obtain ⟨_, K, _, _, _, κ, O, π, uk, rs, fn⟩ := hK I C₀ C D j 𝒰 l ν hj hd hl hν
  haveI := isUltrametricDist_of_li hl
  have hpD : ‖(p : D)‖ = (p : ℝ)⁻¹ := by
    have h1 := hl.nrm (fun _ => algebraMap SeriesGrowthTranscendence.Ab C p) ⟨_, .of_forall fun _ => le_rfl⟩
    rw [hA, map_natCast, map_natCast, hn] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨Y, B', f, q, ul, ad, ac⟩ := hT C₀ K I 𝒰 κ uk X B h n fun i => ⟨(hX i).1, (hX i).2.1⟩
  haveI := hD.2.2.1
  obtain ⟨A⟩ := ac Γ hΓ
  obtain ⟨ω, bs, nt, hU, hc⟩ := hG K D O π rs p B' h Y Γ ad A hD
  have gs : IsUltralimitCurveData j 𝒰 l X B κ O π Y B' f q ω := ⟨uk, rs, fn, ul, ad, bs⟩
  have hP := fun i => And.intro (hX i).1 (hX i).2.2.1
  obtain ⟨γ, gl⟩ := a p h C hp hn I C₀ D K j 𝒰 l ν X B y Φ b₀ κ O π Y B' f q ω hj hl hν hP gs nt hU
  obtain ⟨s, c', N, J, gc⟩ := hc γ gl.li
  refine ⟨s, c', N, ⟨(hL p h C hp hn I D 𝒰 l Φ 0 0 hl hA).1 fun i => (hX i).2.2.2, gc.1.1, gc.1.2.1, ?_, fun α h1 _ h2 h3 => ?_⟩, ?_⟩
  · exact b p h C hp hn I C₀ D K j 𝒰 l ν X B y Φ b₀ κ O π Y B' f q ω γ s c' N J hj hl hν hA hpD hP gs gl gc
  · exact c p h C hp hn I C₀ D K j 𝒰 l ν X B y Φ b₀ κ O π Y B' f q ω γ s c' N J hj hl hν hA hpD hP gs gl gc α h1 ⟨h2, h3⟩
  · exact d p h C hp hn I C₀ D K j 𝒰 l ν X B y Φ b₀ κ O π Y B' f q ω γ s c' N J hj hl hν hA hpD hP gs gl gc
end ProPGrothendieck.NodalCurveReduction
