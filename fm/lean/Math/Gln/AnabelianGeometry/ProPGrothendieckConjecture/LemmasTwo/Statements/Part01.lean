import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Defs

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {g n g' n' : ℕ} {K Ω P E D E' : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] [Group D] [TopologicalSpace D] [Group E'] [TopologicalSpace E']
  (X : Mx (cy p K Ω) g n P E) (ι : Ω →+* PadicAlgCl p) {k : IntermediateField K Ω} (X' : Mx (cy p k Ω) g' n' D E') {O : Subgroup P} (r : O →* D)
abbrev LocalExtensionCondition : Prop := LayerCohomologyPowerIsMotivic p (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom
def ClassPreservedAt [Pf P] (y : P) : Prop := ∀ᶠ z in 𝓝 1, z ∈ PairsOverPlace X.π.toMonoidHom ι → ∃ q, z.1 * X.j y * z.1⁻¹ ∈ (Cyc (q * y * q⁻¹)).map X.j.toMonoidHom
def IsQuotientOfOpenPart : Prop := IsOpen (O : Set P) ∧ Continuous r ∧ Surjective r ∧ ∃ (R : OpenSubgroup E) (m : R →* E'), Continuous m ∧ Surjective m ∧ (∀ q, X.j q ∈ R ↔ q ∈ O) ∧
  (∀ (u : O) (e : R), e = X.j u → m e = X'.j (r u)) ∧ ∀ e y, X'.π (m e) y = X.π e y
def FillsCusps₂ (A : Set P) (B : Set D) : Prop := r '' {u | u.1 ∈ A} = B ∧ (r.ker : Set O) ⊆ closure (Subgroup.closure {u : O | u.1 ∈ A ∧ r u = 1})
def IsLocalCurveAction (𝓙 : Set (Set D)) (i : D → P) : Prop := ∃ (N : Subgroup (E × padicAbsGaloisGroup p)) (κ : N →* MulAut D), IsClosed (N : Set (E × padicAbsGaloisGroup p)) ∧ ↑N ⊆ PairsOverPlace X.π.toMonoidHom ι ∧ IsOpen (Prod.snd '' (N : Set (E × padicAbsGaloisGroup p))) ∧
  (∀ z, z ∈ N ∧ z.2 = 1 ↔ ∃ d, z = (X.j (i d), 1)) ∧ (∀ z d, X.j (i (κ z d)) = z.1.1 * X.j (i d) * z.1.1⁻¹) ∧ MarkedSurfaceGroups.ActsAsOnCurve p κ (·.1.2) Set.univ {p} 𝓙
end
def ShrinkingClaim : Prop := ∀ (E : Type) [Group E] [TopologicalSpace E] [Pf E] (N A : Subgroup E) (V : Set E), IsClosed (N : Set E) → IsClosed (A : Set E) → A.Normal → V ∈ 𝓝 1 → (A : Set E) * N ∈ 𝓝 1 → ((A : Set E) ∩ V) * ((N : Set E) ∩ V) ∈ 𝓝 (1 : E)
def FirstCurveClaim : Prop := ForallMarkedExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X => LocalExtensionCondition X → CurveTowers.A.CompletedCyclicLayersMotivic p (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom
def SubquotientClaim : Prop := ForallMarkedExtensions fun p _ _ _ K Ω P _ _ _ _ _ _ _ _ _ X => ∀ g n (D : Type) [Group D] [TopologicalSpace D] [Pf D] (T : CuspidalExtension.ProPSurfaceGroup p g n D) (O : Subgroup P) (r : O →* D), IsOpen (O : Set P) → Continuous r → Surjective r →
  (∀ᶠ e in 𝓝 1, ∃ σ, T.HasCuspExponent σ (cy p K Ω (X.π e)) ∧ ∀ u : O, ∃ v : O, X.j v = e * X.j u * e⁻¹ ∧ r v = σ (r u)) →
  ∃ (k : IntermediateField K Ω) (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (X' : Mx (cy p k Ω) g n D E'), FiniteDimensional K k ∧ X'.S = T ∧ IsQuotientOfOpenPart X X' r
def ForallSubquotientData (T : ∀ (p : ℕ) [Fact p.Prime] (g n g' n' : ℕ) (K Ω P E D E' : Type) [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Group D] [TopologicalSpace D] [Pf D] [Group E'] [TopologicalSpace E']
    (k : IntermediateField K Ω) (O : Subgroup P), Mx (cy p K Ω) g n P E → Mx (cy p k Ω) g' n' D E' → (O →* D) → Prop) : Prop := ForallMarkedExtensions fun p _ g n K Ω P E _ _ _ _ _ _ _ _ X =>
  ∀ g' n' (D E' : Type) [Group D] [TopologicalSpace D] [Pf D] [Group E'] [TopologicalSpace E'] [Pf E'] (k : IntermediateField K Ω) O X' r, FiniteDimensional K k → IsQuotientOfOpenPart X X' r → T p g n g' n' K Ω P E D E' k O X X' r
def SecondCurveClaim : Prop := ForallSubquotientData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X X' r => FillsCusps₂ r (⋃₀ CuspGroups₄ X.S) (⋃₀ CuspGroups₄ X'.S) → LocalExtensionCondition X → LocalExtensionCondition X'
def LocalDataTransfer : Prop := ForallSubquotientData fun _ _ _ _ _ _ _ _ _ _ D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O X X' r => ∀ ι, (∀ y : O, ClassPreservedAt X ι y.1 → ClassPreservedAt X' ι (r y)) ∧ ∀ (i : D →* O) 𝓙, Continuous i → (∀ d, r (i d) = d) → IsLocalCurveAction X ι 𝓙 (i ·) → IsLocalCurveAction X' ι 𝓙 id
def ThirdCurveClaim : Prop := AbsoluteGenusZero.ForAllGenusZeroExtensions fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ X => ∀ ι, IsLocalCurveAction X ι (CuspGroups₄ X.S) id → AbsoluteGenusZero.IsCurveAtPadicPlace X
def CurveAtEachPlace₂ : Prop := ForallMarkedExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X => ∀ 𝓘 ι, SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 X.j.toMonoidHom X.π.toMonoidHom → IsLocalCurveAction X ι 𝓘 id
def OnlyMarksPreserved : Prop := ForallMarkedExtensions fun _ _ _ _ _ _ P _ _ _ _ _ _ _ _ _ X => ∀ (D : Type) [Group D] [TopologicalSpace D] [Pf D] (i : D →* P) 𝓙 ι, Continuous i → Injective i → IsLocalCurveAction X ι 𝓙 i → ∀ y, MaxCyc y →
  (∀ᶠ z in 𝓝 1, z ∈ PairsOverPlace X.π.toMonoidHom ι → ∀ c : D → D, (∀ d, X.j (i (c d)) = z.1 * X.j (i d) * z.1⁻¹) → ∃ q : D, c y ∈ Cyc (q * y * q⁻¹)) → y ∈ ⋃₀ 𝓙
def CoveringsClaim : Prop := ForallMarkedExtensions fun _ _ _ _ _ _ P _ _ _ _ _ _ _ _ _ X => ∀ (D D' : Type) [Group D] [TopologicalSpace D] [Pf D] [Group D'] [TopologicalSpace D'] (i : D →* P) (f : D' →* D) 𝓙 ι, Continuous i → Injective i → IsOpenEmbedding f →
  (∃ x y : D', x * y ≠ y * x) → IsLocalCurveAction X ι 𝓙 i → IsLocalCurveAction X ι ((f ⁻¹' ·) '' 𝓙) (i ∘ f)
def NoWeightTwoQuotient : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω Ω' Γ : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] [Group Γ] [TopologicalSpace Γ] [Pf Γ]
  (r : ℕ) (C : Fin r → IntermediateField Ω Ω') (π : Γ →* Ω ≃ₐ[K] Ω) (σ : Γ →* Equiv.Perm (Fin r)) (a : Γ → Fin r → RingAut Ω') (ρ : Γ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)) (l : AbsoluteGenusZero.CurveHomProduct p C →ₗ[ℂ_[p]] ℂ_[p]), p ≠ 2 → Continuous π → IsOpen (π.range : Set (Ω ≃ₐ[K] Ω)) →
  (∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) → (∀ e, AbsoluteGenusZero.IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e)) →
  (∀ᶠ e in 𝓝 1, ∀ v, algebraMap ℚ_[p] ℂ_[p] (cy p K Ω (π e) : ℤ_[p]) * l (ρ e v) = l v) → l = 0
def NoNodeOverBase : Prop := ForallMarkedExtensions fun p _ _ _ K Ω P _ _ _ _ _ _ _ _ _ X => LocalExtensionCondition X → ∀ (z : Multiplicative ℤ_[p] →ₜ* P) (O : OpenSubgroup P) (y : O), y = z (ofAdd 1) →
  (∀ᶠ e in 𝓝 1, ∃ q, e * X.j y * e⁻¹ = X.j (q * z (ofAdd (cy p K Ω (X.π e) : ℤ_[p])) * q⁻¹)) → ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ CuspGroups₄ X.S}, l y = 0
def GenusZeroGraphDichotomy : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (k n : ℕ) (x : Fin n → Q) (G : AbsoluteGrothendieck.MarkedGraphOfGroups.CuspidalGraphOfGroups Q k n), G.Good p x 0 → (∀ v, G.gv v = 0) ∧
  (k = 0 ∧ G.r = 0 ∧ G.D 0 = ⊤ ∨ ∃ v b i i', (∀ b', G.vx (.inl b') = v ↔ b' = b) ∧ i ≠ i' ∧ G.vx (.inr i) ≠ v ∧ G.vx (.inr i') ≠ v)
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P]
structure LeafData₃ (S : CuspidalExtension.ProPSurfaceGroup p 0 r P) (l : ℕ) (D : Type) [Group D] [TopologicalSpace D] where
  T : CuspidalExtension.ProPSurfaceGroup p 0 (l + 1) D
  i : D →ₜ* P
  inj : Injective i
  z : Fin (l + 1)
  a : Fin l → AbsoluteGenusZero.Cusp₂ S
  u : ℤ_[p]ˣ
variable {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {l : ℕ} {D : Type} [Group D] [TopologicalSpace D] (Y : LeafData₃ S l D) (O : Subgroup P)
def LeafData₃.IsLeafCusp (c : AbsoluteGenusZero.Cusp₂ S) : Prop := ∀ j, ¬ AbsoluteGenusZero.SameCuspClass O c (Y.a j)
def LeafData₃.LeafInLayer : Prop := AbsoluteGenusZero.IsLayer₂ S O ∧ (∀ d, Y.i d ∈ O) ∧ (∀ j, AbsoluteGenusZero.gn O (Y.a j) = Y.i (Y.T.c (Y.z.succAbove j) (ofAdd Y.u.1))) ∧ (∀ j j', AbsoluteGenusZero.SameCuspClass O (Y.a j) (Y.a j') → j = j') ∧ ∃ c o, ¬ AbsoluteGenusZero.SameCuspClass O c o ∧ Y.IsLeafCusp O c ∧ Y.IsLeafCusp O o
def LeafData₃.IsCuspLike (y : P) : Prop := ∀ d (w : Fin l → ℤ_[p]), Y.IsLeafCusp O d → (∀ j, w j = AbsoluteGenusZero.ps O (Y.a j) d y) → (∃ j, IsUnit (w j)) → (∀ j j', w j = w j') ∨ ∃ j, ∀ j' ≠ j, w j' = 0
variable {O}
def LeafData₃.FillsOtherClasses (d : AbsoluteGenusZero.Cusp₂ S) (ρ : O →* D) : Prop := Continuous ρ ∧ (∀ (x) (y : O), y = Y.i x → ρ y = x) ∧ (ρ.ker : Set O) = closure (Subgroup.closure {y : O | ∃ (c : AbsoluteGenusZero.Cusp₂ S) (t : _), y.1 = c.1 t ∧ Y.IsLeafCusp O c ∧ ¬ AbsoluteGenusZero.SameCuspClass O c d})
def LeafData₃.MapsToNode (d : AbsoluteGenusZero.Cusp₂ S) (ρ : O →* D) : Prop := ∀ y : O, y = AbsoluteGenusZero.gn O d → IsConj (ρ y) (Y.T.c Y.z (ofAdd Y.u.1))
end
def ForallLeafData (m : ℕ) (T : ∀ (p : ℕ) [Fact p.Prime] (r l : ℕ) (P D : Type) [Group P] [TopologicalSpace P] [Group D] [TopologicalSpace D] [Pf D] (S : CuspidalExtension.ProPSurfaceGroup p 0 r P), LeafData₃ S l D → Subgroup P → Prop) : Prop :=
  AbsoluteGenusZero.ForAllGenusZeroSurfaceGroups fun p _ r P _ _ S => ∀ (l : ℕ) (D : Type) [Group D] [TopologicalSpace D] [Pf D] (Y : LeafData₃ S (l + m) D) O, Y.LeafInLayer O → T p r (l + m) P D S Y O
def StepOffLeaf : Prop := ForallLeafData 2 fun _ _ _ _ _ _ _ _ _ _ _ _ Y O => (∀ c o, ¬ AbsoluteGenusZero.SameCuspClass O c o → Y.IsLeafCusp O c → Y.IsLeafCusp O o → Y.LeafInLayer (AbsoluteGenusZero.sb O c o 1)) ∧ ∀ e ψ, AbsoluteGenusZero.IsCuspCharacter O e ψ → ψ (Y.i (Y.T.c Y.z (ofAdd Y.u.1))) = -∑ j, e (Y.a j)
def L3 : Prop := ForallLeafData 2 fun _ _ _ _ _ D _ _ _ _ _ S Y _ => ∃ (l : ℕ) (D' : Type) (_ : Group D') (_ : TopologicalSpace D') (_ : Pf D') (Y' : LeafData₃ S (l + 3) D') (O' : _) (f : D' →* D), Y'.LeafInLayer O' ∧ IsOpenEmbedding f ∧
  ⇑Y'.i = Y.i ∘ f ∧ CuspGroups₄ Y'.T = (f ⁻¹' ·) '' CuspGroups₄ Y.T ∧ ∃ x y : D', x * y ≠ y * x
def RetractionAndMarks : Prop := ForallLeafData 2 fun _ _ _ _ _ D _ _ _ _ _ S Y O => ∀ d, Y.IsLeafCusp O d → ∃ ρ : O →* D, Y.FillsOtherClasses d ρ ∧ (∀ β : AbsoluteGenusZero.CuspidalAut S, AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses β O → ∀ x y : O, y = β.1.1 x → ρ x = 1 → ρ y = 1) ∧ ∀ (y : O) (w : _ → _), (∀ j, w j = AbsoluteGenusZero.ps O (Y.a j) d y) → (∃ j, IsUnit (w j)) →
  MaxCyc (ρ y) ∧ (ρ y ∈ ⋃₀ CuspGroups₄ Y.T → ((∀ j j', w j = w j') ∨ ∃ j, ∀ j' ≠ j, w j' = 0) ∧ (y = AbsoluteGenusZero.gn O d → Y.MapsToNode d ρ))
def QuotientMarking : Prop := ForallLeafData 2 fun _ _ _ _ _ D _ _ _ _ _ S Y O => ∀ d (ρ : O →* D), Y.IsLeafCusp O d → Y.FillsOtherClasses d ρ → Y.MapsToNode d ρ → FillsCusps₂ ρ (⋃₀ CuspGroups₄ S) (⋃₀ CuspGroups₄ Y.T) ∧ ∀ β : AbsoluteGenusZero.CuspidalAut S, AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses β O → ∃ σ, Y.T.HasCuspExponent σ β.1.2.1 ∧
  IsConj (Y.T.c Y.z (ofAdd β.1.2.1.1)) (σ (Y.T.c Y.z (ofAdd 1))) ∧ ∀ x y : O, y = β.1.1 x → ρ y = σ (ρ x)
def TowersMeetInSubgroup : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (g : P) (D : Subgroup P) (𝓞 : Set (Subgroup P)), (∀ U : OpenSubgroup P, ∃ e, U.toSubgroup.index = p ^ e) → IsClosed (D : Set P) → 𝓞.Nonempty →
  (∀ O ∈ 𝓞, g ∈ O ∧ IsOpen (O : Set P) ∧ ∃ (I : Type) (_ : Finite I) (x : I → P), AbsoluteGenusZero.IsFreeProPOn p O x ∧ (D : Set P) = closure (Subgroup.closure (Set.range x ∩ D)) ∧ ∀ i, x i ∉ D → ∃ N ∈ 𝓞, N ≤ O ∧
    ∀ t : O →* Multiplicative (ZMod p), IsLocallyConstant t → (∀ j ≠ i, ∀ y : O, y = x j → t y = 1) → ∀ y : O, y.1 ∈ N → t y = 1) → g ∈ D
def LeafPreserved : Prop := ForallLeafData 3 fun _ _ _ _ _ _ _ _ _ _ _ S Y O => ∀ β : AbsoluteGenusZero.CuspidalAut S, AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses β O → (∀ N, Y.LeafInLayer N → ∀ y ∈ N, IsConj y (β.1.1 (Y.i (Y.T.c Y.z (ofAdd 1)))) → Y.IsCuspLike N y) → ∃ q ∈ O, ∀ d, ∃ d', q * Y.i d * q⁻¹ = β.1.1 (Y.i d')
def NodeOnCompletedLayer : Prop := ForallLeafData 2 fun p _ _ _ P _ _ _ _ _ _ S Y _ => ∃ (O : OpenSubgroup P) (y : O), y = Y.i (Y.T.c Y.z (ofAdd 1)) ∧ ∃ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ CuspGroups₄ S}, l y ≠ 0
def LF : Prop := AbsoluteGenusZero.ForAllGenusZeroExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ X => LayersHodgeTateAtPlace p X.j.toMonoidHom X.π.toMonoidHom → ∃ ι, IsLocalCurveAction X ι (CuspGroups₄ X.S) id ∨ ∃ (l : ℕ) (D : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : Pf D) (Y : LeafData₃ X.S (l + 2) D), Y.LeafInLayer ⊤ ∧ IsLocalCurveAction X ι (CuspGroups₄ Y.T) Y.i
def ForallLeafData₂ (m : ℕ) (T : ∀ (p : ℕ) [Fact p.Prime] (r l : ℕ) (K Ω P E D : Type) [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Group D] [TopologicalSpace D]
    (X : Mx (cy p K Ω) 0 r P E), LeafData₃ X.S l D → Subgroup P → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (n l : ℕ) (K Ω P E D : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P]
  [Group E] [TopologicalSpace E] [Pf E] [Group D] [TopologicalSpace D] [Pf D] (X : Mx (cy p K Ω) 0 (n + 3) P E) (Y : LeafData₃ X.S (l + m) D) O ι, p ≠ 2 → Y.LeafInLayer O → IsLocalCurveAction X ι (CuspGroups₄ Y.T) Y.i → T p (n + 3) (l + m) K Ω P E D X Y O
def RetractionClaim : Prop := ForallLeafData₂ 2 fun _ _ _ _ _ _ _ _ D _ _ _ _ _ _ _ _ _ _ _ Y O => ∀ d (ρ : O →* D), Y.IsLeafCusp O d → Y.FillsOtherClasses d ρ → Y.MapsToNode d ρ
def CuspLikeOnePlaceToAll : Prop := ForallLeafData₂ 2 fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y O => AbsoluteGenusZero.Z0 p → LocalExtensionCondition X → ∀ ι, ∀ y ∈ O, ClassPreservedAt X ι y → Y.IsCuspLike O y
def NoLeafExists : Prop := ForallLeafData₂ 3 fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X _ _ => AbsoluteGenusZero.Z0 p → ¬ LocalExtensionCondition X
def OfA : Prop := (ShrinkingClaim → LocalDataTransfer) ∧ (ShrinkingClaim → NoWeightTwoQuotient → NoNodeOverBase) ∧ (GenusZeroGraphDichotomy → LF) ∧ (StepOffLeaf → RetractionAndMarks) ∧ (StepOffLeaf → TowersMeetInSubgroup → LeafPreserved) ∧ (RetractionAndMarks → OnlyMarksPreserved → RetractionClaim) ∧ (RetractionAndMarks → QuotientMarking → RetractionClaim → SubquotientClaim → SecondCurveClaim → FirstCurveClaim → LocalDataTransfer → ThirdCurveClaim → CurveAtEachPlace₂ → OnlyMarksPreserved → CuspLikeOnePlaceToAll) ∧
  (ShrinkingClaim → RetractionAndMarks → QuotientMarking → RetractionClaim → CuspLikeOnePlaceToAll → LeafPreserved → NodeOnCompletedLayer → NoNodeOverBase → NoLeafExists) ∧ (FirstCurveClaim → ThirdCurveClaim → LF → L3 → CoveringsClaim → NoLeafExists → (∀ (p : ℕ) [Fact p.Prime], AbsoluteGenusZero.Z0 p) → MotivesAndWeightsGiveCurveOfGenus 0)
end ProPGrothendieck.MotivicMarkedExtensions
