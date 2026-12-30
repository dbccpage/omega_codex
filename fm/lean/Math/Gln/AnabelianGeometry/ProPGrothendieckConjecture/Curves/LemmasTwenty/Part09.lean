import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.U
open Filter Multiplicative
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {r : ℕ}
def GenusOneCuspSets (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Q) : Set (Set Q) := {H | ∃ i q, H = MulAut.conj q '' Set.range (S.c i)}
def KeepsCusps₂ (𝓘 : Set (Set Q)) (α : MulAut Q) : Prop := Continuous α ∧ ∀ y, α y ∈ ⋃₀ 𝓘 ↔ y ∈ ⋃₀ 𝓘
def IsConjugationModulo (k : Q → Q) (H : Set Q) (U : OpenSubgroup Q) (N : Subgroup Q) : Prop := ∃ c ∈ H, ∀ x ∈ U, (k x)⁻¹ * (c * x * c⁻¹) ∈ N
end
def SurfaceWordLemma : Prop := A.ForAllOpenCurves fun p _ _ Q _ _ _ _ _ M _ _ _ 𝓘 => A.G1 M → IsFunctionFieldOfGenus (PadicAlgCl p) M 1 ∧ ∃ (r : ℕ) (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Q), 𝓘 \ {{1}} = GenusOneCuspSets S
def FixesAtMostOnePlace : Prop := A.ForAllOpenCurves fun p _ Ω _ _ _ _ _ _ _ _ _ h _ => ∀ V V' : ValuationSubring Ω, IsPlaceTrivialOnConstants (PadicAlgCl p) V → IsPlaceTrivialOnConstants (PadicAlgCl p) V' → ∀ y ∈ AbsoluteGenusZero.InertiaImage h V ∩ AbsoluteGenusZero.InertiaImage h V', y ≠ 1 → ∃ u ∈ h.ker, ∀ z, u.1 z ∈ V' ↔ z ∈ V
def FX : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Type) [Field M] [Algebra (PadicAlgCl p) M] (θ : M ≃ₐ[PadicAlgCl p] M) (V : Fin 5 → ValuationSubring M), IsFunctionFieldOfGenus (PadicAlgCl p) M 1 → Function.Injective V →
  (∀ i, IsPlaceTrivialOnConstants (PadicAlgCl p) (V i) ∧ ∀ z, θ z ∈ V i ↔ z ∈ V i) → θ = 1
def MovedLevelsAreCurves : Prop := A.ForAllOpenCurves fun p _ Ω _ _ _ _ _ _ M _ _ h 𝓘 => ∀ (l : A.LayerWithFilledCusps h) α, KeepsCusps₂ 𝓘 α → ∃ (L : IntermediateField (PadicAlgCl p) Ω) (C : _) (k : Ge L →* l.P), HyperbolicCurves.IsProPCurveGroup p C k ∧ (∀ z, z ∈ L ↔ ∀ u, α⁻¹ (h u) ∈ l.O → u.1 z = z) ∧
  ∀ (u : Ge M) (v : Ge L) (y : l.O.toSubgroup), (∀ z, u.1 z = v.1 z) → h u = α y → k v = l.q y
def LevelMapMemInertiaGroup : Prop := A.ForAllOpenCurves fun p _ Ω _ _ _ _ _ _ M _ _ h 𝓘 => A.G1 M → ∀ (l : A.LayerWithFilledCusps h) H₀ n U α β (θ : Ω ≃ₐ[PadicAlgCl p] Ω), H₀ ∈ 𝓘 \ {{1}} → l.O ≤ U → IsCuspModifiedLevel 𝓘 ∅ H₀ n U (l.q.ker.map l.O.toSubgroup.subtype) → KeepsCusps₂ 𝓘 α → KeepsCusps₂ 𝓘 β → α '' H₀ = β '' H₀ →
  (∀ y, (α y)⁻¹ * β y ∈ (Subgroup.closure (⋃₀ 𝓘)).topologicalClosure) → (∀ (u : Ge M) (y : l.O.toSubgroup), h u = α y → ∃ (v : Ge M) (y' : l.O.toSubgroup), (∀ z, u.1 (θ z) = θ (v.1 z)) ∧ h v = β y' ∧ l.q y' = l.q y) →
  (∀ v : Ge M, β⁻¹ (h v) ∈ l.O → ∃ u : Ge M, (∀ z, u.1 (θ z) = θ (v.1 z)) ∧ α⁻¹ (h u) ∈ l.O) →
  IsConjugationModulo (α⁻¹ * β) H₀ U (l.q.ker.map l.O.toSubgroup.subtype)
def T5 : Prop := A.ForAllCurveExtensions fun _ _ _ _ Ω Q _ _ _ _ _ _ _ _ _ _ _ M _ _ 𝓘 ι h j π => A.G1 M → ∀ H₀ ∈ 𝓘 \ {{1}}, (∃ l : A.LayerWithFilledCusps h, l.FilledLayerCondition ι j π) → ∃ T : Finset Ω, ∀ γ : RingAut Ω, (∀ z ∈ T, γ z = z) → ∀ e, ExtendsImageOnConstants ι π γ e → ∃ (α β : MulAut Q) (q : Q),
  ActsByRelation h γ (α · = ·) ∧ (∀ y, j (q * β y * q⁻¹) = e * j y * e⁻¹) ∧ ∀ (l : A.LayerWithFilledCusps h) n U, l.O ≤ U → IsCuspModifiedLevel 𝓘 ∅ H₀ n U (l.q.ker.map l.O.toSubgroup.subtype) → l.FilledLayerCondition ι j π → IsConjugationModulo (α⁻¹ * β) H₀ U (l.q.ker.map l.O.toSubgroup.subtype)
def ForAllGenusOneSurfaceGroups (R : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (r : ℕ), CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Q → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] r S, p ≠ 2 → R p Q r S
def DeepUnramifiedLayerBases : Prop := ForAllGenusOneSurfaceGroups fun p _ Q _ _ _ _ S => ∀ H₀ ∈ GenusOneCuspSets S, ∀ U O : OpenSubgroup Q, ⋃₀ GenusOneCuspSets S ⊆ U → ∃ V ≤ U, ⋃₀ GenusOneCuspSets S ⊆ V ∧ ∃ (n : ℕ) (x : Fin (n + 2) → V.toSubgroup) (B : Fin n → Set Q), A.IsFreeProPOn₂ p x ∧ (x 0).1 ∈ O ∧ (x 1).1 ∈ O ∧
  (∀ m, B m ∈ GenusOneCuspSets S ∧ B m = closure (Subgroup.zpowers (x m.succ.succ).1 : Set Q)) ∧ ∀ H ∈ GenusOneCuspSets S, ∃ u ∈ V, H = MulAut.conj u '' H₀ ∨ ∃ m, H = MulAut.conj u '' B m
def BoundedLengthWords : Prop := A.ForAllGroupsWithTuples fun p _ F _ _ _ x => ∀ (G : Type) [Group G] [Finite G] (t : F →* G) (y : F), IsPGroup p G → IsLocallyConstant t → t (x 0) = 1 → t (x 1) = 1 → (∀ s : Finset _, s.card ≤ Nat.card G → ∃ s' ⊇ s, ∃ a, Nat.card G ≤ p ^ a ∧
  y ∈ closure (Subgroup.normalClosure ({z | ∃ m ∉ s', z = x (Fin.succ (Fin.succ m))} ∪ Set.range (· ^ p ^ a)) : Set F)) → t y = 1
def GenusOneSurfaceGroupLemma : Prop := ForAllGenusOneSurfaceGroups fun p _ Q _ _ _ _ S => ∀ H₀ ∈ GenusOneCuspSets S, ∀ k : MulAut Q, (∀ 𝓨 ⊆ GenusOneCuspSets S, 𝓨.Finite → ∃ᶠ a in atTop, ∃ U N, IsCuspModifiedLevel (insert {1} (GenusOneCuspSets S)) 𝓨 H₀ (p ^ a) U N ∧ IsConjugationModulo k H₀ U N) → ∃ q, ∀ y, k y = q * y * q⁻¹
def OfU : Prop := (FixesAtMostOnePlace → MovedLevelsAreCurves ∧ (HyperbolicCurves.NonabelianMapGeometricIff → A.GroupTupleLemma → SurfaceWordLemma → FX → MovedLevelsAreCurves → LevelMapMemInertiaGroup)) ∧ (HyperbolicCurves.NonabelianMapGeometricIff → A.FieldMapsAct → SurfaceWordLemma → FixesAtMostOnePlace → MovedLevelsAreCurves → LevelMapMemInertiaGroup → T5) ∧ (A.GroupTupleLemma → DeepUnramifiedLayerBases) ∧ (DeepUnramifiedLayerBases → BoundedLengthWords → GenusOneSurfaceGroupLemma) ∧ (SurfaceWordLemma → T5 → GenusOneSurfaceGroupLemma → GenusOneTuplesLemma)
end ProPGrothendieck.CurveTowers.T.U
