import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.HyperbolicMarkedExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.MovingCuspExistence

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Pointwise
section
variable (p : ℕ) (G : Type) [Group G] {X : Type} [TopologicalSpace X] [MulAction G X] (R : Setoid X)
def IsClopenSaturated (C : Set X) : Prop := IsClopen C ∧ ∀ s t, R s t → s ∈ C → t ∈ C
def IsVirtuallyPPowerOnClopens (X : Type) [TopologicalSpace X] [MulAction G X] : Prop := ∃ G₀ : Subgroup G, G₀.index ≠ 0 ∧
  ∀ C : Set X, IsClopen C → (MulAction.stabilizer G C).index ≠ 0 ∧ ∃ a, ∀ x ∈ G₀, x ^ p ^ a • C = C
def IsSeparatedWithInfiniteOrbits (W : Set X) : Prop := IsVirtuallyPPowerOnClopens p G X ∧ (∀ x : G, Continuous (x • · : X → X)) ∧ (∀ (x : G) s t, R s t → R (x • s) (x • t)) ∧
  (∀ s t, ¬ R s t → ∃ C, IsClopenSaturated R C ∧ s ∈ C ∧ t ∉ C) ∧ IsClopenSaturated R W ∧ ∀ t ∈ W, ∀ H : Subgroup G, (∀ x ∈ H, R (x • t) t) → H.index = 0
variable {G} {N : Type} [CommGroup N] [TopologicalSpace N] (a : G →* MulAut N) (D : Subgroup G)
def EquivariantEndomorphisms : Set (N →* N) := {e | Continuous e ∧ ∀ d ∈ D, ∀ x, e (a d x) = a d (e x)}
def IsSpread₂ (ψ : G) : Prop := ∀ (V : OpenSubgroup N) (K L : Subgroup (N →* N)), (L : Set (N →* N)) = EquivariantEndomorphisms a D → K ≤ L → (∀ e ∈ L, e.range ≤ V → e ∈ K) → K.relIndex L ≠ 0 →
  (∀ e ∈ K, (a ψ).toMonoidHom.comp (e.comp (a ψ⁻¹).toMonoidHom) ∈ K) → MonoidHom.id N ∈ K
variable {p} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] (χ : G →* ℤ_[p]ˣ) (ac : G →* MulAut F)
def IsSuccLayer {j : ℕ} (μ : N → TestFunctionFunctional p (Fin (j + 1) → F)) : Prop := Function.Injective μ ∧ (∀ x y, μ (x * y) = μ x + μ y) ∧ (∀ m, IsAutomorphismLeadingTerm m ↔ ∃ x, μ x = m) ∧
  (∀ k φ, IsLocallyConstant fun x => μ x k φ) ∧ ∀ z x k φ ψ, IsScaledPullback ((χ z : ℤ_[p]) ^ (j + 1)) (ac z ∘ ·) φ ψ → μ (a z x) k φ = μ x k ψ
variable {χ ac} [TopologicalSpace G]
def IsCompactModel (Γ : MeasureFilteredGroup₂ χ ac) : Prop := Continuous χ ∧ (∀ f, Continuous fun b => ac b f) ∧ (∀ j, IsClosed (Γ.H j : Set G)) ∧
  (∀ j k φ, IsLocallyConstant fun b : Γ.H j => Γ.pr j b k φ) ∧ ∀ j (m : TestFunctionFunctional p (Fin (j + 1) → F)), IsAutomorphismLeadingTerm m ↔ ∃ b ∈ Γ.H (j + 1), Γ.pr (j + 1) b = m
def IsTopologicallyFinitelyGenerated₂ (H : Subgroup G) : Prop := ∃ Y : Finset G, (H : Set G) = closure (Subgroup.closure (Y : Set G))
end
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ}
def IsLiftModuloLevel (X : HyperbolicMarkedExtension p g n) {Q : Type} [Group Q] [TopologicalSpace Q] {la : Q →* ℤ_[p]ˣ} {ac : Q →* MulAut X.F} (Γ : MeasureFilteredGroup₂ la ac) (j : ℕ) (G : Subgroup (X.E × Q)) : Prop :=
  IsClosed (G : Set (X.E × Q)) ∧ (∀ x ∈ G, la x.2 = X.χ (X.M.π x.1) ∧ ac x.2 = KernelConj X.M x.1) ∧ (∀ e, ∃ b, (e, b) ∈ G) ∧ ∀ b, (1, b) ∈ G ↔ b ∈ Γ.H j
def PreservesCuspsAndCupForm {F F' : Type} [Group F] [TopologicalSpace F] [Group F'] [TopologicalSpace F'] (S : CuspidalExtension.ProPSurfaceGroup p g n F) (S' : CuspidalExtension.ProPSurfaceGroup p g n F') (f : F → F') : Prop :=
  (∀ i, ∃ i', IsConj (S'.c i' (ofAdd 1)) (f (S.c i (ofAdd 1)))) ∧
  ∀ l m : F' →ₜ* Multiplicative ℤ_[p], (∀ i t, l (S'.c i t) = 1) → (∀ i t, m (S'.c i t) = 1) → S.om (l ∘ f) (m ∘ f) = S'.om l m
def IsMarkedExtensionIso₂ (Y Y' : HyperbolicMarkedExtension p g n) (b : Y.B ≃ₜ* Y'.B) (e : Y.E ≃ₜ* Y'.E) : Prop := (∀ x, Y'.χ (b x) = Y.χ x) ∧ (∀ x, Y'.M.π (e x) = b (Y.M.π x)) ∧
  ∃ f : Y.F ≃ₜ* Y'.F, (∀ q, Y'.M.j (f q) = e (Y.M.j q)) ∧ PreservesCuspsAndCupForm Y.M.S Y'.M.S f
def Up.CentralizerMovesPointFiniteIndex {X : HyperbolicMarkedExtension p g n} (U : Up X) (x : U.P) : Prop := ∃ H : Subgroup X.F, H.index ≠ 0 ∧ ∀ y ∈ H, ∃ e, U.A.N.π e = X.M.j y ∧ Commute e (U.A.N.j x)
end
def CompactActionBlocks : Prop := ∀ (p : ℕ) [Fact p.Prime] (G X : Type) [Group G] [TopologicalSpace X] [CompactSpace X] [MulAction G X] (R : Setoid X) (W : Set X) (H : Subgroup G) (k : ℕ),
  IsSeparatedWithInfiniteOrbits p G R W → H.index ≠ 0 → ∃ (m : ℕ) (C : Fin m → Set X) (x : Fin m → Fin (p ^ k) → H), (∀ i, IsClopenSaturated R (C i) ∧ C i ⊆ W ∧ ∀ l, (x i l).1 • C i ⊆ W) ∧
    ∀ t ∈ W, ∃! z : Fin m × Fin (p ^ k), t ∈ (x z.1 z.2).1 • C z.1
def IZ : Prop := ∀ (p : ℕ) [Fact p.Prime] (G X : Type) [Group G] [TopologicalSpace X] [CompactSpace X] [MulAction G X] (R : Setoid X) (W : Set X) (k : ℕ)
  (T : AddSubgroup (LocallyConstant X (ZMod (p ^ k)))) (m : LocallyConstant X (ZMod (p ^ k)) → ZMod (p ^ k)), IsSeparatedWithInfiniteOrbits p G R W → (∀ φ ∈ T, ∀ ψ ∈ T, m (φ + ψ) = m φ + m ψ) →
  (∀ φ ∈ T, ∀ C (h : IsClopenSaturated R C), φ.indicator h.1 ∈ T) → (∀ φ ∈ T, ∀ ψ ∈ T, ∀ x : G, (∀ t, ψ t = φ (x • t)) → m φ = m ψ) → ∀ φ ∈ T, (∀ t ∉ W, φ t = 0) → m φ = 0
def CompactFamilyClassesSeparated : Prop := ∀ (Z X : Type) [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] (R : Setoid X) (τ : Z × X → X)
  (A B : Set X), Continuous τ → (∀ s t, R s t ↔ ∃ z, τ (z, s) = t) → IsClosed A → IsClosed B → (∀ s ∈ A, ∀ t ∈ B, ¬ R s t) → ∃ C, IsClopenSaturated R C ∧ A ⊆ C ∧ Disjoint B C
def SurfaceGroupAffineActions : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (_ : CuspidalExtension.ProPSurfaceGroup p g n F) (G : Type) [Group G] [MulAction G F] (j : ℕ),
  (∀ x : G, ∃ (l : F) (σ : MulAut F), Continuous σ ∧ ∀ q, x • q = l * σ q) → IsVirtuallyPPowerOnClopens p G (Fin j → F)
def LayersStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (F Q : Type) [Group F] [TopologicalSpace F] [Pf F] [Group Q] [TopologicalSpace Q] [Pf Q] (la : Q →* ℤ_[p]ˣ) (ac : Q →* MulAut F) (Γ : MeasureFilteredGroup₂ la ac) (j : ℕ), IsCompactModel Γ →
  ∃ (N : Type) (_ : CommGroup N) (_ : TopologicalSpace N) (_ : Pf N) (a : Q →* MulAut N) (μ : N → TestFunctionFunctional p (Fin (j + 1) → F)) (ν : Γ.H (j + 1) →ₜ* N),
    IsSuccLayer a la ac μ ∧ Function.Surjective ν ∧ (Continuous fun z : Q × N => a z.1 z.2) ∧ (∀ b, μ (ν b) = Γ.pr (j + 1) b) ∧
    ∀ (z : Q) (b b' : Γ.H (j + 1)), b'.1 = z * b * z⁻¹ → ν b' = a z (ν b)
def LayersAreSpread : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : CuspidalExtension.ProPSurfaceGroup p g n F) (G N : Type) [Group G] [TopologicalSpace G] [Pf G] [CommGroup N] [TopologicalSpace N] [Pf N] (χ : G →* ℤ_[p]ˣ) (ac : G →* MulAut F) (a : G →* MulAut N)
  (j : ℕ) (μ : N → TestFunctionFunctional p (Fin (j + 1) → F)) (D : Subgroup G) (ψ : G), 2 < 2 * g + n → (Continuous fun z : G × F => ac z.1 z.2) → (∀ x, S.HasCuspExponent (ac x) (χ x)) → IsSuccLayer a χ ac μ →
  IsProPGroup₃ p N ∧ (D.Normal → IsClosed (D : Set G) → D ≤ χ.ker → ¬ IsOfFinOrder (χ ψ) → IsSpread₂ a D ψ)
def SectionWithFixedClass : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (_ : CuspidalExtension.ProPSurfaceGroup p g n F) (G N : Type) [Group G] [TopologicalSpace G] [Pf G] [CommGroup N] [TopologicalSpace N] [Pf N] (a : G →* MulAut N) (ι : N →ₜ* G) (T D : Subgroup G) (t : T →ₜ* F)
  (Y : Finset G) (ψ : G), Function.Injective ι → (∀ z x, ι (a z x) = z * ι x * z⁻¹) → IsProPGroup₃ p N → T.Normal → D.Normal → IsClosed (T : Set G) → T ≤ D → (∀ x, ι x ∈ T) →
  Function.Surjective t → (∀ y : T, t y = 1 ↔ ∃ x, ι x = y) → (Y : Set G) ⊆ D → D ≤ (Subgroup.closure Y ⊔ T ⊔ D ⊓ Subgroup.centralizer T).topologicalClosure → IsSpread₂ a D ψ →
  ∃ s : F →ₜ* T, (∀ q, t (s q) = q) ∧ ∀ d ∈ D, ∃ x, ∀ q, ∃ q', ι x * d * s q * (ι x * d)⁻¹ = s q'
def SurfaceGroupCuspidalElements : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : CuspidalExtension.ProPSurfaceGroup p g n F), 2 < 2 * g + n → (∀ x y, IsTrivialOrCuspidal S x → IsTrivialOrCuspidal S y → IsTrivialOrCuspidal S (x * y * x⁻¹ * y⁻¹) → Commute x y) ∧
  (∀ i s y, s ≠ 1 → Commute y (S.c i s) → ∃ t, y = S.c i t) ∧ (∀ i i' s t y, s ≠ 1 → y * S.c i s * y⁻¹ = S.c i' t → i = i' ∧ s = t ∧ ∃ u, y = S.c i u) ∧
  ∀ (H : Subgroup F) (x : F), H.index ≠ 0 → (∀ y ∈ H, Commute y x) → x = 1
def ForAllFixedClasses (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] (_ : CuspidalExtension.ProPSurfaceGroup p g n F) (j : ℕ), (F → TestFunctionFunctional p (Fin (j + 1) → F)) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (D : Subgroup X.E) (j : ℕ) (o : X.F → TestFunctionFunctional p (Fin (j + 1) → X.F)), X.IsGeometricSubgroup D → X.FiniteOrbitTrivialOrCuspidal D → Zce o →
    (∀ d ∈ D, ∃ o', IsScaledTransportOf (KernelConj X.M d) 1 o o' ∧ IsMeasureCoboundary₂ (o - o')) → T p g n X.F X.M.S j o
def BoundsOnEachCusp {p : ℕ} [Fact p.Prime] {g n j : ℕ} {F : Type} [Group F] [TopologicalSpace F] (S : CuspidalExtension.ProPSurfaceGroup p g n F) (o : F → TestFunctionFunctional p (Fin j → F)) : Prop :=
  ∀ i k (φ : LocallyConstant (Fin j → F) (ZMod (p ^ k))), (∀ t, φ (MulAut.conj (S.c i (ofAdd 1)) ∘ t) = φ t) → (∀ s, φ (S.c i ∘ s) = 0) → o (S.c i (ofAdd 1)) k φ = 0
def FixedClassesBoundOnCusps : Prop := ForAllFixedClasses fun _ _ _ _ _ _ _ S _ o => BoundsOnEachCusp S o
def HR : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : CuspidalExtension.ProPSurfaceGroup p g n F) (j : ℕ) (o : F → TestFunctionFunctional p (Fin j → F)), 2 < 2 * g + n → Zce o → BoundsOnEachCusp S o → IsCoboundaryOnCusps S o
def FixedClassCoboundaryStatement : Prop := ForAllFixedClasses fun _ _ _ _ _ _ _ S _ o => IsCoboundaryOnCusps S o → IsMeasureCoboundary₂ o
def X1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (D : Subgroup X.E) (G N : Type) [Group G] [TopologicalSpace G] [Pf G] [CommGroup N] [TopologicalSpace N] [Pf N] (a : G →* MulAut N) (ι : N →ₜ* G) (t : G →ₜ* X.E)
  (j : ℕ) (μ : N → TestFunctionFunctional p (Fin (j + 1) → X.F)), X.Fr D → Function.Injective ι → (∀ z x, ι (a z x) = z * ι x * z⁻¹) → Function.Surjective t → (∀ y, t y = 1 ↔ ∃ x, ι x = y) →
  IsSuccLayer a (X.χ.comp (X.M.π.comp t).toMonoidHom) ((KernelConj X.M).comp t.toMonoidHom) μ →
  (∀ d ∈ D, KernelConj X.M d = 1 → ∃ z, t z = d ∧ ∀ y, X.M.π (t y) = 1 → Commute z y) → ∃ s : X.E →ₜ* G, ∀ e, t (s e) = e
def ClopenClassStep : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (D : Subgroup X.E) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (la : Q →* ℤ_[p]ˣ) (ac : Q →* MulAut X.F) (Γ : MeasureFilteredGroup₂ la ac) (j : ℕ) (G : Subgroup (X.E × Q)),
  X.Fr D → IsCompactModel Γ → IsLiftModuloLevel X Γ (j + 1) G → ∃ G' ≤ G, IsLiftModuloLevel X Γ (j + 2) G'
def A1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n), ∃ (P : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P), Nonempty (AddedCusp X.M (1 : Unit →* X.E) P P)
def MovingCuspExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (D : Subgroup X.E), X.Fr D → Nonempty (Up X)
def N1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (U : Up X) (x : U.P) (i : Fin n) (s : Multiplicative ℤ_[p]), U.CentralizerMovesPointFiniteIndex x → s ≠ 1 → U.A.φ x = U.A.φ (U.A.N.S.c i.castSucc s) →
  ∃ q, U.A.φ q = 1 ∧ x = q * U.A.N.S.c i.castSucc s * q⁻¹
def N2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (U : Up X) (Λ : KernelMeasureFiltration (FilledGroupOfAddedCusp U.A X.hy)) (x : U.P), U.CentralizerMovesPointFiniteIndex x → U.A.φ x = 1 →
  x = 1 ∨ ∃ q s, s ≠ 1 ∧ q * x * q⁻¹ * (U.A.N.S.c (Fin.last n) s)⁻¹ ∈ Λ.H 2
def N3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (U : Up X), ∃ Λ : KernelMeasureFiltration (FilledGroupOfAddedCusp U.A X.hy), ∀ x s, U.CentralizerMovesPointFiniteIndex x → s ≠ 1 → x * (U.A.N.S.c (Fin.last n) s)⁻¹ ∈ Λ.H 2 →
  ∃ q, U.A.φ q = 1 ∧ x = q * U.A.N.S.c (Fin.last n) s * q⁻¹
def MovingCuspBasicProperties : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (U : Up X), (∀ x y, X.M.π x = X.M.π y → ∃ e, U.A.N.π e = x ∧ U.A.f e = y) ∧
  (∀ i y, ∃ e, U.A.N.π e = X.M.j y ∧ ∀ s, Commute e (U.A.N.j (U.A.N.S.c i s))) ∧
  (∀ d, KernelConj X.M d = 1 → ∃ e, U.A.N.π e = d ∧ KernelConj U.A.N e = 1) ∧
  (∀ e s t, s ≠ 1 → KernelConj U.A.N e (U.A.N.S.c (Fin.last n) s) = U.A.N.S.c (Fin.last n) t → U.A.f e = U.A.N.π e) ∧
  IsTopologicallyFinitelyGenerated₂ ((X.M.π.comp U.A.N.π).toMonoidHom.ker) ∧ IsProPGroup₃ p (X.M.π.comp U.A.N.π).toMonoidHom.ker
def MovingCuspIsFrame : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (D : Subgroup X.E) (U : Up X), X.Fr D → U.fo.Fr (D.comap U.A.N.π.toMonoidHom)
def MapsOverIdentityAreInner : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (U : Up X) (τ : U.E →ₜ* U.E), (∀ e, U.A.N.π (τ e) = U.A.N.π e) → (∀ e, U.A.f (τ e) = U.A.f e) →
  X.HasInfiniteOrderExponent → ∃ q, U.A.φ q = 1 ∧ ∀ e, τ e = U.A.N.j q * e * (U.A.N.j q)⁻¹
def FinitelyManyRelations : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (_ : CuspidalExtension.ProPSurfaceGroup p g n F) (D : Type) [Group D] [TopologicalSpace D] [Pf D] (t : D →ₜ* F), IsProPGroup₃ p D → IsTopologicallyFinitelyGenerated₂ (⊤ : Subgroup D) → Function.Surjective t →
  ∃ Z : Finset D, (t.toMonoidHom.ker : Set D) = closure (Subgroup.normalClosure (Z : Set D))
def ProfiniteModuleActionStatement : Prop := ∀ (G N : Type) [Group G] [TopologicalSpace G] [Pf G] [CommGroup N] [TopologicalSpace N] [Pf N] (a : G →* MulAut N) (K D : Subgroup G) (Z : Finset D) (ψ : G) (h : K →ₜ* N),
  (Continuous fun z : G × N => a z.1 z.2) → K.Normal → D.Normal → K ≤ D → (K.subgroupOf D : Set D) = closure (Subgroup.normalClosure (Z : Set D)) →
  (∀ (z : G) (x y : K), y.1 = z * x * z⁻¹ → h y = a z (h x)) → IsSpread₂ a D ψ → ∀ x, h x = 1
def KernelActsTrivially : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (B P E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] (r : B →ₜ* X.E) (A : AddedCusp X.M r.toMonoidHom P E),
  X.HasInfiniteOrderExponent → Function.Surjective r → IsTopologicallyFinitelyGenerated₂ (X.M.π.comp r).toMonoidHom.ker → IsProPGroup₃ p (X.M.π.comp r).toMonoidHom.ker → ∀ x, r x = 1 → x ∈ A.Z
def MapToMovingCusp : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (U : Up X) (B P E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] (r : B →ₜ* X.E) (A : AddedCusp X.M r.toMonoidHom P E) (α : P ≃ₜ* U.P),
  IsAddedCuspEquivariantIso A U.A r ⊤ α → PreservesCuspsAndCupForm A.N.S U.A.N.S α ∧ ∃ Θ : E →ₜ* U.E, (∀ e, U.A.N.π (Θ e) = r (A.N.π e) ∧ U.A.f (Θ e) = A.f e) ∧ (∀ q, Θ (A.N.j q) = U.A.N.j (α q)) ∧
    (Function.Bijective r → Function.Bijective Θ)
def SwapLastTwoCusps : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (U : Up X) (V : Up U.fo), ∃ N : Mx V.fo.χ g (n + 1 + 1) V.P V.E, N.j = V.A.N.j ∧ N.π = V.A.N.π ∧ N.S.a = V.A.N.S.a ∧ N.S.b = V.A.N.S.b ∧
  (∀ i s, IsConj (N.S.c i s) (V.A.N.S.c (Equiv.swap (Fin.last n).castSucc (Fin.last _) i) s)) ∧
  ∀ e, ∃ q, e * N.j (N.S.c (Fin.last _) (ofAdd 1)) * e⁻¹ = N.j (q * N.S.c (Fin.last _) (ofAdd (V.fo.χ (N.π e) : ℤ_[p])) * q⁻¹)
def ForgetMiddlePoint : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (U : Up X) (V : Up U.fo), X.HasInfiniteOrderExponent → ∃ (σ : U.E →ₜ* U.E) (W : AddedCusp U.A.N σ.toMonoidHom V.P V.E), W.N.j = V.A.N.j ∧ W.N.π = V.A.N.π ∧
  PreservesCuspsAndCupForm V.A.N.S W.N.S id ∧ (∀ s, IsConj (W.N.S.c (Fin.last _) s) (V.A.N.S.c (Fin.last n).castSucc s)) ∧ (∀ x, U.A.N.π (σ x) = U.A.f x) ∧ ∀ e, U.A.f (W.f e) = U.A.f (V.A.f e)
def L1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (U : Up X) (V : Up U.fo), X.HasInfiniteOrderExponent → ∃ (s : U.E ≃ₜ* U.E) (Θ : V.E ≃ₜ* V.E), (∀ x, U.A.N.π (s x) = U.A.f x) ∧
  X.ConjugateByFibre (U.A.f ∘ s) U.A.N.π ∧ IsMarkedExtensionIso₂ V.fo V.fo s Θ ∧ ∀ e, U.A.f (V.A.f (Θ e)) = U.A.f (V.A.f e)
def L2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (X' : HyperbolicMarkedExtension p g n) (U : Up X) (U' : Up X') b e, X.HasInfiniteOrderExponent → IsMarkedExtensionIso₂ X X' b e → ∃ Θ, IsMarkedExtensionIso₂ U.fo U'.fo e Θ ∧ ∀ x, U'.A.f (Θ x) = e (U.A.f x)
def NoFinitelyGeneratedStableModule : Prop := ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Group F] [TopologicalSpace F] [Pf F] [Group L] [TopologicalSpace L] [Pf L] (c : Multiplicative ℤ_[p] →ₜ* F) (j : ℕ) (μ : L → TestFunctionFunctional p (Fin (j + 1) → F)), Function.Injective c → IsTopologicallyFinitelyGenerated₂ (⊤ : Subgroup L) →
  (∀ x, IsPadicMeasure₂ (μ x)) → (∀ x y, μ (x * y) = μ x + μ y) → (∀ k φ, IsLocallyConstant fun x => μ x k φ) →
  (∀ x, ∃ y, ∀ k φ ψ, IsScaledPullback 1 (c (ofAdd 1) • ·) φ ψ → μ y k φ = μ x k ψ) → ∀ x, μ x = 0
def R1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (U : Up X) (A : Type) [Group A] [TopologicalSpace A] [Pf A] (α β : A →ₜ* U.E), X.HasInfiniteOrderExponent → Function.Surjective β → IsTopologicallyFinitelyGenerated₂ β.toMonoidHom.ker →
  (∀ a, U.A.N.π (α a) = U.A.N.π (β a) ∧ U.A.f (α a) = U.A.f (β a)) → U.fo.ConjugateByFibre α β
def MovingCuspTowerStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (r : ℕ) (Y : HyperbolicMarkedExtension p g (n + r)) (t : MovingCuspTower X r Y) (A : Type) [Group A] [TopologicalSpace A] [Pf A] (α β : A →ₜ* Y.E), X.HasInfiniteOrderExponent → Nonempty (Up Y) →
  Function.Surjective β → IsTopologicallyFinitelyGenerated₂ β.toMonoidHom.ker → (∀ i, X.ConjugateByFibre (t.pj i ∘ α) (t.pj i ∘ β)) → ∃ y, X.M.π (t.pj 0 y) = 1 ∧ ∀ a, α a = y * β a * y⁻¹
def SwapAdjacentPoints : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (r : ℕ) (Y : HyperbolicMarkedExtension p g (n + r)) (t : MovingCuspTower X r Y) (k : Fin r), X.HasInfiniteOrderExponent → Nonempty (Up Y) →
  ∃ Θ : Y.E ≃ₜ* Y.E, (∀ i, X.ConjugateByFibre (t.pj (Equiv.swap k.castSucc k.succ i) ∘ Θ) (t.pj i)) ∧ (k.succ ≠ Fin.last r → ∃ b, IsMarkedExtensionIso₂ Y Y b Θ)
def N0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (X : HyperbolicMarkedExtension p g 0) (U : Up X) (x : U.P), U.CentralizerMovesPointFiniteIndex x → U.A.φ x = 1
def ClopenClassImplications : Prop := (CompactActionBlocks → IZ) ∧ (CompactActionBlocks → CompactFamilyClassesSeparated → SurfaceGroupAffineActions → LayersAreSpread) ∧ (IZ → CompactFamilyClassesSeparated → SurfaceGroupAffineActions → SurfaceGroupCuspidalElements → FixedClassesBoundOnCusps ∧ FixedClassCoboundaryStatement) ∧ (CompactFamilyClassesSeparated → SurfaceGroupCuspidalElements → HR) ∧ (LayersAreSpread → SectionWithFixedClass → FixedClassesBoundOnCusps → HR → FixedClassCoboundaryStatement → X1) ∧ (LayersStatement → X1 → ClopenClassStep) ∧ (ClopenClassStep → A1 → MovingCuspExists) ∧
  (IZ → CompactFamilyClassesSeparated → SurfaceGroupAffineActions → SurfaceGroupCuspidalElements → MovingCuspBasicProperties → N1 ∧ N2 ∧ N3) ∧ (SurfaceGroupCuspidalElements → MovingCuspBasicProperties) ∧ (MovingCuspBasicProperties → N1 → N2 → N3 → MovingCuspIsFrame) ∧ (SurfaceGroupCuspidalElements → MovingCuspBasicProperties → N1 → N2 → N3 → MapsOverIdentityAreInner) ∧ (LayersStatement → LayersAreSpread → FinitelyManyRelations → ProfiniteModuleActionStatement → KernelActsTrivially) ∧ (SurfaceGroupCuspidalElements → SwapLastTwoCusps) ∧
  (MovingCuspBasicProperties → KernelActsTrivially → MapToMovingCusp → SwapLastTwoCusps → ForgetMiddlePoint) ∧ (MovingCuspBasicProperties → MapsOverIdentityAreInner → MapToMovingCusp → ForgetMiddlePoint → L1) ∧ (MapToMovingCusp → L2) ∧ (MovingCuspBasicProperties → NoFinitelyGeneratedStableModule → MapsOverIdentityAreInner → R1) ∧ (MovingCuspBasicProperties → L1 → R1 → MovingCuspTowerStatement) ∧ (L1 → L2 → SwapAdjacentPoints) ∧ (MovingCuspExists → MovingCuspIsFrame → FrameExtendsToAllLevels) ∧
  (L2 → SwapAdjacentPoints → MovingCuspTowerStatement → TowersUniqueAndSymmetric) ∧ (MovingCuspBasicProperties → N0) ∧ (MovingCuspBasicProperties → N0 → N2 → N3 → MovingCuspExists → MovingCuspIsFrame → X3)
end ProPGrothendieck.MarkedExtensions₂
