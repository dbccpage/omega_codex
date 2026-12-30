import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace MiddleDegreeVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def AdjCalc : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (g : ℕ) (X Y : AbS R g) (c : Cl.Pic X.A) (c' : Cl.Pic Y.A),
  (∀ (f : Hom X Y) (f' : Hom Y X) (m : ℕ), 0 < m → Mult c c' f m → Hom.comp f' f = m • Hom.id X →
    Adj c c' f f' ∧ Mult c' c f' m) ∧
  (∀ (f : Hom X Y) (m n : ℕ), 0 < n → Mult c c' (n • f) (n ^ 2 * m) → Mult c c' f m) ∧
  (∀ (Z : AbS R g) (c'' : Cl.Pic Z.A) (f : Hom X Y) (f' : Hom Y X) (h : Hom Y Z) (m n N : ℕ), 0 < N → 0 < m →
    Hom.comp f' f = N • Hom.id X → Mult c c' f m → Mult c c'' (Hom.comp h f) (m * n) → Mult c' c'' h n) ∧
  ∀ (O : Type) [CommRing O] [StarRing O] (i : O →+* End Y) (t N : ℕ) (h : Hom X Y) (h' k' : Hom Y X),
    IsPol ⟨Y, i⟩ c' t → 0 < N → Nat.Coprime t N → Adj c c' h h' → h' = N • k' → ∃ k, h = N • k
def DivisibilityAtPlaceCalculus : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R],
  (∀ w, L.IsUnitAtPlace₂ w 1 ∧ L.IsUnitAtPlace₂ w (L.e w) ∧ (∀ b b', L.IsUnitAtPlace₂ w b → L.IsUnitAtPlace₂ w b' → L.IsUnitAtPlace₂ w (b * b')) ∧
    (∀ b, L.IsUnitAtPlace₂ w b ↔ L.IsUnitAtPlace₂ (L.c w) (star b)) ∧ (∀ b, L.IsUnitAtPlace₂ w b → b ≠ 0) ∧ (∀ n : ℕ, ¬ L.l ∣ n → L.IsUnitAtPlace₂ w n) ∧
    ∀ n : ℕ, ∃ b, L.IsUnitAtPlace₂ w b ∧ (∃ b' b'', b - 1 = (L.l : O) ^ n * b' + (1 - L.e w) ^ n * b'') ∧
      ∀ u, u ≠ w → ∃ b' b'', b = (L.l : O) ^ n * b' + (1 - L.e u) ^ n * b'') ∧
  (∀ (X : AbelianSchemeWithAction₂ O R g) (b : O), b ≠ 0 → IsLinearWithQuasiInverse (X := X) (Y := X) (End.h (X.i b))) ∧
  (∀ (X Y Z : AbelianSchemeWithAction₂ O R g) (f : Hom X.X Y.X) (f' : Hom Y.X Z.X), IsLinearWithQuasiInverse f → IsLinearWithQuasiInverse f' → IsLinearWithQuasiInverse (Hom.comp f' f)) ∧
  (∀ (X Y : AbelianSchemeWithAction₂ O R g) (f : Hom X.X Y.X) (f' : Hom Y.X X.X) (n : ℕ), 0 < n → IsOrderLinearHom X.i Y.i f →
    Hom.comp f' f = n • Hom.id X.X → IsLinearWithQuasiInverse f' ∧ Hom.comp f f' = n • Hom.id Y.X) ∧
  (∀ (X Y Z : AbelianSchemeWithAction₂ O R g) (f : Hom X.X Y.X) (ρ ρ' : Hom Y.X Z.X), IsLinearWithQuasiInverse f →
    (Hom.comp ρ f = Hom.comp ρ' f → ρ = ρ') ∧ (IsOrderLinearHom X.i Z.i (Hom.comp ρ f) → IsOrderLinearHom Y.i Z.i ρ) ∧
    (IsLinearWithQuasiInverse (Hom.comp ρ f) → IsLinearWithQuasiInverse ρ) ∧ ∀ n : ℕ, 0 < n → n • ρ = n • ρ' → ρ = ρ') ∧
  ∀ (w : W) (X Y₁ Y₂ : AbelianSchemeWithAction₂ O R g) (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X), IsLinearWithQuasiInverse f₁ → IsOrderLinearHom X.i Y₂.i f₂ →
    (L.DividesAtPlace₂ w f₁ f₂ ↔ (L.KernelAtPlace₂ w f₁).le (L.KernelAtPlace₂ w f₂)) ∧
    (∀ (Z : AbelianSchemeWithAction₂ O R g) (h : Hom Z.X X.X), IsLinearWithQuasiInverse h → (L.DividesAtPlace₂ w (Hom.comp f₁ h) (Hom.comp f₂ h) ↔ L.DividesAtPlace₂ w f₁ f₂)) ∧
    (∀ r : ℕ, L.DividesAtPlace₂ w (L.l ^ r • f₁) (L.l ^ r • f₂) ↔ L.DividesAtPlace₂ w f₁ f₂) ∧
    ∀ (r : ℕ) (f' : Hom Y₁.X X.X), Hom.comp f' f₁ = L.mul X r → (∀ u, L.DividesAtPlace₂ u f₁ f₂) → ∃ ρ, Hom.comp ρ f₁ = f₂
def IsogenyDeterminedByKernelAtPlace : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R] (w : W) (r t : ℕ) (X Y₁ Y₂ : AbelianSchemeWithAction₂ O R g) (c : Cl.Pic X.X.A) (c₁ : Cl.Pic Y₁.X.A)
  (c₂ : Cl.Pic Y₂.X.A) (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X), ¬ L.l ∣ t → IsPol Y₁ c₁ t → IsPol Y₂ c₂ t →
  (∀ (g₁ : Hom Y₁.X X.X) (g₂ : Hom Y₂.X X.X), IsOrderLinearHom X.i Y₁.i f₁ → IsOrderLinearHom X.i Y₂.i f₂ → Hom.comp g₁ f₁ = L.mul X r →
    Hom.comp g₂ f₂ = L.mul X r → Mult c c₁ f₁ (L.l ^ r) → Mult c c₂ f₂ (L.l ^ r) →
    (L.DividesAtPlace₂ w f₁ f₂ ↔ L.DividesAtPlace₂ (L.c w) f₂ f₁) ∧ ((∀ u, L.Eqv u f₁ f₂ ∨ L.Eqv (L.c u) f₁ f₂) → IsoBy c₁ c₂ f₁ f₂)) ∧
  (L.AtW w r c c₁ f₁ → L.AtW w r c c₂ f₂ → L.Eqv w f₁ f₂ ∨ L.Eqv (L.c w) f₁ f₂ → IsoBy c₁ c₂ f₁ f₂)
def AtCalc : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R] (w : W) (X Y Z : AbelianSchemeWithAction₂ O R g) (c : Cl.Pic X.X.A) (c' : Cl.Pic Y.X.A) (c'' : Cl.Pic Z.X.A),
  (∀ r, L.AtW w r c c (L.mul X r)) ∧ ∀ (r : ℕ) (f : Hom X.X Y.X), L.AtW w r c c' f → IsLinearWithQuasiInverse f ∧ L.AtW (L.c w) r c c' f ∧
    (∀ s, L.AtW w (s + r) c c' (L.l ^ s • f)) ∧
    (∀ (s : ℕ) (f' : Hom Y.X Z.X), L.AtW w s c' c'' f' → L.AtW w (r + s) c c'' (Hom.comp f' f)) ∧
    (∀ (s t : ℕ) (f' : Hom Y.X Z.X), ¬ L.l ∣ t → IsPol Y c' t → L.AtW w (r + s) c c'' (Hom.comp f' f) → L.AtW w s c' c'' f') ∧
    (∀ f' : Hom Y.X X.X, Hom.comp f' f = L.mul X (2 * r) → L.AtW w r c' c f') ∧
    ∀ (s t : ℕ) (f₀ : Hom X.X Y.X), ¬ L.l ∣ t → IsPol X c t → f = L.l ^ s • f₀ → s ≤ r → L.AtW w (r - s) c c' f₀
def DegreeAtPlaceCalculus : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (w : W) (X Y Z : AbelianSchemeWithAction₂ O R g) (f : Hom X.X Y.X), IsLinearWithQuasiInverse f →
  (∃ d, L.HasDegreeAtPlace w f d) ∧ (∀ d d', L.HasDegreeAtPlace w f d → L.HasDegreeAtPlace w f d' → d = d') ∧
  (∀ (f' : Hom Y.X Z.X) d d', IsLinearWithQuasiInverse f' → L.HasDegreeAtPlace w f d → L.HasDegreeAtPlace w f' d' → L.HasDegreeAtPlace w (Hom.comp f' f) (d + d')) ∧
  (∀ (f' : Hom X.X Z.X) d d', IsLinearWithQuasiInverse f' → L.HasDegreeAtPlace w f d → L.HasDegreeAtPlace w f' d' → L.DividesAtPlace₂ w f f' → d ≤ d' ∧ (d = d' → L.DividesAtPlace₂ w f' f)) ∧
  (L.HasDegreeAtPlace w f 0 ↔ L.DividesAtPlace₂ w f (Hom.id X.X)) ∧ ∀ b, L.IsUnitAtPlace₂ w b → L.HasDegreeAtPlace w (End.h (X.i b)) 0
def Height : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (w : W) (X : AbelianSchemeWithAction₂ O R g), 0 < g → 2 * Module.finrank ℤ O = g →
  L.HasDegreeAtPlace w (L.mul X 1) 4
structure IsActionBaseChange₂ {O : Type} [CommRing O] {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (φ : R →+* R') (X : AbelianSchemeWithAction₂ O R g)
    (X' : AbelianSchemeWithAction₂ O R' g) (a : X'.X.A ⟶ X.X.A) : Prop where
  bc : IsBC φ X.X X'.X a
  lin : ∀ b, Hom.m (End.h (X'.i b)) ≫ a = a ≫ Hom.m (End.h (X.i b))
def BCCalc : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R] (R' : Type) [CommRing R'] [IsNoetherianRing R'] (φ : R →+* R'),
  (∀ X : AbelianSchemeWithAction₂ O R g, ∃ X' a, IsActionBaseChange₂ φ X X' a) ∧
  ∀ (X Y Z : AbelianSchemeWithAction₂ O R g) (X' Y' Z' : AbelianSchemeWithAction₂ O R' g) (a : _) (b : _) (e : _), IsActionBaseChange₂ φ X X' a → IsActionBaseChange₂ φ Y Y' b → IsActionBaseChange₂ φ Z Z' e →
  (∀ c t, IsPol X c t → IsPol X' (Cl.pbc a c) t) ∧
  ((L.l : R) = 0 → ∀ n (τ : L.FrobeniusTwist₂ n X Y) (X'' : AbelianSchemeWithAction₂ O R' g) (τ' : L.FrobeniusTwist₂ n X' X''), ∃ e' : X''.X.A ⟶ Y.X.A, IsActionBaseChange₂ φ Y X'' e' ∧
    e' ≫ τ.gA = τ'.gA ≫ a ∧ Hom.m τ'.F ≫ e' = a ≫ Hom.m τ.F ∧ Hom.m τ'.V ≫ a = e' ≫ Hom.m τ.V) ∧
  ∀ (f : Hom X.X Y.X) (f' : Hom X'.X Y'.X), Hom.m f' ≫ b = a ≫ Hom.m f →
    (IsOrderLinearHom X.i Y.i f → IsOrderLinearHom X'.i Y'.i f') ∧ (IsLinearWithQuasiInverse f → IsLinearWithQuasiInverse f') ∧
    (∀ c c' m, Mult c c' f m → Mult (Cl.pbc a c) (Cl.pbc b c') f' m) ∧
    (∀ w d, Nontrivial R' → L.HasDegreeAtPlace w f d → L.HasDegreeAtPlace w f' d) ∧
    (∀ w r c c', L.AtW w r c c' f → L.AtW w r (Cl.pbc a c) (Cl.pbc b c') f') ∧
    ∀ (w : W) (h : Hom X.X Z.X) (h' : Hom X'.X Z'.X), Hom.m h' ≫ e = a ≫ Hom.m h → (L.DividesAtPlace₂ w f h → L.DividesAtPlace₂ w f' h') ∧
      (φ.FaithfullyFlat → IsLinearWithQuasiInverse f → IsOrderLinearHom X.i Z.i h → L.DividesAtPlace₂ w f' h' → L.DividesAtPlace₂ w f h)
def TwCalc : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R], (L.l : R) = 0 →
  (∀ n (X : AbelianSchemeWithAction₂ O R g), ∃ X', Nonempty (L.FrobeniusTwist₂ n X X')) ∧
  (∀ n (X' : AbelianSchemeWithAction₂ O R g), Function.Bijective (fun y : R => y ^ L.l) → ∃ X, Nonempty (L.FrobeniusTwist₂ n X X')) ∧
  (∀ n (X X' : AbelianSchemeWithAction₂ O R g) (τ : L.FrobeniusTwist₂ n X X'), IsLinearWithQuasiInverse τ.F ∧ IsLinearWithQuasiInverse τ.V ∧ Hom.comp τ.F τ.V = L.mul X' n ∧
    (∀ c, Mult c (Cl.pbc τ.gA c) τ.F (L.l ^ n) ∧ Adj c (Cl.pbc τ.gA c) τ.F τ.V) ∧
    (∀ X'' (τ' : L.FrobeniusTwist₂ n X X''), ∃ θ : Hom X'.X X''.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom X'.i X''.i θ ∧ Hom.m θ ≫ τ'.gA = τ.gA ∧
      Hom.comp θ τ.F = τ'.F ∧ Hom.comp τ'.V θ = τ.V) ∧
    (∀ m X'' (τ' : L.FrobeniusTwist₂ m X' X''), ∃ τ'' : L.FrobeniusTwist₂ (n + m) X X'', τ''.gA = τ'.gA ≫ τ.gA ∧ τ''.F = Hom.comp τ'.F τ.F ∧
      τ''.V = Hom.comp τ.V τ'.V) ∧
    (Function.Bijective (fun y : R => y ^ L.l) → ∀ c' t, IsPol X' c' t → ∃ c, Cl.pbc τ.gA c = c' ∧ IsPol X c t) ∧
    ∀ (Y Y' : AbelianSchemeWithAction₂ O R g) (τ' : L.FrobeniusTwist₂ n Y Y'),
      (∀ f : Hom X.X Y.X, ∃ f', τ.Map τ' f f') ∧
      (Function.Bijective (fun y : R => y ^ L.l) → ∀ f' : Hom X'.X Y'.X, ∃ f, τ.Map τ' f f') ∧
      ∀ f f', τ.Map τ' f f' → Hom.comp τ'.F f = Hom.comp f' τ.F ∧ Hom.comp f τ.V = Hom.comp τ'.V f' ∧
        (Function.Bijective (fun y : R => y ^ L.l) → (IsLinearWithQuasiInverse f' → IsLinearWithQuasiInverse f) ∧ (IsOrderLinearHom X'.i Y'.i f' → IsOrderLinearHom X.i Y.i f)))
def QuotEx : Prop := ∀ (O : Type) [CommRing O] [StarRing O] (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (X : AbelianSchemeWithAction₂ O κ g)
  (S : PointSubfunctor₂ X.X) (n N : ℕ), S.IsGrp → Ord X.X S n → 0 < N →
  (∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), S T x → N • x = 0 ∧ ∀ b, S T (orderActionOnPoints X.i b x)) →
  ∃ (Y : AbelianSchemeWithAction₂ O κ g) (π : Hom X.X Y.X) (π' : Hom Y.X X.X), IsOrderLinearHom X.i Y.i π ∧ Hom.comp π' π = N • Hom.id X.X ∧
    ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), Hom.app π _ x = 0 ↔ S T x
def TanIn {κ : Type} [Field κ] {g : ℕ} {X : AbS κ g} (d : X.Lie) (S : PointSubfunctor₂ X) (v : d.V) : Prop :=
  ∀ (h : Ideal.span {(DualNumber.eps : DualNumber κ)} * Ideal.span {DualNumber.eps} = ⊥),
    S (DualNumber κ) (d.τ (DualNumber κ) _ h (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ v))
def FinSub : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (g : ℕ) (X : AbS κ g) (d : X.Lie) (S : PointSubfunctor₂ X) (n : ℕ), Ord X S n →
  (∀ (g' : ℕ) (Y : AbS κ g') (h : Hom X Y), ∃ n', n' ≤ n ∧ Ord X (S.ker h) n') ∧
  Finite {x : X.P κ // S κ x} ∧ Nat.card {x : X.P κ // S κ x} ≤ n ∧
  (S.IsGrp → (Nat.card {x : X.P κ // S κ x} = n ↔ ∀ v, TanIn d S v → v = 0)) ∧
  (S κ 0 → (∀ x, S κ x → x = 0) →
    ((∀ v v', TanIn d S v → TanIn d S v' → ¬ LinearIndependent κ ![v, v']) → ∀ (S₁ S₂ : PointSubfunctor₂ X) n₁ n₂, Ord X S₁ n₁ →
      Ord X S₂ n₂ → S₁.le S → S₂.le S → S₁.le S₂ ∨ S₂.le S₁) ∧
    ∀ (p f : ℕ) (σ : κ →+* κ) (X' : AbS κ g) (gA : X'.A ⟶ X.A) (F : Hom X X'), p.Prime → (p : κ) = 0 →
      (∀ y, σ y = y ^ p ^ f) → IsBC σ X X' gA → IsFrob gA (p ^ f) F →
      (n ≤ p ^ f → S.le (S.ker F)) ∧
      ((∀ v v', TanIn d S v → TanIn d S v' → ¬ LinearIndependent κ ![v, v']) → S.le (S.ker F) → n ≤ p ^ f)) ∧
  ∀ (p f : ℕ) (σ : κ →+* κ) (g' : ℕ) (Y Y' : AbS κ g') (gA : Y'.A ⟶ Y.A) (F : Hom Y Y') (h : Hom X Y), p.Prime → (p : κ) = 0 →
    (∀ y, σ y = y ^ p ^ f) → IsBC σ Y Y' gA → IsFrob gA (p ^ f) F → n ≤ p ^ f → (∀ x, S κ x → Hom.app h _ x = 0) →
    S.le (S.ker (Hom.comp F h))
def ZeroDifferentialFrobeniusDegree₂ : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 → ∀ (w : W) (X X' : AbelianSchemeWithAction₂ O κ g) (τ : L.FrobeniusTwist₂ 1 X X') (d : X.X.Lie),
  L.HasDegreeAtPlace w τ.F (Module.finrank κ (L.LieAtPlace w X d)) ∧
  (∀ (Y : AbelianSchemeWithAction₂ O κ g) (h : Hom X.X Y.X), IsOrderLinearHom X.i Y.i h →
    (∀ v, v ∈ L.TangentKernelAtPlace₂ w X d h ↔ TanIn d (L.KernelAtPlace₂ w h) v) ∧ (L.DividesAtPlace₂ w τ.F h ↔ L.TangentKernelAtPlace₂ w X d h = L.LieAtPlace w X d)) ∧
  ∀ (D : O →+* Module.End κ d.V), (∀ b, Lie.IsDifferentialOf d d (End.h (X.i b)) (D b)) →
    L.LieAtPlace w X d = LinearMap.range (D (L.e w)) ∧ ∀ v, v ∈ L.LieAtPlace w X d ↔ D (L.e w) v = v
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace MiddleDegreeVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
structure LocalIsogenyCalculus₂ : Prop where
  adj : AdjCalc
  dv : DivisibilityAtPlaceCalculus
  fw : IsogenyDeterminedByKernelAtPlace
  atPlace₃ : AtCalc
  dg : DegreeAtPlaceCalculus
  bc : BCCalc
  tw : TwCalc
  qt : QuotEx
  fs : FinSub
  dz : ZeroDifferentialFrobeniusDegree₂
def RkCalc : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 → ∀ (X : AbelianSchemeWithAction₂ O κ g),
  (∀ d : X.X.Lie, (∀ w, L.HasDegreeAtPlace w (L.mul X 1) 4) → ((∀ w, Module.finrank κ (L.LieAtPlace w X d) = 2) ↔ L.HasHeightFourDimensionTwo X)) ∧
  (L.HasHeightFourDimensionTwo X → (∀ (Y : AbelianSchemeWithAction₂ O κ g) (f : Hom X.X Y.X), IsLinearWithQuasiInverse f → L.HasHeightFourDimensionTwo Y) ∧ (∀ (Y : AbelianSchemeWithAction₂ O κ g) (f : Hom Y.X X.X), IsLinearWithQuasiInverse f → L.HasHeightFourDimensionTwo Y) ∧
    ∀ w n X' (τ : L.FrobeniusTwist₂ n X X'), L.HasDegreeAtPlace w τ.F (2 * n) ∧ L.HasDegreeAtPlace w τ.V (2 * n) ∧ L.HasDegreeAtPlace w (L.mul X n) (4 * n))
def NilCalc : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 → ∀ (w : W) (X : AbelianSchemeWithAction₂ O κ g), L.HasHeightFourDimensionTwo X →
  (∀ X' (τ : L.FrobeniusTwist₂ 2 X X') (d : X'.X.Lie), L.Nil w X ↔ L.TangentKernelAtPlace₂ w X' d τ.V = L.LieAtPlace w X' d) ∧
  (∀ X' (τ : L.FrobeniusTwist₂ 1 X X') (d : X'.X.Lie), (L.SSp w X ↔ L.TangentKernelAtPlace₂ w X' d τ.V = L.LieAtPlace w X' d) ∧
    (L.IsOrdinaryAt₂ w X ↔ L.TangentKernelAtPlace₂ w X' d τ.V = ⊥) ∧ (L.SSp w X ↔ L.SSp w X') ∧
    (L.IsOrdinaryAt₂ w X → ∀ (T : Type) [CommRing T] [Algebra κ T] [IsLocalRing T] [Module.Finite κ T] (x : X.X.P T) (ρ : T →ₐ[κ] κ),
      L.KernelAtPlace₂ w (L.mul X 1) T x → P.map X.X ρ x = 0 → Hom.app τ.F _ x = 0)) ∧
  (∃ e ≤ 2, Nat.card {x : X.X.P κ // L.KernelAtPlace₂ w (L.mul X 1) κ x} = L.l ^ e) ∧
  (L.SSp w X → L.Nil w X) ∧ (L.Nil w X → ¬ L.IsOrdinaryAt₂ w X) ∧
  (∀ (Y : AbelianSchemeWithAction₂ O κ g) (f : Hom X.X Y.X), IsLinearWithQuasiInverse f → (L.Nil w X ↔ L.Nil w Y) ∧ (L.IsOrdinaryAt₂ w X ↔ L.IsOrdinaryAt₂ w Y) ∧
    (L.DividesAtPlace₂ w f (Hom.id X.X) → (L.SSp w X ↔ L.SSp w Y))) ∧
  (∀ n X' (τ : L.FrobeniusTwist₂ n X X'), ¬ L.Nil w X → ∀ (d : X'.X.Lie), 2 ≤ n → Module.finrank κ (L.TangentKernelAtPlace₂ w X' d τ.V) ≤ 1) ∧
  ∀ c t, ¬ L.l ∣ t → IsPol X c t → (L.SSp w X ↔ L.SSp (L.c w) X) ∧
    (L.Nil (L.c w) X ↔ ∀ x : X.X.P κ, L.IsPrimaryPoint₂ X w x → x = 0)
def IsogenyDeterminedByKernelPoints : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 → ∀ (w : W) (r t : ℕ) (X Y₁ Y₂ : AbelianSchemeWithAction₂ O κ g) (c : Cl.Pic X.X.A) (c₁ : Cl.Pic Y₁.X.A)
  (c₂ : Cl.Pic Y₂.X.A) (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X) (d : ℕ), ¬ L.l ∣ t → L.HasHeightFourDimensionTwo X → IsPol X c t → IsPol Y₁ c₁ t →
  IsPol Y₂ c₂ t → L.AtW w r c c₁ f₁ → L.AtW w r c c₂ f₂ → ¬ L.Bas w X → L.HasDegreeAtPlace w f₁ d → L.HasDegreeAtPlace w f₂ d →
  (∀ x : X.X.P κ, L.IsPrimaryPoint₂ X w x ∨ L.IsPrimaryPoint₂ X (L.c w) x → (Hom.app f₁ _ x = 0 ↔ Hom.app f₂ _ x = 0)) → IsoBy c₁ c₂ f₁ f₂
structure Tgt {O : Type} [CommRing O] [StarRing O] {R : Type} [CommRing R] {g : ℕ} (X : AbelianSchemeWithAction₂ O R g) (t : ℕ) : Type 1 where
  Y : AbelianSchemeWithAction₂ O R g
  c : Cl.Pic Y.X.A
  pol : IsPol Y c t
  f : Hom X.X Y.X
def FinCl {O : Type} [CommRing O] [StarRing O] {R : Type} [CommRing R] {g : ℕ} {X : AbelianSchemeWithAction₂ O R g} {t : ℕ}
    (A : Tgt X t → Prop) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (lab : Tgt X t → ι), ∀ y y', A y → A y' → lab y = lab y' → IsoBy y.c y'.c y.f y'.f
def FiniteIsogenyType : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 → ∀ (w : W) (r t : ℕ) (X : AbelianSchemeWithAction₂ O κ g) (c : Cl.Pic X.X.A), ¬ L.l ∣ t → L.HasHeightFourDimensionTwo X → IsPol X c t →
  ¬ L.Bas w X → FinCl fun y : Tgt X t => L.AtW w r c y.c y.f
def SuperspecialFinite : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 → ∀ (w : W) (r t : ℕ) (X : AbelianSchemeWithAction₂ O κ g) (c : Cl.Pic X.X.A), ¬ L.l ∣ t → L.HasHeightFourDimensionTwo X → IsPol X c t →
  L.SSp w X → FinCl fun y : Tgt X t => L.AtW w r c y.c y.f ∧ L.SSp w y.Y
def SmallSub : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 → ∀ (w : W) (X : AbelianSchemeWithAction₂ O κ g), L.HasHeightFourDimensionTwo X → L.Nil w X → (∀ x : X.X.P κ, L.IsPrimaryPoint₂ X w x → x = 0) →
  ∀ (Y : AbelianSchemeWithAction₂ O κ g) (h : Hom X.X Y.X), IsLinearWithQuasiInverse h →
  (L.HasDegreeAtPlace w h 1 → (∀ X' (τ : L.FrobeniusTwist₂ 1 X X'), L.DividesAtPlace₂ w h τ.F) ∧ (∀ X' (τ : L.FrobeniusTwist₂ 1 X' X), L.DividesAtPlace₂ w h τ.V) ∧
    (¬ L.SSp w X → L.SSp w Y ∧ ∀ (Y' : AbelianSchemeWithAction₂ O κ g) (h' : Hom X.X Y'.X), IsLinearWithQuasiInverse h' → L.HasDegreeAtPlace w h' 1 → L.Eqv w h h')) ∧
  (L.HasDegreeAtPlace w h 3 → L.DividesAtPlace₂ w h (L.mul X 1) → (∀ X' (τ : L.FrobeniusTwist₂ 1 X X'), L.DividesAtPlace₂ w τ.F h) ∧ ∀ X' (τ : L.FrobeniusTwist₂ 1 X' X), L.DividesAtPlace₂ w τ.V h)
def NonSuperspecialNeighbour : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 → ∀ (w : W) (t : ℕ) (Y X₁ : AbelianSchemeWithAction₂ O κ g) (c : Cl.Pic Y.X.A) (c₁ : Cl.Pic X₁.X.A) (φ₁ : Hom X₁.X Y.X),
  ¬ L.l ∣ t → L.HasHeightFourDimensionTwo Y → IsPol Y c t → IsPol X₁ c₁ t → L.Bas w Y → ¬ L.SSp w Y → L.IsHeckeTypeIsogeny w 1 c₁ c φ₁ → L.SSp w X₁ ∧
  ∀ (X₂ : AbelianSchemeWithAction₂ O κ g) (c₂ : Cl.Pic X₂.X.A) (φ₂ : Hom X₂.X Y.X), IsPol X₂ c₂ t → L.IsHeckeTypeIsogeny w 1 c₂ c φ₂ →
    ∃ θ : Hom X₁.X X₂.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom X₁.i X₂.i θ ∧ Mult c₁ c₂ θ 1 ∧ Hom.comp φ₂ θ = φ₁
def FrobeniusAtPlaceCalculus : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R], (L.l : R) = 0 → ∀ (w : W) (t : ℕ) (X Y₁ Y₂ : AbelianSchemeWithAction₂ O R g) (c : Cl.Pic X.X.A) (c₁ : Cl.Pic Y₁.X.A)
  (c₂ : Cl.Pic Y₂.X.A), ¬ L.l ∣ t → IsPol X c t → IsPol Y₁ c₁ t → IsPol Y₂ c₂ t →
  (∀ f₁ f₂, L.IsFrobeniusType₂ w c c₁ f₁ → L.IsFrobeniusType₂ w c c₂ f₂ → IsoBy c₁ c₂ f₁ f₂) ∧
  (∀ f₁ f₂, L.IsPhi w c c₁ f₁ → L.IsPhi w c c₂ f₂ → IsoBy c₁ c₂ f₁ f₂) ∧
  (IsLocalRing R → ∀ f₁ f₂, L.IsHeckeTypeIsogeny w 4 c c₁ f₁ → L.IsHeckeTypeIsogeny w 4 c c₂ f₂ → IsoBy c₁ c₂ f₁ f₂) ∧
  (IsLocalRing R → ∀ (Y₃ : AbelianSchemeWithAction₂ O R g) (c₃ : Cl.Pic Y₃.X.A) a₁ a₂ s, IsPol Y₃ c₃ t → L.IsFrobeniusType₂ w c c₁ a₁ → L.IsFrobeniusType₂ w c₁ c₂ a₂ →
    L.IsHeckeTypeIsogeny w 4 c₃ c₂ s → ∃ h, L.IsPhi w c c₃ h ∧ Hom.comp s h = Hom.comp a₂ a₁)
inductive PhiIsogenyChain {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents₂ O W) {R : Type} [CommRing R] {g : ℕ}
    (t : ℕ) (X : AbelianSchemeWithAction₂ O R g) (c : Cl.Pic X.X.A) : List W → Tgt X t → Prop
  | nil (h : IsPol X c t) : PhiIsogenyChain L t X c [] ⟨X, c, h, Hom.id X.X⟩
  | cons (w : W) (ws : List W) (y : Tgt X t) (Z : AbelianSchemeWithAction₂ O R g) (c' : Cl.Pic Z.X.A) (hp : IsPol Z c' t) (h : Hom y.Y.X Z.X) :
      PhiIsogenyChain L t X c ws y → L.IsPhi w y.c c' h → PhiIsogenyChain L t X c (w :: ws) ⟨Z, c', hp, Hom.comp h y.f⟩
def AllPhi : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R], (L.l : R) = 0 → ∀ (t : ℕ) (X X' : AbelianSchemeWithAction₂ O R g) (c : Cl.Pic X.X.A) (ws : List W) (y : Tgt X t)
  (τ : L.FrobeniusTwist₂ 2 X X'), ¬ L.l ∣ t → IsPol X c t → ws ≠ [] → ws.Nodup → (∀ w, w ∈ ws ↔ L.c w ∉ ws) → PhiIsogenyChain L t X c ws y →
  IsoBy y.c (Cl.pbc τ.gA c) y.f (L.l ^ (ws.length - 1) • τ.F)
def FrobeniusAtPlaceRecognition : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 → ∀ (w : W) (t : ℕ) (X Y : AbelianSchemeWithAction₂ O κ g) (c : Cl.Pic X.X.A) (c' : Cl.Pic Y.X.A), ¬ L.l ∣ t →
  L.HasHeightFourDimensionTwo X → IsPol X c t → IsPol Y c' t →
  (∀ f (d : X.X.Lie), L.IsHeckeTypeIsogeny w 2 c c' f → (L.IsFrobeniusType₂ w c c' f ↔ L.TangentKernelAtPlace₂ w X d f = L.LieAtPlace w X d)) ∧
  (∀ f, L.IsHeckeTypeIsogeny w 2 c c' f → L.IsOrdinaryAt₂ w X → (L.IsFrobeniusType₂ w c c' f ↔ ∀ x : X.X.P κ, L.KernelAtPlace₂ w f κ x → x = 0)) ∧
  (∀ h, L.IsPhi w c c' h → L.SSp w X → IsoBy c c' (L.mul X 1) h) ∧
  ∀ (Z : AbelianSchemeWithAction₂ O κ g) (c'' : Cl.Pic Z.X.A) φ h, IsPol Z c'' t → L.SSp w X → L.IsHeckeTypeIsogeny w 1 c c' φ → L.IsPhi w c' c'' h →
    ∃ φ₃, L.IsHeckeTypeIsogeny w 1 c c'' φ₃ ∧ L.l • φ₃ = Hom.comp h φ
def Lines : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 → ∀ (w : W) (t : ℕ) (X : AbelianSchemeWithAction₂ O κ g) (c : Cl.Pic X.X.A) (d : X.X.Lie), ¬ L.l ∣ t → L.HasHeightFourDimensionTwo X →
  IsPol X c t → L.SSp w X →
  (∀ y : Tgt X t, L.IsHeckeTypeIsogeny w 1 c y.c y.f → ∃ ℓ₀, L.IsLine w d y.f ℓ₀ ∧ Module.finrank κ ℓ₀ = 1 ∧ ℓ₀ ≤ L.LieAtPlace (L.c w) X d ∧
    ∀ ℓ₁, L.IsLine w d y.f ℓ₁ → ℓ₁ = ℓ₀) ∧
  (∀ (y y' : Tgt X t) ℓ₀, L.IsHeckeTypeIsogeny w 1 c y.c y.f → L.IsHeckeTypeIsogeny w 1 c y'.c y'.f → L.IsLine w d y.f ℓ₀ → L.IsLine w d y'.f ℓ₀ →
    IsoBy y.c y'.c y.f y'.f) ∧
  ∃ b : Fin 2 → d.V, LinearIndependent κ b ∧ Submodule.span κ (Set.range b) = L.LieAtPlace (L.c w) X d ∧
    ∀ (y z : Tgt X t) (h : Hom y.Y.X z.Y.X) (s u : κ), L.IsHeckeTypeIsogeny w 1 c y.c y.f → L.IsHeckeTypeIsogeny w 1 c z.c z.f → L.IsPhi w y.c z.c h →
      L.l • z.f = Hom.comp h y.f → L.IsLine w d y.f (Submodule.span κ {s • b 0 + u • b 1}) →
      L.IsLine w d z.f (Submodule.span κ {s ^ L.l ^ 2 • b 0 + u ^ L.l ^ 2 • b 1})
def LangSemilinearFixedBasis₂ : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (p f n : ℕ) (V : Type) [AddCommGroup V] [Module κ V]
  [Module.Finite κ V] (Φ : V →+ V), p.Prime → (p : κ) = 0 → 0 < f → Module.finrank κ V = n → Function.Injective Φ →
  (∀ (a : κ) v, Φ (a • v) = a ^ p ^ f • Φ v) → ∃ b : Module.Basis (Fin n) κ V, ∀ i, Φ (b i) = b i
end MiddleDegreeVanishing
end
end
section
noncomputable section
namespace MiddleDegreeVanishing
namespace DerivationCotangentSquare
variable {κ A : Type} [Field κ] [CommRing A] [Algebra κ A]

def IsDer (t : A →ₐ[κ] κ) (φ : A →ₗ[κ] κ) : Prop := ∀ y y', φ (y * y') = t y * φ y' + t y' * φ y

theorem pts_indep : LinearIndependent κ (fun t : A →ₐ[κ] κ => (t.toLinearMap : Module.Dual κ A)) :=
  linearIndependent_algHom_toLinearMap κ A κ

theorem pts_finite [Module.Finite κ A] : Finite (A →ₐ[κ] κ) :=
  (pts_indep (κ := κ) (A := A)).finite

theorem card_pts_le [Module.Finite κ A] : Nat.card (A →ₐ[κ] κ) ≤ Module.finrank κ A := by
  haveI := pts_finite (κ := κ) (A := A)
  letI := Fintype.ofFinite (A →ₐ[κ] κ)
  rw [Nat.card_eq_fintype_card, ← Subspace.dual_finrank_eq]
  exact (pts_indep (κ := κ) (A := A)).fintype_card_le_finrank

theorem max_pt [IsAlgClosed κ] [Module.Finite κ A] (M : Ideal A) [hM : M.IsMaximal] :
    ∃ t : A →ₐ[κ] κ, RingHom.ker t = M := by
  letI : Field (A ⧸ M) := Ideal.Quotient.field M
  have hb : Function.Bijective (algebraMap κ (A ⧸ M)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : κ ≃ₐ[κ] (A ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId κ _) hb
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ κ M), ?_⟩
  ext y
  simp only [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  constructor
  · intro h
    have : Ideal.Quotient.mk M y = 0 := by
      have h' : e.symm (Ideal.Quotient.mk M y) = 0 := h
      simpa using h'
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  · intro h
    have : Ideal.Quotient.mk M y = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h
    show e.symm (Ideal.Quotient.mk M y) = 0
    rw [this, map_zero]

theorem nil_of_pts [IsAlgClosed κ] [Module.Finite κ A] (y : A) (h : ∀ t : A →ₐ[κ] κ, t y = 0) :
    IsNilpotent y := by
  haveI : IsArtinianRing A := isArtinian_of_tower κ inferInstance
  have : y ∈ nilradical A := by
    rw [nilradical_eq_sInf, Ideal.mem_sInf]
    intro P hP
    haveI : P.IsPrime := hP
    haveI : P.IsMaximal := IsArtinianRing.isMaximal_of_isPrime P
    obtain ⟨t, rfl⟩ := max_pt (κ := κ) P
    exact h t
  exact this

theorem pow_fin [Module.Finite κ A] (y : A) (h : IsNilpotent y) : y ^ Module.finrank κ A = 0 := by
  have hn : IsNilpotent (LinearMap.mulLeft κ y) := by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, by rw [LinearMap.pow_mulLeft, hn, LinearMap.mulLeft_zero_eq_zero]⟩
  have h1 := ((LinearMap.charpoly_nilpotent_tfae (LinearMap.mulLeft κ y)).out 1 2).1 hn
  have h2 := LinearMap.aeval_self_charpoly (LinearMap.mulLeft κ y)
  rw [h1, map_pow, Polynomial.aeval_X, LinearMap.pow_mulLeft] at h2
  simpa using congrArg (fun f : A →ₗ[κ] A => f 1) h2

theorem red_of_card [IsAlgClosed κ] [Module.Finite κ A] (h : Nat.card (A →ₐ[κ] κ) = Module.finrank κ A) (y : A)
    (hy : IsNilpotent y) : y = 0 := by
  haveI := pts_finite (κ := κ) (A := A)
  letI := Fintype.ofFinite (A →ₐ[κ] κ)
  have hs := (pts_indep (κ := κ) (A := A)).span_eq_top_of_card_eq_finrank'
    (by rw [Subspace.dual_finrank_eq, ← h, Nat.card_eq_fintype_card])
  have hle : Submodule.span κ (Set.range fun t : A →ₐ[κ] κ => (t.toLinearMap : Module.Dual κ A)) ≤
      LinearMap.ker (Module.Dual.eval κ A y) := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    have : t y = 0 := (hy.map t).eq_zero
    simpa using this
  rw [hs] at hle
  exact (Module.forall_dual_apply_eq_zero_iff κ y).1 fun φ => hle (Submodule.mem_top (x := φ))

theorem card_of_red [IsAlgClosed κ] [Module.Finite κ A] (h : ∀ y : A, IsNilpotent y → y = 0) :
    Nat.card (A →ₐ[κ] κ) = Module.finrank κ A := by
  haveI := pts_finite (κ := κ) (A := A)
  letI := Fintype.ofFinite (A →ₐ[κ] κ)
  refine le_antisymm card_pts_le ?_
  let ev : A →ₗ[κ] ((A →ₐ[κ] κ) → κ) := LinearMap.pi fun t => t.toLinearMap
  have hi : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact h y (nil_of_pts y fun t => congrFun hy t)
  have := LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at this

theorem der_one {t : A →ₐ[κ] κ} {φ : A →ₗ[κ] κ} (h : IsDer t φ) : φ 1 = 0 := by
  have := h 1 1
  simp only [mul_one, map_one, one_mul] at this
  linear_combination -this

theorem der_zero_of_red [IsAlgClosed κ] [Module.Finite κ A] (hr : ∀ y : A, IsNilpotent y → y = 0)
    (t : A →ₐ[κ] κ) (φ : A →ₗ[κ] κ) (h : IsDer t φ) : φ = 0 := by
  haveI : IsArtinianRing A := isArtinian_of_tower κ inferInstance
  haveI : IsReduced A := ⟨fun y hy => hr y hy⟩
  haveI : IsSemisimpleRing A := IsArtinianRing.isSemisimpleRing_of_isReduced A
  obtain ⟨e, he, hM⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (RingHom.ker t)
  have hte : t e = 0 := by
    have : e ∈ RingHom.ker t := hM ▸ Ideal.mem_span_singleton_self e
    exact this
  have h1 := der_one h
  have hφe : φ e = 0 := by
    have := h e e
    rw [he.eq, hte] at this
    simpa using this
  ext y
  have hm : y - t y • 1 ∈ RingHom.ker t := by simp [RingHom.mem_ker]
  rw [hM, Ideal.mem_span_singleton] at hm
  obtain ⟨z, hz⟩ := hm
  have : y = t y • 1 + e * z := by rw [← hz]; abel
  rw [this, map_add, map_smul, h1, h e z, hte, hφe]
  simp

def ConstSq (t : A →ₐ[κ] κ) : Submodule κ A :=
  Submodule.span κ {1} ⊔ ((RingHom.ker t) ^ 2).restrictScalars κ

theorem der_of_dual (t : A →ₐ[κ] κ) (ψ : Module.Dual κ (A ⧸ ConstSq t)) : IsDer t (ψ ∘ₗ (ConstSq t).mkQ) := by
  intro y y'
  have hz : ∀ u ∈ ConstSq t, (ψ ∘ₗ (ConstSq t).mkQ) u = 0 := fun u hu => by
    simp [(Submodule.Quotient.mk_eq_zero _).2 hu]
  set c := t y
  set c' := t y'
  have hm : y - c • 1 ∈ RingHom.ker t := by simp [RingHom.mem_ker, c]
  have hm' : y' - c' • 1 ∈ RingHom.ker t := by simp [RingHom.mem_ker, c']
  have hp : (y - c • 1) * (y' - c' • 1) ∈ ConstSq t := Submodule.mem_sup_right (by
    show _ ∈ (RingHom.ker t) ^ 2
    rw [pow_two]; exact Ideal.mul_mem_mul hm hm')
  have h1 : (1 : A) ∈ ConstSq t := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have e : y * y' = c • y' + c' • y - (c * c') • 1 + (y - c • 1) * (y' - c' • 1) := by
    simp only [Algebra.smul_def, map_mul, mul_one]; ring
  rw [e, map_add, map_sub, map_add, map_smul, map_smul, map_smul, hz _ h1, hz _ hp]
  simp

theorem le_sq_of_der (t : A →ₐ[κ] κ) [Module.Finite κ A] (h : ∀ φ, IsDer t φ → φ = 0) :
    RingHom.ker t ≤ (RingHom.ker t) ^ 2 := by
  intro μ hμ
  have h0 : (ConstSq t).mkQ μ = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff κ _).1 fun ψ => ?_
    exact LinearMap.congr_fun (h _ (der_of_dual t ψ)) μ
  have hU : μ ∈ ConstSq t := (Submodule.Quotient.mk_eq_zero _).1 h0
  obtain ⟨a, ha, ν, hν, rfl⟩ := Submodule.mem_sup.1 hU
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  have hν' : ν ∈ (RingHom.ker t) ^ 2 := hν
  have hνk : ν ∈ RingHom.ker t := Ideal.pow_le_self two_ne_zero hν'
  have hc : c = 0 := by
    have h1 : t (c • 1 + ν) = 0 := hμ
    have h2 : t ν = 0 := hνk
    simpa [h2] using h1
  simpa [hc] using hν'

end DerivationCotangentSquare
end MiddleDegreeVanishing
end
end
section
noncomputable section
namespace MiddleDegreeVanishing
namespace CotangentRankSurjectivity
open DerivationCotangentSquare
variable {κ A : Type} [Field κ] [CommRing A] [Algebra κ A]

theorem red_of_der [IsAlgClosed κ] [Module.Finite κ A] (h : ∀ (t : A →ₐ[κ] κ) φ, IsDer t φ → φ = 0) (y : A)
    (hy : IsNilpotent y) : y = 0 := by
  by_contra hne
  haveI : IsNoetherianRing A := IsNoetherianRing.of_finite κ A
  let N : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A A y)
  have hN : N ≠ ⊤ := fun e => hne (by
    have : (1 : A) ∈ N := e ▸ Submodule.mem_top
    simpa [N] using this)
  obtain ⟨M, hM, hNM⟩ := Ideal.exists_le_maximal N hN
  obtain ⟨t, rfl⟩ := max_pt (κ := κ) M
  have hsq := le_sq_of_der t (h t)
  have hid : IsIdempotentElem (RingHom.ker t) := by
    rw [pow_two] at hsq
    exact le_antisymm Ideal.mul_le_left hsq
  obtain ⟨e, he, hM'⟩ := (Ideal.isIdempotentElem_iff_of_fg _ (IsNoetherian.noetherian _)).1 hid
  have hyk : y ∈ RingHom.ker t := (hy.map t).eq_zero
  have hek : e ∈ RingHom.ker t := hM' ▸ Ideal.mem_span_singleton_self e
  rw [hM', Ideal.mem_span_singleton] at hyk
  obtain ⟨z, rfl⟩ := hyk
  have h1 : 1 - e ∈ N := by
    show (1 - e) • (e * z) = 0
    have : e * e = e := he
    rw [smul_eq_mul]
    linear_combination (-z) * this
  have h2 := hNM h1
  have h3 : t (1 - e) = 0 := h2
  have h4 : t e = 0 := hek
  rw [map_sub, h4, map_one] at h3
  simp at h3

theorem cot_gen [Module.Finite κ A] (t : A →ₐ[κ] κ)
    (H : ∀ φ φ', IsDer t φ → IsDer t φ' → ∃ a b : κ, (a ≠ 0 ∨ b ≠ 0) ∧ a • φ + b • φ' = 0) :
    ∃ π ∈ RingHom.ker t, RingHom.ker t ≤ Ideal.span {π} ⊔ (RingHom.ker t) ^ 2 := by
  have h0 : Module.finrank κ (Module.Dual κ (A ⧸ ConstSq t)) ≤ 1 := by
    by_cases hd : ∃ ψ₀ : Module.Dual κ (A ⧸ ConstSq t), ψ₀ ≠ 0
    · obtain ⟨ψ₀, hψ₀⟩ := hd
      refine finrank_le_one ψ₀ fun ψ => ?_
      obtain ⟨a, b, hab, e⟩ := H _ _ (der_of_dual t ψ₀) (der_of_dual t ψ)
      have e' : ∀ q, a * ψ₀ q + b * ψ q = 0 := fun q => by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
        simpa using LinearMap.congr_fun e y
      have hb : b ≠ 0 := by
        rintro rfl
        have ha : a ≠ 0 := by simpa using hab
        exact hψ₀ (LinearMap.ext fun q => by simpa [ha] using e' q)
      refine ⟨-a / b, LinearMap.ext fun q => ?_⟩
      have := e' q
      simp only [LinearMap.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -this
    · push Not at hd
      exact finrank_le_one 0 fun ψ => ⟨0, by simp [hd ψ]⟩
  rw [Subspace.dual_finrank_eq] at h0
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h0
  obtain ⟨y₀, rfl⟩ := Submodule.mkQ_surjective _ v
  refine ⟨y₀ - t y₀ • 1, by simp [RingHom.mem_ker], fun μ hμ => ?_⟩
  obtain ⟨c, hc⟩ := hv ((ConstSq t).mkQ μ)
  have hU : μ - c • y₀ ∈ ConstSq t := by
    refine (Submodule.Quotient.mk_eq_zero _).1 ?_
    have : (ConstSq t).mkQ (μ - c • y₀) = 0 := by rw [map_sub, map_smul, hc, sub_self]
    exact this
  obtain ⟨a, ha, ν, hν, e⟩ := Submodule.mem_sup.1 hU
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 ha
  have hν' : ν ∈ (RingHom.ker t) ^ 2 := hν
  have hνk : t ν = 0 := Ideal.pow_le_self two_ne_zero hν'
  have hμ' : t μ = 0 := hμ
  have hb : b = - (c * t y₀) := by
    have := congrArg t e
    simp only [map_add, map_sub, map_smul, hνk, hμ', map_one, smul_eq_mul] at this
    linear_combination this
  have : μ = c • (y₀ - t y₀ • 1) + ν := by
    simp only [hb, Algebra.smul_def, map_neg, map_mul, mul_one, Algebra.algebraMap_self, RingHom.id_apply] at e ⊢
    linear_combination -e
  rw [this]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_of_tower_mem _ c
    (Ideal.mem_span_singleton_self _))) (Submodule.mem_sup_right hν')

variable [IsAlgClosed κ] [Module.Finite κ A]

theorem ker_span (t : A →ₐ[κ] κ) (hU : ∀ t' : A →ₐ[κ] κ, t' = t)
    (H : ∀ φ φ', IsDer t φ → IsDer t φ' → ∃ a b : κ, (a ≠ 0 ∨ b ≠ 0) ∧ a • φ + b • φ' = 0) :
    ∃ π, RingHom.ker t = Ideal.span {π} := by
  obtain ⟨π, hπ, hle⟩ := cot_gen t H
  haveI : IsNoetherianRing A := IsNoetherianRing.of_finite κ A
  have hj : RingHom.ker t ≤ Ideal.jacobson ⊥ := by
    intro y hy
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro M ⟨-, hM⟩
    haveI := hM
    obtain ⟨t', rfl⟩ := max_pt (κ := κ) M
    rw [hU t']; exact hy
  have : RingHom.ker t ≤ Ideal.span {π} :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) hj
      (by rw [smul_eq_mul, ← pow_two]; exact hle)
  exact ⟨π, le_antisymm this ((Ideal.span_singleton_le_iff_mem _).2 hπ)⟩

theorem unit_of (t : A →ₐ[κ] κ) (hU : ∀ t' : A →ₐ[κ] κ, t' = t) (y : A) (hy : y ∉ RingHom.ker t) : IsUnit y := by
  by_contra hc
  obtain ⟨M, hM, hyM⟩ := exists_max_ideal_of_mem_nonunits hc
  obtain ⟨t', rfl⟩ := max_pt (κ := κ) M
  rw [hU t'] at hyM
  exact hy hyM

theorem forms (t : A →ₐ[κ] κ) (hU : ∀ t' : A →ₐ[κ] κ, t' = t) (π : A) (hπ : RingHom.ker t = Ideal.span {π})
    (y : A) (hy : y ≠ 0) : ∃ (k : ℕ) (u : A), IsUnit u ∧ y = π ^ k * u := by
  have hπk : π ∈ RingHom.ker t := hπ ▸ Ideal.mem_span_singleton_self π
  obtain ⟨N, hN⟩ := nil_of_pts (κ := κ) π fun t' => by rw [hU t']; exact hπk
  have claim : ∀ m : ℕ, (∃ (k : ℕ) (u : A), IsUnit u ∧ y = π ^ k * u) ∨ ∃ z, y = π ^ m * z := by
    intro m
    induction m with
    | zero => exact Or.inr ⟨y, by simp⟩
    | succ m ih =>
      rcases ih with h | ⟨z, hz⟩
      · exact Or.inl h
      · by_cases hk : z ∈ RingHom.ker t
        · rw [hπ, Ideal.mem_span_singleton'] at hk
          obtain ⟨a, rfl⟩ := hk
          exact Or.inr ⟨a, by rw [hz, pow_succ]; ring⟩
        · exact Or.inl ⟨m, z, unit_of t hU z hk, hz⟩
  rcases claim N with h | ⟨z, hz⟩
  · exact h
  · exact absurd (by rw [hz, hN, zero_mul]) hy

theorem total (t : A →ₐ[κ] κ) (hU : ∀ t' : A →ₐ[κ] κ, t' = t) (π : A) (hπ : RingHom.ker t = Ideal.span {π})
    (J J' : Ideal A) : J ≤ J' ∨ J' ≤ J := by
  by_contra hc
  push Not at hc
  obtain ⟨a, ha, ha'⟩ := SetLike.not_le_iff_exists.1 hc.1
  obtain ⟨b, hb, hb'⟩ := SetLike.not_le_iff_exists.1 hc.2
  have ha0 : a ≠ 0 := by rintro rfl; exact ha' J'.zero_mem
  have hb0 : b ≠ 0 := by rintro rfl; exact hb' J.zero_mem
  obtain ⟨i, u, hu, hau⟩ := forms t hU π hπ a ha0
  obtain ⟨j, w, hw, hbw⟩ := forms t hU π hπ b hb0
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨w, rfl⟩ := hw
  rcases le_total i j with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    refine hb' ?_
    have : b = (↑u⁻¹ * π ^ d * w) * a := by
      rw [hbw, hau, pow_add]
      have : (↑u⁻¹ : A) * u = 1 := by simp
      linear_combination (-π ^ i * π ^ d * (w : A)) * this
    rw [this]; exact J.mul_mem_left _ ha
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ha' ?_
    have : a = (↑w⁻¹ * π ^ d * u) * b := by
      rw [hbw, hau, pow_add]
      have : (↑w⁻¹ : A) * w = 1 := by simp
      linear_combination (-π ^ j * π ^ d * (u : A)) * this
    rw [this]; exact J'.mul_mem_left _ hb

omit [IsAlgClosed κ] in
theorem rank_le (t : A →ₐ[κ] κ) (π : A) (hπ : RingHom.ker t = Ideal.span {π}) (Q : ℕ) (h : π ^ Q = 0) :
    Module.finrank κ A ≤ Q := by
  let W : Submodule κ A := Submodule.span κ (Set.range fun i : Fin Q => π ^ (i : ℕ))
  have claim : ∀ k ≤ Q, ∀ y, ∃ z, y - π ^ k * z ∈ W := by
    intro k
    induction k with
    | zero => exact fun _ y => ⟨y, by simp⟩
    | succ k ih =>
      intro hk y
      obtain ⟨z, hz⟩ := ih (by omega) y
      have hm : z - t z • 1 ∈ RingHom.ker t := by simp [RingHom.mem_ker]
      rw [hπ, Ideal.mem_span_singleton'] at hm
      obtain ⟨a, ha⟩ := hm
      refine ⟨a, ?_⟩
      have e : y - π ^ (k + 1) * a = (y - π ^ k * z) + t z • π ^ k := by
        simp only [Algebra.smul_def, mul_one] at ha ⊢
        linear_combination (-π ^ k) * ha
      rw [e]
      exact W.add_mem hz (W.smul_mem _ (Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩))
  have hW : W = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨z, hz⟩ := claim Q le_rfl y
    simpa [h] using hz
  have h2 : Module.finrank κ W ≤ Fintype.card (Fin Q) := finrank_range_le_card (R := κ) _
  rw [hW, finrank_top, Fintype.card_fin] at h2
  exact h2

omit [IsAlgClosed κ] [Module.Finite κ A] in
theorem surj_of_epi {B : Type} [CommRing B] [Algebra κ B] [Module.Finite κ B] (u : A →ₐ[κ] B)
    (h : ∀ (T : Type) [CommRing T] [Algebra κ T] (a b : B →ₐ[κ] T), a.comp u = b.comp u → a = b) :
    Function.Surjective u := by
  let f : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom u.toRingHom
  have epi : CategoryTheory.Epi f := by
    constructor
    intro C a b e
    letI : Algebra κ C := (a.hom.comp (algebraMap κ B)).toAlgebra
    have he : ∀ y, a.hom (u y) = b.hom (u y) := fun y => by
      have := congrArg (fun m => m.hom y) e
      exact this
    let a' : B →ₐ[κ] C := { a.hom with commutes' := fun _ => rfl }
    let b' : B →ₐ[κ] C := { b.hom with
      commutes' := fun r => by
        have := he (algebraMap κ A r)
        rw [AlgHom.commutes] at this
        exact this.symm }
    have := h C a' b' (AlgHom.ext fun y => he y)
    ext y
    exact congrArg (fun m : B →ₐ[κ] C => m y) this
  have hfin : f.hom.Finite := by
    refine RingHom.Finite.of_comp_finite (f := algebraMap κ A) ?_
    have : (f.hom.comp (algebraMap κ A)) = algebraMap κ B := RingHom.ext fun r => u.commutes r
    rw [this]
    exact RingHom.finite_algebraMap.2 inferInstance
  exact RingHom.surjective_of_epi_of_finite f hfin

end CotangentRankSurjectivity
end MiddleDegreeVanishing
end
end
section
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching
def TanLow : Prop := ∀ (κ : Type) [Field κ] (p g n r : ℕ) (X : UnitaryShimuraModels.AbS κ g) (d : X.Lie) (S : MiddleDegreeVanishing.PointSubfunctor₂ X) (b : Fin r → d.V),
  p.Prime → (p : κ) = 0 → S.IsGrp → UnitaryShimuraModels.Ord X S n → LinearIndependent κ b → (∀ i, MiddleDegreeVanishing.TanIn d S (b i)) → p ^ r ≤ n
namespace DerivationMonomials
variable {κ : Type} [Field κ] {A : Type} [CommRing A] [Algebra κ A] {ι : Type} [DecidableEq ι]
def mono (x : ι → A) (m : Multiset ι) : A := (m.map x).prod
@[simp] theorem mono_zero (x : ι → A) : mono x 0 = 1 := by simp [mono]
@[simp] theorem mono_cons (x : ι → A) (j : ι) (m : Multiset ι) : mono x (j ::ₘ m) = x j * mono x m := by simp [mono]
section
variable (ε : A →ₐ[κ] κ)
theorem der_pow (E : Derivation κ A A) (k : ℕ) : ∀ u ∈ RingHom.ker ε ^ (k + 1), E u ∈ RingHom.ker ε ^ k := by
  induction k with
  | zero => intro u _; simp
  | succ k ih =>
    intro u hu
    rw [pow_succ] at hu
    refine Submodule.mul_induction_on hu (fun a ha c hc => ?_) (fun a c ha hc => ?_)
    · rw [E.leibniz, smul_eq_mul, smul_eq_mul]
      refine Ideal.add_mem _ ?_ ?_
      · exact Ideal.mul_mem_right _ _ ha
      · rw [pow_succ, mul_comm c]; exact Ideal.mul_mem_mul (ih a ha) hc
    · rw [map_add]; exact Ideal.add_mem _ ha hc
variable {x : ι → A} (hx : ∀ j, ε (x j) = 0)
include hx
theorem mono_mem (m : Multiset ι) : mono x m ∈ RingHom.ker ε ^ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons j m ih =>
    rw [mono_cons, Multiset.card_cons, pow_succ, mul_comm (RingHom.ker ε ^ _)]
    exact Ideal.mul_mem_mul (hx j) ih
variable {D : ι → Derivation κ A A} (hD : ∀ i j, ε (D i (x j)) = if i = j then 1 else 0)
include hD
theorem leib (a : ι) (m : Multiset ι) :
    D a (mono x m) - (m.count a : A) * mono x (m.erase a) ∈ RingHom.ker ε ^ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons j m ih =>
    have hy : D a (x j) - (if a = j then 1 else 0) ∈ RingHom.ker ε := by
      rw [RingHom.mem_ker, map_sub, hD a j]; split_ifs <;> simp
    have h1 : x j * (D a (mono x m) - (m.count a : A) * mono x (m.erase a)) ∈ RingHom.ker ε ^ (Multiset.card m + 1) := by
      rw [pow_succ, mul_comm (RingHom.ker ε ^ _)]; exact Ideal.mul_mem_mul (hx j) ih
    have h2 : (D a (x j) - (if a = j then 1 else 0)) * mono x m ∈ RingHom.ker ε ^ (Multiset.card m + 1) := by
      rw [pow_succ, mul_comm (RingHom.ker ε ^ _)]; exact Ideal.mul_mem_mul hy (mono_mem ε hx m)
    rw [Multiset.card_cons]
    have h3 := Ideal.add_mem _ h1 h2
    convert h3 using 1
    rw [mono_cons, (D a).leibniz, smul_eq_mul, smul_eq_mul]
    by_cases h : a = j
    · subst h
      rw [Multiset.erase_cons_head, Multiset.count_cons_self]
      by_cases hm : a ∈ m
      · have : mono x m = x a * mono x (m.erase a) := by rw [← mono_cons, Multiset.cons_erase hm]
        rw [if_pos rfl]; push_cast; rw [show mono x m = x a * mono x (m.erase a) from this]; ring
      · rw [Multiset.count_eq_zero_of_notMem hm, if_pos rfl]; push_cast; ring
    · rw [Multiset.erase_cons_tail m (Ne.symm h), Multiset.count_cons_of_ne h, if_neg h, mono_cons]; ring

theorem pair {p : ℕ} [CharP κ p] (e : Multiset ι) (he : ∀ i, e.count i < p) : ∃ Θ : A →ₗ[κ] A,
    (∀ u ∈ RingHom.ker ε ^ (Multiset.card e + 1), ε (Θ u) = 0) ∧ ε (Θ (mono x e)) ≠ 0 ∧
    ∀ m, m ≠ e → Multiset.card e ≤ Multiset.card m → ε (Θ (mono x m)) = 0 := by
  induction e using Multiset.induction_on with
  | empty =>
    refine ⟨LinearMap.id, fun u hu => by simpa using hu, by simp, fun m hm _ => ?_⟩
    have h1 := mono_mem ε hx m
    have h2 : 1 ≤ Multiset.card m := Multiset.card_pos.2 hm
    exact Ideal.pow_le_self (by omega) h1
  | cons a e ih =>
    obtain ⟨Θ, h1, h2, h3⟩ := ih fun i => by
      have := he i
      rcases eq_or_ne i a with rfl | h
      · rw [Multiset.count_cons_self] at this; omega
      · rwa [Multiset.count_cons_of_ne h] at this
    have hc : ((a ::ₘ e).count a : κ) ≠ 0 := fun h0 => by
      have := (CharP.cast_eq_zero_iff κ p _).1 h0
      have h4 := Nat.le_of_dvd (by rw [Multiset.count_cons_self]; omega) this
      have := he a
      omega
    have key : ∀ m, Multiset.card e + 1 ≤ Multiset.card m → ε (Θ (D a (mono x m))) =
        (m.count a : κ) * ε (Θ (mono x (m.erase a))) := fun m hm => by
      have h5 := Ideal.pow_le_pow_right hm (leib ε hx hD a m)
      have h6 := h1 _ h5
      have h7 : (m.count a : A) * mono x (m.erase a) = (m.count a : κ) • mono x (m.erase a) := by
        rw [Algebra.smul_def]; simp
      rw [h7, map_sub, map_sub, map_smul, map_smul, sub_eq_zero] at h6
      simpa using h6
    refine ⟨Θ ∘ₗ (D a).toLinearMap, fun u hu => ?_, ?_, fun m hm hcard => ?_⟩
    · rw [Multiset.card_cons] at hu
      exact h1 _ (der_pow ε (D a) _ u hu)
    · have := key (a ::ₘ e) (by simp)
      change ε (Θ (D a (mono x (a ::ₘ e)))) ≠ 0
      rw [this, Multiset.erase_cons_head]
      exact mul_ne_zero hc h2
    · rw [Multiset.card_cons] at hcard
      change ε (Θ (D a (mono x m))) = 0
      rw [key m hcard]
      by_cases ha : a ∈ m
      · rw [h3 _ (fun h => hm (by rw [← h, Multiset.cons_erase ha])) (by rw [Multiset.card_erase_of_mem ha, Nat.pred_eq_sub_one]; omega), mul_zero]
      · rw [Multiset.count_eq_zero_of_notMem ha]; simp
def enc [Fintype ι] {p : ℕ} (f : ι → Fin p) : Multiset ι := ∑ i, (f i : ℕ) • {i}
omit hx hD in
theorem count_encoding [Fintype ι] {p : ℕ} (f : ι → Fin p) (i : ι) : (enc f).count i = f i := by
  simp [enc, Multiset.count_sum', Multiset.count_singleton]
theorem indep [Fintype ι] {p : ℕ} [CharP κ p] : LinearIndependent κ (fun f : ι → Fin p => mono x (enc f)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc f₁
  by_contra hf
  obtain ⟨f, hf1, hf2⟩ := Finset.exists_min_image (Finset.univ.filter fun f => c f ≠ 0)
    (fun f => Multiset.card (enc f)) ⟨f₁, by simpa using hf⟩
  obtain ⟨Θ, -, h2, h3⟩ := pair ε hx hD (p := p) (enc f) (fun i => by rw [count_encoding]; exact (f i).2)
  have := congrArg (fun u => ε (Θ u)) hc
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at this
  rw [Finset.sum_eq_single f (fun f' _ hne => ?_) (by simp)] at this
  · exact (mul_ne_zero (by simpa using hf1) h2) this
  · by_cases h0 : c f' = 0
    · simp [h0]
    · rw [h3 _ (fun h => hne (funext fun i => Fin.ext (by rw [← count_encoding, h, count_encoding]))) (hf2 _ (by simpa using h0)), mul_zero]
end
theorem dual_basis [Finite ι] {M : Type} [AddCommGroup M] [Module κ M] (β : ι → M →ₗ[κ] κ) (hb : LinearIndependent κ β) :
    ∃ x : ι → M, ∀ i j, β i (x j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite ι
  have hs : LinearMap.range (LinearMap.pi β) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    refine hf (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    have h0 := Fintype.linearIndependent_iff.1 hb (fun i => f (Pi.single i 1)) (LinearMap.ext fun u => by
      have := hle (LinearMap.mem_range_self (LinearMap.pi β) u)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at this
      have hsg : ∀ i : ι, (fun j : ι => if i = j then (1 : κ) else 0) = Pi.single i 1 := fun i => by
        ext j; by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      simp only [hsg] at this
      simpa [mul_comm] using this) i
    simpa using h0
  have hx : ∀ j, ∃ u, LinearMap.pi β u = Pi.single j 1 := fun j => LinearMap.range_eq_top.1 hs _
  choose x hx using hx
  refine ⟨x, fun i j => ?_⟩
  have := congrFun (hx j) i
  simpa [Pi.single_apply] using this
theorem lower_alg [Fintype ι] [Module.Finite κ A] {p : ℕ} [CharP κ p] (ε : A →ₐ[κ] κ) (D : ι → Derivation κ A A)
    (h : LinearIndependent κ fun i => ε.toLinearMap ∘ₗ (D i).toLinearMap) : p ^ Fintype.card ι ≤ Module.finrank κ A := by
  obtain ⟨x, hx⟩ := dual_basis _ h
  have := (indep ε (x := fun j => x j - algebraMap κ A (ε (x j))) (by simp) (D := D) (fun i j => by
    have := hx i j
    simpa using this) (p := p)).fintype_card_le_finrank
  simpa using this
end DerivationMonomials
end DerivedPatching
end
end
