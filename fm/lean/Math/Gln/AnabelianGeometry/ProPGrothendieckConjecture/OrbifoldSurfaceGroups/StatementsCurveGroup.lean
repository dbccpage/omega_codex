import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.CuspQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.NumberFieldStatements

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative NumberField ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition cy HasOnePlaceOver TrY)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Gam)
open AbsoluteGrothendieck.L0 (Qb)
structure Lo (p : ℕ) [Fact p.Prime] (n : ℕ) where
  (B P E : Type)
  [i1 : Group B] [i2 : TopologicalSpace B] [i3 : Pf B] [i4 : Group P] [i5 : TopologicalSpace P] [i6 : Pf P] [i7 : Group E] [i8 : TopologicalSpace E] [i9 : Pf E]
  χ : B →* ℤ_[p]ˣ
  g : ℕ
  N : Mx χ g n P E
  dm : IsImageOfCurveGroupOver N ⊤
attribute [instance] Lo.i1 Lo.i2 Lo.i3 Lo.i4 Lo.i5 Lo.i6 Lo.i7 Lo.i8 Lo.i9
section
variable {p : ℕ} [Fact p.Prime] {g n k : ℕ} {B D E B' P E' P' E'' W : Type} [Group B] [TopologicalSpace B] [Group D] [TopologicalSpace D] [Group E] [TopologicalSpace E] [Group B'] [TopologicalSpace B']
  [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E'] [Group P'] [TopologicalSpace P'] [Group E''] [TopologicalSpace E'']
def NotVirtuallyCommutative (D : Type) [Group D] [TopologicalSpace D] : Prop := ∀ U : OpenSubgroup D, ∃ x ∈ U, ∃ y ∈ U, ¬ Commute x y
def IsTorsionFreeSubgroup (O : Subgroup D) : Prop := ∀ x ∈ O, IsOfFinOrder x → x = 1
def IsCuspPowerQuotient (S : ProPSurfaceGroup p g n P) (φ : P →ₜ* D) (a : Fin n → ℤ_[p]) : Prop := Function.Surjective φ ∧
  (φ.toMonoidHom.ker : Set P) = closure (Subgroup.normalClosure (Set.range fun i => S.c i (ofAdd (a i))) : Set P)
def IsOpenSubgroupCusps (S : ProPSurfaceGroup p g n P) (V : Subgroup P) (i : Fin k → Fin n) (q : Fin k → P) (e : Fin k → ℕ) : Prop :=
  (∀ b (t : ℤ_[p]), q b * S.c (i b) (ofAdd t) * (q b)⁻¹ ∈ V ↔ (p : ℤ_[p]) ^ e b ∣ t) ∧ ∀ c x, ∃! b, i b = c ∧ ∃ v ∈ V, ∃ t, x = v * q b * S.c c t
variable (χ : B →* ℤ_[p]ˣ) (j : D →ₜ* E) (π : E →ₜ* B) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (a : Fin n → ℤ_[p])
def IsMarkedOrbifoldExtension : Prop := Function.Injective j ∧ Function.Surjective π ∧ (∀ e, π e = 1 ↔ ∃ q, j q = e) ∧
  ∀ e i, ∃ q, e * j (m i (ofAdd 1)) * e⁻¹ = j (q * m i (ofAdd (χ (π e) : ℤ_[p])) * q⁻¹)
def MapsCuspsToMarks {χ' : B' →* ℤ_[p]ˣ} (N : Mx χ' g n P E') (f : E' →ₜ* E) : Prop := ∃ φ : P →ₜ* D, IsCuspPowerQuotient N.S φ a ∧ (∀ q, f (N.j q) = j (φ q)) ∧
  (∀ e, π (f e) = 1 → N.π e = 1) ∧ (∀ e, χ (π (f e)) = χ' (N.π e)) ∧ ∀ i, ∃ u : ℤ_[p]ˣ, IsConj (m i (ofAdd (u : ℤ_[p]))) (φ (N.S.c i (ofAdd 1)))
def HasEnoughLocalCurves (L : W → Lo p n) (f : ∀ w, (L w).E →ₜ* E) : Prop := IsMarkedOrbifoldExtension χ j π m ∧ NotVirtuallyCommutative D ∧ (∀ i t, m i (ofAdd t) = 1 ↔ a i ∣ t) ∧ (∀ w, MapsCuspsToMarks χ j π m a (L w).N (f w)) ∧
  ArithmeticCharacterCondition χ fun w => (π.comp (f w)).toMonoidHom.range
def Up (L : W → Lo p n) (f : ∀ w, (L w).E →ₜ* E) : Prop := ∃ (D₁ E₁ : Type) (_ : Group D₁) (_ : TopologicalSpace D₁) (_ : Pf D₁) (_ : Group E₁) (_ : TopologicalSpace E₁) (_ : Pf E₁)
  (j₁ : D₁ →ₜ* E₁) (γ : E₁ →ₜ* E) (m₁ : Fin n → Multiplicative ℤ_[p] →ₜ* D₁) (f₁ : ∀ w, (L w).E →ₜ* E₁), HasEnoughLocalCurves χ j₁ (π.comp γ) m₁ a L f₁ ∧
    (∀ w e, γ (f₁ w e) = f w e) ∧ ∀ i t, γ (j₁ (m₁ i t)) = j (m i t)
variable {χ} (M : Mx χ g n D E) (N : Mx χ g k P E') (s : Fin n ↪ Fin k) (f : E' →ₜ* E) (φ : P →ₜ* D)
def CuspPointFixingElements (b : Fin k) (q : P) : Set E := f '' {e | e * N.j (q * N.S.c b (ofAdd 1) * q⁻¹) * e⁻¹ = N.j (q * N.S.c b (ofAdd (χ (N.π e) : ℤ_[p])) * q⁻¹)}
open Classical in
def IsSeveralCuspFilling : Prop := IsCuspPowerQuotient N.S φ (fun b => if b ∈ Set.range s then 0 else 1) ∧ (∀ q, f (N.j q) = M.j (φ q)) ∧ (∀ e, M.π (f e) = N.π e) ∧
  (∀ i, IsConj (M.S.c i (ofAdd 1)) (φ (N.S.c (s i) (ofAdd 1)))) ∧
  (∀ l l' : D →ₜ* Multiplicative ℤ_[p], (∀ i t, l (M.S.c i t) = 1) → (∀ i t, l' (M.S.c i t) = 1) → N.S.om (l ∘ φ) (l' ∘ φ) = M.S.om l l') ∧
  ∀ b ∉ Set.range s, (∀ x, ∃ e ∈ CuspPointFixingElements N f b 1, M.π e = x) ∧ ∀ b' ∉ Set.range s, b ≠ b' → ∀ q, ∀ e ∈ CuspPointFixingElements N f b 1 ∩ CuspPointFixingElements N f b' q, IsOfFinOrder (χ (M.π e))
def IsCuspPreservingEquivariantMap (N' : Mx χ g k P' E'') (f' : E'' →ₜ* E) (φ' : P' →ₜ* D) (J : Subgroup B) (α : P ≃ₜ* P') : Prop := (∀ q, φ' (α q) = φ q) ∧
  (∀ b, IsConj (N'.S.c b (ofAdd 1)) (α (N.S.c b (ofAdd 1)))) ∧ ∀ e, N.π e ∈ J → ∃ e', f' e' = f e ∧
    ∀ q r, e * N.j q * e⁻¹ = N.j r → e' * N'.j (α q) * e'⁻¹ = N'.j (α r)
def IsNormalisingLiftWithExponent {Y : Type} [Group Y] (ι : E →* Y) (J : Subgroup B) (y : Y) (u : ℤ_[p]ˣ) (β : MulAut P) : Prop := Continuous β ∧ N.S.HasCuspExponent β u ∧
  (∀ q, ι (f (N.j (β q))) = y * ι (f (N.j q)) * y⁻¹) ∧ ∀ e, N.π e ∈ J → ∃ e', ι (f e') = y * ι (f e) * y⁻¹ ∧
    ∀ q r, e * N.j q * e⁻¹ = N.j r → e' * N.j (β q) * e'⁻¹ = N.j (β r)
end
def MarksAreCusps : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (B D E W : Type) [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Nonempty W] (χ : B →* ℤ_[p]ˣ) (j : D →ₜ* E) (π : E →ₜ* B) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (a : Fin n → ℤ_[p]) (L : W → Lo p n) (f : ∀ w, (L w).E →ₜ* E),
  p ≠ 2 → (∀ i, m i (ofAdd 1) ≠ 1) → HasEnoughLocalCurves χ j π m a L f → Up χ j π m 0 L f
def Tri (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [NumberField k] : Prop := ∀ (D E : Type) [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  (j : D →ₜ* E) (π : E →ₜ* AbsGaloisGroup₂ k) (m : Fin 3 → Multiplicative ℤ_[l] →ₜ* D) (a : Fin 3 → ℕ), ∑ i, ((l : ℚ) ^ a i)⁻¹ < 1 → IsMarkedOrbifoldExtension (cy l k (Kb k)) j π m →
  (∀ ι : Kb k →+* Qb l, ∃ (Γ : Subgroup (padicAbsGaloisGroup l)) (P X : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group X) (_ : TopologicalSpace X) (_ : Pf X) (χ : Γ →* ℤ_[l]ˣ)
    (N : Mx χ 0 3 P X) (f : X →ₜ* E), IsOpen (Γ : Set (padicAbsGaloisGroup l)) ∧ AbsoluteGrothendieck.CrossedProductExtension.IsCurveE l N.j.toMonoidHom N.π.toMonoidHom (fun c => N.S.c c (ofAdd 1)) 0 ∧
      MapsCuspsToMarks (cy l k (Kb k)) j π m (fun i => l ^ a i) N f ∧ ∀ e, (f e, (N.π e).1) ∈ Gam π.toMonoidHom l ι) →
  ∀ (ε : ℕ+ → Kb k) (y : Fin 3 → k) (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]
    (κ : Kb k →+* Ω), Eps ε → Function.Injective y → AbsoluteGrothendieck.GenusZeroProLGluing.IsEmbeddingOverBase k κ → ∃ (X : Type) (_ : Group X) (_ : TopologicalSpace X) (_ : Pf X) (γ : X →ₜ* E)
      (x : Fin 3 → (π.comp γ).toMonoidHom.ker) (h : ℤ_[l]ˣ), TrY l (π.comp γ).toMonoidHom x ε h (fun c => algebraMap k _ (y c)) κ ∧ Function.Surjective γ ∧
        (γ.toMonoidHom.ker : Set X) = closure (Subgroup.normalClosure (Set.range fun c => (x c : X) ^ l ^ a c) : Set X)
def T1 (l : ℕ) [Fact l.Prime] : Prop := l ≠ 2 → ∀ (k : Type) [Field k] [NumberField k], HasOnePlaceOver l (maximalRealSubfield k) → Tri l k
def T2 (l : ℕ) [Fact l.Prime] : Prop := l ≠ 2 → KummerCharacters₂.LogarithmMatrixZeroBlockBound l → ∀ (k : Type) [Field k] [NumberField k], Tri l k
def OrbifoldQuotientLemma1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P D : Type) [Group P] [TopologicalSpace P] [Pf P] [Group D] [TopologicalSpace D] [Pf D] (S : ProPSurfaceGroup p g n P) (φ : P →ₜ* D) (a : Fin n → ℤ_[p]) (k : ℕ) (s : Fin k ↪ Fin n), IsCuspPowerQuotient S φ a →
  (∀ i, a (s i) = 0) → (∀ i ∉ Set.range s, φ (S.c i (ofAdd 1)) = 1) →
  ∃ T : ProPSurfaceGroup p g k D, T.a = φ ∘ S.a ∧ T.b = φ ∘ S.b ∧ ∀ i, IsConj (T.c i (ofAdd 1)) (φ (S.c (s i) (ofAdd 1)))
def ProPSurfaceSubgroupLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P : Type) [Group P] [TopologicalSpace P] [Pf P] (S : ProPSurfaceGroup p g n P) (V : Subgroup P), 2 < 2 * g + n → 0 < n → IsOpen (V : Set P) →
  (∃ k i q e, IsOpenSubgroupCusps (k := k) S V i q e) ∧ ∀ k i q e, IsOpenSubgroupCusps (k := k) S V i q e → (∃ (h : ℕ) (T : ProPSurfaceGroup p h k V), 2 * h + k = V.index * (2 * g + n - 2) + 2 ∧
    ∀ b, ∃ (u : ℤ_[p]ˣ) (v : V), (v * T.c b (ofAdd (u : ℤ_[p])) * v⁻¹ : V) = q b * S.c (i b) (ofAdd (p ^ e b)) * (q b)⁻¹) ∧
    ∀ a : Fin n → ℤ_[p], (∀ b, (p : ℤ_[p]) ^ e b ∣ a (i b)) → ∀ x ∈ Subgroup.normalClosure (Set.range fun c => S.c c (ofAdd (a c))),
      x ∈ (Subgroup.normalClosure {v : V | ∃ b, v.1 = q b * S.c (i b) (ofAdd (a (i b))) * (q b)⁻¹}).map V.subtype
def OrbifoldQuotientLemma2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P D : Type) [Group P] [TopologicalSpace P] [Pf P] [Group D] [TopologicalSpace D] [Pf D] (S : ProPSurfaceGroup p g n P) (φ : P →ₜ* D) (a : Fin n → ℤ_[p]), IsCuspPowerQuotient S φ a → NotVirtuallyCommutative D → 0 < n → 2 < 2 * g + n ∧
  (∀ x, IsOfFinOrder x → ∃ i q t, x = φ (q * S.c i t * q⁻¹)) ∧ (∀ i t, a i = 0 → φ (S.c i t) = 1 → t = 1) ∧
  (∀ i i' q t t', φ (q * S.c i t * q⁻¹) = φ (S.c i' t') → φ (S.c i' t') ≠ 1 → i = i' ∧ ∃ r, φ q = φ (S.c i r)) ∧
  (∀ (U : OpenSubgroup D) x, (∀ y ∈ U, Commute x y) → x = 1) ∧ ∃ U : OpenSubgroup D, IsTorsionFreeSubgroup U.toSubgroup
def OrbifoldQuotientLemma3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (P D : Type) [Group P] [TopologicalSpace P] [Pf P] [Group D] [TopologicalSpace D] [Pf D] (S : ProPSurfaceGroup p 0 3 P) (φ : P →ₜ* D) (a : Fin 3 → ℕ),
  p ≠ 2 → ∑ i, ((p : ℚ) ^ a i)⁻¹ < 1 → IsCuspPowerQuotient S φ (fun i => p ^ a i) → NotVirtuallyCommutative D ∧ ∀ i, φ (S.c i (ofAdd 1)) ≠ 1
def SurfaceMarkingGenusComparison : Prop := ∀ (p : ℕ) [Fact p.Prime] (g h n : ℕ) (P : Type) [Group P] [TopologicalSpace P] [Pf P] (S : ProPSurfaceGroup p g n P) (T : ProPSurfaceGroup p h n P), g = h ∧
  ∀ u : Fin n → ℤ_[p], (∀ i, IsConj (T.c i (ofAdd (u i))) (S.c i (ofAdd 1))) → ∀ i i', u i = u i'
def CuspRescalingLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (L : Lo p n) (v : ℤ_[p]ˣ), 2 < 2 * L.g + n → 0 < n → ∃ N : Mx L.χ L.g n L.P L.E,
  N.j = L.N.j ∧ N.π = L.N.π ∧ IsImageOfCurveGroupOver N ⊤ ∧ ∀ i, IsConj (N.S.c i (ofAdd 1)) (L.N.S.c i (ofAdd (v : ℤ_[p])))
def LocalCurveCoverLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (L : Lo p n) (V : Subgroup L.E) (O : Subgroup L.P) i q e, 2 < 2 * L.g + n → 0 < n →
  IsOpen (V : Set L.E) → IsOpen (O : Set L.P) → O.map L.N.j.toMonoidHom ≤ V → V ≤ Subgroup.normalizer (O.map L.N.j.toMonoidHom : Set L.E) → IsOpenSubgroupCusps (k := k) L.N.S O i q e →
  ∃ (L' : Lo p k) (ι : L'.E →ₜ* L.E), Function.Injective ι ∧ ι.toMonoidHom.range = V ∧ (ι.comp L'.N.j).toMonoidHom.range = O.map L.N.j.toMonoidHom ∧
    (∀ x, L.χ (L.N.π (ι x)) = L'.χ (L'.N.π x)) ∧
    ∀ b, ∃ v ∈ O, ι (L'.N.j (L'.N.S.c b (ofAdd 1))) = L.N.j (v * (q b * L.N.S.c (i b) (ofAdd (p ^ e b)) * (q b)⁻¹) * v⁻¹)
def LocalCurveExtensionLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (L : Lo p n) (B F E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ L.g k F E) (f : L.E →ₜ* E) (φ : L.P →ₜ* F) (a : Fin n → ℤ_[p]) (s : Fin k ↪ Fin n) (u : ℤ_[p]ˣ), IsCuspPowerQuotient L.N.S φ a → (∀ i, a (s i) = 0) →
  (∀ i ∉ Set.range s, φ (L.N.S.c i (ofAdd 1)) = 1) → (∀ q, f (L.N.j q) = M.j (φ q)) → (∀ e, χ (M.π (f e)) = L.χ (L.N.π e)) →
  (∀ i, IsConj (M.S.c i (ofAdd (u : ℤ_[p]))) (φ (L.N.S.c (s i) (ofAdd 1)))) → IsImageOfCurveGroupOver M (M.π.comp f).toMonoidHom.range
def OrbifoldLayerLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (B D E W : Type) [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Nonempty W] (χ : B →* ℤ_[p]ˣ) (j : D →ₜ* E) (π : E →ₜ* B) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (a : Fin n → ℤ_[p]) (L : W → Lo p n) (f : ∀ w, (L w).E →ₜ* E)
  (O : Subgroup D), HasEnoughLocalCurves χ j π m a L f → 0 < n → IsOpen (O : Set D) → IsTorsionFreeSubgroup O → (O.map j.toMonoidHom).Normal → ∃ (B₁ : Type) (_ : Group B₁) (_ : TopologicalSpace B₁) (_ : Pf B₁) (u : B₁ →* ℤ_[p]ˣ) (g k : ℕ)
    (M : Mx u g k O E), 2 < 2 * g + k ∧ (∀ q, M.j q = j q) ∧ (ArithmeticCharacterCondition u fun w => (M.π.comp (f w)).toMonoidHom.range) ∧
      (∀ w, IsImageOfCurveGroupOver M (M.π.comp (f w)).toMonoidHom.range) ∧ (∀ w e, u (M.π (f w e)) = χ (π (f w e))) ∧ (∀ e, IsOfFinOrder (u (M.π e) / χ (π e))) ∧
      (∀ b, ∃ i q t, a i = 0 ∧ (M.S.c b (ofAdd 1) : D) = q * m i t * q⁻¹) ∧
      ∀ i q t, a i = 0 → q * m i t * q⁻¹ ∈ O → ∃ (b : Fin k) (v : O) (r : Multiplicative ℤ_[p]), q * m i t * q⁻¹ = (v * M.S.c b r * v⁻¹ : O)
def OrbifoldExtensionLemma1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E B' P E' P' E'' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  [Group B'] [TopologicalSpace B'] [Pf B'] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] [Group P'] [TopologicalSpace P'] [Pf P']
  [Group E''] [TopologicalSpace E''] [Pf E''] (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (r : B' →* E) (A : AddedCusp M r P E') (U : AddedCusp M (MonoidHom.id E) P' E''), 2 < 2 * g + n →
  Continuous χ → Continuous r → (∀ x, M.π (r x) = 1 → x = 1) → (∃ x, ¬ IsOfFinOrder (χ (M.π (r x)))) → IsImageOfCurveGroupOver A.N ⊤ → ∃ α, IsAddedCuspEquivariantIso A U r ⊤ α
def X1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (B D E W : Type) [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Nonempty W] (χ : B →* ℤ_[p]ˣ) (j : D →ₜ* E) (π : E →ₜ* B) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (a : Fin n → ℤ_[p]) (L : W → Lo p n) (f : ∀ w, (L w).E →ₜ* E)
  (O : Subgroup D) (i : Fin n), p ≠ 2 → HasEnoughLocalCurves χ j π m a L f → IsOpen (O : Set D) → IsTorsionFreeSubgroup O → (O.map j.toMonoidHom).Normal → m i (ofAdd 1) ≠ 1 → (∀ x, ∃ t, x * m i t ∈ O) →
  Up χ j π m (Function.update a i 0) L f
def OrbifoldExtensionLemma2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n k : ℕ) (B F E P E' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (N : Mx χ g k P E') (s : Fin n ↪ Fin k) (f : E' →ₜ* E) (φ : P →ₜ* F)
  (W : Type) (J : W → Subgroup B) (w₀ : W) (r r' : B →ₜ* E'), 2 < 2 * g + n → IsSeveralCuspFilling M N s f φ → ArithmeticCharacterCondition χ J → (∀ x, N.π (r x) = x) → (∀ x, f (r' x) = f (r x)) →
  (∀ x, ∀ b ∉ Set.range s, ∀ q, f (r x) ∈ CuspPointFixingElements N f b q → IsOfFinOrder (χ x)) → (∀ w, ∃ q, ∀ x ∈ J w, r' x = N.j q * r x * (N.j q)⁻¹) → (∀ x ∈ J w₀, r' x = r x) → r' = r
def OrbifoldExtensionLemma3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n k : ℕ) (B F E P E' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (N : Mx χ g k P E') (s : Fin n ↪ Fin k) (f : E' →ₜ* E) (φ : P →ₜ* F)
  (P' E'' : Type) [Group P'] [TopologicalSpace P'] [Pf P'] [Group E''] [TopologicalSpace E''] [Pf E''] (N' : Mx χ g k P' E'') (f' : E'' →ₜ* E) (φ' : P' →ₜ* F)
  (W : Type) (J : W → Subgroup B) (w₀ : W) (α : P ≃ₜ* P'), 2 < 2 * g + n → IsSeveralCuspFilling M N s f φ → IsSeveralCuspFilling M N' s f' φ' → ArithmeticCharacterCondition χ J →
  (∀ b ∉ Set.range s, ∃ q, CuspPointFixingElements N f b 1 = CuspPointFixingElements N' f' b q) → (∀ w, ∃ β, IsCuspPreservingEquivariantMap N f φ N' f' φ' (J w) β) → IsCuspPreservingEquivariantMap N f φ N' f' φ' (J w₀) α → IsCuspPreservingEquivariantMap N f φ N' f' φ' ⊤ α
def CurveGroupExtensionLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n k : ℕ) (B F E P E' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (N : Mx χ g k P E') (s : Fin n ↪ Fin k) (f : E' →ₜ* E) (φ : P →ₜ* F)
  (J : Subgroup B) (α : P ≃ₜ* P), 2 < 2 * g + n → Continuous χ → IsSeveralCuspFilling M N s f φ → (∃ x ∈ J, ¬ IsOfFinOrder (χ x)) → IsCuspPreservingEquivariantMap N f φ N f φ J α →
  ∃ q, φ q = 1 ∧ ∀ x, α x = q * x * q⁻¹
def OrbifoldExtensionLemma4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n k : ℕ) (B F E P E' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (N : Mx χ g k P E') (s : Fin n ↪ Fin k) (f : E' →ₜ* E) (φ : P →ₜ* F)
  (W Y : Type) [Nonempty W] [Group Y] [TopologicalSpace Y] [Pf Y] (J : W → Subgroup B) (ι : E →ₜ* Y) (u : Y →* ℤ_[p]ˣ), 2 < 2 * g + n → IsSeveralCuspFilling M N s f φ → ArithmeticCharacterCondition χ J →
  Function.Injective ι → ι.toMonoidHom.range.Normal → IsOpen (Set.range ι) → Continuous u → (∀ e, u (ι e) = χ (M.π e)) →
  (∀ y, ∀ b ∉ Set.range s, ∃ b' ∉ Set.range s, ∃ q, MulAut.conj y '' (ι '' CuspPointFixingElements N f b 1) = ι '' CuspPointFixingElements N f b' q) → (∀ y w, ∃ β, IsNormalisingLiftWithExponent N f ι.toMonoidHom (J w) y (u y) β) →
  ∃ (Y' : Type) (_ : Group Y') (_ : TopologicalSpace Y') (_ : Pf Y') (γ : Y' →ₜ* Y) (κ : E' →ₜ* Y'), Function.Surjective γ ∧ Function.Injective κ ∧ (∀ e, γ (κ e) = ι (f e)) ∧
    (∀ y, γ y ∈ Set.range ι → y ∈ Set.range κ) ∧ (∀ y, ∃ β : P → P, N.S.HasCuspExponent β (u (γ y)) ∧ ∀ q, y * κ (N.j q) * y⁻¹ = κ (N.j (β q))) ∧
    ∀ (Z : Type) [Group Z] [TopologicalSpace Z] [Pf Z] (h : Z →ₜ* Y) (c : Z →* MulAut P) (w : W), (∀ q, Continuous fun z => c z q) →
      (∀ z, IsNormalisingLiftWithExponent N f ι.toMonoidHom (J w) (h z) (u (h z)) (c z)) → ∃ h' : Z →ₜ* Y', (∀ z, γ (h' z) = h z) ∧ ∀ z q, h' z * κ (N.j q) * (h' z)⁻¹ = κ (N.j (c z q))
def OrbifoldCurveGroupLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (B D E W : Type) [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Nonempty W] (χ : B →* ℤ_[p]ˣ) (j : D →ₜ* E) (π : E →ₜ* B) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (a : Fin n → ℤ_[p]) (L : W → Lo p n) (f : ∀ w, (L w).E →ₜ* E)
  (O : Subgroup D) (T : Finset (Fin n)), p ≠ 2 → HasEnoughLocalCurves χ j π m a L f → IsOpen (O : Set D) → IsTorsionFreeSubgroup O → (O.map j.toMonoidHom).Normal → (∀ i ∈ T, m i (ofAdd 1) ≠ 1 ∧ ∀ x, ∃ t, x * m i t ∈ O) →
  Up χ j π m (fun i => if i ∈ T then 0 else a i) L f
def S1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (B D E W : Type) [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Nonempty W] (χ : B →* ℤ_[p]ˣ) (j : D →ₜ* E) (π : E →ₜ* B) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (a : Fin n → ℤ_[p]) (L : W → Lo p n) (f : ∀ w, (L w).E →ₜ* E)
  (O : Subgroup D) (i : Fin n) (t : Multiplicative ℤ_[p]), p ≠ 2 → HasEnoughLocalCurves χ j π m a L f → IsOpen (O : Set D) → IsTorsionFreeSubgroup O → (O.map j.toMonoidHom).Normal → orderOf (m i t) = p →
  (∀ x, x * m i t * x⁻¹ * (m i t)⁻¹ ∈ O) → Up χ j π m (Function.update a i 0) L f
end ProPGrothendieck.OrbifoldSurfaceGroup
