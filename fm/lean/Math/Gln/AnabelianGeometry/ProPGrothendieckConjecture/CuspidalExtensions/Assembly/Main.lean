import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
def rel {D : Type} [Group D] {g n : ℕ} (a b : Fin g → D) (c : Fin n → D) : D :=
  (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod * (List.ofFn c).prod
structure ProPSurfaceGroup (p : ℕ) [Fact p.Prime] (g n : ℕ) (P : Type) [Group P] [TopologicalSpace P] where
  a : Fin g → P
  b : Fin g → P
  c : Fin n → Multiplicative ℤ_[p] →ₜ* P
  pro : ∀ U : OpenSubgroup P, ∃ e, U.toSubgroup.index = p ^ e
  one : rel a b (fun i => c i (ofAdd 1)) = 1
  univ : ∀ (D : Type) [Group D] [Finite D], IsPGroup p D → ∀ (u v : Fin g → D) (w : Fin n → D), rel u v w = 1 →
    ∃! t : P →* D, IsLocallyConstant t ∧ (∀ i, t (a i) = u i) ∧ (∀ i, t (b i) = v i) ∧ ∀ i, t (c i (ofAdd 1)) = w i
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E B' P E' B'' P' E'' : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F]
  [Group E] [TopologicalSpace E] [Group B'] [TopologicalSpace B'] [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E']
  [Group B''] [TopologicalSpace B''] [Group P'] [TopologicalSpace P'] [Group E''] [TopologicalSpace E'']
def ProPSurfaceGroup.om (S : ProPSurfaceGroup p g n F) (l m : F → Multiplicative ℤ_[p]) : ℤ_[p] :=
  ∑ i, (toAdd (l (S.a i)) * toAdd (m (S.b i)) - toAdd (l (S.b i)) * toAdd (m (S.a i)))
def ProPSurfaceGroup.HasCuspExponent (S : ProPSurfaceGroup p g n F) (σ : F → F) (u : ℤ_[p]) : Prop :=
  (∀ i, ∃ i', IsConj (S.c i' (ofAdd u)) (σ (S.c i (ofAdd 1)))) ∧
  ∀ l m : F →ₜ* Multiplicative ℤ_[p], (∀ i t, l (S.c i t) = 1) → (∀ i t, m (S.c i t) = 1) → S.om (l ∘ σ) (m ∘ σ) = u * S.om l m
structure Mx (χ : B →* ℤ_[p]ˣ) (g n : ℕ) (F E : Type) [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E] where
  S : ProPSurfaceGroup p g n F
  j : F →ₜ* E
  π : E →ₜ* B
  inj : Function.Injective j
  surj : Function.Surjective π
  ex : ∀ e, π e = 1 ↔ ∃ q, j q = e
  mark : ∀ e (σ : F → F), (∀ q, j (σ q) = e * j q * e⁻¹) → S.HasCuspExponent σ (χ (π e))
variable {χ : B →* ℤ_[p]ˣ}
structure AddedCusp (M : Mx χ g n F E) (r : B' →* E) (P E' : Type) [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E'] where
  N : Mx (χ.comp (M.π.toMonoidHom.comp r)) g (n + 1) P E'
  f : E' →ₜ* E
  φ : P →ₜ* F
  fj : ∀ q, f (N.j q) = M.j (φ q)
  base : ∀ e, M.π (f e) = M.π (r (N.π e))
  onto : Function.Surjective φ
  ker : (φ.toMonoidHom.ker : Set P) = closure (Subgroup.normalClosure {N.S.c (Fin.last n) (ofAdd 1)} : Set P)
  old : ∀ i, IsConj (M.S.c i (ofAdd 1)) (φ (N.S.c i.castSucc (ofAdd 1)))
  orientationCompat : ∀ l m : F →ₜ* Multiplicative ℤ_[p], (∀ i t, l (M.S.c i t) = 1) → (∀ i t, m (M.S.c i t) = 1) → N.S.om (l ∘ φ) (m ∘ φ) = M.S.om l m
  pt : ∀ x, ∃ e, N.π e = x ∧ f e = r x ∧ e * N.j (N.S.c (Fin.last n) (ofAdd 1)) * e⁻¹ =
    N.j (N.S.c (Fin.last n) (ofAdd (χ (M.π (r x)) : ℤ_[p])))
variable {M : Mx χ g n F E} {r : B' →* E} {r' : B'' →* E} (A : AddedCusp M r P E') (A' : AddedCusp M r' P' E'')
def IsAddedCuspEquivariantIso (i : B' → B'') (J : Subgroup B') (α : P ≃ₜ* P') : Prop := (∀ q, A'.φ (α q) = A.φ q) ∧
  (∀ k, IsConj (A'.N.S.c k (ofAdd 1)) (α (A.N.S.c k (ofAdd 1)))) ∧
  (∃ q, A'.φ q = 1 ∧ α (A.N.S.c (Fin.last n) (ofAdd 1)) = q * A'.N.S.c (Fin.last n) (ofAdd 1) * q⁻¹) ∧
  ∀ e, A.N.π e ∈ J → ∃ e', A'.N.π e' = i (A.N.π e) ∧ A'.f e' = A.f e ∧
    ∀ q s, e * A.N.j q * e⁻¹ = A.N.j s → e' * A'.N.j (α q) * e'⁻¹ = A'.N.j (α s)
end
def AddedCuspUniqueness : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E B' P E' P' E'' W : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E] [Group B'] [TopologicalSpace B'] [Pf B'] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E''] [TopologicalSpace E''] [Pf E'']
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (r : B' →* E) (A : AddedCusp M r P E') (A' : AddedCusp M r P' E'') (J : W → Subgroup B') (w₀ : W) (α : P ≃ₜ* P'),
  2 < 2 * g + n → Continuous r → ArithmeticCharacterCondition (χ.comp (M.π.toMonoidHom.comp r)) J → (∀ w, ∃ β, IsAddedCuspEquivariantIso A A' id (J w) β) → IsAddedCuspEquivariantIso A A' id (J w₀) α → IsAddedCuspEquivariantIso A A' id ⊤ α
def MovingCuspExists₂ : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E W : Type) [Nonempty W] [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (J : W → Subgroup B), 2 < 2 * g + n → ArithmeticCharacterCondition χ J →
  (∀ w, ∃ (P E' : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E'), Nonempty (AddedCusp M ((J w).comap M.π.toMonoidHom).subtype P E')) →
  ∃ (P E' : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E'), Nonempty (AddedCusp M (MonoidHom.id E) P E')
def MovingCuspUnique : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E P E' P' E'' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E''] [TopologicalSpace E''] [Pf E'']
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (H : Subgroup B) (A : AddedCusp M (H.comap M.π.toMonoidHom).subtype P E') (A' : AddedCusp M (MonoidHom.id E) P' E''),
  2 < 2 * g + n → Continuous χ → (∃ x ∈ H, ¬ IsOfFinOrder (χ x)) →
  ∃ α, IsAddedCuspEquivariantIso A A' Subtype.val ⊤ α ∧ ∀ β, IsAddedCuspEquivariantIso A A' Subtype.val ⊤ β → ∃ q, A'.φ q = 1 ∧ ∀ s, β s = q * α s * q⁻¹
def AddedCuspUniquenessNumberField : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (F E P E' P' E'' : Type) [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E''] [TopologicalSpace E''] [Pf E'']
  (M : Mx (cy p K Ω) g n F E) (d : (Ω ≃ₐ[K] Ω) →* E) (A : AddedCusp M d P E') (A' : AddedCusp M d P' E''), 2 < 2 * g + n → Continuous d → (∀ x, M.π (d x) = x) →
  (∀ v : Ideal (𝓞 K), v.IsMaximal → (p : 𝓞 K) ∈ v → ∃ (w : Ideal (𝓞 Ω)) (J : Subgroup (Ω ≃ₐ[K] Ω)), w.IsMaximal ∧
    w.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v ∧ J.relIndex (w.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 ∧ ∃ β, IsAddedCuspEquivariantIso A A' id J β) →
  ∃ (α : P ≃ₜ* P') (Θ : E' ≃ₜ* E''), IsAddedCuspEquivariantIso A A' id ⊤ α ∧ (∀ q, Θ (A.N.j q) = A'.N.j (α q)) ∧ (∀ e, A'.f (Θ e) = A.f e) ∧
    ∀ β, IsAddedCuspEquivariantIso A A' id ⊤ β → ∃ q, A'.φ q = 1 ∧ ∀ s, β s = q * α s * q⁻¹
def AddedCuspTheoremProfiniteBase : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (B F E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (ρ : B →ₜ* (Ω ≃ₐ[K] Ω)) (M : Mx ((cy p K Ω).comp ρ.toMonoidHom) g n F E), 2 < 2 * g + n → Function.Surjective ρ →
  (∀ v : Ideal (𝓞 K), v.IsMaximal → (p : 𝓞 K) ∈ v → ∃ (w : Ideal (𝓞 Ω)) (J : Subgroup (Ω ≃ₐ[K] Ω)), w.IsMaximal ∧
    w.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v ∧ J.relIndex (w.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 ∧ ∃ (P E' : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E'),
      Nonempty (AddedCusp M ((J.comap ρ.toMonoidHom).comap M.π.toMonoidHom).subtype P E')) →
  ∃ (P E' : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E'), Nonempty (AddedCusp M (MonoidHom.id E) P E')
def LF : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F) (σ : F ≃ₜ* F) (u : ℤ_[p]ˣ) (q : F),
  2 < 2 * g + n → S.HasCuspExponent σ u → q ≠ 1 → σ q = q → IsOfFinOrder u
section
variable (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X]
abbrev TestFunctionFunctional : Type := ∀ k, LocallyConstant X (ZMod (p ^ k)) → ZMod (p ^ k)
variable {p X}
def IsPadicMeasure₂ (m : TestFunctionFunctional p X) : Prop := (∀ k φ ψ, m k (φ + ψ) = m k φ + m k ψ) ∧
  ∀ k k' (θ : ZMod (p ^ k) →+ ZMod (p ^ k')) φ ψ, (∀ t, ψ t = θ (φ t)) → m k' ψ = θ (m k φ)
variable [Group X]
def IsCosetMeasureCocycle (q : X) (c : X → TestFunctionFunctional p X) : Prop := (∀ x, IsPadicMeasure₂ (c x)) ∧ (∀ k φ, IsLocallyConstant fun x => c x k φ) ∧
  ∀ x y k (φ ψ : LocallyConstant X (ZMod (p ^ k))), (∀ t, φ (t * q) = φ t) → (∀ t, ψ t = φ (x * t)) → c (x * y) k φ = c x k φ + c y k ψ
def SameAbelianizationClass (p : ℕ) [Fact p.Prime] (q a : X) : Prop := ∀ l : X →ₜ* Multiplicative ℤ_[p], l q = l a
end
def SurfaceGroupDoubling : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g (n + 1) F) (σ : F ≃ₜ* F) (u : ℤ_[p]ˣ), 1 < 2 * g + n → S.HasCuspExponent σ u →
  (∀ i, IsConj (S.c i (ofAdd (u : ℤ_[p]))) (σ (S.c i (ofAdd 1)))) →
  ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : Pf Q) (T : ProPSurfaceGroup p (2 * g + n) 0 Q) (i : F →ₜ* Q) (τ : Q ≃ₜ* Q),
    Function.Injective i ∧ T.HasCuspExponent τ u ∧ ∀ x, τ (i x) = i (σ x)
def PowerExponentMultiplicativity : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F) (σ : F ≃ₜ* F) (u : ℤ_[p]ˣ), 2 < 2 * g + n → S.HasCuspExponent σ u →
  (∀ k : ℕ, S.HasCuspExponent (σ^[k]) (u ^ k : ℤ_[p]ˣ)) ∧ ∃ k : ℕ, 0 < k ∧ ∀ i, IsConj (S.c i (ofAdd ((u ^ k : ℤ_[p]ˣ) : ℤ_[p]))) (σ^[k] (S.c i (ofAdd 1)))
def ClosedSurfaceMapHasExponent : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p (g + 2) 0 Q) (σ : Q →ₜ* Q), ∃ u, S.HasCuspExponent σ u
def PrimitiveClassStandardisation : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p (g + 2) 0 Q),
  (∀ (q : Q) (l : Q →ₜ* Multiplicative ℤ_[p]), IsUnit (toAdd (l q)) → ∃ T : ProPSurfaceGroup p (g + 2) 0 Q, SameAbelianizationClass p q (T.a 0) ∧ ∀ l m : Q →ₜ* Multiplicative ℤ_[p], T.om l m = S.om l m) ∧
  ∀ U : OpenSubgroup Q, U.toSubgroup.index = p → ∃ T : ProPSurfaceGroup p (g + 2) 0 Q, (∀ i, T.a i ∈ U) ∧ (∀ i ≠ 0, T.b i ∈ U) ∧ ∀ l m : Q →ₜ* Multiplicative ℤ_[p], T.om l m = S.om l m
def IndexPSubgroupGenerators : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p (g + 2) 0 Q) (U : OpenSubgroup Q), U.toSubgroup.index = p → (∀ i, S.a i ∈ U) → (∀ i ≠ 0, S.b i ∈ U) →
  ∃ T : ProPSurfaceGroup p (p * (g + 1) + 1) 0 U, ∀ l m : Q →ₜ* Multiplicative ℤ_[p], T.om (fun x => l x) (fun x => m x) = p * S.om l m
def CuspidalExtensionLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p (g + 2) 0 Q) (σ : Q ≃ₜ* Q) (u : ℤ_[p]ˣ) (q : Q), S.HasCuspExponent σ u → q ≠ 1 → σ q = q →
  ∃ (h k : ℕ) (O : Type) (_ : Group O) (_ : TopologicalSpace O) (_ : Pf O) (T : ProPSurfaceGroup p (h + 2) 0 O) (τ : O ≃ₜ* O) (x : O),
    0 < k ∧ T.HasCuspExponent τ (u ^ k : ℤ_[p]ˣ) ∧ τ x = x ∧ SameAbelianizationClass p x (T.a 0)
def CentralisersProcyclicMalnormal : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (_ : ProPSurfaceGroup p g n F) (d : F), 2 < 2 * g + n → d ≠ 1 →
  ∃ x : Multiplicative ℤ_[p] →ₜ* F, Function.Injective x ∧ (∀ y, Commute y d ↔ ∃ t, y = x t) ∧ ∀ y s t, s ≠ 1 → y * x s * y⁻¹ = x t → ∃ t', y = x t'
def D1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p (g + 2) 0 Q) (q : Q) (c : Q → TestFunctionFunctional p Q), SameAbelianizationClass p q (S.a 0) → IsCosetMeasureCocycle q c → (∀ x k r, c x k (LocallyConstant.const _ r) = 0) →
  ∃ m, IsPadicMeasure₂ m ∧ ∀ x k (φ ψ : LocallyConstant Q (ZMod (p ^ k))), (∀ t, φ (t * q) = φ t) → (∀ t, ψ t = φ (x * t)) → c x k φ = m k ψ - m k φ
def D2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p (g + 2) 0 Q) (q : Q) (e : Q →ₜ* Multiplicative ℤ_[p]), SameAbelianizationClass p q (S.a 0) → (∀ i, e (S.a i) = 1) → (∀ i ≠ 0, e (S.b i) = 1) → e (S.b 0) = ofAdd 1 →
  ∃ c : Q → TestFunctionFunctional p Q, IsCosetMeasureCocycle q c ∧ (∀ x k r, c x k (LocallyConstant.const _ r) = PadicInt.toZModPow k (toAdd (e x)) * r) ∧
    ((∀ k (φ : LocallyConstant Q (ZMod (p ^ k))), (∀ t, φ (t * q) = φ t) → (∀ t, φ (q * t) = φ t) → c q k φ = 0) →
      ∀ x, e x = 1 → ∀ k (φ : LocallyConstant Q (ZMod (p ^ k))), (∀ s t, e s = e t → φ s = φ t) → c x k φ = 0)
def D3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p (g + 2) 0 Q) (σ : Q ≃ₜ* Q) (u : ℤ_[p]ˣ) (q : Q) (m : TestFunctionFunctional p Q), IsPadicMeasure₂ m → σ q = q → ¬ IsOfFinOrder u →
  (∀ k (φ ψ : LocallyConstant Q (ZMod (p ^ k))), (∀ t, φ (t * q) = φ t) → (∀ t, φ (q * t) = φ t) → (∀ t, ψ t = φ (σ t)) → m k φ = PadicInt.toZModPow k (u : ℤ_[p]) * m k ψ) →
  ∀ k (φ : LocallyConstant Q (ZMod (p ^ k))), (∀ t, φ (t * q) = φ t) → (∀ t, φ (q * t) = φ t) → m k φ = 0
def D4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (q : Q) (m : TestFunctionFunctional p Q), IsPadicMeasure₂ m →
  (∀ k (φ : LocallyConstant Q (ZMod (p ^ k))), (∀ t, φ (t * q) = φ t) → (∀ t, φ (q * t) = φ t) → m k φ = 0) →
  ∃ m', IsPadicMeasure₂ m' ∧ ∀ k (φ ψ : LocallyConstant Q (ZMod (p ^ k))), (∀ t, φ (t * q) = φ t) → (∀ t, ψ t = φ (q * t)) → m k φ = m' k ψ - m' k φ
def D5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p (g + 2) 0 Q) (q : Q) (m : TestFunctionFunctional p Q), SameAbelianizationClass p q (S.a 0) → IsPadicMeasure₂ m →
  (∀ k (φ ψ : LocallyConstant Q (ZMod (p ^ k))), (∀ t, φ (t * q) = φ t) → (∀ t, ψ t = φ (q * t)) → m k φ = m k ψ) →
  ∃ s : ℤ_[p], ∀ k (φ : LocallyConstant Q (ZMod (p ^ k))), (∀ t, φ (t * q) = φ t) → m k φ = PadicInt.toZModPow k s * φ 1
def D6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (c : ℤ_[p] → TestFunctionFunctional p ℤ_[p]) (u : ℤ_[p]ˣ) (s : ℤ_[p]), (∀ x, IsPadicMeasure₂ (c x)) → (∀ k φ, IsLocallyConstant fun x => c x k φ) →
  (∀ x y k (φ ψ : LocallyConstant ℤ_[p] (ZMod (p ^ k))), (∀ t, ψ t = φ (x + t)) → c (x + y) k φ = c x k φ + c y k ψ) →
  (∀ k r, c 1 k (LocallyConstant.const _ r) = r) →
  (∀ x k (φ ψ : LocallyConstant ℤ_[p] (ZMod (p ^ k))), (∀ t, ψ t = φ (u * t)) →
    c (u * x) k φ = PadicInt.toZModPow k (u : ℤ_[p]) * c x k ψ + PadicInt.toZModPow k s * (φ (u * x) - φ 0)) → IsOfFinOrder u
def HypothesisPassesToNextLevel : Prop := ∀ (p : ℕ) [Fact p.Prime] (B E W : Type) [Nonempty W] [Group B] [TopologicalSpace B] [Pf B] [Group E] [TopologicalSpace E] [Pf E] (χ : B →* ℤ_[p]ˣ) (π : E →ₜ* B) (J : W → Subgroup B),
  Function.Surjective π → ArithmeticCharacterCondition χ J → ArithmeticCharacterCondition (χ.comp π.toMonoidHom) fun w => (J w).comap π.toMonoidHom
def FixedElementExponent : Prop := SurfaceGroupDoubling → PowerExponentMultiplicativity → CuspidalExtensionLemma → D1 → D2 → D3 → D4 → D5 → D6 → LF
end ProPGrothendieck.CuspidalExtension
