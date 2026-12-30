import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition)
section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} (L : Lo p n) {B D E : Type} [Group B] [TopologicalSpace B] [Group D] [TopologicalSpace D] [Group E] [TopologicalSpace E]
def Lo.K (a : Fin n → ℤ_[p]) : Set L.E := L.N.j '' closure (Subgroup.normalClosure (Set.range fun i => L.N.S.c i (ofAdd (a i))) : Set L.P)
def Cv (j : D →ₜ* E) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (a : Fin n → ℤ_[p]) : Set E := {e | ∃ i q t, a i = 0 ∧ e = j (q * m i t * q⁻¹)}
def ZpowersConjugatingElements (x : E) : Set E := {e | e * x * e⁻¹ ∈ Subgroup.zpowers x}
def MarksAreCuspsOnOpenNormal {W : Type} (j : D →ₜ* E) (O : Subgroup D) (a : Fin n → ℤ_[p]) (L : W → Lo p n) (f : ∀ w, (L w).E →ₜ* E) : Prop :=
  ∃ (B₁ V P V₁ : Type) (_ : Group B₁) (_ : TopologicalSpace B₁) (_ : Pf B₁) (_ : Group V) (_ : TopologicalSpace V) (_ : Pf V) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P)
    (_ : Group V₁) (_ : TopologicalSpace V₁) (_ : Pf V₁) (_ : Pf O) (u : B₁ →* ℤ_[p]ˣ) (g l k : ℕ) (M : Mx u g l O V) (N : Mx u g k P V₁) (s : Fin l ↪ Fin k) (γ : V₁ →ₜ* V)
    (φ : P →ₜ* O) (ι : V →ₜ* E) (F : ∀ w, E → ι.toMonoidHom.range.comap (f w).toMonoidHom →ₜ* V₁), 2 < 2 * g + l ∧ 0 < k ∧ IsSeveralCuspFilling M N s γ φ ∧
      (ArithmeticCharacterCondition u fun z : W × E => (N.π.comp (F z.1 z.2)).toMonoidHom.range) ∧ Function.Injective ι ∧ ι.toMonoidHom.range.Normal ∧ IsOpen (Set.range ι) ∧
      (∀ q, ι (M.j q) = j q) ∧ (∀ y, ∀ b ∉ Set.range s, ∃ b' ∉ Set.range s, ∃ q, MulAut.conj y '' (ι '' CuspPointFixingElements N γ b 1) = ι '' CuspPointFixingElements N γ b' q) ∧
      ∀ w y, (∀ x, ι (γ (F w y x)) = y * f w x * y⁻¹) ∧ (∀ x, F w y x = 1 ↔ x.1 ∈ (L w).K a) ∧ Set.range N.j ⊆ Set.range (F w y) ∧
        Cv N.j N.S.c 0 = Set.range N.j ∩ F w y '' {x | x.1 ∈ Cv (L w).N.j (L w).N.S.c a}
end
def OrbifoldInductiveStepConclusion : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (B D E W : Type) [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Nonempty W] (χ : B →* ℤ_[p]ˣ) (j : D →ₜ* E) (π : E →ₜ* B) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (a : Fin n → ℤ_[p]) (L : W → Lo p n) (f : ∀ w, (L w).E →ₜ* E)
  (a' : Fin n → ℤ_[p]) (Y : Type) [Group Y] [TopologicalSpace Y] [Pf Y] (γ : Y →ₜ* E) (f₁ : ∀ w, (L w).E →ₜ* Y), p ≠ 2 → 0 < n → HasEnoughLocalCurves χ j π m a L f →
  (∀ i, a' i = a i ∨ a' i = 0 ∧ m i (ofAdd 1) ≠ 1) → Function.Surjective γ → (∀ w e, γ (f₁ w e) = f w e) → (∀ w e, f₁ w e = 1 ↔ e ∈ (L w).K a') →
  (∀ w y, γ y = 1 → y ∈ Set.range (f₁ w)) → (∀ w w' i y, a' i = 0 → ∃ t ≠ 1, y * f₁ w ((L w).N.j ((L w).N.S.c i t)) * y⁻¹ ∈ f₁ w' '' Cv (L w').N.j (L w').N.S.c a') →
  Up χ j π m a' L f
def DescentToOpenSubgroup : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (B D E W : Type) [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Nonempty W] (χ : B →* ℤ_[p]ˣ) (j : D →ₜ* E) (π : E →ₜ* B) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (a : Fin n → ℤ_[p]) (L : W → Lo p n) (f : ∀ w, (L w).E →ₜ* E)
  (O : Subgroup D), 0 < n → HasEnoughLocalCurves χ j π m a L f → IsOpen (O : Set D) → (O.map j.toMonoidHom).Normal →
  ∃ (k : ℕ) (B' E' : Type) (_ : Group B') (_ : TopologicalSpace B') (_ : Pf B') (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (_ : Pf O) (χ' : B' →* ℤ_[p]ˣ) (j' : O →ₜ* E') (π' : E' →ₜ* B')
    (m' : Fin k → Multiplicative ℤ_[p] →ₜ* O) (a' : Fin k → ℤ_[p]) (L' : W → Lo p k) (f' : ∀ w, (L' w).E →ₜ* E') (ι : E' →ₜ* E) (κ : ∀ w, (L' w).E →ₜ* (L w).E)
    (i : Fin k → Fin n) (q : Fin k → D) (e : Fin k → ℕ), HasEnoughLocalCurves χ' j' π' m' a' L' f' ∧ Function.Injective ι ∧ ι.toMonoidHom.range.Normal ∧ IsOpen (Set.range ι) ∧
      (∀ x, ι (j' x) = j x) ∧ (∀ x, χ' (π' x) = χ (π (ι x))) ∧ (∀ b t, (m' b (ofAdd t) : D) = q b * m (i b) (ofAdd (p ^ e b * t)) * (q b)⁻¹) ∧
      (∀ b t, q b * m (i b) (ofAdd t) * (q b)⁻¹ ∈ O ↔ (p : ℤ_[p]) ^ e b ∣ t) ∧ (∀ c x, ∃ b, i b = c ∧ ∃ v ∈ O, ∃ t, x = v * q b * m c t) ∧
      ∀ w, Function.Injective (κ w) ∧ (∀ x, f w (κ w x) = ι (f' w x)) ∧ (∀ x, f w x ∈ Set.range ι → x ∈ Set.range (κ w)) ∧ ∀ c,
        κ w '' (L' w).K (fun b => if i b = c then 0 else a' b) = (L w).K (Function.update a c 0) ∧
        Cv (L' w).N.j (L' w).N.S.c (fun b => if i b = c then 0 else a' b) = κ w ⁻¹' Cv (L w).N.j (L w).N.S.c (Function.update a c 0)
def LA : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (B D E W : Type) [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Nonempty W] (χ : B →* ℤ_[p]ˣ) (j : D →ₜ* E) (π : E →ₜ* B) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (a : Fin n → ℤ_[p]) (L : W → Lo p n) (f : ∀ w, (L w).E →ₜ* E)
  (D₁ E₁ : Type) [Group D₁] [TopologicalSpace D₁] [Pf D₁] [Group E₁] [TopologicalSpace E₁] [Pf E₁] (j₁ : D₁ →ₜ* E₁) (γ : E₁ →ₜ* E) (m₁ : Fin n → Multiplicative ℤ_[p] →ₜ* D₁) (f₁ : ∀ w, (L w).E →ₜ* E₁)
  (O : Subgroup D) (T : Finset (Fin n)), T.Nonempty → HasEnoughLocalCurves χ j π m a L f → HasEnoughLocalCurves χ j₁ (π.comp γ) m₁ (fun i => if i ∈ T then 0 else a i) L f₁ →
  (∀ w e, γ (f₁ w e) = f w e) → (∀ i t, γ (j₁ (m₁ i t)) = j (m i t)) → IsOpen (O : Set D) → IsTorsionFreeSubgroup O → (O.map j.toMonoidHom).Normal → O.index = p →
  (∀ i ∈ T, orderOf (m i (ofAdd 1)) = p) → ∃ (B₁ P : Type) (_ : Group B₁) (_ : TopologicalSpace B₁) (_ : Pf B₁) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Pf O) (u : B₁ →* ℤ_[p]ˣ) (g l k : ℕ)
    (M : Mx u g l O E) (N : Mx u g k P E₁) (s : Fin l ↪ Fin k) (φ : P →ₜ* O), 2 < 2 * g + l ∧ IsSeveralCuspFilling M N s γ φ ∧ (∀ q, M.j q = j q) ∧ (∀ e, u (M.π e) = χ (π e)) ∧
      (ArithmeticCharacterCondition u fun w => (M.π.comp (f w)).toMonoidHom.range) ∧ Cv N.j N.S.c 0 = Set.range N.j ∩ Cv j₁ m₁ (fun i => if i ∈ T then 0 else a i) ∧
      (∀ b ∉ Set.range s, ∃ i ∈ T, ∃ x, CuspPointFixingElements N γ b 1 = ZpowersConjugatingElements (j (x * m i (ofAdd 1) * x⁻¹))) ∧
      (∀ i ∈ T, ∀ x, ∃ b ∉ Set.range s, ∃ q, CuspPointFixingElements N γ b q = ZpowersConjugatingElements (j (x * m i (ofAdd 1) * x⁻¹)))
def CuspAutomorphismExponent : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n k : ℕ) (B F E P E' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (N : Mx χ g k P E') (s : Fin n ↪ Fin k) (f : E' →ₜ* E) (φ : P →ₜ* F)
  (β : MulAut P) (σ : MulAut F), 2 < 2 * g + n → 0 < k → IsSeveralCuspFilling M N s f φ → Continuous β → (∀ b, ∃ b' q t, β (N.S.c b (ofAdd 1)) = q * N.S.c b' t * q⁻¹) →
  (∀ x, φ (β x) = σ (φ x)) → ∃ v : ℤ_[p]ˣ, N.S.HasCuspExponent β v ∧ M.S.HasCuspExponent σ v ∧ ∀ v' : ℤ_[p]ˣ, M.S.HasCuspExponent σ v' → v' = v
def OrbifoldKernelLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (B D E W : Type) [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Nonempty W] (χ : B →* ℤ_[p]ˣ) (j : D →ₜ* E) (π : E →ₜ* B) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (a : Fin n → ℤ_[p]) (L : W → Lo p n) (f : ∀ w, (L w).E →ₜ* E)
  (i : Fin n) (w : W) (z x : (L w).E), HasEnoughLocalCurves χ j π m a L f → m i (ofAdd 1) ≠ 1 → (x ∈ (L w).K (Function.update a i 0) → z * x * z⁻¹ ∈ (L w).K (Function.update a i 0)) ∧
    (x ∈ Cv (L w).N.j (L w).N.S.c (Function.update a i 0) → z * x * z⁻¹ ∈ Cv (L w).N.j (L w).N.S.c (Function.update a i 0))
def OrbifoldOrderKernelLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (B D E W : Type) [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Nonempty W] (χ : B →* ℤ_[p]ˣ) (j : D →ₜ* E) (π : E →ₜ* B) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (a : Fin n → ℤ_[p]) (L : W → Lo p n) (f : ∀ w, (L w).E →ₜ* E)
  (O : Subgroup D) (i : Fin n) (t : Multiplicative ℤ_[p]), p ≠ 2 → HasEnoughLocalCurves χ j π m a L f → IsOpen (O : Set D) → IsTorsionFreeSubgroup O → (O.map j.toMonoidHom).Normal → orderOf (m i t) = p →
  (∀ x, x * m i t * x⁻¹ * (m i t)⁻¹ ∈ O) → MarksAreCuspsOnOpenNormal j O (Function.update a i 0) L f
end ProPGrothendieck.OrbifoldSurfaceGroup
