import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.Statement

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition)
section
variable {p : ℕ} [Fact p.Prime] {g n k : ℕ} {B D E P : Type} [Group B] [TopologicalSpace B] [Group D] [TopologicalSpace D] [Group E] [TopologicalSpace E] [Group P] [TopologicalSpace P] {χ : B →* ℤ_[p]ˣ}
def TorsionInMalnormalMarks (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) : Prop := (∀ x, IsOfFinOrder x → ∃ i q t, x = q * m i t * q⁻¹) ∧ ∀ i i' q t t', q * m i t * q⁻¹ = m i' t' → m i' t' ≠ 1 → i = i' ∧ ∃ r, q = m i r
def IsLastCuspFilling (M : Mx χ g k P E) (L : Lo p (k + 1)) (f : L.E →ₜ* E) (φ : L.P →ₜ* P) : Prop := IsCuspPowerQuotient L.N.S φ (Pi.single (Fin.last k) 1) ∧ (∀ q, f (L.N.j q) = M.j (φ q)) ∧ (∀ e, χ (M.π (f e)) = L.χ (L.N.π e)) ∧
  (∀ e, M.π (f e) = 1 → L.N.π e = 1) ∧ ∀ b, ∃ v : ℤ_[p]ˣ, IsConj (M.S.c b (ofAdd (v : ℤ_[p]))) (φ (L.N.S.c b.castSucc (ofAdd 1)))
end
def TorsionInMarksLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P D : Type) [Group P] [TopologicalSpace P] [Pf P] [Group D] [TopologicalSpace D] [Pf D] (S : ProPSurfaceGroup p g n P) (φ : P →ₜ* D) (a : Fin n → ℤ_[p])
  (m : Fin n → Multiplicative ℤ_[p] →ₜ* D), IsCuspPowerQuotient S φ a → NotVirtuallyCommutative D → 0 < n → (∀ i, ∃ u : ℤ_[p]ˣ, IsConj (m i (ofAdd (u : ℤ_[p]))) (φ (S.c i (ofAdd 1)))) → TorsionInMalnormalMarks m
def LocalCurveOverLayerFilled : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (B D E W : Type) [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Nonempty W] (χ : B →* ℤ_[p]ˣ) (j : D →ₜ* E) (π : E →ₜ* B) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (a : Fin n → ℤ_[p]) (L : W → Lo p n) (f : ∀ w, (L w).E →ₜ* E)
  (O : Subgroup D) [Pf O] (i : Fin n) (B₁ : Type) [Group B₁] [TopologicalSpace B₁] [Pf B₁] (u : B₁ →* ℤ_[p]ˣ) (g k : ℕ) (M : Mx u g k O E) (w : W), HasEnoughLocalCurves χ j π m a L f → IsOpen (O : Set D) → IsTorsionFreeSubgroup O → m i (ofAdd 1) ≠ 1 → a i ≠ 0 → (∀ x, ∃ t, x * m i t ∈ O) → 2 < 2 * g + k →
  (∀ q, M.j q = j q) → (∀ e, u (M.π (f w e)) = χ (π (f w e))) → (∀ b, ∃ i q t, a i = 0 ∧ (M.S.c b (ofAdd 1) : D) = q * m i t * q⁻¹) →
  (∀ i q t, a i = 0 → q * m i t * q⁻¹ ∈ O → ∃ (b : Fin k) (v : O) (r : Multiplicative ℤ_[p]), q * m i t * q⁻¹ = (v * M.S.c b r * v⁻¹ : O)) →
  ∃ (L' : Lo p (k + 1)) (ρ : (L w).E →ₜ* L'.E) (f' : L'.E →ₜ* E) (φ : L'.P →ₜ* O), Function.Surjective ρ ∧ (∀ e, f' (ρ e) = f w e) ∧ IsCuspPowerQuotientWithCusps (L w) (Function.update a i 0) ρ (CuspGroupElements L'.N) ∧ IsLastCuspFilling M L' f' φ
def RescaledCuspSystemLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g k : ℕ) (B F E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E] (χ : B →* ℤ_[p]ˣ) (M : Mx χ g k F E)
  (L : Lo p (k + 1)) (f : L.E →ₜ* E) (φ : L.P →ₜ* F) (z : L.P), 2 < 2 * g + k → IsLastCuspFilling M L f φ → ∃ (N : Mx L.χ g (k + 1) L.P L.E) (v : ℤ_[p]ˣ), N.j = L.N.j ∧ N.π = L.N.π ∧ IsImageOfCurveGroupOver N ⊤ ∧
    (∀ b, IsConj (N.S.c b (ofAdd 1)) (L.N.S.c b (ofAdd (v : ℤ_[p])))) ∧ N.S.c (Fin.last k) (ofAdd 1) = z * L.N.S.c (Fin.last k) (ofAdd (v : ℤ_[p])) * z⁻¹ ∧
    (φ.toMonoidHom.ker : Set L.P) = closure (Subgroup.normalClosure {N.S.c (Fin.last k) (ofAdd 1)} : Set L.P) ∧ (∀ b, IsConj (M.S.c b (ofAdd 1)) (φ (N.S.c b.castSucc (ofAdd 1)))) ∧
    ∀ l l' : F →ₜ* Multiplicative ℤ_[p], (∀ b t, l (M.S.c b t) = 1) → (∀ b t, l' (M.S.c b t) = 1) → N.S.om (l ∘ φ) (l' ∘ φ) = M.S.om l l'
open Classical in
def StableCuspSetFilling : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (L : Lo p n) (s : Fin k ↪ Fin n), 2 < 2 * L.g + k →
  (∀ e, ∀ b ∉ Set.range s, ∃ b' ∉ Set.range s, ∃ q t, e * L.N.j (L.N.S.c b (ofAdd 1)) * e⁻¹ = L.N.j (q * L.N.S.c b' t * q⁻¹)) →
  ∃ (L' : Lo p k) (ρ : L.E →ₜ* L'.E) (φ : L.P →ₜ* L'.P), Function.Surjective ρ ∧ IsCuspPowerQuotient L.N.S φ (fun b => if b ∈ Set.range s then 0 else 1) ∧ (∀ q, ρ (L.N.j q) = L'.N.j (φ q)) ∧
    (∀ e, L'.χ (L'.N.π (ρ e)) = L.χ (L.N.π e) ∧ (L'.N.π (ρ e) = 1 → L.N.π e = 1)) ∧ ∀ b, IsConj (L'.N.S.c b (ofAdd 1)) (φ (L.N.S.c (s b) (ofAdd 1)))
def LayerCuspMatching : Prop := ∀ (p : ℕ) [Fact p.Prime] (h g n k l : ℕ) (P D : Type) [Group P] [TopologicalSpace P] [Pf P] [Group D] [TopologicalSpace D] [Pf D] (S : ProPSurfaceGroup p h n P) (φ : P →ₜ* D) (a : Fin n → ℤ_[p])
  (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (O : Subgroup D) [Pf O] (T : ProPSurfaceGroup p g k O) (i : Fin n) (c : Fin l → Fin n) (q : Fin l → P) (e : Fin l → ℕ), Function.Surjective φ → TorsionInMalnormalMarks m → (∀ i t, m i (ofAdd t) = 1 ↔ a i ∣ t) →
  (∀ i, ∃ u : ℤ_[p]ˣ, IsConj (m i (ofAdd (u : ℤ_[p]))) (φ (S.c i (ofAdd 1)))) → O.Normal → IsTorsionFreeSubgroup O → a i ≠ 0 → (∀ x, ∃ t, x * m i t ∈ O) → 2 < 2 * g + k → IsOpenSubgroupCusps S (O.comap φ.toMonoidHom) c q e →
  (∀ b, ∃ i q t, a i = 0 ∧ (T.c b (ofAdd 1) : D) = q * m i t * q⁻¹) → (∀ i q t, a i = 0 → q * m i t * q⁻¹ ∈ O → ∃ (b : Fin k) (v : O) (r : Multiplicative ℤ_[p]), q * m i t * q⁻¹ = (v * T.c b r * v⁻¹ : O)) →
  (∀ b, a (c b) ≠ 0 → Associated ((p : ℤ_[p]) ^ e b) (a (c b))) ∧ ∃ s : Fin (k + 1) ↪ Fin l, c (s (Fin.last k)) = i ∧ (∀ b, b ∈ Set.range s ↔ Function.update a i 0 (c b) = 0) ∧
    ∀ b : Fin k, a (c (s b.castSucc)) = 0 ∧ ∃ (v : ℤ_[p]ˣ) (y : O), φ (q (s b.castSucc) * S.c (c (s b.castSucc)) (ofAdd (p ^ e (s b.castSucc))) * (q (s b.castSucc))⁻¹) = (y * T.c b (ofAdd (v : ℤ_[p])) * y⁻¹ : O)
end ProPGrothendieck.OrbifoldSurfaceGroup
