import Mathlib
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
structure Ce (K : Type) [NormedCommRing K] where
  A : Subring K
  B : Subring K
  a : K →+ K
  b : K →+ K
  h : K →+ K
  um : IsUltrametricDist K ∧ CompleteSpace K ∧ ‖(1 : K)‖ ≤ 1 ∧ IsClosed (B : Set K)
  sp : ∀ x, a x + b x + h x = x ∧ ‖a x‖ ≤ ‖x‖ ∧ ‖b x‖ ≤ ‖x‖ ∧ (x ∈ A ↔ a x = x) ∧ (x ∈ B ↔ h x = 0 ∧ a x ∈ B) ∧
    a (a x) = a x ∧ a (b x) = 0 ∧ b (a x) = 0 ∧ ∀ y ∈ B, b (y * b x) = y * b x
section D
variable {K K' : Type} [NormedCommRing K] [NormedCommRing K'] (C : Ce K) (C' : Ce K')
def U1 (u : K) : Prop := ‖u - 1‖ < 1
abbrev Ce.Q : Type := Additive Kˣ ⧸ AddSubgroup.closure {u : Additive Kˣ | U1 (u.toMul : K) ∧ ((u.toMul : K) ∈ C.A ∨ (u.toMul : K) ∈ C.B)}
def Ce.cl (u : K) : C.Q := if h : IsUnit u then QuotientAddGroup.mk (Additive.ofMul h.unit) else 0
def Ce.G (ρ : ℝ) : AddSubgroup C.Q := AddSubgroup.closure (C.cl '' {u | U1 u ∧ ‖u - 1‖ ≤ ρ})
def CompatibleDivisionSequences (l : ℕ) (M : Type) [AddCommGroup M] : AddSubgroup (ℕ → M) :=
  (l • (LinearMap.funLeft ℤ M Nat.succ).toAddMonoidHom - AddMonoidHom.id _).ker
abbrev Ce.Z (l : ℕ) : Type := CompatibleDivisionSequences l (C.G 1)
def Ce.at {l : ℕ} (x : C.Z l) (n : ℕ) : C.Q := (x.1 n).1
def Ce.IsContractingMorphism (φ : K →+* K') : Prop := ∀ x, ‖φ x‖ ≤ ‖x‖ ∧ (x ∈ C.A → φ x ∈ C'.A) ∧ (x ∈ C.B → φ x ∈ C'.B)
def Ce.IsFilteredModule (l : ℕ) [Fact l.Prime] [Module ℚ_[l] (C.Z l)] : Prop :=
  ∀ (c : ℚ_[l]) (x : C.Z l) (n : ℕ) (ρ : ℝ), ‖c‖ ≤ 1 → C.at x n ∈ C.G ρ → C.at (c • x) n ∈ C.G ρ
def Ce.IsRadiusContinuous {l : ℕ} (φ : C.Z l →+ C'.Z l) : Prop := ∃ ρ > (0 : ℝ), ∃ ρ' < (1 : ℝ), ∀ x n, C.at x n ∈ C.G ρ → C'.at (φ x) n ∈ C'.G ρ'
def lo (l : ℕ) (u : K) : K := limUnder atTop fun n => Ring.inverse (l : K) ^ n * (u ^ l ^ n - 1)
def Ce.Lo (l : ℕ) (L : C.Q → K) : Prop := ∀ u, U1 u → L (C.cl u) = C.h (lo l u)
def Ce.IsScaledPrimeInvertible (l : ℕ) : Prop := l.Prime ∧ (∃ i ∈ C.A, i ∈ C.B ∧ (l : K) * i = 1) ∧ ∀ x : K, ‖l * x‖ = ‖x‖ / l
end D
def N1 : Prop := ∀ (K : Type) [NormedCommRing K] (C : Ce K),
  (∀ u, U1 u → ∃ v, ‖v - 1‖ ≤ ‖u - 1‖ ∧ u * v = 1 ∧ (u ∈ C.A → v ∈ C.A) ∧ (u ∈ C.B → v ∈ C.B)) ∧
  (∀ u v, IsUnit u → IsUnit v → C.cl (u * v) = C.cl u + C.cl v ∧
    (C.cl u = C.cl v ↔ ∃ x ∈ C.A, ∃ y ∈ C.B, U1 x ∧ U1 y ∧ u = v * x * y)) ∧
  ∀ ρ ≥ (0 : ℝ), (∀ g, g ∈ C.G ρ ↔ ∃ z, C.h z = z ∧ ‖z‖ < 1 ∧ ‖z‖ ≤ ρ ∧ g = C.cl (1 + z)) ∧
    ∀ z z', C.h z = z → C.h z' = z' → ‖z‖ < 1 → ‖z'‖ < 1 → (C.cl (1 + z) - C.cl (1 + z') ∈ C.G ρ ↔ ‖z - z'‖ ≤ ρ)
def N2 : Prop := ∀ (l : ℕ) (K : Type) [NormedCommRing K] (C : Ce K) (ρ : ℝ) (x : ℕ → C.Q), l.Prime → ‖(l : K)‖ < 1 → 0 ≤ ρ → ρ < 1 →
  (∀ n, x n ∈ C.G 1 ∧ l • x (n + 1) - x n ∈ C.G ρ) → ∃! y : C.Z l, ∀ n, C.at y n - x n ∈ C.G ρ
def N3 : Prop := ∀ (l : ℕ) (K : Type) [NormedCommRing K] (C : Ce K), C.IsScaledPrimeInvertible l →
  (∀ u : K, U1 u → Tendsto (fun n => Ring.inverse (l : K) ^ n * (u ^ l ^ n - 1)) atTop (nhds (lo l u)) ∧
    HasSum (fun n : ℕ => -(Ring.inverse ((n + 1 : ℕ) : K) * (1 - u) ^ (n + 1))) (lo l u) ∧ (u ∈ C.A → lo l u ∈ C.A) ∧ (u ∈ C.B → lo l u ∈ C.B) ∧
    ∀ v, U1 v → lo l (u * v) = lo l u + lo l v) ∧
  (∀ z : K, ‖z‖ ≤ ((l : ℝ) ^ 2)⁻¹ → ∃! u, ‖u - 1‖ ≤ ‖z‖ ∧ lo l u = z) ∧ ∃ L, C.Lo l L ∧ ∀ ρ < (1 : ℝ), ∃ (c : ℕ) (M : ℝ),
    ∀ g ∈ C.G ρ, ‖L g‖ ≤ M ∧ (L g = 0 → l ^ c • g = 0)
def N4 : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Type) [NormedCommRing K] (C : Ce K), ‖(l : K)‖ < 1 → (∃ _ : Module ℚ_[l] (C.Z l), C.IsFilteredModule l) ∧
  ∀ (K' : Type) [NormedCommRing K'] (C' : Ce K'), ‖(l : K')‖ < 1 →
    (∀ φ, C.IsContractingMorphism C' φ → ∃ ψ : C.Q →+ C'.Q, (∀ u, IsUnit u → ψ (C.cl u) = C'.cl (φ u)) ∧ ∀ ρ, ∀ g ∈ C.G ρ, ψ g ∈ C'.G ρ) ∧
    ∀ [Module ℚ_[l] (C.Z l)] [Module ℚ_[l] (C'.Z l)] φ, C.IsFilteredModule l → C'.IsFilteredModule l → C.IsRadiusContinuous C' φ → ∀ (c : ℚ_[l]) (x : C.Z l), φ (c • x) = c • φ x
abbrev LaurentCoefficientFamily (r : ℕ) (S : Type) := Fin (r + 1) → ℤ → S
abbrev PolarIndex (r : ℕ) := Fin (r + 1) × ℕ
def po {r : ℕ} {S : Type} (f : LaurentCoefficientFamily r S) (p : PolarIndex r) : S := f p.1 (-(p.2 + 1))
def IsCompleteUltrametricRing (S : Type) [NormedCommRing S] : Prop := IsUltrametricDist S ∧ CompleteSpace S ∧ ‖(1 : S)‖ ≤ 1
structure Lr (r : ℕ) (S K : Type) [NormedCommRing S] [NormedCommRing K] where
  co : K →+ LaurentCoefficientFamily r S
  c : S →+* K
  ul : IsCompleteUltrametricRing S
  nr : ∀ x, ∀ ρ ≥ (0 : ℝ), ‖x‖ ≤ ρ ↔ ∀ j i, ‖co x j i‖ ≤ ρ
  rg : ∀ f : LaurentCoefficientFamily r S, (∃ x, co x = f) ↔ (∃ M : ℝ, ∀ j i, ‖f j i‖ ≤ M) ∧ ∀ j, Tendsto (f j) atBot (nhds 0)
  mu : ∀ x y j n, HasSum (fun i => co x j i * co y j (n - i)) (co (x * y) j n)
  cs : ∀ s j i, co (c s) j i = if i = 0 then s else 0
structure PolarGapData (r : ℕ) (O : Type) [NormedCommRing O] where
  Γ : Finset (PolarIndex r)
  a : PolarIndex r → LaurentCoefficientFamily r O
  ec : ∀ p, (p ∈ Γ → a p = 0) ∧ a p 0 0 = 0 ∧ (∀ p' ∉ Γ, p ∉ Γ → po (a p) p' = if p' = p then 1 else 0) ∧ ∀ j i, ‖a p j i‖ ≤ 1
  ml : ∀ p p' (f : LaurentCoefficientFamily r O), (∀ j n, f j n = ∑ᶠ i : ℤ, a p j i * a p' j (n - i)) →
    ∀ j n, ∑ᶠ s, po f s * a s j n = f j n - if n = 0 then f 0 0 else 0
  rs : ∀ p p', ∑ j, ∑ᶠ i : ℤ, i * (a p j (-i) * a p' j i) = 0
structure PolarGapLaurentChart {r : ℕ} {O : Type} [NormedCommRing O] (D : PolarGapData r O) (S K : Type) [NormedCommRing S] [NormedCommRing K] extends Lr r S K, Ce K where
  ι : O →+* S
  io : ∀ c, ‖ι c‖ ≤ ‖c‖
  ft : ∀ x, (x ∈ A ↔ ∀ j n, HasSum (fun p => po (co x) p * ι (D.a p j n)) (co x j n - if n = 0 then co x 0 0 else 0)) ∧
    (x ∈ B ↔ po (co x) = 0) ∧ (b x = x ↔ x ∈ B ∧ co x 0 0 = 0) ∧ (h x = x ↔ (∀ j, ∀ i ≥ (0 : ℤ), co x j i = 0) ∧ ∀ p ∉ D.Γ, po (co x) p = 0)
section S
variable {r : ℕ} {S K S' K' : Type} [NormedCommRing S] [NormedCommRing K] [NormedCommRing S'] [NormedCommRing K'] (L : Lr r S K) (L' : Lr r S' K')
def Lr.of (f : LaurentCoefficientFamily r S) : K := epsilon fun x => L.co x = f
def Lr.Up (φ : S → S') (ψ : K → K') : Prop := ∀ x j i, L'.co (ψ x) j i = φ (L.co x j i)
def Lr.pt (j : Fin (r + 1)) (z : S) : K := 1 - L.of (Pi.single j (Pi.single (-1) z))
def Lr.de (x : K) : K := L.of fun j n => (n + 1 : ℤ) * L.co x j (n + 1)
def Lr.re (x : K) : S := ∑ j, L.co x j (-1)
def Lr.ev (x : K) (j : Fin (r + 1)) (z : S) : S := ∑' n : ℕ, L.co x j n * z ^ n
def Lr.pi (x : K) (j : Fin (r + 1)) (z : S) : S := ∑' n : ℕ, Ring.inverse ((n + 1 : ℕ) : S) * L.co x j n * z ^ (n + 1)
end S
section T
variable {r : ℕ} {O S K S' K' : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] [NormedCommRing S'] [NormedCommRing K'] {D : PolarGapData r O}
def PolarGapLaurentChart.LiftsCoefficientMap {l : ℕ} (C : PolarGapLaurentChart D S K) (C' : PolarGapLaurentChart D S' K') (s : S → S') (ρ : ℝ) (ψ : C.toCe.Z l →+ C'.toCe.Z l) : Prop := ∀ x n u u', U1 u →
  C.toCe.at x n = C.toCe.cl u → (∀ j i, ‖C'.co u' j i - s (C.co u j i)‖ ≤ ρ) → C'.toCe.at (ψ x) n - C'.toCe.cl u' ∈ C'.toCe.G ρ
def IsApproximateHom (s : S → S') (ρ : ℝ) : Prop := ‖s 1 - 1‖ ≤ ρ ∧ ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
  ‖s x‖ ≤ max ‖x‖ ρ ∧ ‖s (x + y) - s x - s y‖ ≤ ρ ∧ ‖s (x * y) - s x * s y‖ ≤ ρ
end T
def L0 : Prop := ∀ (r : ℕ) (S : Type) [NormedCommRing S], IsCompleteUltrametricRing S → ∃ (K : Type) (_ : NormedCommRing K), Nonempty (Lr r S K)
def L1 : Prop := ∀ (r : ℕ) (S K : Type) [NormedCommRing S] [NormedCommRing K] (L : Lr r S K), IsCompleteUltrametricRing K ∧
  (∀ x y, L.de (x * y) = x * L.de y + y * L.de x ∧ L.de (x + y) = L.de x + L.de y ∧ ‖L.de x‖ ≤ ‖x‖ ∧ L.re (L.de x) = 0) ∧
  (∀ x y j z, po (L.co x) = 0 → po (L.co y) = 0 → ‖z‖ < 1 → po (L.co (x * y)) = 0 ∧ L.ev (x * y) j z = L.ev x j z * L.ev y j z) ∧
  ∀ (S' K' : Type) [NormedCommRing S'] [NormedCommRing K'] (L' : Lr r S' K'),
    (∀ φ : S →+* S', (∀ s, ‖φ s‖ ≤ ‖s‖) → ∃ ψ : K →+* K', L.Up L' φ ψ)
def L2 : Prop := ∀ (r : ℕ) (O S K : Type) [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] (D : PolarGapData r O) (L : Lr r S K) (ι : O →+* S),
  (∀ c, ‖ι c‖ ≤ ‖c‖) → ∃ C : PolarGapLaurentChart D S K, C.toLr = L ∧ C.ι = ι
def L3 : Prop := ∀ (r : ℕ) (O S K : Type) [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] (D : PolarGapData r O) (C : PolarGapLaurentChart D S K),
  (∀ x ∈ C.A, ∀ y ∈ C.A, C.re (x * C.de y) = 0) ∧ (∀ s x, C.c s ∈ C.A ∧ C.c s ∈ C.B ∧ C.h (C.c s * x) = C.c s * C.h x) ∧
  (∀ x ∈ C.A, x ∈ C.B → ∃ s, x = C.c s) ∧
  ∀ (S' K' : Type) [NormedCommRing S'] [NormedCommRing K'] (C' : PolarGapLaurentChart D S' K') (φ : S →+ S') (ψ : K → K'), Continuous φ →
    (∀ c s, φ (C.ι c * s) = C'.ι c * φ s) → C.Up C'.toLr φ ψ → ∀ x, ψ (C.a x) = C'.a (ψ x) ∧ ψ (C.h x) = C'.h (ψ x)
def W1 : Prop := ∀ (r : ℕ) (O : Type) [NormedCommRing O] (D : PolarGapData r O), ∃ N > (0 : ℕ), ∀ (S K : Type) [NormedField S] [NormedCommRing K] (C : PolarGapLaurentChart D S K)
    (F : Subfield S) (z : K), IsAlgClosed F → C.h z = z → ‖z‖ < 1 → (∀ j i, C.co z j i ∈ F) → ∃ y : Fin (r + 1) → Fin N → S,
  (∀ j i, y j i ∈ F ∧ ‖y j i‖ ^ N ≤ ‖z‖) ∧ 1 + z = ∏ j, ∏ i, C.pt j (y j i)
def W2 : Prop := ∀ (l r : ℕ) (O S K S' K' : Type) [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] [NormedCommRing S'] [NormedCommRing K']
    (D : PolarGapData r O) (C : PolarGapLaurentChart D S K) (C' : PolarGapLaurentChart D S' K') (s : S → S') (ρ : ℝ), l.Prime → ‖(l : S)‖ < 1 → ‖(l : S')‖ < 1 → 0 < ρ → ρ < 1 →
  IsApproximateHom s ρ → (∀ c, ‖c‖ ≤ 1 → ‖s (C.ι c) - C'.ι c‖ ≤ ρ) → ∃! ψ : C.toCe.Z l →+ C'.toCe.Z l, C.LiftsCoefficientMap C' s ρ ψ
def W3 : Prop := ∀ (l r f : ℕ) (O S K : Type) [NormedCommRing O] [NormedField S] [NormedCommRing K] (D : PolarGapData r O) (C : PolarGapLaurentChart D S K) (ρ : ℝ)
    (ψ : C.toCe.Z l →+ C.toCe.Z l), l.Prime → IsAlgClosed S → ‖(l : S)‖ ≤ ρ → 0 < ρ → ρ < 1 → (∀ c, ‖c‖ ≤ 1 → ‖C.ι c ^ l ^ f - C.ι c‖ ≤ ρ) →
  C.LiftsCoefficientMap C (· ^ l ^ f) ρ ψ → Function.Bijective ψ
def R1 : Prop := ∀ (l r : ℕ) (O S K : Type) [NormedCommRing O] [NormedField S] [NormedCommRing K] (D : PolarGapData r O) (C : PolarGapLaurentChart D S K), C.toCe.IsScaledPrimeInvertible l →
  (∀ u, U1 u → u * C.de (lo l u) = C.de u) ∧ ∀ η ∈ C.B, (∀ y ∈ C.B, C.re (y * η) = 0) ∧
    ∀ j z, ‖z‖ < 1 → C.re (lo l (C.pt j z) * η) = -C.pi η j z
def K0 : Prop := ∀ (O : Type) [NormedCommRing O], ‖(1 : O)‖ ≤ 1 → ∃ D : PolarGapData 0 O, D.Γ = ∅
end PadicSections.G.LocalCurveModels
