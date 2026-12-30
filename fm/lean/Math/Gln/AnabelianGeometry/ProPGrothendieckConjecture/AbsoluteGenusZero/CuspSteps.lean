import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.Main

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] (S : CuspidalExtension.ProPSurfaceGroup p 0 r P)
def Cusp₂ : Type := {c : ℤ_[p] → P // ∃ i q, ∀ t, c t = q * S.c i (ofAdd t) * q⁻¹}
instance : MulAction P (Cusp₂ S) where
  smul q c := ⟨fun t => q * c.1 t * q⁻¹, by obtain ⟨i, y, h⟩ := c.2; exact ⟨i, q * y, fun t => by simp [h, mul_assoc]⟩⟩
  one_smul c := Subtype.ext (funext fun t => show 1 * c.1 t * 1⁻¹ = _ by simp)
  mul_smul x y c := Subtype.ext (funext fun t => show x * y * c.1 t * (x * y)⁻¹ = x * (y * c.1 t * y⁻¹) * x⁻¹ by simp [mul_assoc])
def CuspidalAut : Subgroup (MulAut P × ℤ_[p]ˣ × Equiv.Perm (Cusp₂ S)) where
  carrier := {κ | Continuous κ.1 ∧ Continuous κ.1.symm ∧ ∀ a t, κ.1 (a.1 t) = (κ.2.2 a).1 (κ.2.1 * t)}
  one_mem' := ⟨continuous_id, continuous_id, fun a t => by simp⟩
  mul_mem' {x y} h k := ⟨h.1.comp k.1, k.2.1.comp h.2.1, fun a t => by simp [k.2.2, h.2.2, mul_assoc]⟩
  inv_mem' {x} h := ⟨h.2.1, h.1, fun a t => x.1.injective (by simp [h.2.2])⟩
variable {S} (κ : CuspidalAut S) (O : Subgroup P)
def CuspidalAut.mp : Subgroup P := O.map κ.1.1.toMonoidHom
def SameCuspClass (a b : Cusp₂ S) : Prop := ∃ y ∈ O, a = y • b
def CuspidalAut.PreservesLayerAndCuspClasses : Prop := CuspidalAut.mp κ O = O ∧ ∀ a, SameCuspClass O (κ.1.2.2 a) a
def gn (a : Cusp₂ S) : P := a.1 1 ^ O.relIndex (Subgroup.zpowers (a.1 1))
def IsCuspCharacter (e : Cusp₂ S → ℤ_[p]) (ψ : P → ℤ_[p]) : Prop := ContinuousOn ψ O ∧ (∀ x ∈ O, ∀ y ∈ O, ψ (x * y) = ψ x + ψ y) ∧ ∀ a, ψ (gn O a) = e a
def dv (a b c : Cusp₂ S) : ℤ_[p] := (if SameCuspClass O c a then 1 else 0) - if SameCuspClass O c b then 1 else 0
def ps (a b : Cusp₂ S) : P → ℤ_[p] := Classical.epsilon (IsCuspCharacter O (dv O a b))
def sb (a b : Cusp₂ S) (n : ℕ) : Subgroup P := Subgroup.closure {y | y ∈ O ∧ (p : ℤ_[p]) ^ n ∣ ps O a b y}
def ThreeDistinctCuspClasses (a b c : Cusp₂ S) : Prop := ¬ SameCuspClass O a b ∧ ¬ SameCuspClass O c a ∧ ¬ SameCuspClass O c b
def IsCuspTransversal (T : Finset (Cusp₂ S)) : Prop := ∀ a, ∃! b, b ∈ T ∧ SameCuspClass O a b
variable (p) in
def IsFreeProPOn {I : Type} (x : I → P) : Prop := (∀ i, x i ∈ O) ∧ ∀ (D : Type) [Group D] [Finite D], IsPGroup p D → ∀ v : I → D,
  ∃! t : O →* D, IsLocallyConstant t ∧ ∀ i (y : O), y = x i → t y = v i
variable (S)
inductive IsLayer₂ : Subgroup P → Prop
  | top : IsLayer₂ ⊤
  | step {N : Subgroup P} {a b : Cusp₂ S} (n : ℕ) : IsLayer₂ N → ¬ SameCuspClass N a b → IsLayer₂ (sb N a b n)
def IsGenusZeroSubgroup : Prop := IsOpen (O : Set P) ∧ ∃ (T : Finset (Cusp₂ S)) (o : Cusp₂ S), IsCuspTransversal O T ∧ 3 ≤ T.card ∧ o ∈ T ∧ IsFreeProPOn p O (fun b : T.erase o => gn O b.1) ∧ ∀ e ψ, IsCuspCharacter O e ψ → ∑ b ∈ T, e b = 0
structure LayerProperties : Prop where
  free : ∀ (T : Finset (Cusp₂ S)), IsCuspTransversal O T → ∀ o ∈ T, IsFreeProPOn p O fun b : T.erase o => gn O b.1
  ex : ∀ T e, IsCuspTransversal O T → (∀ a b : Cusp₂ S, SameCuspClass O a b → e a = e b) → ∑ b ∈ T, e b = 0 → ∃ ψ, IsCuspCharacter O e ψ
  sum : ∀ (T : Finset (Cusp₂ S)) e ψ, IsCuspTransversal O T → IsCuspCharacter O e ψ → ∑ b ∈ T, e b = 0
  un : ∀ (e : Cusp₂ S → ℤ_[p]) ψ ψ', IsCuspCharacter O e ψ → IsCuspCharacter O e ψ' → ∀ y ∈ O, ψ y = ψ' y
  ps : ∀ a b : Cusp₂ S, IsCuspCharacter O (dv O a b) (ps O a b)
  cusp : ∀ a : Cusp₂ S, ∃ k : ℕ, gn O a = a.1 (p ^ k) ∧ (∀ t, a.1 t ∈ O ↔ (p : ℤ_[p]) ^ k ∣ t) ∧ ∀ e ψ t, IsCuspCharacter O e ψ → ψ (a.1 (p ^ k * t)) = t * e a
  stab : ∀ (a : Cusp₂ S) e ψ, IsCuspCharacter O e ψ → e a = 0 → ∀ y ∈ O, y • a = a → ψ y = 0
  mem : ∀ (a b : Cusp₂ S) n y, y ∈ sb O a b n ↔ y ∈ O ∧ (p : ℤ_[p]) ^ n ∣ AbsoluteGenusZero.ps O a b y
  ram : ∀ (a b : Cusp₂ S) n, ¬ SameCuspClass O a b → ∀ c, (ThreeDistinctCuspClasses O a b c → gn (sb O a b n) c = gn O c) ∧ (¬ ThreeDistinctCuspClasses O a b c → gn (sb O a b n) c = gn O c ^ p ^ n ∧ ∀ c', SameCuspClass O c' c → SameCuspClass (sb O a b n) c' c)
variable {S}
def CappedCoveringEigenspace (S : CuspidalExtension.ProPSurfaceGroup p 0 r P) (ψ : P → ℤ_[p]) (m : ℕ) (θ : ℂ_[p]) (l : P → ℂ_[p]) : Prop := ∀ N, N = {z | z ∈ O ∧ (p : ℤ_[p]) ^ m ∣ ψ z} → ContinuousOn l N ∧ (∀ x ∈ N, ∀ y ∈ N, l (x * y) = l x + l y) ∧
  (∀ (a : Cusp₂ S) t, a.1 t ∈ N → l (a.1 t) = 0) ∧ ∀ y ∈ O, ∀ z ∈ N, l (y * z * y⁻¹) = θ ^ (ψ y).appr m * l z
def CuspidalAut.IsEventuallyScalar (ψ : P → ℤ_[p]) : Prop := ∀ᶠ m in Filter.atTop, ∀ θ, IsPrimitiveRoot θ (p ^ m) → ∃ x, ∀ l, CappedCoveringEigenspace O S ψ m θ l → ∀ z ∈ O, (p : ℤ_[p]) ^ m ∣ ψ z → l (κ.1.1 z) = x * l z
end
def xr {k : Type} [Field k] (a b c d : k) : k := (d - a) * (c - b) / ((d - b) * (c - a))
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {k : Type} [Field k] (u : Subgroup P → Cusp₂ S → k)
def cr (O : Subgroup P) (a b c d : Cusp₂ S) : k := xr (u O a) (u O b) (u O c) (u O d)
def Tr (g : k → k) (κ : CuspidalAut S) (O : Subgroup P) (a b c d : Cusp₂ S) : Prop := cr u (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) (κ.1.2.2 c) (κ.1.2.2 d) = g (cr u O a b c d)
def TransportsAllCrossRatios (g : k → k) (κ : CuspidalAut S) : Prop := ∀ O a b c d, IsLayer₂ S O → ThreeDistinctCuspClasses O a b c → ThreeDistinctCuspClasses O a b d → Tr u g κ O a b c d
structure At (ζ : ℕ → k) : Prop where
  prim : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)
  sep : ∀ O a b, IsLayer₂ S O → (u O a = u O b ↔ SameCuspClass O a b)
  root : ∀ O a b c d n, IsLayer₂ S O → ThreeDistinctCuspClasses O a b c → ThreeDistinctCuspClasses O a b d → cr u (sb O a b n) a b c d ^ p ^ n = cr u O a b c d
  deck : ∀ O a b c d n, IsLayer₂ S O → ThreeDistinctCuspClasses O a b c → ThreeDistinctCuspClasses O a b d → ∀ y ∈ O, cr u (sb O a b n) a b c (y • d) = ζ n ^ (ps O a b y).appr n * cr u (sb O a b n) a b c d
  inn : ∀ (κ : CuspidalAut S) q, κ.1 = (MulAut.conj q, 1, MulAction.toPerm q) → TransportsAllCrossRatios u id κ
end
def ForAllGenusZeroSurfaceGroups (T : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (P : Type) [Group P] [TopologicalSpace P], CuspidalExtension.ProPSurfaceGroup p 0 r P → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (P : Type) [Group P] [TopologicalSpace P] [Pf P] (S : CuspidalExtension.ProPSurfaceGroup p 0 (n + 3) P), T p (n + 3) P S
def FreeMapsToProP : Prop := ∀ (p : ℕ) (P D I : Type) [Group P] [TopologicalSpace P] [Pf P] [Group D] [TopologicalSpace D] [Pf D] (O : Subgroup P) (x : I → P) (v : I → D),
  (∀ U : OpenSubgroup D, ∃ e, U.toSubgroup.index = p ^ e) → IsFreeProPOn p O x → ∃! t : O →* D, Continuous t ∧ ∀ i (y : O), y = x i → t y = v i
def FreeBasisChange : Prop := ∀ (p : ℕ) [Fact p.Prime] (P I J : Type) [Group P] [TopologicalSpace P] [Fintype I] [Fintype J] (O : Subgroup P) (x : I → P) (y : J → P), IsFreeProPOn p O x → Fintype.card J ≤ Fintype.card I → (∀ j, y j ∈ O) →
  (∀ t : O →* Multiplicative (ZMod p), IsLocallyConstant t → (∀ j (z : O), z = y j → t z = 1) → t = 1) → IsFreeProPOn p O y
def FreeExponentKernel : Prop := ∀ (p n : ℕ) [Fact p.Prime] (P I : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (O N : Subgroup P) (x : Option I → P) (t : O →* Multiplicative (ZMod (p ^ n))), IsFreeProPOn p O x → IsLocallyConstant t →
  (∀ i (y : O), y = x i → t y = ofAdd (if i = none then 1 else 0)) → N = t.ker.map O.subtype →
  IsFreeProPOn p N fun i : Option (I × Fin (p ^ n)) => i.elim (x none ^ p ^ n) fun j => x none ^ j.2.1 * x (some j.1) * (x none ^ j.2.1)⁻¹
def L0 : Prop := ForAllGenusZeroSurfaceGroups fun _ _ _ _ _ _ S => IsGenusZeroSubgroup S ⊤
def L1 : Prop := ForAllGenusZeroSurfaceGroups fun _ _ _ _ _ _ S => ∀ O, IsGenusZeroSubgroup S O → LayerProperties S O
def L2 : Prop := ForAllGenusZeroSurfaceGroups fun _ _ _ _ _ _ S => ∀ O (a b : Cusp₂ S) n, IsGenusZeroSubgroup S O → ¬ SameCuspClass O a b → IsGenusZeroSubgroup S (sb O a b n)
def LayersGenusZero : Prop := ForAllGenusZeroSurfaceGroups fun p _ _ _ _ _ S => ∀ O, IsLayer₂ S O → IsGenusZeroSubgroup S O ∧ LayerProperties S O ∧ (∀ (a b : Cusp₂ S) n, ¬ SameCuspClass O a b → ∀ y ∈ sb O a b n, ps O a b y = p ^ n * ps (sb O a b n) a b y) ∧ ∀ κ : CuspidalAut S, IsLayer₂ S (CuspidalAut.mp κ O) ∧
  ∀ a b, (SameCuspClass (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) ↔ SameCuspClass O a b) ∧ (∀ y ∈ O, ps (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) (κ.1.1 y) = κ.1.2.1 * ps O a b y) ∧ ∀ n, CuspidalAut.mp κ (sb O a b n) = sb (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) n
def TowerIntersectionTrivial : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (g : P) (𝓞 : Set (Subgroup P)), (∀ U : OpenSubgroup P, ∃ e, U.toSubgroup.index = p ^ e) → 𝓞.Nonempty →
  (∀ O ∈ 𝓞, g ∈ O ∧ ∃ (I : Type) (_ : Finite I) (x : I → P), IsFreeProPOn p O x ∧ ∀ i, ∃ N ∈ 𝓞, N ≤ O ∧ ∀ t : O →* Multiplicative (ZMod p), IsLocallyConstant t → (∀ j ≠ i, ∀ y : O, y = x j → t y = 1) → ∀ y : O, y.1 ∈ N → t y = 1) → g = 1
def LayerTowerIntersection : Prop := ForAllGenusZeroSurfaceGroups fun _ _ _ P _ _ S => ∀ (g : P) (o : Cusp₂ S) (𝓞 : Set (Subgroup P)), 𝓞.Nonempty → (∀ O ∈ 𝓞, g ∈ O ∧ IsLayer₂ S O ∧ ∀ a, ¬ SameCuspClass O a o → sb O a o 1 ∈ 𝓞) → g = 1
def ScalarTrivialFirstOrder : Prop := ForAllGenusZeroSurfaceGroups fun _ _ _ _ _ _ S => ∀ O (κ : CuspidalAut S) e ψ a b c d, IsLayer₂ S O → κ.1.2.1 = 1 → CuspidalAut.PreservesLayerAndCuspClasses κ O → IsCuspCharacter O e ψ → ThreeDistinctCuspClasses O a b c → ThreeDistinctCuspClasses O a b d → e a ≠ 0 → e b ≠ 0 → e c ≠ 0 → e d ≠ 0 → CuspidalAut.IsEventuallyScalar κ O ψ →
  ∀ x ∈ O, ∀ y ∈ O, κ.1.2.2 c = x • c → κ.1.2.2 d = y • d → ps O a b x = ps O a b y
def InnerOfCrossRatioPreserving : Prop := ForAllGenusZeroSurfaceGroups fun _ _ _ _ _ _ S => ∀ (k : Type) [Field k] (u : _ → Cusp₂ S → k) ζ (κ : CuspidalAut S), At u ζ → κ.1.2.1 = 1 → CuspidalAut.PreservesLayerAndCuspClasses κ ⊤ → TransportsAllCrossRatios u id κ → ∃ q, κ.1.1 = MulAut.conj q
def OfG : Prop := (FreeMapsToProP → L0) ∧ (FreeMapsToProP → FreeBasisChange → L1) ∧ (FreeExponentKernel → L1 → L2) ∧ (L0 → L1 → L2 → LayersGenusZero) ∧ (LayersGenusZero → TowerIntersectionTrivial → LayerTowerIntersection) ∧ (FreeMapsToProP → LayersGenusZero → ScalarTrivialFirstOrder) ∧ (LayersGenusZero → LayerTowerIntersection → InnerOfCrossRatioPreserving)
end ProPGrothendieck.AbsoluteGenusZero
