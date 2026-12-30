import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.TowerAction
import Gln.AnabelianGeometry.Foundations.Statements.FreeGroups.DualCharacterBasis
import Gln.AnabelianGeometry.Foundations.Statements.FreeGroups.AbelianQuotient
import Gln.AnabelianGeometry.Foundations.Statements.FreeGroups.InjectiveDerivation

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

noncomputable section

section
variable (l : ℕ) [Fact l.Prime] {H ι : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [DecidableEq ι]
def MagnusCoefficientsOn (U : Subgroup H) (x : ι → H) (mg : H → List ι → ℤ_[l]) : Prop := U = (Subgroup.closure (Set.range x)).topologicalClosure ∧
  (∀ w, ContinuousOn (fun g => mg g w) (U : Set H)) ∧ (∀ g ∈ U, mg g [] = 1 ∧ ((∀ w, w ≠ [] → mg g w = 0) → g = 1) ∧
    ∀ h ∈ U, ∀ w : List ι, mg (g * h) w = ∑ k ∈ Finset.range (w.length + 1), mg g (w.take k) * mg h (w.drop k)) ∧
  ∀ (i : ι) (w : List ι), w ≠ [] → mg (x i) w = if w = [i] then 1 else 0
end
def NDw {l : ℕ} [Fact l.Prime] {H ι : Type} [Group H] (U : Subgroup H) (mg : H → List ι → ℤ_[l]) (m : ℕ) (g : H) : Prop :=
  g ∈ U ∧ ∀ w : List ι, w ≠ [] → w.length ≤ m → mg g w = 0
def NUs (N : ℕ) (H : Type) [Group H] [TopologicalSpace H] : Subgroup H := ⨅ χ : {χ : H →* Multiplicative (ZMod N) // IsOpen (χ.ker : Set H)}, χ.1.ker
abbrev NLz (N : ℕ) : Type := {t : Fin N × Fin N // ¬ (t.1.1 = 0 ∧ t.2.1 = 0)}
section
variable {H : Type} [Group H] (x : Fin 2 → H)
def nzz : H := x 0 * x 1 * (x 0)⁻¹ * (x 1)⁻¹
def generatorPowerProduct {N : ℕ} (t : Fin N × Fin N) : H := x 0 ^ t.1.1 * x 1 ^ t.2.1
def nlt (N : ℕ) : Fin 2 ⊕ NLz N → H := Sum.elim (fun i => x i ^ N) fun t => generatorPowerProduct x t.1 * nzz x * (generatorPowerProduct x t.1)⁻¹
end
def NJw {l : ℕ} [Fact l.Prime] {H : Type} [Group H] [TopologicalSpace H] (mg : ∀ n : ℕ, H → List (Fin 2 ⊕ NLz (l ^ n)) → ℤ_[l]) (m : ℕ) (g : H) : Prop :=
  ∀ n, NDw (NUs (l ^ n) H) (mg n) m g
def ForallPrimeTopologicalGroup (P : ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H], Prop) : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H], CgProL l H → P l H
def ForallWordCoefficientSetting (P : ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (_ : Fin 2 → H)
    (_ : ∀ n : ℕ, H → List (Fin 2 ⊕ NLz (l ^ n)) → ℤ_[l]), Prop) : Prop := ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (x : Fin 2 → H) (mg : ∀ n : ℕ, H → List (Fin 2 ⊕ NLz (l ^ n)) → ℤ_[l]), CgFreeOn l x →
  (∀ n, MagnusCoefficientsOn l (NUs (l ^ n) H) (nlt x (l ^ n)) (mg n)) → P l H x mg
def NMg : Prop := ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (U : Subgroup H) (ι : Type) [DecidableEq ι] (m : ℕ) (σ : Fin m ≃ ι) (y : ι → U), IsClosed (U : Set H) → CgFreeOn l (y ∘ σ) →
  ∃ mg, MagnusCoefficientsOn l U (fun i => (y i : H)) mg
def NAl : Prop := ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (U : Subgroup H) (ι : Type) [DecidableEq ι] (x : ι → H) (mg : H → List ι → ℤ_[l]), MagnusCoefficientsOn l U x mg → ∀ m : ℕ, NDw U mg m 1 ∧ ∀ g, NDw U mg m g → NDw U mg m g⁻¹ ∧
  (∀ h, NDw U mg m h → NDw U mg m (g * h) ∧ ∀ w : List ι, w.length = m + 1 → mg (g * h) w = mg g w + mg h w) ∧ ∀ h ∈ U, NDw U mg (m + 1) (g * h * g⁻¹ * h⁻¹) ∧
    ∀ (i j : ι) (u : List ι), u.length = m → mg (g * h * g⁻¹ * h⁻¹) (i :: (u ++ [j])) = mg g (i :: u) * mg h [j] - mg h [i] * mg g (u ++ [j])
def NFn : Prop := ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (U U' : Subgroup H) (ι ι' : Type) [Fintype ι] [DecidableEq ι] [DecidableEq ι'] (x : ι → H) (x' : ι' → H) (mg : H → List ι → ℤ_[l]) (mg' : H → List ι' → ℤ_[l]) (f : H →* H),
  MagnusCoefficientsOn l U x mg → MagnusCoefficientsOn l U' x' mg' → Continuous f → (∀ i, f (x i) ∈ U') → ∀ (m : ℕ) (g : H), NDw U mg m g → NDw U' mg' m (f g) ∧
    ∀ w' : Fin (m + 1) → ι', mg' (f g) (List.ofFn w') = ∑ w : Fin (m + 1) → ι, mg g (List.ofFn w) * ∏ k, mg' (f (x (w k))) [w' k]
def NUn : Prop := ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ x : Fin 2 → H, CgFreeOn l x → (∀ h : H, (∀ n, h ∈ NUs (l ^ n) H) ↔ h ∈ (commutator H).topologicalClosure) ∧
  Ncl {nzz x} = (commutator H).topologicalClosure ∧ ∀ n : ℕ, IsOpen (NUs (l ^ n) H : Set H) ∧ NUs (l ^ (n + 1)) H ≤ NUs (l ^ n) H ∧
    (∀ a : H →* H, Continuous a → ∀ u ∈ NUs (l ^ n) H, a u ∈ NUs (l ^ n) H) ∧ (∃ π : H →* Multiplicative (ZMod (l ^ n) × ZMod (l ^ n)), π.ker = NUs (l ^ n) H ∧
      π (x 0) = Multiplicative.ofAdd (1, 0) ∧ π (x 1) = Multiplicative.ofAdd (0, 1)) ∧ ∃ L : List (Fin (l ^ n) × Fin (l ^ n)), L.Nodup ∧ (∀ t, t ∈ L) ∧
      (L.map fun t => generatorPowerProduct x t * nzz x * (generatorPowerProduct x t)⁻¹).prod = nzz fun i => x i ^ l ^ n
def NFr : Prop := ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ x : Fin 2 → H, CgFreeOn l x → ∀ n : ℕ, ∃ (y : Fin 2 ⊕ NLz (l ^ n) → NUs (l ^ n) H) (m : ℕ) (σ : Fin m ≃ Fin 2 ⊕ NLz (l ^ n)),
  (∀ i, (y i : H) = nlt x (l ^ n) i) ∧ CgFreeOn l (y ∘ σ)
def NSc : Prop := ForallWordCoefficientSetting fun l _ H _ _ _ x mg => ∀ (m : ℕ) (g : H), NJw mg m g → (∀ (n : ℕ) (w : List (Fin 2 ⊕ NLz (l ^ n))) (i : Fin 2), w.length = m + 1 → Sum.inl i ∈ w → mg n g w = 0) ∧
  ∀ a : MulAut H, Continuous a → NJw mg m (a g) ∧ ∀ n : ℕ, (NDw (NUs (l ^ n) H) (mg n) (m + 1) g → NDw (NUs (l ^ n) H) (mg n) (m + 1) (a g)) ∧
    ∀ Q : ℕ, a (nzz x) = nzz x ^ Q → (∀ h : H, a h * h⁻¹ ∈ NUs (l ^ n) H) → ∀ w, w.length = m + 1 → mg n (a g) w = (Q : ℤ_[l]) ^ (m + 1) * mg n g w
def NRl : Prop := ForallWordCoefficientSetting fun l _ H _ _ _ x mg => ∀ (m n : ℕ) (a : MulAut H), Continuous a → a (nzz x) = nzz x → (∀ h : H, NJw mg m (a h * h⁻¹)) →
  (∀ u ∈ NUs (l ^ n) H, NDw (NUs (l ^ n) H) (mg n) (m + 1) (a u * u⁻¹)) ∧
    ∀ s t : NLz (l ^ n), mg n (a (generatorPowerProduct x t.1) * (generatorPowerProduct x t.1)⁻¹) [Sum.inr s] = mg n (a (generatorPowerProduct x s.1) * (generatorPowerProduct x s.1)⁻¹) [Sum.inr t]
def NEv : Prop := ∀ (l : ℕ) [Fact l.Prime] (Y : Type) [AddCommGroup Y] [Finite Y] (la : Y → Y → ℤ_[l]) (f : Y → ℤ_[l]), (∀ t t' s, la (t + t') s = la t s + la t' (s - t)) →
  (∀ s t, la t s - la s t = f t - f s) → ∀ t s, la (-t) (-s) = la t s
def FreeGroupFirstLayer : Prop := ForallWordCoefficientSetting fun l _ H _ _ _ x mg => ∀ a ι : MulAut H, Continuous a → Continuous ι → a (nzz x) = nzz x → ι (nzz x) = nzz x → (∀ h : H, NJw mg 0 (a h * h⁻¹)) →
  (∀ h : H, h * ι h ∈ (commutator H).topologicalClosure) → a * (ι * a * ι⁻¹) = 1 → ∀ h : H, NJw mg 1 (a h * h⁻¹)
def WordCoefficientsOfDualCharacters : Prop := DualCharactersAbelianization → NUn
def NBs : Prop := ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (m : ℕ) (x y : Fin m → H), CgFreeOn l x → Dense ((Subgroup.closure (Set.range y) : Subgroup H) : Set H) → CgFreeOn l y
def WordCoefficientsBasisReduction : Prop := BasisOfDualCharacters → NBs
def NFrOf : Prop := CharacterKernelBasis → NBs → NUn → NFr
def NFnOf : Prop := NAl → NFn
def NScOf : Prop := NAl → NFn → NUn → NSc
def WordCoefficientsFirstReduction : Prop := NAl → NUn → NSc → NRl
def WordCoefficientsSecondReduction : Prop := NAl → NUn → NSc → NRl → NEv → FreeGroupFirstLayer
def WordCoefficientsThirdReduction : Prop := NMg → NAl → NUn → NFr → NSc → NRl → FreeGroupFirstLayer → NIv

end

end PuncturedLineSections
end G
end PadicSections
