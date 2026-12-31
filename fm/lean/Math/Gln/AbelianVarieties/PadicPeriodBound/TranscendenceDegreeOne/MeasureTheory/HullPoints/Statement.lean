import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.Defs
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EndInCone
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.TaylorCoefficients
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.HullPointsCells
import Gln.AbelianVarieties.MumfordTate.TateForms.Statements.AbelianFamily.ArithmeticLemmas

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc pr variableMap₂ FunOf)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.LG (Low)
open MumfordTateTateForms.N (mx Tri)
open PeriodBoundJetGap (Fld)
open HadamardCones (IsometryFamily co)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V : Type} [Fintype V]
structure HullContext (c : Rc A 𝕂 k ℛ 𝒞) (V : Type) [Fintype V] where
  ne : Nonempty V
  E3 : 3 ≤ c.E
  e : BoxSides c.b V
  e_eq : ∀ᶠ j in c.UU, ∀ u, e.e j u = c.sc 2 j
  s2 : ℝ
  s2_eq : Tendsto (fun j => U.om (c.a₀ j) (c.sc 4 j) / c.lg j) c.UU (𝓝 s2)
  deg : ∃ᶠ v in c.most, ∀ᶠ j in c.UU, Nat.card (v j).k = (v j).p.1
abbrev PolynomialsIn (V : Type) := MvPolynomial V ℤ
abbrev Nam (V σ : Type) := ℕ → NameSampleSpace → σ → PolynomialsIn V
abbrev NameMap₂ (V σ σ' : Type) := ℕ → Matrix σ σ' (PolynomialsIn V)
abbrev TaylorIndex₂ (k : ℕ) (V σ : Type) := σ × (V → Fin (2 * k))
variable {c : Rc A 𝕂 k ℛ 𝒞} {σ σ' σ'' P : Type} [Fintype σ] [Fintype σ'] [Fintype σ''] [Fintype P] {Γ : ℕ → Type}
def NameMap₂.ap (g : NameMap₂ V σ σ') (R : Nam V σ') : Nam V σ := fun j ω => g j *ᵥ R j ω
abbrev vm (g : ℕ → Ren) (R : ∀ j, NameSampleSpace → Γ j) (j : ℕ) : NameSampleSpace → Γ j := variableMap₂ (g j) (R j)
def shiftName (s : ℕ → V → ℕ) (G : Nam V σ) : Nam V σ := fun j ω p => MvPolynomial.aeval (fun u => .X u + (s j u : PolynomialsIn V)) (G j ω p)
def taylorCoeffAt₂ (G : NameSampleSpace → σ → PolynomialsIn V) (s : V → ℤ) (y : TaylorIndex₂ k V σ) (ω : NameSampleSpace) : ℤ := MvPolynomial.eval s (hd (mon y.2) (G ω y.1))
def dp (o : Bool) (d : σ → ℕ) (y : TaylorIndex₂ k V σ) : ℕ := if o ∧ ∑ u, (y.2 u : ℕ) = 0 then 0 else d y.1 - ∑ u, (y.2 u : ℕ)
namespace Rc
variable (c)
def AlmostEverywhereEqual (R R' : ∀ j, NameSampleSpace → Γ j) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ j in c.UU, Loc (R j) ∧ Loc (R' j) ∧ JetTheory.pr (fun ω => R j ω ≠ R' j ω) ≤ ε
def Fr (I : ℕ → Finset Name) (R : ∀ j, NameSampleSpace → Γ j) : Prop := ∀ᶠ j in c.UU, ∃ J : Finset Name, DependsOn (R j) (J : Set Name) ∧ Disjoint J (I j)
def KeepsNames (I : ℕ → Finset Name) (g : ℕ → Ren) : Prop := ∀ᶠ j in c.UU, ∀ ω, ∀ a ∈ I j, (g j).1 ω a = ω a
def RenamingOnNames (I : ℕ → Finset Name) (g : ℕ → Ren) : Prop := ∀ᶠ j in c.UU, ∀ ω, ∀ a ∉ I j, (g j).1 ω a = ω a
def DisjointNames (I I' : ℕ → Finset Name) : Prop := ∀ᶠ j in c.UU, Disjoint (I j) (I' j)
def Lo (K : ℕ → ℕ) (R : Nam V σ) : Prop := ∀ C, ∀ᶠ j in c.UU, ∀ ω p, (R j ω p).totalDegree * C ≤ K j ∧ ∀ α, |(R j ω p).coeff α| ^ C ≤ c.Q j ^ K j
def IsLowMap (K : ℕ → ℕ) (g : NameMap₂ V σ σ') : Prop := c.Lo K fun j _ (y : σ × σ') => g j y.1 y.2
structure PartialDegreeName (V σ : Type) [Fintype V] where
  K : ℕ → ℕ
  e : ∀ j, U.Bk σ V (K j) → ℕ
  ok : ∀ᶠ j in c.UU, Function.Injective (e j) ∧ c.κ j ≤ K j ∧ K j ≤ c.κ j ^ c.E
structure BoxesWithCopies (σ : Type) where
  m : ℕ → ℕ
  e : ℕ → ℕ × σ ↪ ℕ
  ok : ∀ᶠ j in c.UU, 2 ≤ m j
variable {c}
def PartialDegreeName.G (N : c.PartialDegreeName V σ) : Nam V σ := fun j ω => U.pol fun y => iv (coord (U.blockSide (c.Q j) y) (N.e j y)) ω
def PartialDegreeName.I (N : c.PartialDegreeName V σ) (j : ℕ) : Finset Name := Finset.univ.image fun y => nm (U.blockSide (c.Q j) y) (N.e j y)
def PartialDegreeName.Fit (N : c.PartialDegreeName V σ) (R : Nam V σ') : Prop := c.Fr N.I R ∧ c.Lo N.K R
def PartialDegreeName.add (N : c.PartialDegreeName V σ) (R : Nam V σ) (j : ℕ) : Ren := epsilon fun g : Ren => (∀ ω, ∀ a ∉ N.I j, g.1 ω a = ω a) ∧ ∀ ω y,
  variableMap₂ g (coord (U.blockSide (c.Q j) y) (N.e j y)) ω = coord (U.blockSide (c.Q j) y) (N.e j y) ω + ((R j ω y.1).coeff (mon y.2) : ℤ)
def BoxesWithCopies.x (ξ : c.BoxesWithCopies σ) (V : Type) (n : ℕ → ℤ) (i : ℕ) : Nam V σ := fun j ω p => .C (n j * iv (coord (ξ.m j) (ξ.e j (i, p))) ω)
def BoxesWithCopies.I (ξ : c.BoxesWithCopies σ) (i j : ℕ) : Finset Name := Finset.univ.image fun p => nm (ξ.m j) (ξ.e j (i, p))
def BoxesWithCopies.Off (ξ : c.BoxesWithCopies σ) (I : ℕ → Finset Name) : Prop := ∀ i, c.DisjointNames (ξ.I i) I
def BoxesWithCopies.sw (ξ : c.BoxesWithCopies σ) (i i' j : ℕ) : Ren := epsilon fun g : Ren => (∀ ω, ∀ a ∉ ξ.I i j ∪ ξ.I i' j, g.1 ω a = ω a) ∧
  ∀ a p, variableMap₂ g (coord (ξ.m j) (ξ.e j (a, p))) = coord (ξ.m j) (ξ.e j (Equiv.swap i i' a, p))
def nameJetAtPlace (v : Win c.F) (δ : TaylorIndex₂ k V σ → ℕ) (G : Nam V σ) (j : ℕ) (s : V → ℤ) := zq v j δ (taylorCoeffAt₂ (G j) s)
def NameConditionAtPlace (v : Win c.F) (G : Nam V σ) : Prop := ∃ K : ℕ → ℕ, ∀ᶠ j in c.UU, 2 * k ≤ K j ∧ K j ≤ c.κ j ^ c.E ∧ Loc (G j) ∧ (∀ ω p u, (G j ω p).degreeOf u ≤ K j) ∧
  ∃ E : U.Bk σ V (K j) → NameSampleSpace → ZMod (pw v (2 * k) j), JointlyUniformMod E ∧ JetTheory.pr (fun ω => ∃ y, E y ω ≠ (G j ω y.1).coeff (mon y.2)) ≤ (c.lg j)⁻¹ ^ 4
variable (c)
def Lw (G : Nam V σ) : Prop := ∀ y : TaylorIndex₂ k V σ, ∃ β : ℕ → ℕ, ∀ᶠ j in c.UU, c.Q j ^ (8 * k + 4) ≤ β j ∧ Real.log (β j) ≤ c.κ j ^ (2 * c.E + 1) ∧
  ∀ s : V → ℤ, (∀ u, |s u| ≤ c.Q j) → U.Adm (c.lg j) (β j) (taylorCoeffAt₂ (G j) s y)
def Gd (G : Nam V σ) : Prop := (∀ v, c.WindowInRange v → NameConditionAtPlace v G) ∧ c.Lw G
abbrev HullAuxiliaryType (V : Type) := ℕ → (V → ℕ) → Ren
def Sft (𝒯 : HullAuxiliaryType V) (G : Nam V σ) : Prop := ∀ s : ℕ → V → ℕ, (∀ᶠ j in c.UU, ∀ u, s j u ≤ c.Q j) → c.AlmostEverywhereEqual (vm (fun j => 𝒯 j (s j)) G) (shiftName s G)
structure Nms (V : Type) [Fintype V] : Prop where
  gd : ∀ {σ} [Fintype σ] (N : c.PartialDegreeName V σ) R, N.Fit R → c.Gd (N.G + R) ∧ c.AlmostEverywhereEqual (vm (N.add R) N.G) (N.G + R)
  good_map₂ : ∀ {σ} [Fintype σ] (G : Nam V σ) g, c.Gd G → c.Gd (vm g G)
  lo : ∀ {σ} [Fintype σ] (N : c.PartialDegreeName V σ), c.Lo (N.K ^ 3) N.G ∧ ∀ j, DependsOn (N.G j) (N.I j : Set Name)
  add : ∀ {σ} [Fintype σ] (N : c.PartialDegreeName V σ) R R', c.Fr N.I R → c.Fr N.I R' → c.RenamingOnNames N.I (N.add R) ∧ ∀ᶠ j in c.UU, N.add (R + R') j = N.add R j * N.add R' j ∧
    ∀ J : Finset Name, DependsOn (R j) (J : Set Name) → Renaming (N.add R j).1 (N.I j ∪ J)
  wr : ∀ {σ} [Fintype σ] (N : c.PartialDegreeName V σ) R, c.Fr N.I R → ∀ᶠ j in c.UU, ∀ ω, R j ω = 0 → vm (N.add R) N.G j ω = N.G j ω
  comm : ∀ {σ} [Fintype σ] (N : c.PartialDegreeName V σ) R (g : ℕ → Ren), c.Fr N.I R → (∀ᶠ j in c.UU, ∃ J, Renaming (g j).1 J ∧ Disjoint J (N.I j)) →
    c.Fr N.I (vm g R) ∧ ∀ᶠ j in c.UU, g j * N.add R j = N.add (vm g R) j * g j
  conj : ∀ (I : ℕ → Finset Name) (g r : ℕ → Ren), (∀ᶠ j in c.UU, Renaming (r j).1 (I j)) → c.KeepsNames I g → c.KeepsNames I (r⁻¹ * g * r) ∧ c.RenamingOnNames I r
  ex : ∀ {σ} [Fintype σ] (N N' : c.PartialDegreeName V σ), N.K = N'.K → c.DisjointNames N.I N'.I → ∃ g : ℕ → Ren, ∀ᶠ j in c.UU, Renaming (g j).1 (N.I j ∪ N'.I j) ∧
    vm g N.G j = N'.G j ∧ vm g N'.G j = N.G j
  tw : ∀ {σ} [Fintype σ] (N : c.PartialDegreeName V σ), ∃ 𝒯, c.Sft 𝒯 N.G ∧ ∀ j s, Renaming (𝒯 j s).1 (N.I j)
  new : ∀ σ [Fintype σ] (I : ℕ → Finset Name), (∀ K, (∀ᶠ j in c.UU, c.κ j ≤ K j ∧ K j ≤ c.κ j ^ c.E) → ∃ N : c.PartialDegreeName V σ, N.K = K ∧ c.DisjointNames N.I I) ∧
    ∀ ξ : c.BoxesWithCopies σ, ∃ ξ' : c.BoxesWithCopies σ, ξ'.m = ξ.m ∧ (∀ i, c.DisjointNames (ξ'.I (2 * i + 1)) I) ∧ ∀ i, ∀ᶠ j in c.UU, ∀ p, ξ'.e j (2 * i, p) = ξ.e j (i, p)
  sw : ∀ {σ} [Fintype σ] (ξ : c.BoxesWithCopies σ) i i', ∀ᶠ j in c.UU, Renaming (ξ.sw i i' j).1 (ξ.I i j ∪ ξ.I i' j) ∧
    (∀ n a, vm (ξ.sw i i') (ξ.x V n a) j = ξ.x V n (Equiv.swap i i' a) j) ∧ ∀ a a', ξ.sw i i' j * ξ.sw a a' j = ξ.sw (Equiv.swap i i' a) (Equiv.swap i i' a') j * ξ.sw i i' j
abbrev O (a : BoxSides c.b V) := (one c.b).mul a.ix
variable {c}
def evG (K : ℕ → Type) [∀ j, CommRing (K j)] (a : BoxSides c.b V) : Mat K (c.O a) (c.O a) := fun j s e => ∏ u, ((s.2 u : ℕ) : K j) ^ (e.2 u : ℕ)
def IsG (δ : TaylorIndex₂ k V σ → ℕ) (G : Nam V σ) (a : BoxSides c.b V) (y : c.K.S.X (c.O a)) : Prop := y ∈ c.BoundedElements₂ (c.sc 1) _ ∧ c.g.m.ms.Mod a y ∧ ∀ᶠ v in c.most,
  (c.pl v).S.op (evG _ a) (c.red v y) = (c.pl v).S.par (ι := c.O a) fun j s => nameJetAtPlace v δ G j fun u => (s.2 u : ℕ)
def CvG (c : Rc A 𝕂 k ℛ 𝒞) (V : Type) [Fintype V] : Prop := ∀ v (σ : Type) [Fintype σ] o (d : σ → ℕ) (G : Nam V σ), c.WindowInRange v → (∀ p, d p ≤ 2 * k) → NameConditionAtPlace v G →
  (∀ (ι : ExponentialSizeIndexSets c.b) (s : ∀ j, ι.ι j → _), Tight _ (ι := ι) fun j y => nameJetAtPlace v (dp o d) G j (s j y)) ∧
  ∀ ι κ (r : U.IndexedModules (c.pl v).K (fun _ => V) (c.D₁ ^ 2) ι) (r' : U.IndexedModules _ _ _ κ) θ, IsQuasiIsomorphism₂ θ → U.TwI r r' θ (c.sc 3 * c.D₁) →
    (c.pl v).S.op θ ((c.pl v).S.par fun j y => nameJetAtPlace v (dp o d) G j (r.w j y)) = (c.pl v).S.par fun j y => nameJetAtPlace v (dp o d) G j (r'.w j y)
end Rc
open Rc
namespace HullContext
variable (h : HullContext c V)
abbrev X := c.K.S.X (c.O h.e)
def hp (o : Bool) (d : σ → ℕ) (G : Nam V σ) : h.X := @epsilon _ ⟨0⟩ (IsG (dp o d) G h.e)
def shM (s : ℕ → V → ℕ) : Mat c.F.L (c.O h.e) (c.O h.e) := fun j y x => ∏ u, (((x.2 u : ℕ).choose (y.2 u) * s j u ^ (x.2 u - y.2 u : ℕ) : ℕ) : c.F.L j)
def Eqv (𝒯 : HullAuxiliaryType V) : Set h.X := {y | y ∈ c.BoundedElements₂ (c.sc 1) _ ∧ c.g.m.ms.Mod h.e y ∧ ∀ s : ℕ → V → ℕ, (∀ᶠ j in c.UU, ∀ u, s j u ≤ c.sc 2 j) →
  c.K.S.op (h.shM s) y = c.K.S.ren (fun j => 𝒯 j (s j)) y}
def pt (Y : ∀ j, NameSampleSpace → Γ j) : h.X := c.K.pt _ Y
def DepthCondition (k : ℕ) (d : σ → ℕ) : Prop := ∀ p, d p ≤ 2 * k
structure Hul : Prop where
  ex : ∀ {σ} [Fintype σ] o (d : σ → ℕ) G, DepthCondition k d → c.Gd G → IsG (dp o d) G h.e (h.hp o d G) ∧ ∀ a r : BoxSides c.b V, IsQuasiIsomorphism₂ (upM (one c.b) a h.e (blk c.F.L h.e r)) →
    (∀ᶠ j in c.UU, ∀ u, a.e j u ≤ c.Q j) → IsG (dp o d) G a (c.K.S.op (upM _ a h.e (blk _ h.e r)) (c.K.S.cp 1 (h.hp o d G)))
  ren : ∀ {σ} [Fintype σ] o (d : σ → ℕ) G G' g, DepthCondition k d → c.Gd G → c.Gd G' → c.AlmostEverywhereEqual (vm g G) G' → c.K.S.ren g (h.hp o d G) = h.hp o d G'
  eqv : ∀ {σ} [Fintype σ] o (d : σ → ℕ) G 𝒯, DepthCondition k d → c.Gd G → c.Sft 𝒯 G → h.hp o d G ∈ h.Eqv 𝒯
  gram : ∀ {σ} [Fintype σ] o o' (d d' : σ → ℕ) G, DepthCondition k d → DepthCondition k d' → c.Gd G →
    ip (h.hp o d G) (h.hp o' d' G) = (∑ y : TaylorIndex₂ k V σ, min (dp o d y) (dp o' d' y) : ℕ) * h.s2
structure Br {Y : Type} [MetricSpace Y] [Hadamard Y] [HCone Y] (act : (ℕ → Ren) → Y → Y) (β : h.X → Y) : Prop where
  iso : ∀ g, Iso (act g)
  mul : ∀ g g' y, act (g * g') y = act g (act g' y)
  one : ∀ g y, (∀ᶠ j in c.UU, g j = 1) → act g y = y
  ren : ∀ g y, c.g.m.ms.Mod h.e y → β (c.K.S.ren g y) = act g (β y)
  sh : ∀ y y', c.g.m.ms.Mod h.e y → c.g.m.ms.Mod h.e y' → dist (β y) (β y') ≤ dist y y' ∧ nrm (β y) = nrm y
  eqv : ∀ 𝒯, IsoOn (h.Eqv 𝒯) β
def AllB (p : ∀ {Y : Type} [MetricSpace Y] [Hadamard Y] [HCone Y] {act : (ℕ → Ren) → Y → Y} {β : h.X → Y}, h.Br act β → Prop) : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [Hadamard Y] [HCone Y] act (β : h.X → Y) (B : h.Br act β), p B
section
variable {h} {Y : Type} [MetricSpace Y] [Hadamard Y] [HCone Y] {act : (ℕ → Ren) → Y → Y} {β : h.X → Y} (B : h.Br act β)
def Br.kp (I : ℕ → Finset Name) : IsometryFamily Y := .of (fun g : {g // c.KeepsNames I g} => act g.1) fun _ => B.iso _
def Br.sw (ξ : c.BoxesWithCopies σ) : IsometryFamily Y := .of (fun p : ℕ × ℕ => act (ξ.sw p.1 p.2)) fun _ => B.iso _
def Br.Pos (I : ℕ → Finset Name) (y : Y) : Prop := y ∈ (B.kp I).Fix ∧ ∀ (σ : Type) [Fintype σ] (N : c.PartialDegreeName V σ) d, DepthCondition k d → c.DisjointNames N.I I → 0 ≤ ip y (β (h.hp false d N.G))
def Br.Tgt (N : c.PartialDegreeName V σ) (I : ℕ → Finset Name) (y : Y) : Prop := B.Pos I y ∧ (∀ᶠ j in c.UU, N.I j ⊆ I j) ∧ ∀ R, c.Fr N.I R → c.AlmostEverywhereEqual R 0 → act (N.add R) y = y
def Br.IsHullArrow (_ : h.Br act β) (N : c.PartialDegreeName V σ) (y : Y) (g : NameMap₂ V σ σ') (o : Bool) (d : σ' → ℕ) (N' : c.PartialDegreeName V σ') : Prop :=
  act (N.add (g.ap N'.G)) (y ⊞₂ β (h.hp o d N'.G)) = y ⊞₂ β (h.hp o d N'.G)
def Br.Nul (_ : h.Br act β) (o : Bool) (d : σ → ℕ) (N : c.PartialDegreeName V σ) (g : NameMap₂ V σ σ') : Prop := ∀ R, N.Fit R → (∀ᶠ j in c.UU, ∀ ω p, (R j ω p).totalDegree = 0) →
  act (N.add (g.ap R)) (β (h.hp o d N.G)) = β (h.hp o d N.G)
def Br.Fre : Prop := ∀ (σ : Type) [Fintype σ] (N : c.PartialDegreeName V σ) (ξ : c.BoxesWithCopies σ) n d I, DepthCondition k d → c.DisjointNames N.I I → ξ.Off I → ξ.Off N.I → c.Lo N.K (ξ.x V n 0) →
  ∀ z ∈ co ({β (h.hp false d N.G), β (h.hp true d N.G)} ∪ Set.range fun i => β (h.hp false d (N.G + ξ.x V n i))), (B.kp I).Free z
structure Br.End : Prop where
  tgt : ∀ {σ} [Fintype σ] (N : c.PartialDegreeName V σ) d, DepthCondition k d → B.Tgt N N.I (β (h.hp false d N.G))
  mov : ∀ {σ σ'} [Fintype σ] [Fintype σ'] (N : c.PartialDegreeName V σ) (N' : c.PartialDegreeName V σ') I y g o d R, DepthCondition k d → B.Tgt N I y → c.DisjointNames N'.I I → B.IsHullArrow N y g o d N' → N'.Fit R → c.Fr N.I R →
    dist (act (N.add (g.ap R)) y) y ≤ 2 * dist (act (N'.add R) (β (h.hp o d N'.G))) (β (h.hp o d N'.G))
  via : ∀ {σ σ' σ''} [Fintype σ] [Fintype σ'] [Fintype σ''] (N : c.PartialDegreeName V σ) (N' : c.PartialDegreeName V σ') (N'' : c.PartialDegreeName V σ'') I y g (g' : NameMap₂ V σ' σ'') d d', DepthCondition k d → DepthCondition k d' → B.Tgt N I y →
    c.DisjointNames N'.I I → c.DisjointNames N''.I I → c.DisjointNames N''.I N'.I → c.Lo N'.K (g'.ap N''.G) → B.IsHullArrow N y g false d N' → B.IsHullArrow N' (β (h.hp false d N'.G)) g' false d' N'' →
    B.IsHullArrow N y (fun j => g j * g' j) false d' N''
  col : ∀ {σ σ'} [Fintype σ] [Fintype σ'] (N : c.PartialDegreeName V σ) (N' : c.PartialDegreeName V σ') (ξ : c.BoxesWithCopies σ') I y g d, DepthCondition k d → B.Tgt N I y → c.DisjointNames N'.I I → ξ.Off I → ξ.Off N'.I →
    c.Lo N'.K (ξ.x V 1 0) → (∀ᶠ j in c.UU, c.Q j ^ (2 * k + 2) ≤ ξ.m j) → act (N.add (g.ap (ξ.x V 1 0))) y = y → B.IsHullArrow N y g false d N' → B.IsHullArrow N y g true d N'
  cut : ∀ {σ σ'} [Fintype σ] [Fintype σ'] (N : c.PartialDegreeName V σ) (N' : c.PartialDegreeName V σ') (ξ : c.BoxesWithCopies σ') I y g d z, DepthCondition k d → B.Tgt N I y → c.DisjointNames N'.I I → ξ.Off I → ξ.Off N'.I →
    (∃ C, ∀ᶠ j in c.UU, c.Q j ^ (2 * k + 2) ≤ ξ.m j ∧ ξ.m j ≤ c.Q j ^ C) → B.IsHullArrow N y g false d N' → z = (B.sw ξ).av (act (N.add (g.ap (ξ.x V 1 0))) y) →
    B.Tgt N I z ∧ dist y z ^ 2 ≤ 16 * (∑ p, d p : ℕ) * h.s2 ∧ B.IsHullArrow N z g true d N' ∧
    ∀ (σ'' : Type) [Fintype σ''] (N'' : c.PartialDegreeName V σ'') g' o d', DepthCondition k d' → c.DisjointNames N''.I I → ξ.Off N''.I → B.IsHullArrow N y g' o d' N'' → B.IsHullArrow N z g' o d' N''
def ShortBoxesTimesUnit (c : Rc A 𝕂 k ℛ 𝒞) (d : ℕ) (m : ℕ → ℕ) (n : ℕ → ℤ) : Prop := d ≤ 2 * k ∧ ∃ C, ∀ᶠ j in c.UU, (c.sc 4 j * c.a₀ j) ^ d ≤ m j ∧ m j ≤ c.Q j ^ C ∧
  |n j| ≤ c.Q j ^ C ∧ ∀ q ∈ c.𝒬 j, ¬(q.1 : ℤ) ∣ n j
def Br.Var : Prop := ∀ (σ : Type) [Fintype σ] (N : c.PartialDegreeName V σ) (ξ : c.BoxesWithCopies σ) (F F' : NameMap₂ V σ σ) d n I y, ShortBoxesTimesUnit c d ξ.m n → c.DisjointNames N.I I → ξ.Off N.I → B.Pos I y →
  c.IsLowMap N.K F → c.IsLowMap N.K F' → (∀ᶠ j in c.UU, N.K j ^ 4 ≤ c.κ j ^ c.E) → (∀ N' : c.PartialDegreeName V σ, N'.K = N.K ^ 4 → B.Nul false (fun _ => d) N' (F' * F - 1)) →
  ∀ z ∈ (B.sw ξ).Fix, card σ * d * h.s2 ≤ dist z (β (h.hp false (fun _ => d) (N.G + F.ap (ξ.x V n 0))) ⊞₂ y) ^ 2
end
structure Prd : Prop where
  arr : ∀ {σ σ'} [Fintype σ] [Fintype σ'] (N : c.PartialDegreeName V σ) (N' : c.PartialDegreeName V σ') (g : NameMap₂ V σ σ') d d' z, DepthCondition k d → DepthCondition k d' → c.DisjointNames N.I N'.I → c.Lo N.K (g.ap N'.G) →
    (∀ᶠ j in c.UU, ∀ p p', d' p' < d p → g j p p' = 0) → z = h.hp false d N.G ⊞₂ h.hp false d' N'.G → c.K.S.ren (N.add (g.ap N'.G)) z = z
  shift : ∀ {σ} [Fintype σ] (N : c.PartialDegreeName V σ) o d R {Γ : ℕ → Type} (Y : ∀ j, NameSampleSpace → Γ j) (C : ℝ), DepthCondition k d → N.Fit R → c.Fr N.I Y →
    (∀ᶠ j in c.UU, JetTheory.H (Y j) ≤ C * c.lg j ∧ FunOf (R j) (Y j)) → h.pt Y ⊞₂ h.hp o d (N.G + R) = h.pt Y ⊞₂ h.hp o d N.G
  car : ∀ {σ} [Fintype σ] (N : c.PartialDegreeName V σ) o d R (C : ℕ), DepthCondition k d → N.Fit R → (∀ᶠ j in c.UU, (Set.range (R j)).encard ≤ C) → h.hp o d (N.G + R) = h.hp o d N.G
  con : ∀ {σ} [Fintype σ] (N : c.PartialDegreeName V σ) d R, DepthCondition k d → N.Fit R → (∀ᶠ j in c.UU, ∀ ω p, (R j ω p).totalDegree = 0) → h.hp true d (N.G + R) = h.hp true d N.G
  mean : ∀ {σ} [Fintype σ] (N : c.PartialDegreeName V σ) (ξ : c.BoxesWithCopies σ) d, DepthCondition k d → ξ.Off N.I → c.Lo N.K (ξ.x V 1 0) → (∀ᶠ j in c.UU, c.Q j ^ (2 * k + 2) ≤ ξ.m j) →
    ∀ K, HadamardCones.IsClosedConvex K → (∀ i, h.hp false d (N.G + ξ.x V 1 i) ∈ K) → h.hp true d N.G ∈ K
  perp : ∀ {σ} [Fintype σ] (N : c.PartialDegreeName V σ) o d (ι : ExponentialSizeIndexSets c.b) (a : BoxSides c.b V) x I (y : c.K.S.X (((one c.b).mul ι).mul a.ix)), DepthCondition k d → c.DisjointNames N.I I → IsG (dp o d) N.G a x →
    (∀ᶠ j in c.UU, ∀ u, a.e j u * c.τ j ^ 5 ≤ c.Q j) → c.g.m.ms.Mod a y → (∀ g, c.KeepsNames I g → c.K.S.ren g y = y) → ip y (c.K.S.op (swM _ _ a.ix ι) (c.K.S.cp 1 x)) = 0
  two : ∀ {σ σ'} [Fintype σ] [Fintype σ'] (N : c.PartialDegreeName V σ) (N' : c.PartialDegreeName V σ') d d', DepthCondition k d → DepthCondition k d' → c.DisjointNames N.I N'.I → ip (h.hp false d N.G) (h.hp false d' N'.G) = 0
  fre : h.AllB fun B => B.Fre
def Sho : Prop := ∀ (σ : Type) [Fintype σ] (N : c.PartialDegreeName V σ) (ξ : c.BoxesWithCopies σ) d n (z : h.X), ShortBoxesTimesUnit c d ξ.m n → ξ.Off N.I → (∀ i i', c.K.S.ren (ξ.sw i i') z = z) →
  card σ * d * h.s2 ≤ dist z (h.hp false (fun _ => d) (N.G + ξ.x V n 0)) ^ 2

variable {ν ν' : ExponentialSizeIndexSets c.b}
abbrev vl (ψ : PolynomialModuleFamily c.F.L V ν) (y : h.X) := c.g.m.ms.vl h.e ψ y
end HullContext
structure Cen (c : Rc A 𝕂 k ℛ 𝒞) (V P : Type) where
  N : ∀ j, 𝓞 (c.F.L j)
  a : ∀ j, V → MvPolynomial P (𝓞 (c.F.L j))
  C : ℕ
  ok : ∀ᶠ j in c.UU, N j ≠ 0 ∧ ∀ u, (a j u).totalDegree * c.Q₀ j ≤ C * c.Q j ∧ ∀ x ∈ insert (N j) (Set.range (a j u).coeff), ∀ s : c.F.L j →+* ℂ,
    ‖s x‖ ≤ Real.exp (C * c.Q j / c.Q₀ j)
def Cen.w (z : Cen c V P) (j : ℕ) (u : V) : MvPolynomial P (c.F.L j) := .C (z.N j : c.F.L j)⁻¹ * (z.a j u).map (algebraMap _ _)
def pull {ν : ExponentialSizeIndexSets c.b} (w : ∀ j, V → MvPolynomial P (c.F.L j)) (ψ : PolynomialModuleFamily c.F.L P ν) : PolynomialModuleFamily c.F.L V ν := fun j => (ψ j).comp (MvPolynomial.aeval (w j))
def Ord {S : Type} [CommRing S] (w : V → S) (o : Bool) (i : ℕ) (g : PolynomialsIn V) : Prop := ∀ α : V →₀ ℕ, α.degree < i → (o → α ≠ 0) → MvPolynomial.aeval w (hd α g) = 0
structure LowDistanceReduction (c : Rc A 𝕂 k ℛ 𝒞) : Type 2 where
  O : ℕ → Type
  R : ℕ → Type
  [rO : ∀ j, CommRing (O j)]
  [rR : ∀ j, CommRing (R j)]
  f : ∀ j, O j →+* c.F.L j
  ρ : ∀ j, O j →+* R j
  inj : ∀ j, Function.Injective (f j)
  S : UltrafilterModuleSystem c.b R fun _ => GG Name
  D : Dg c.g.m.ms S f ρ (fun _ => MonoidHom.id _) fun _ => MonoidHom.id _
  iso : ∀ ι, IsoOn (c.BoundedElements₂ (c.sc 1) ι) D.red
  fac : S.AsymptoticMatrixCondition (ι := one c.b) (κ := one c.b) fun j => ((c.sc 2 j).factorial : R j) • 1
attribute [instance] LowDistanceReduction.rO LowDistanceReduction.rR
namespace LowDistanceReduction
variable (w : LowDistanceReduction c) {ν ν' : ExponentialSizeIndexSets c.b}
def Tm (N : ∀ j, w.O j) : Prop := w.S.AsymptoticMatrixCondition (ι := one c.b) (κ := one c.b) fun j => w.ρ j (N j) ^ c.sc 2 j • 1
def Int (N : ∀ j, w.O j) (ψ : PolynomialModuleFamily c.F.L V ν) (θ : V → Mat w.R ν ν) : Prop := w.Tm N ∧ ∀ᶠ j in c.UU, ∀ u, ∃ t : Matrix (ν.ι j) (ν.ι j) (w.O j),
  t.map (w.f j) = w.f j (N j) • ψ j (.X u) ∧ t.map (w.ρ j) = θ u j
def bar (h : HullContext c V) (ψ : PolynomialModuleFamily c.F.L V ν) (y : h.X) : w.S.X ((one c.b).mul ν) := w.D.red (h.vl ψ y)
end LowDistanceReduction
namespace HullContext
variable (h : HullContext c V)
structure HullReadingLaws : Prop where
  id : h.Br c.K.S.ren id
  cn : ∀ 𝒯, IsClosedUnderAddSmul (h.Eqv 𝒯) ∧ IsClosed (h.Eqv 𝒯) ∧ ∀ z ∈ c.BoundedElements₂ (c.sc 1) (one c.b), (∀ s : ℕ → V → ℕ, c.K.S.ren (fun j => 𝒯 j (s j)) z = z) → c.K.S.cp 1 z ∈ h.Eqv 𝒯
  vl : ∀ ν (ψ : PolynomialModuleFamily c.F.L V ν), h.Br c.g.m.ms.ren (h.vl ψ)
  ev : ∀ ν (ψ : PolynomialModuleFamily c.F.L V ν) 𝒯 (t : Mat c.F.L (((one c.b).mul ν).mul h.e.ix) ((c.O h.e).mul ν)), (∀ j y x, t j y x = ψ j (∏ u, (.X u + (y.2 u : ℕ)) ^ (x.1.2 u : ℕ)) y.1.2 x.2) →
    IsQuasiIsomorphism₂ t ∧ ∀ y ∈ h.Eqv 𝒯, c.K.S.op t (c.K.S.cp 1 y) = c.K.S.cp (ν := h.e.ix) (fun j s => 𝒯 j (s ·)) (h.vl ψ y)
  bar : ∀ (w : LowDistanceReduction c) ν (ψ : PolynomialModuleFamily c.F.L V ν) N θ, w.Int N ψ θ → h.Br w.S.ren (w.bar h ψ)
  hom : ∀ (w : LowDistanceReduction c) ν ν' (ψ : PolynomialModuleFamily c.F.L V ν) (ψ' : PolynomialModuleFamily c.F.L V ν') N θ θ' (t : Mat w.R ν' ν) 𝒯, w.Int N ψ θ → w.Int N ψ' θ' → w.S.AsymptoticMatrixCondition t →
    (∀ᶠ j in c.UU, ∀ u, t j * θ u j = θ' u j * t j) → ∀ y ∈ h.Eqv 𝒯,
      w.S.op (ι := (one c.b).mul ν) (κ := (one c.b).mul ν') (fun j => (1 : Matrix Unit Unit (w.R j)) ⊗ₖ t j) (w.bar h ψ y) = w.bar h ψ' y
  tri : ∀ (w : LowDistanceReduction c) ν (ψ ψ' : PolynomialModuleFamily c.F.L V ν) N θ θ' (d : ∀ j, ν.ι j → ℕ) 𝒯, w.Int N ψ θ → w.Int N ψ' θ' → (∀ᶠ j in c.UU, ∀ u, Tri (d j) (d j) (θ u j) (θ' u j)) →
    ∀ y ∈ h.Eqv 𝒯, w.S.gr (ι := (one c.b).mul ν) (fun j a => d j a.2) 1 (w.bar h ψ y) = w.bar h ψ' y
  spare : ∀ (w : LowDistanceReduction c) ν (P σ : Type) [Fintype P] [Fintype σ] (ψ : PolynomialModuleFamily c.F.L P ν) a a' N N' θ θ' (M : c.PartialDegreeName V σ) o d R, w.Int N (pull a ψ) θ → w.Int N' (pull a' ψ) θ' → DepthCondition k d → M.Fit R →
    (∀ u, (∀ᶠ j in c.UU, a j u = a' j u) ∨ ∀ᶠ j in c.UU, ∀ ω p, (R j ω p).degreeOf u = 0) →
    w.bar h (pull a ψ) (h.hp o d (M.G + R)) = w.bar h (pull a ψ) (h.hp o d M.G) → w.bar h (pull a' ψ) (h.hp o d (M.G + R)) = w.bar h (pull a' ψ) (h.hp o d M.G)
def OLaw : Prop := ∀ (P σ σ' : Type) [Fintype P] [Fintype σ] [Fintype σ'] (z : Cen c V P) ν (ψ : PolynomialModuleFamily c.F.L P ν) (N : c.PartialDegreeName V σ) (N' : c.PartialDegreeName V σ') (g : NameMap₂ V σ σ') R o d d' y,
  DepthCondition k d → DepthCondition k d' → c.DisjointNames N.I N'.I → N.Fit (g.ap N'.G + R) → (∀ᶠ j in c.UU, ∀ p, (∀ p', Ord (z.w j) false (d p - d' p') (g j p p')) ∧ ∀ ω, Ord (z.w j) o (d p) (R j ω p)) →
  y = h.vl (pull z.w ψ) (h.hp o d N.G) ⊞₂ h.vl (pull z.w ψ) (h.hp false d' N'.G) → c.g.m.ms.ren (N.add (g.ap N'.G + R)) y = y
end HullContext
def Szd {S : Type} [CommRing S] (θ : S) (s : ℕ) (x : MvPolynomial P S) : Prop := ∃ F : PolynomialsIn (Option P), Low s F ∧ x = MvPolynomial.aeval (·.elim (.C θ) .X) F
def HullContext.Star (h : HullContext c V) : Prop := ∀ (w : LowDistanceReduction c) (P T σ σ' : Type) [Fintype P] [Fintype T] [Fintype σ] [Fintype σ'] ν (ψ : PolynomialModuleFamily c.F.L P ν) (B : ℕ) (f : Polynomial ℤ) (θ N : ∀ j, w.O j)
  (a : ∀ j, V → MvPolynomial P (c.F.L j)) (ε : ∀ j, T → MvPolynomial P (c.F.L j)) (W : Fin ((card P + 2) * (B + 1) + 3) ↪ V) t t' (M : c.PartialDegreeName V σ) (g : NameMap₂ V σ σ') (R : Nam V σ') d,
  f.Monic → w.Tm (fun j => f.derivative.aeval (θ j)) → w.Int 1 ψ t → w.Int N (pull a ψ) t' → w.Int 1 (pull ε ψ) 0 → d ≤ 2 * k → c.IsLowMap M.K g → M.Fit R →
  (∀ᶠ j in c.UU, f.aeval (θ j) = 0 ∧ c.κ j ^ B * c.Q₀ j ≤ c.Q j ∧ c.κ j ^ 5 ≤ M.K j ∧ (∀ i p', (∀ p, (g j p p').degreeOf (W i) = 0) ∧ ∀ ω, (R j ω p').degreeOf (W i) = 0) ∧
    let Z := Szd (P := P) (w.f j (θ j)) (c.κ j ^ B); Z (.C (w.f j (N j))) ∧ (∀ i, Z (ε j i)) ∧ (∀ u ∉ Set.range W, Z (w.f j (N j) • a j u)) ∧
      ∀ p p' (α : V →₀ ℕ), α.degree < d → ∃ x : T → _, (∀ i, Z (x i)) ∧ w.f j (N j) • MvPolynomial.aeval (a j) (hd α (g j p p')) = ∑ i, ε j i ^ (2 * d) * x i) →
  w.bar h (pull a ψ) (h.hp false (fun _ => d) (M.G + g.ap R)) = w.bar h (pull a ψ) (h.hp false (fun _ => d) M.G)
def BlocksOfFixedPointsAndMeans : Prop := ForAllModuleSystems fun {b _ G _ _} S => ∀ (ι ν : ExponentialSizeIndexSets b) (x : S.X (ι.mul ν)) y, S.IsDirectSumOfPieces x y →
  (∀ Γ : ∀ j, Subgroup (G j), (∀ g : ∀ j, Γ j, S.ren (fun j => g j) x = x) → ∀ᶠ q in most ν, ∀ g : ∀ j, Γ j, S.ren (fun j => g j) (y q) = y q) ∧
  ∀ (g : ℕ → ∀ j, G j) a a', S.IsDirectSumOfPieces ((IsometryFamily.of (fun i => S.ren (g i)) a).av x) fun q => (IsometryFamily.of (fun i => S.ren (g i)) a').av (y q)
def AllH (p : ∀ {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {c : Rc A 𝕂 k ℛ 𝒞} {V : Type} [Fintype V],
    HullContext c V → Prop) : Prop := AllR fun c => ∀ (V : Type) [Fintype V] (h : HullContext c V), p h
abbrev HullContext.Nms (_ : HullContext c V) := c.Nms V
abbrev HullContext.CvG (_ : HullContext c V) := c.CvG V
def VariableNamesStatement : Prop := AllH fun h => h.Nms
def HullStatement : Prop := AllH fun h => h.Nms → h.CvG ∧ h.Hul
def HullPointPropertyXi : Prop := AllH fun h => h.Nms → h.Hul → h.HullReadingLaws
def HullProductStatement : Prop := AllH fun h => h.Nms → h.CvG → h.Hul → h.HullReadingLaws → h.Prd
def HullShortStatement : Prop := AllH fun h => h.Nms → h.CvG → h.Hul → h.Sho
def HullPointSecondProperty : Prop := AllH fun h => h.Nms → h.CvG → h.Hul → h.HullReadingLaws → h.OLaw
def StarredAtomStatement : Prop := AllH fun h => h.Nms → h.Hul → h.HullReadingLaws → h.OLaw → h.Star
def HullConclusion : Prop := AllH fun h => h.Nms → h.Hul → h.HullReadingLaws → h.Prd → h.AllB fun B => B.End
def HullPointThirdProperty : Prop := AllH fun h => h.Nms → h.Hul → h.HullReadingLaws → h.Prd → h.Sho → h.AllB fun B => B.End → B.Var

end TranscendenceDegreeOne.E
