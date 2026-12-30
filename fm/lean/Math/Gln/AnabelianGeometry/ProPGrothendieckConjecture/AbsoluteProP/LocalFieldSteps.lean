import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement02

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Multiplicative
class abbrev Pf (E : Type) [Group E] [TopologicalSpace E] := IsTopologicalGroup E, CompactSpace E, T2Space E, TotallyDisconnectedSpace E
section
variable {E A : Type} [Group E] [TopologicalSpace E] [CommGroup A]
def CharacterKernelMod (n : ℕ) (H : Subgroup E) : Subgroup E := (⨅ f : {f : H →* Multiplicative (ZMod n) // IsLocallyConstant f}, f.1.ker).map H.subtype
def ProPResidual₃ (p : ℕ) (H : Subgroup E) : Subgroup E := (sInf {U : Subgroup H | U.Normal ∧ IsOpen (U : Set H) ∧ ∃ e, U.index = p ^ e}).map H.subtype
def HasClosedComplement (N H : Subgroup E) : Prop := ∃ S : Subgroup E, IsClosed (S : Set E) ∧ S ⊓ N = ⊥ ∧ S ⊔ N = H
def IsFiniteAbelianNormalPGroup (p : ℕ) (N : Subgroup E) : Prop := Finite N ∧ IsPGroup p N ∧ N.Normal ∧ ∀ a ∈ N, ∀ b ∈ N, a * b = b * a
variable [MulDistribMulAction E A] (I J : Subgroup E)
def IsCocycleOn (w : E → A) : Prop := (IsLocallyConstant fun x : I => w x) ∧ ∀ x ∈ I, ∀ y ∈ I, w (x * y) = w x * x • w y
def IsEquivariantCharacterOn (f : E → A) : Prop := (IsLocallyConstant fun x : I => f x) ∧ ∀ x ∈ I, (∀ y ∈ I, f (x * y) = f x * f y) ∧ ∀ g, f (g * x * g⁻¹) = g • f x
def tw (g : E) (w : E → A) : E → A := fun x => g • w (g⁻¹ * x * g)
def Bd (φ : E) (w : E → A) : Prop := ∃ (v : E → A) (a : A), IsCocycleOn I v ∧ ∀ x ∈ I, w x = tw φ v x / v x * (x • a / a)
def co (u : E → A) (g : E) : A := ∏ᶠ (c : I ⧸ J.subgroupOf I) (d : I ⧸ J.subgroupOf I) (_ : (c.out : E)⁻¹ * g * d.out ∈ J), (c.out : E) • u ((c.out : E)⁻¹ * g * d.out)
end
section
variable (p : ℕ) [Fact p.Prime]
abbrev Qb : Type := PadicAlgCl p
abbrev G0 : Type := Qb p ≃ₐ[ℚ_[p]] Qb p
def PadicInertiaSubgroup₂ : Subgroup (G0 p) := fixingSubgroup _ {z : Qb p | ∃ n, ¬ p ∣ n ∧ z ^ n = 1}
def WildInertia₂ : Subgroup (G0 p) := fixingSubgroup _ {z : Qb p | ∃ n, ¬ p ∣ n ∧ z ^ n = p}
def RootsOfUnityFixer (n : ℕ) : Subgroup (G0 p) := fixingSubgroup _ {z : Qb p | z ^ n = 1}
def CyclotomicCharacterKernel : Subgroup (G0 p) := ⨅ n, RootsOfUnityFixer p (p ^ n)
variable {p} (G D : Subgroup (G0 p))
def IsFixedBySubgroup₅ (z : Qb p) : Prop := ∀ g ∈ G, g z = z
def IsUniformizerOfFixedField (π : Qb p) : Prop := IsFixedBySubgroup₅ G π ∧ π ≠ 0 ∧ ‖π‖ < 1 ∧ ∀ z ≠ 0, IsFixedBySubgroup₅ G z → ∃ n : ℤ, ‖z‖ = ‖π‖ ^ n
def IsFrobeniusGenerator (φ : G0 p) : Prop := φ ∈ G ∧ (∃ f > 0, ∀ z, ‖z‖ ≤ 1 → ‖φ z - z ^ p ^ f‖ < 1) ∧ G = (G ⊓ PadicInertiaSubgroup₂ p ⊔ zpowers φ).topologicalClosure
def nm (z : Qb p) : Qb p := ∏ᶠ c : D ⧸ G.subgroupOf D, c.out.1 z
variable {E : Type} [Group E] [TopologicalSpace E] (q : E →* G0 p)
def IsCrossedMap₂ (b : E → (Qb p)ˣ) : Prop := IsLocallyConstant b ∧ ∀ x y, b (x * y) = b x * q x • b y
def Gd : Prop := ∀ f : q.ker →* (Qb p)ˣ, IsLocallyConstant f → (∀ e (t u : q.ker), u.1 = e * t * e⁻¹ → f u = q e • f t) → ∃ b, IsCrossedMap₂ q b ∧ ∀ t : q.ker, b t = f t
variable (H : Subgroup (G0 p × G0 p))
def IsCongruentPairSubgroup : Prop := IsClosed (H : Set (G0 p × G0 p)) ∧ H.map (.snd _ _) = G ∧ ∀ x ∈ H, x.1 * x.2⁻¹ ∈ CharacterKernelMod p (G ⊓ WildInertia₂ p) ⊓ CyclotomicCharacterKernel p
def IsExtendableCongruentPairSubgroup : Prop := IsCongruentPairSubgroup G H ∧ Gd ((MonoidHom.snd _ _).comp H.subtype)
def ch (g : G0 p) : ℤ_[p] := (cyclotomicCharacter (Qb p) p g.toRingEquiv : ℤ_[p]ˣ)
variable {G} {l : ℕ} [NeZero l] (θ : G →* Multiplicative (ZMod l)) (κ : G → ZMod l → ℤ_[p])
def IsNontrivialSumZeroCocycle : Prop := Continuous κ ∧ (∀ g, ∑ c, κ g c = 0) ∧ (∀ g h c, κ (g * h) c = κ g c + ch g.1 * κ h (c - (θ g).toAdd)) ∧ ∀ v : ZMod l → ℤ_[p], ∃ g c, κ g c ≠ ch g.1 * v (c - (θ g).toAdd) - v c
variable {S : Type} [Fintype S] (Γ : Subgroup E) (κ : S → ℕ → E → (Qb p)ˣ)
def ProjectiveWithCharacterBasis (p : ℕ) : Prop := ∀ (N : Type) [Group N] [TopologicalSpace N] [Pf N] (r : N →* E), ProPResidual₃ p (⊤ : Subgroup N) = ⊥ → Continuous r → r.range = Γ → ∃ σ : Γ →* N, Continuous σ ∧ ∀ u, r (σ u) = u
def Ba : Prop := ∀ n, (∀ a, (IsLocallyConstant fun u : Γ => κ a n u) ∧ ∀ u ∈ Γ, κ a 0 u = 1 ∧ κ a (n + 1) u ^ p = κ a n u ∧ ∀ v ∈ Γ, κ a n (u * v) = κ a n u * κ a n v) ∧
  ∀ f : Γ →* (Qb p)ˣ, IsLocallyConstant f → (∀ u, f u ^ p ^ n = 1) → ∃! i : S → ZMod (p ^ n), ∀ u, f u = ∏ a, κ a n u ^ (i a).val
end
def A0 (T : ∀ (p : ℕ) [Fact p.Prime], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime], T p
def ForAllOpenLocalGaloisSubgroups (T : ∀ (p : ℕ) [Fact p.Prime], Subgroup (G0 p) → Prop) : Prop := A0 fun p _ => ∀ G : Subgroup (G0 p), IsOpen (G : Set (G0 p)) → T p G
def ForAllProfiniteGroups (T : ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Group E] [TopologicalSpace E] [Pf E], Prop) : Prop := A0 fun p _ => ∀ (E : Type) [Group E] [TopologicalSpace E] [Pf E], T p E
def ForAllFiniteModules (T : ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (G0 p)) (A : Type) [CommGroup A] [MulDistribMulAction G A], ℕ → Subgroup G → Subgroup G → Prop) : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G =>
  ∀ (A : Type) [CommGroup A] [MulDistribMulAction G A] [Finite A] (n : ℕ) (U : Subgroup G), (∀ a : A, a ^ p ^ n = 1) → U.Normal → IsOpen (U : Set G) → (∀ g ∈ U, g.1 ∈ RootsOfUnityFixer p (p ^ n) ∧ ∀ a : A, g • a = a) →
    T p G A (p ^ n) ((PadicInertiaSubgroup₂ p).subgroupOf G) U
def L1 : Prop := A0 fun p _ => (∀ g, g ∈ PadicInertiaSubgroup₂ p ↔ ∀ z, ‖z‖ ≤ 1 → ‖g z - z‖ < 1) ∧ (∀ z : Qb p, ‖z‖ = 1 → ∃! ζ, (∃ n, ¬ p ∣ n ∧ ζ ^ n = 1) ∧ ‖z - ζ‖ < 1) ∧
  (∀ g, g ∈ WildInertia₂ p ↔ ∀ z ≠ 0, ‖g z - z‖ < ‖z‖) ∧ WildInertia₂ p ≤ PadicInertiaSubgroup₂ p ⊓ RootsOfUnityFixer p p ∧ ∀ H ∈ ({PadicInertiaSubgroup₂ p, WildInertia₂ p, CyclotomicCharacterKernel p} : Set _) ∪ Set.range (RootsOfUnityFixer p), H.Normal ∧ IsClosed (H : Set (G0 p))
def L2 : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∃ π, IsFixedBySubgroup₅ G π ∧ IsUniformizerOfFixedField (G ⊓ PadicInertiaSubgroup₂ p) π
def InertiaUniformizerNormPower : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∀ G' ≤ G, IsOpen (G' : Set (G0 p)) → ∀ π π', IsUniformizerOfFixedField (G ⊓ PadicInertiaSubgroup₂ p) π → IsUniformizerOfFixedField (G' ⊓ PadicInertiaSubgroup₂ p) π' → ‖π‖ = ‖π'‖ ^ (G' ⊓ PadicInertiaSubgroup₂ p).relIndex (G ⊓ PadicInertiaSubgroup₂ p)
def L3 : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∃ φ : G, IsFrobeniusGenerator G φ ∧ ∀ n ≠ 0, ∃ θ : G →* Multiplicative (ZMod n), IsLocallyConstant θ ∧ θ φ = ofAdd 1 ∧ (PadicInertiaSubgroup₂ p).subgroupOf G ≤ θ.ker
def L4 : Prop := A0 fun p _ => ProPResidual₃ p (WildInertia₂ p) = ⊥
def TM : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∀ H ≤ ProPResidual₃ p G, IsClosed (H : Set (G0 p)) → ∀ (A : Type) [Group A] (θ : H →* A), IsLocallyConstant θ → (∀ h, ∃ n, θ h ^ p ^ n = 1) → (WildInertia₂ p).subgroupOf H ≤ θ.ker → θ = 1
def L5 : Prop := A0 fun p _ => ∀ (n m : ℕ) (z : Qb p), ¬ p ∣ m → ‖z - 1‖ ≤ ‖(p : Qb p)‖ ^ (n + 2) → ∃ y, y ^ (m * p ^ n) = z ∧ ‖y - 1‖ ≤ ‖(p : Qb p)‖ ^ 2 ∧ ∀ g : G0 p, g z = z → g y = y
def CrossedMapsAreCoboundaries : Prop := A0 fun p _ => ∀ H : Subgroup (G0 p), IsClosed (H : Set (G0 p)) → ∀ b, IsCrossedMap₂ H.subtype b → ∃ α : (Qb p)ˣ, ∀ g : H, b g = g.1 • α / α
def CharacterKernelOpen : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => IsOpen (CharacterKernelMod p G : Set (G0 p))
def N1 : Prop := A0 fun p _ => ∀ (σ : G0 p) (x : Qb p), (σ ^ p) x = x → ‖x‖ ≤ 1 → ∃ y ∈ Subring.closure (Set.range fun i : ℕ => (σ ^ i) x), ‖y‖ ≤ ‖x‖ ^ 2 ∧
  ∏ i ∈ Finset.range p, (σ ^ i) (1 + x) = 1 + ∑ i ∈ Finset.range p, (σ ^ i) (x + y) + ∏ i ∈ Finset.range p, (σ ^ i) x
def ForAllOpenPairsWithInertiaElement (T : ∀ (p : ℕ) [Fact p.Prime], Subgroup (G0 p) → Subgroup (G0 p) → (Qb p → Qb p) → Prop) : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∀ G' ≤ G, IsOpen (G' : Set (G0 p)) → ∀ σ ∈ G ⊓ PadicInertiaSubgroup₂ p, σ ∉ G' →
  ((G' ⊓ PadicInertiaSubgroup₂ p).subgroupOf (G ⊓ PadicInertiaSubgroup₂ p)).Normal → (G' ⊓ PadicInertiaSubgroup₂ p).relIndex (G ⊓ PadicInertiaSubgroup₂ p) = p → T p (G ⊓ PadicInertiaSubgroup₂ p) (G' ⊓ PadicInertiaSubgroup₂ p) fun x => ∏ i ∈ Finset.range p, (σ ^ i) x
def N2 : Prop := ForAllOpenPairsWithInertiaElement fun _ _ J J' N => ∀ a ≠ 0, IsFixedBySubgroup₅ J a → ‖a‖ < 1 → ∃ x, IsFixedBySubgroup₅ J' x ∧ ‖N x - (1 + a)‖ < ‖a‖
def NormSurjective : Prop := ForAllOpenPairsWithInertiaElement fun _ _ J J' N => ∀ a, IsFixedBySubgroup₅ J a → ∃ x, IsFixedBySubgroup₅ J' x ∧ N x = a
def UnitFrobeniusDecomposition : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∀ φ u n, IsFrobeniusGenerator G φ → IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) u → ‖u‖ = 1 → ∃ v y, IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) v ∧ IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) y ∧ v ≠ 0 ∧ u = φ v / v * y ^ p ^ n
def InertiaProjective : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => G ≤ RootsOfUnityFixer p p → AbsoluteGrothendieck.PuncturedLineInertia.Proj p ↥(G ⊓ PadicInertiaSubgroup₂ p)
def ComplementAveraging : Prop := ForAllProfiniteGroups fun p _ E _ _ _ => ∀ N H : Subgroup E, IsFiniteAbelianNormalPGroup p N → IsOpen (H : Set E) → ¬ p ∣ H.index → HasClosedComplement N H → HasClosedComplement N ⊤
def ComplementOverOpenSubgroup : Prop := ForAllProfiniteGroups fun p _ E _ _ _ => ∀ (q : E →* G0 p) (G : Subgroup (G0 p)), Continuous q → IsFiniteAbelianNormalPGroup p q.ker → IsOpen (G : Set (G0 p)) → q.range = G ⊓ PadicInertiaSubgroup₂ p → HasClosedComplement q.ker ⊤
def C1 : Prop := ∀ (E A : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CommGroup A] [MulDistribMulAction E A] (I J : Subgroup E) [I.Normal] [J.Normal], J ≤ I → J.relIndex I ≠ 0 → IsOpen (J.subgroupOf I : Set I) →
  (∀ u : E → A, IsCocycleOn J u → IsCocycleOn I (co I J u) ∧ ∀ g, ∃ a : A, ∀ x ∈ I, co I J (tw g u) x = tw g (co I J u) x * (x • a / a)) ∧ (∀ u v : E → A, co I J (u * v) = co I J u * co I J v ∧ (Set.EqOn u v J → co I J u = co I J v)) ∧
  (∀ a b : A, b = ∏ᶠ c : I ⧸ J.subgroupOf I, c.out.1 • a → ∀ x ∈ I, co I J (fun y => y • a / a) x = x • b / b) ∧
  ∀ (B : Type) [CommGroup B] [MulDistribMulAction E B] (f : A →* B) (u : E → A), (∀ (g : E) a, f (g • a) = g • f a) → co I J (f ∘ u) = f ∘ co I J u
def C2 : Prop := ForAllFiniteModules fun _ _ G A _ _ _ I U => ∀ w : G → A, IsCocycleOn I w → ∃ (u : G → A) (a : A), IsCocycleOn (I ⊓ U) u ∧ ∀ x ∈ I, w x = co I (I ⊓ U) u x * (x • a / a)
def C3 : Prop := ForAllFiniteModules fun p _ G A _ _ q I U => ∀ (φ : G) (α : (Qb p)ˣ) (κ : G → rootsOfUnity q (Qb p)), IsFrobeniusGenerator (U.map G.subtype) φ → IsUniformizerOfFixedField ((I ⊓ U).map G.subtype) (α ^ q) → (∀ x ∈ I ⊓ U, (κ x).1 = x • α / α) →
  (∀ u : G → A, IsCocycleOn (I ⊓ U) u → ∃ m : _ →* A, Bd (I ⊓ U) φ (u / m ∘ κ)) ∧ ∀ (g : G) (m m' : rootsOfUnity q (Qb p) →* A), (∀ ζ ζ', ζ'.1 = g • ζ.1 → m' ζ' = g • m ζ) → Bd (I ⊓ U) φ (tw g (m ∘ κ) / m' ∘ κ)
def C4 : Prop := ForAllFiniteModules fun _ _ G A _ _ _ I _ => ∀ φ : G, IsFrobeniusGenerator G φ → (∀ (w : G → A) g, IsCocycleOn I w → Bd I φ (tw g w / w)) ∧ ∀ v w : G → A, Bd I φ v → Bd I φ w → Bd I φ (v / w)
def C5 : Prop := ForAllFiniteModules fun p _ G A _ _ q _ _ => ∀ m : rootsOfUnity q (Qb p) →* A, (∀ f : A →* (Qb p)ˣ, (∀ (g : G) a, f (g • a) = g • f a) → f.comp m = 1) →
  m ∈ closure {d | ∃ (g : G) (m m' : rootsOfUnity q (Qb p) →* A), (∀ ζ ζ', ζ'.1 = g • ζ.1 → m' ζ' = g • m ζ) ∧ d = m' / m}
def D1 : Prop := ForAllFiniteModules fun p _ G A _ _ _ I _ => ∀ (φ : G) (w : G → A), IsFrobeniusGenerator G φ → IsCocycleOn I w →
  (∀ f : A →* (Qb p)ˣ, (∀ (g : G) a, f (g • a) = g • f a) → ∃ α : (Qb p)ˣ, ‖α.1‖ = 1 ∧ ∀ x ∈ I, f (w x) = x • α / α) → Bd I φ w
def ComplementNormalizerExtension : Prop := ForAllProfiniteGroups fun p _ E _ _ _ => ∀ (N S : Subgroup E) (e : E), IsFiniteAbelianNormalPGroup p N → IsClosed (S : Set E) → S ⊓ N = ⊥ → e ∈ normalizer (S : Set E) →
  (∀ a, ∃ θ : E →* Multiplicative (ZMod (p ^ a)), IsLocallyConstant θ ∧ θ e = ofAdd 1 ∧ S ⊔ N ≤ θ.ker) → (S ⊔ zpowers e).topologicalClosure ⊓ N = ⊥
def LocalDualityComplement : Prop := ForAllProfiniteGroups fun p _ E _ _ _ => ∀ (q : E →* G0 p) (e : E) J, Continuous q → IsFiniteAbelianNormalPGroup p q.ker → IsOpen (q.range : Set (G0 p)) → IsFrobeniusGenerator q.range (q e) → J = (PadicInertiaSubgroup₂ p).comap q →
  (∀ f : q.ker →* (Qb p)ˣ, (∀ e (t u : q.ker), u.1 = e * t * e⁻¹ → f u = q e • f t) → ∃ (b : E → (Qb p)ˣ) (γ : (Qb p)ˣ), IsCrossedMap₂ (q.comp J.subtype) (b ∘ (↑)) ∧ (∀ t : q.ker, b t = f t) ∧ ‖γ.1‖ = 1 ∧
    ∀ x ∈ J, q e • b (e⁻¹ * x * e) / b x = q x • γ / γ) → HasClosedComplement q.ker ⊤
def CocycleGroupExtension : Prop := ForAllFiniteModules fun p _ G A _ _ _ _ _ => ∀ c : G → G → A, IsLocallyConstant c.uncurry → (∀ x y z, c x y * c (x * y) z = x • c y z * c x (y * z)) → ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E)
  (q : E →* G0 p) (i : A →* E) (r : G → E), Continuous q ∧ Continuous r ∧ Function.Injective i ∧ q.ker = i.range ∧ q.range = G ∧ ∀ x, q (r x) = x ∧ (∀ a, r x * i a = i (x • a) * r x) ∧ ∀ y, r x * r y = i (c x y) * r (x * y)
def ComplementOfCharacterExtension : Prop := ForAllProfiniteGroups fun p _ E _ _ _ => ∀ q : E →* G0 p, Continuous q → IsFiniteAbelianNormalPGroup p q.ker → IsOpen (q.range : Set (G0 p)) → Gd q → HasClosedComplement q.ker ⊤
def BU : Prop := ForAllProfiniteGroups fun p _ E _ _ _ => ∀ P : Subgroup E, IsClosed (P : Set E) → (∀ n, IsClosed (CharacterKernelMod n P : Set E) ∧ normalizer (P : Set E) ≤ normalizer (CharacterKernelMod n P)) ∧ IsClosed (ProPResidual₃ p P : Set E) ∧
  normalizer (P : Set E) ≤ normalizer (ProPResidual₃ p P) ∧ ProPResidual₃ p (ProPResidual₃ p P) = ProPResidual₃ p P ∧ (∀ S ≤ P, ProPResidual₃ p S ≤ ProPResidual₃ p P ∧ CharacterKernelMod p S ≤ CharacterKernelMod p P) ∧ (ProPResidual₃ p P = ⊥ → ∀ S ≤ P, IsClosed (S : Set E) → S ⊔ CharacterKernelMod p P = P → S = P) ∧
  ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [Pf E'] (r : E →* E'), Continuous r → (ProPResidual₃ p P).map r = ProPResidual₃ p (P.map r) ∧ (CharacterKernelMod p P).map r = CharacterKernelMod p (P.map r)
def F1 : Prop := ForAllOpenLocalGaloisSubgroups fun _ _ G => ∀ H, IsCongruentPairSubgroup G H → H.map (.fst _ _) = G
def F2 : Prop := ForAllOpenLocalGaloisSubgroups fun _ _ G => ∀ c : Set _, c.Nonempty → IsChain (· ≤ ·) c → (∀ H ∈ c, IsExtendableCongruentPairSubgroup G H) → IsExtendableCongruentPairSubgroup G (sInf c)
def F3 : Prop := A0 fun p _ => ∀ (P T : Subgroup (G0 p)) (f : T →* (Qb p)ˣ) t u (v : T), P ≤ RootsOfUnityFixer p p → IsLocallyConstant f → (∀ a, ∃ n, f a ^ p ^ n = 1) → (∀ g ∈ P, ∀ a : T, ∃ b : T, b.1 = g * a * g⁻¹ ∧ f b = g • f a) →
  t ∈ P ⊓ CyclotomicCharacterKernel p → t ^ p ∈ T → (∀ g ∈ P, g * t * g⁻¹ * t⁻¹ ∈ T) → u ∈ CharacterKernelMod p P ⊓ CyclotomicCharacterKernel p → v.1 = u * t * u⁻¹ * t⁻¹ → f v = 1
def F0 : Prop := ForAllProfiniteGroups fun p _ E _ _ _ => ∀ (q : E →* G0 p) (T : Subgroup E), Continuous q → IsOpen (q.range : Set (G0 p)) → T.Normal → T.relIndex q.ker ≠ 0 → (∀ a ∈ q.ker, a ^ p ∈ T ∧ ∀ b ∈ q.ker, a * b * a⁻¹ * b⁻¹ ∈ T) →
  {S : Subgroup E | IsClosed (S : Set E) ∧ S ⊓ q.ker = T ∧ S ⊔ q.ker = ⊤}.Finite
def F4 : Prop := ForAllOpenLocalGaloisSubgroups fun _ _ G => ∀ H t, IsExtendableCongruentPairSubgroup G H → (t, 1) ∈ H → t ≠ 1 → ∃ H' < H, IsExtendableCongruentPairSubgroup G H'
def F5 : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∀ β : G →* G, Continuous β → Function.Surjective β → (∀ g, (β g * g⁻¹).1 ∈ WildInertia₂ p) → Function.Injective β
def LF : Prop := ForAllOpenLocalGaloisSubgroups fun _ _ G => ∀ H, IsExtendableCongruentPairSubgroup G H → ∃ β : G ≃ₜ* G, ∀ g, ((β g).1, g.1) ∈ H
def NormOneSymbolStatement : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∀ D (h : G ≤ D) n (θ : D →* Multiplicative (ZMod (p ^ n))) (α : (Qb p)ˣ), IsLocallyConstant θ → IsFixedBySubgroup₅ G (α ^ p ^ n) → nm G D (α ^ p ^ n) = 1 →
  ∃ b : G → (Qb p)ˣ, IsLocallyConstant b ∧ ∀ x y, b (x * y) = b x * x • b y * (x • (y • α / α)) ^ (θ (inclusion h x)).toAdd.val
def O1 : Prop := ∀ (p : ℕ) (N A : Type) [Group N] [CommGroup A] (R T : Subgroup N) (f : T →* A), T ≤ R → (∀ n (t : T), ∃ u : T, u.1 = n * t * n⁻¹ ∧ f u = f t) → (∀ r ∈ R, r ^ p ∈ T ∧ ∀ s ∈ R, r * s * r⁻¹ * s⁻¹ ∈ T) →
  ∃ τ : R →* A, ∀ (r : R) (t : T), t.1 = r.1 ^ p → τ r = f t ^ p
def ForAllGeneratedOvergroups (T : ∀ (p : ℕ) [Fact p.Prime] (G _ : Subgroup (G0 p)), Subgroup G → Prop) : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∀ D ≥ G, G ⊔ ProPResidual₃ p (D ⊓ RootsOfUnityFixer p p) = D → T p G D ((WildInertia₂ p ⊓ ProPResidual₃ p (D ⊓ RootsOfUnityFixer p p)).subgroupOf G)
def O2 : Prop := ForAllGeneratedOvergroups fun p _ G D N => N.Normal ∧ N ≤ (CyclotomicCharacterKernel p).subgroupOf G ∧ (∃ m, ∀ z n, IsFixedBySubgroup₅ D z → z ^ p ^ n = 1 → z ^ p ^ m = 1) ∧
  (∀ n (θ : G →* Multiplicative (ZMod (p ^ n))), IsLocallyConstant θ → N ≤ θ.ker → ∃ θ' : D →* _, IsLocallyConstant θ' ∧ ∀ (g : G) (d : D), g.1 = d → θ' d = θ g) ∧
  ∀ α : Qb p, IsFixedBySubgroup₅ G (α ^ p) → IsFixedBySubgroup₅ (N.map G.subtype) α → ∃ y r, IsFixedBySubgroup₅ G y ∧ IsFixedBySubgroup₅ D r ∧ α ^ p = y ^ p * r
def ForAllOvergroupExtensionData (T : ∀ (p : ℕ) [Fact p.Prime] (G _ : Subgroup (G0 p)) (E S : Type) [Group E] [TopologicalSpace E] [Fintype S], Subgroup G → Subgroup E → (G →* E) → (S → ℕ → E → (Qb p)ˣ) → Prop) : Prop := ForAllGeneratedOvergroups fun p _ G D N =>
  ∀ (E S : Type) [Group E] [TopologicalSpace E] [Pf E] [Fintype S] Γ (π : G →* E) κ, Continuous π → N.map π = Γ → Ba Γ κ → (∀ a n g, ∀ u ∈ Γ, κ a n (π g * u * (π g)⁻¹) = g • κ a n u) → T p G D E S N Γ π κ
def O3 : Prop := ForAllOvergroupExtensionData fun p _ G _ _ S _ _ _ N Γ π κ => ∀ (σ : Γ →* G) (T : Subgroup G) (f : G → (Qb p)ˣ), Continuous σ → (∀ u, σ u ∈ N ∧ π (σ u) = u) → T = N ⊓ π.ker ⊓ (CharacterKernelMod p (G ⊓ WildInertia₂ p)).subgroupOf G → IsEquivariantCharacterOn T f →
  ∃ (n : ℕ) (θ : S → G →* Multiplicative (ZMod (p ^ n))), (∀ a, IsLocallyConstant (θ a) ∧ N ≤ (θ a).ker) ∧ ∀ g (u v : Γ), u.1 ∈ CharacterKernelMod (p ^ 2) (CharacterKernelMod p Γ) →
    v.1 = π g * u * (π g)⁻¹ → f (g * σ u * g⁻¹ * (σ v)⁻¹) = ∏ a, (g • κ a (n + 2) u) ^ (θ a g).toAdd.val
def LiftingObstruction : Prop := ForAllOvergroupExtensionData fun p _ G D E _ _ _ _ N Γ π κ => ProjectiveWithCharacterBasis Γ p → ∃ m, ∀ π' : G →* E, Continuous π' → (∀ g, π' g * (π g)⁻¹ ∈ CharacterKernelMod (p ^ 2) (CharacterKernelMod p Γ) ∧ ∀ a, κ a m (π' g * (π g)⁻¹) = 1) →
  (∀ a n, ∃ α : (Qb p)ˣ, nm G D (α ^ p ^ n) = 1 ∧ ∀ g, κ a n (π' g * (π g)⁻¹) = g • α / α) → ∃ β : G ≃ₜ* G, ∀ g, π (β g) = π' g ∧ β g * g⁻¹ ∈ N
def S0 : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∀ (l : ℕ) [NeZero l] (θ : G →* Multiplicative (ZMod l)) y, IsLocallyConstant θ → Function.Surjective θ → IsFixedBySubgroup₅ (θ.ker.map G.subtype) y → nm (θ.ker.map G.subtype) G y = 1 → y ≠ 1 →
  ‖y - 1‖ ≤ ‖(p : Qb p)‖ ^ 2 → ∃ κ, IsNontrivialSumZeroCocycle θ κ ∧ ∀ g ∈ θ.ker, (∀ (h : G) α n, α ^ p ^ n = h.1 y → g.1 α = α) → κ g = 0
def S1 : Prop := ForAllOpenLocalGaloisSubgroups fun _ _ G => ∀ (l : ℕ) [NeZero l] (θ : G →* Multiplicative (ZMod l)), l ≠ 1 → IsLocallyConstant θ → Function.Surjective θ → ∃ κ, IsNontrivialSumZeroCocycle θ κ
def ForAllOpenSubgroupsFixingRoots (T : ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (G0 p)) (l : ℕ) [NeZero l], (G →* Multiplicative (ZMod l)) → (G → ZMod l → ℤ_[p]) → Subgroup G → Prop) : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G =>
  ∀ U ≤ G ⊓ RootsOfUnityFixer p p, IsOpen (U : Set (G0 p)) → G ≤ normalizer U → ∀ (l : ℕ) [NeZero l] (θ : G →* _) κ (w : G), l.Prime → ¬ l ∣ p * (p - 1) → IsLocallyConstant θ → w.1 ∈ ProPResidual₃ p U → θ w = ofAdd 1 → IsNontrivialSumZeroCocycle θ κ → T p G l θ κ ((WildInertia₂ p ⊓ ProPResidual₃ p U).subgroupOf G)
def S2 : Prop := ForAllOpenSubgroupsFixingRoots fun _ _ _ _ _ θ κ N => ∃ κ', IsNontrivialSumZeroCocycle θ κ' ∧ Set.EqOn κ' κ N ∧ ∀ g, ∃ n ∈ N, κ' g = κ' n
def S3 : Prop := ForAllOpenSubgroupsFixingRoots fun p _ G _ _ _ κ N => ∃ e ≥ 1, ∀ (T U : Subgroup G) (f : G → (Qb p)ˣ), (∀ u, u ∈ U ↔ u ∈ N ∧ u.1 ∈ CharacterKernelMod p (G ⊓ WildInertia₂ p) ∧ ∃ n ∈ N, κ u = p ^ e • κ n) → (∀ t, t ∈ T ↔ t ∈ U ∧ κ t = 0) → IsEquivariantCharacterOn T f →
  ∃ F, IsEquivariantCharacterOn U F ∧ Set.EqOn F f T
def S4 : Prop := ForAllOpenSubgroupsFixingRoots fun p _ G _ _ _ κ N => (∀ g, ∃ n ∈ N, κ g = κ n) → ∃ e : ℕ, ∀ j : ℤ_[p], ∃ β : G ≃ₜ* G, ∀ g, β g * g⁻¹ ∈ N ∧ ∀ c, κ (β g) c = κ g c + p ^ e * j * κ g (c - 1)
def ScalingAutomorphismsExist : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∀ U ≤ G ⊓ RootsOfUnityFixer p p, IsOpen (U : Set (G0 p)) → G ≤ normalizer U → ∃ (β : ℤ_[p] → G ≃ₜ* G) (H G' : Subgroup G), IsClosed (H : Set G) ∧ IsOpen (G' : Set G) ∧
  (∀ j, (∀ g, (β j g * g⁻¹).1 ∈ ProPResidual₃ p U) ∧ G' ≤ normalizer (H.comap (β j : G →* G))) ∧ Function.Injective fun j => H.comap (β j : G →* G)
def OfL : Prop := (L1 → L2 ∧ InertiaUniformizerNormPower ∧ L3 ∧ L4) ∧ (L1 → L3 → TM) ∧ (L2 → L5 → CrossedMapsAreCoboundaries → CharacterKernelOpen) ∧ (L1 → L2 → (InertiaUniformizerNormPower → N1 → N2) ∧ (InertiaUniformizerNormPower → L5 → N2 → NormSurjective) ∧ (L5 → UnitFrobeniusDecomposition)) ∧ (L1 → NormSurjective → InertiaProjective) ∧ (L1 → InertiaProjective → ComplementAveraging → ComplementOverOpenSubgroup) ∧
  (L1 → C1 → ComplementOverOpenSubgroup → C2) ∧ (L1 → CrossedMapsAreCoboundaries → UnitFrobeniusDecomposition → C3) ∧ (L1 → C4) ∧ (L1 → L2 → InertiaUniformizerNormPower → L3 → CrossedMapsAreCoboundaries → C1 → C2 → C3 → C4 → C5 → D1) ∧ (L1 → L3 → CrossedMapsAreCoboundaries → ComplementOverOpenSubgroup → D1 → ComplementNormalizerExtension → LocalDualityComplement) ∧ (L3 → LocalDualityComplement → ComplementOfCharacterExtension) ∧ (CharacterKernelOpen → F0) ∧
  (L1 → L4 → BU → F1 ∧ (F1 → F2) ∧ (ComplementOfCharacterExtension → F0 → F1 → F3 → F4) ∧ (CharacterKernelOpen → F5) ∧ (F1 → F2 → F4 → F5 → LF)) ∧ (CocycleGroupExtension → ComplementOfCharacterExtension → NormOneSymbolStatement) ∧ (L1 → L2 → S0) ∧ (S0 → S1) ∧
  (L1 → L4 → BU → TM → (L2 → CrossedMapsAreCoboundaries → O2) ∧ (O1 → O2 → O3) ∧ (O2 → O3 → NormOneSymbolStatement → LF → LiftingObstruction) ∧ S2 ∧ (L2 → S3) ∧ (S3 → LF → S4) ∧ (L3 → S1 → S2 → S4 → ScalingAutomorphismsExist))
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
