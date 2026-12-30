import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LiftDefs
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
variable {p m : ℕ} {J : Type} [SmallCategory J]

structure IsOver (E : Cx m J) (N : Cx p J) (r : ∀ c, E.M c →+ N.M c) : Prop where
  isHom : ∀ c, IsHom 0 (r c)
  nat : ∀ {c c'} (φ : c ⟶ c') x, r c' (E.map φ x) = N.map φ (r c x)

structure IsRed {j : ℕ} (E : Cx (p ^ j) J) (N : Cx p J) (r : ∀ c, E.M c →+ N.M c) : Prop extends IsOver E N r where
  surj : ∀ c, Function.Surjective (r c)
  ker : ∀ c x, r c x = 0 → ∃ y : E.M c, p • y = x
  flat : ∀ c (x : E.M c), p • x = 0 → ∃ y : E.M c, p ^ (j - 1) • y = x

open scoped Classical in
structure IsUltraMap {ι κ G : Type} {A B : ι → Type} [∀ i, CommRing (A i)] [∀ i, CommGroup (B i)] [CommRing κ] [CommGroup G] (β : ∀ i, B i →* A i)
    (γ : G →* κ) (ξ : (∀ i, A i) →+* κ) (Y : ∀ i, Cx m (J × SingleObj (B i))) (E : Cx m (J × SingleObj G))
    (q : ∀ c, ℤ → (∀ i, (Y i).M (c, .star _)) →+ E.M (c, .star _)) : Prop where
  deg : ∀ c n (x : ∀ i, (Y i).M (c, .star _)), (∀ i, x i ∈ DifferentialGrading.X n) → q c n x ∈ DifferentialGrading.X n
  comm : ∀ c n (x : ∀ i, (Y i).M (c, .star _)), (∀ i, x i ∈ DifferentialGrading.X (n + 1)) → d (q c (n + 1) x) = q c n fun i => d (x i)
  nat : ∀ {c c'} (φ : c ⟶ c') (b : ∀ i, B i) (a : G), ξ (fun i => β i (b i)) = γ a → ∀ n (x : ∀ i, (Y i).M (c, .star _)), (∀ i, x i ∈ DifferentialGrading.X n) →
    E.map (i := (c, .star _)) (j := (c', .star _)) (φ, a) (q c n x) = q c' n fun i => (Y i).map (i := (c, .star _)) (j := (c', .star _)) (φ, b i) (x i)
  ultra : ∀ c n (x : ∀ i, (Y i).M (c, .star _)) (U : Set ι), ξ (fun i => if i ∈ U then 1 else 0) = 1 → (∀ i, x i ∈ DifferentialGrading.X n) → (∀ i ∈ U, x i = 0) → q c n x = 0

variable (p) [StableData p]

class ChainData where
  Integral : ∀ {J : Type} [SmallCategory J] {X : Cx p J} {j : ℕ}, Lift X → ∀ (E : Cx (p ^ j) J) (N : Cx p J), (∀ c, E.M c →+ N.M c) →
    (∀ c, X.M c → N.M c) → Prop

export ChainData (Integral)

class ChainLaws [ChainData p] : Prop where
  pull {I J : Type} [SmallCategory I] [SmallCategory J] {u : I ⥤ J} {X : Cx p I} {Y N : Cx p J} {j : ℕ} {E : Cx (p ^ j) J} {a : Lift X} {b : Lift Y} {r f g} :
    Integral b E N r g → Sph u a b 0 f → Integral a (E.comap u) (N.comap u) (fun i => r (u.obj i)) fun i x => g (u.obj i) (f i x)
  patch {ι κ G J : Type} {A B : ι → Type} [∀ i, CommRing (A i)] [∀ i, Algebra (ZMod p) (A i)] [∀ i, CommGroup (B i)] [CommRing κ] [CommGroup G] [Algebra (ZMod p) κ]
    [SmallCategory J] {β : ∀ i, B i →* A i} {γ : G →* κ} {ξ : (∀ i, A i) →+* κ} {X : ∀ i, LinearComplexDiagram (A i) J} {a : ∀ i, Lift ((X i).cx p (β i))} {b} {j : ℕ}
    {Y : ∀ i, Cx (p ^ j) (J × SingleObj (B i))} {r : ∀ i c, (Y i).M c →+ (X i).obj c.1} {E : Cx (p ^ j) (J × SingleObj G)} {N ρ q f} :
    Patchable p β γ ξ → (∀ i c, Module.Projective (A i) ((X i).obj c)) → IsLiftPatch γ ξ a b → (∀ i, Integral (a i) (Y i) ((X i).cx p (β i)) (r i) fun _ x => x) →
    IsRed E N ρ → Scalar γ N → IsUltraMap β γ ξ Y E q → IsMap (𝟭 _) (patchedComplex p γ ξ X) N 0 f →
    (∀ c n (x : ∀ i, (Y i).M (c, .star _)), (∀ i, x i ∈ DifferentialGrading.X n) → ρ _ (q c n x) = f (c, .star _) (pat.mk ξ _ n fun i => r i (c, .star _) (x i))) →
    Integral b E N ρ f

end ArtinAllFields.SphereSpectrum.Pat
