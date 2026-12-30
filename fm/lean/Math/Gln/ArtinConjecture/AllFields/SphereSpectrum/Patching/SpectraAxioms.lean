import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.SphericalCalculus
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.TateDefs
noncomputable section
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

structure Rigid (u : I ⥤ J) (S : Cx p I) (T N : Cx p J) (a : ∀ i, S.M i → T.M (u.obj i)) : Prop where
  surj : ∀ n h, IsMap u S N n h → ∃ g : ∀ j, T.M j → N.M j, IsMap (𝟭 J) T N n g ∧ Null u S N n fun i y => h i y - g (u.obj i) (a i y)
  inj : ∀ n (g : ∀ j, T.M j → N.M j), IsMap (𝟭 J) T N n g → Null u S N n (fun i y => g (u.obj i) (a i y)) → Null (𝟭 J) T N n g

def Univ (u : I ⥤ J) (X : Cx p I) (Y N : Cx p J) (f : ∀ i, X.M i → Y.M (u.obj i)) : Prop :=
  ∃ (R : X.Res) (S : Y.Res) (a : _), IsMap u R.P S.P 0 a ∧ Null u R.P Y 0 (fun i x => f i (R.ε i x) - S.ε _ (a i x)) ∧ Rigid u R.P S.P N a

structure IsPi {ι : Type} (X : ι → Cx p J) (P : Cx p J) (π : ∀ i j, P.M j → (X i).M j) : Prop where
  isMap : ∀ i, IsMap (𝟭 J) P (X i) 0 (π i)
  surj : ∀ j n (x : ∀ i, (X i).M j), (∀ i, x i ∈ DifferentialGrading.X n) → ∃ y ∈ DifferentialGrading.X n, ∀ i, π i j y = x i
  inj : ∀ j n, ∀ y ∈ DifferentialGrading.X n, (∀ i, π i j y = 0) → y = 0

structure IsTelescope (X T : Cx p J) (z : ∀ j, X.M j → X.M j) (π : ℕ → ∀ j, X.M j → T.M j) : Prop where
  isMap : ∀ k, IsMap (𝟭 J) X T 0 (π k)
  step : ∀ k j x, π (k + 1) j (z j x) = π k j x
  surj : ∀ j y, ∃ k x, π k j x = y
  ker : ∀ k j x, π k j x = 0 → ∃ m, (z j)^[m] x = 0

structure IsPush (X Y Z W : Cx p J) (f : ∀ j, X.M j → Y.M j) (g : ∀ j, X.M j → Z.M j) (f' : ∀ j, Y.M j → W.M j) (g' : ∀ j, Z.M j → W.M j)
    (h : ∀ j, X.M j → W.M j) : Prop where
  isNat : IsNat (𝟭 J) X W 1 h
  htpy : ∀ j x, f' j (f j x) - g' j (g j x) = d (h j x) + h j (d x)
  surj : ∀ j w, ∃ x y z, h j x + f' j y + g' j z = w
  inj : ∀ j x y z, h j x + f' j y + g' j z = 0 → x = 0 ∧ y = 0 ∧ z = 0

abbrev act {B : Type} [Monoid B] (X : Cx p (J × SingleObj B)) (j : J × SingleObj B) (b : B) : X.M j →+ X.M j := X.map (i := j) (j := j) (𝟙 j.1, b)

variable {κ : Type} [Field κ]

def Scalar {B R : Type} [Monoid B] [CommRing R] (γ : B →* R) (X : Cx p (J × SingleObj B)) : Prop :=
  ∀ c : B →₀ ℤ, (c.sum fun b n => n • γ b) = 0 → ∀ j x, (c.sum fun b n => n • act X j b x) = 0

structure IsMod (X : Cx p (J × SingleObj κˣ)) : Prop where
  add : ∀ j (a b c : κˣ), (a + b : κ) = c → ∀ x, d x = 0 → ∃ y, d y = act X j a x + act X j b x - act X j c x
  bounded : ∃ b : ℕ, ∀ n > (b : ℤ), ∀ j, ExactAt (X.M j) n

variable (p) [StableData p]

class StableUniv : Prop where
  univ {I J : Type} [SmallCategory I] [SmallCategory J] {u : I ⥤ J} {S : Cx p I} {T : Cx p J} (s : Lift S) {a} :
    S.Free → T.Free → IsMap u S T 0 a → Rigid u S T T a → ∃ t : Lift T, Sph u s t 0 a

class StableOps : Prop where
  pi {ι J : Type} [SmallCategory J] {X : ι → Cx p J} {P π} (a : ∀ i, Lift (X i)) : IsPi X P π → ∃ b : Lift P, (∀ i, Sph (𝟭 J) b (a i) 0 (π i)) ∧
    ∀ (T : Cx p J) (t : Lift T) (f : ∀ j, T.M j → P.M j), IsMap (𝟭 J) T P 0 f → (∀ i, Sph (𝟭 J) t (a i) 0 fun j x => π i j (f j x)) → Sph (𝟭 J) t b 0 f
  push {J : Type} [SmallCategory J] {X Y Z : Cx p J} {a : Lift X} {b : Lift Y} {c : Lift Z} {f : ∀ j, X.M j → Y.M j} {g : ∀ j, X.M j → Z.M j} : X.Free →
    Sph (𝟭 J) a b 0 f → Sph (𝟭 J) a c 0 g → ∃ (W : Cx p J) (w : Lift W) (f' g' h : _), IsPush X Y Z W f g f' g' h ∧ Sph (𝟭 J) b w 0 f' ∧ Sph (𝟭 J) c w 0 g'
  split {J : Type} [SmallCategory J] {X : Cx p J} {a : Lift X} {z : ∀ j, X.M j → X.M j} : X.Free → Sph (𝟭 J) a a 0 z → (∀ j, Fitting (z j)) →
    ∃ (T F : Cx p J) (t : Lift T) (f : Lift F) (π : _) (σ : ∀ j, F.M j → X.M j), IsTelescope X T z π ∧ Sph (𝟭 J) a t 0 (π 0) ∧ Sph (𝟭 J) f a 0 σ ∧
      ∀ j, IsQuasiIsomorphism fun x => π 0 j (σ j x)

variable {p}

def TateMap (c : ∀ i : I, i ⟶ i) (u : I ⥤ J) {X : Cx p J} {W : Cx p I} (a : Lift X) (w : Lift W) : Prop :=
  ∃ (F : Cx p I) (t : Lift F) (π : _) (f : ∀ i, F.M i → W.M i), Sph u t a 0 π ∧ (∀ i, IsQuasiIsomorphism (π i)) ∧ Sph (𝟭 I) t w 0 f ∧
    ∀ i, ∃ N : ℤ, ∀ n ≥ N, BorelIso p (F.map (c i)) (W.map (c i)) n (f i)

variable (J) in
abbrev sc {B B' : Type} [Monoid B] [Monoid B'] (v : B →* B') : J × SingleObj B ⥤ J × SingleObj B' := (𝟭 J).prod v.toFunctor

abbrev ix (B : Type) [Monoid B] (u : I ⥤ J) : I × SingleObj B ⥤ J × SingleObj B := u.prod (𝟭 _)

def Tied (c : ∀ i : I, i ⟶ i) (u : I ⥤ J) (v : I ⥤ K) {X : Cx p (J × SingleObj κˣ)} {Y : Cx p (K × SingleObj κˣ)} (a : Lift X) (b : Lift Y) : Prop :=
  ∃ (W : Cx p (I × SingleObj κˣ)) (w : Lift W), IsMod W ∧ TateMap (fun i => (c i.1, 𝟙 i.2)) (ix κˣ u) a w ∧ TateMap (fun i => (c i.1, 𝟙 i.2)) (ix κˣ v) b w

end ArtinAllFields.SphereSpectrum.Pat
