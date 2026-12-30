import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open IsLocalRing Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly

abbrev Hat {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] : Type :=
  AdicCompletion (maximalIdeal (Localization.AtPrime 𝔭)) (Localization.AtPrime 𝔭)
abbrev toHat {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] : T →+* Hat 𝔭 := algebraMap T (Hat 𝔭)
def IsHatMap {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (𝔮 : Ideal S) [𝔮.IsPrime] (𝔭 : Ideal T) [𝔭.IsPrime]
    (F : Hat 𝔮 →+* Hat 𝔭) : Prop := IsLocalHom F ∧ ∀ a, F (toHat 𝔮 a) = toHat 𝔭 (f a)
def IsCompleteNoetherianLocal₆ (R : Type) [CommRing R] : Prop :=
  IsNoetherianRing R ∧ ∃ _ : IsLocalRing R, IsAdicComplete (maximalIdeal R) R

def CompleteLocalExcellence : Prop := ∀ (T : Type) [CommRing T] [IsDomain T] [IsIntegrallyClosed T], IsCompleteNoetherianLocal₆ T →
  ∀ (𝔭 : Ideal T) [𝔭.IsPrime], IsDomain (Hat 𝔭) ∧ IsIntegrallyClosed (Hat 𝔭)

def HatBasic : Prop := ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (𝔭 : Ideal T) [𝔭.IsPrime],
  IsCompleteNoetherianLocal₆ (Hat 𝔭) ∧ (IsDomain T → Function.Injective (toHat 𝔭)) ∧ (∀ a, IsUnit (toHat 𝔭 a) ↔ a ∉ 𝔭) ∧
  (∀ x : Hat 𝔭, ∃ a, ∃ s ∉ 𝔭, ¬ IsUnit (x * toHat 𝔭 s - toHat 𝔭 a)) ∧
  (∀ (R : Type) [CommRing R], IsCompleteNoetherianLocal₆ R → ∀ g : T →+* R, (∀ a, IsUnit (g a) ↔ a ∉ 𝔭) →
    ∃! G : Hat 𝔭 →+* R, IsLocalHom G ∧ ∀ a, G (toHat 𝔭 a) = g a) ∧
  ∀ (S : Type) [CommRing S] [IsNoetherianRing S] (f : S →+* T), ∃! F, IsHatMap f (𝔭.comap f) 𝔭 F

def HatFinite : Prop := ∀ (S T : Type) [CommRing S] [CommRing T] [IsNoetherianRing S] [Algebra S T] [Module.Finite S T]
  (𝔮 : Ideal S) [𝔮.IsPrime],
  (∀ (𝔭 : Ideal T) [𝔭.IsPrime] (F : Hat 𝔮 →+* Hat 𝔭), IsHatMap (algebraMap S T) 𝔮 𝔭 F →
    F.Finite ∧ Subring.closure (Set.range F ∪ Set.range (toHat 𝔭)) = ⊤ ∧
    (IsDomain S → IsIntegrallyClosed S → IsDomain T → Function.Injective (algebraMap S T) → IsDomain (Hat 𝔮) →
      Function.Injective F) ∧
    ∀ (Q : Ideal (Hat 𝔭)) [Q.IsPrime], Algebra.IsEtaleAt S (Q.comap (toHat 𝔭)) →
      letI := F.toAlgebra; Algebra.IsEtaleAt (Hat 𝔮) Q) ∧
  ∀ (L : Type) [Field L] (y : T →+* L) (σ : Hat 𝔮 →+* L), y.comp (algebraMap S T) = σ.comp (toHat 𝔮) →
    ∃ (𝔭 : Ideal T) (_ : 𝔭.IsPrime) (F : Hat 𝔮 →+* Hat 𝔭) (Y : Hat 𝔭 →+* L),
      IsHatMap (algebraMap S T) 𝔮 𝔭 F ∧ Y.comp (toHat 𝔭) = y ∧ Y.comp F = σ

def HatFlat : Prop := ∀ (S T : Type) [CommRing S] [CommRing T] [IsNoetherianRing S] [IsNoetherianRing T] (f : S →+* T),
  f.Flat → ∀ (𝔮 : Ideal S) [𝔮.IsPrime] (𝔭 : Ideal T) [𝔭.IsPrime] (F : Hat 𝔮 →+* Hat 𝔭), IsHatMap f 𝔮 𝔭 F →
    F.FaithfullyFlat

def Spans {G n R : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing R] (r : G →* Matrix n n R) : Prop :=
  Submodule.span R (Set.range r) = ⊤
def R10_2 : Prop := ∀ (G n R : Type) [Group G] [Fintype n] [DecidableEq n] [CommRing R] [IsLocalRing R]
  (r r' : G →* Matrix n n R), Spans r → Spans r' → (∀ g, (r g).trace = (r' g).trace) →
  ∃ x : (Matrix n n R)ˣ, (∀ g, x.val * r g = r' g * x.val) ∧
    ∀ y : Matrix n n R, (∀ g, y * r g = r' g * y) → ∃ a : R, y = a • x.val
def Pol {G n R : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing R] (c : G →* G) (r : G →* Matrix n n R) : Prop :=
  ∀ g, (r (c g)).trace = (r g⁻¹).trace
def AbstractGroupExtensionLemma : Prop := R10_2 → ∀ (G n R : Type) [Group G] [Fintype n] [DecidableEq n] [Nonempty n] [CommRing R] [IsLocalRing R]
  [IsAdicComplete (maximalIdeal R) R], IsUnit (2 : R) → ∀ (f : ℕ) [NeZero f] (π : G →* Multiplicative (ZMod f)) (τ : G),
  π τ = Multiplicative.ofAdd 1 → ∀ c : G →* G, (∀ g, π (c g) = π g) →
  ∀ (r' : π.ker →* Matrix n n R) (V : G →* Matrix n n (ResidueField R)), Spans r' →
  (∀ g g' : π.ker, (g' : G) = τ * g * τ⁻¹ → (r' g').trace = (r' g).trace) →
  (∀ g g' : π.ker, (g' : G) = c g → (r' g').trace = (r' g⁻¹).trace) →
  (∀ g : π.ker, (r' g).map (residue R) = V g) → V τ = 1 → Pol c V →
  ∃! r : G →* Matrix n n R, (∀ g : π.ker, r g = r' g) ∧ Pol c r ∧ ∀ g, (r g).map (residue R) = V g
def FiniteOrderMatrixSum : Prop := ∀ (n L : Type) [Fintype n] [DecidableEq n] [Field L] [CharZero L] (f : ℕ) (x : Matrix n n L),
  0 < f → x ^ f = 1 → (∑ i ∈ Finset.range f, x ^ i).det = if x = 1 then (f : L) ^ Fintype.card n else 0

def MultilinearFormRegularSequence : Prop := ∀ (R ι : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Fintype ι] [DecidableEq ι]
  (x y : ι → R) (l : List ι), l.Nodup → (∀ i, i ∈ l) → RingTheory.Sequence.IsRegular R (l.map x ++ l.map y) →
  ∀ c : Finset ι → R, (∃ J, IsUnit (c J)) → ∑ J, c J * ((∏ i ∈ J, x i) * ∏ i ∈ Jᶜ, y i) ≠ 0

def R13_1alg : Prop := ∀ (p : ℕ) [Fact p.Prime] (A R ι : Type) [CommRing A] [CommRing R] [Finite ι], IsCompleteNoetherianLocal₆ A → IsCompleteNoetherianLocal₆ R →
  (p : A) ∈ nonunits A → (p : R) ∈ nonunits R → ∀ (g : A →+* R) (b : ι → R) (n : ℕ) (x : ι → A),
  (∀ z, x z - 1 ∈ nonunits A) → (∀ z, b z ^ p ^ n - g (x z) ∈ nonunits R) →
  ∃ G : MvPowerSeries ι A →+* R, (∀ a, G (MvPowerSeries.C a) = g a) ∧ ∀ z, G (1 + MvPowerSeries.X z) = b z
section bar
variable {𝒪 ι Υ : Type} [CommRing 𝒪] [IsLocalRing 𝒪] [CommGroup Υ]
def groupRingAugmentation₄ {R : Type} [CommRing R] : MonoidAlgebra R Υ →ₐ[R] R := MonoidAlgebra.lift R R Υ 1
def bar (x : MonoidAlgebra (MvPowerSeries ι 𝒪) Υ) : MvPowerSeries ι (ResidueField 𝒪) :=
  MvPowerSeries.map (residue 𝒪) (groupRingAugmentation₄ x)
def valAt {R : Type} [CommRing R] (η : Υ →* Rˣ) : MonoidAlgebra R Υ →ₐ[R] R :=
  MonoidAlgebra.lift R R Υ ((Units.coeHom R).comp η)
end bar
def GroupRingNormProperties : Prop := ∀ (Υ : Type) [CommGroup Υ] [Fintype Υ],
  (∀ (O R : Type) [CommRing O] [IsDomain O] [CommRing R] (j : O →+* R) [Fintype (Υ →* Oˣ)],
    Fintype.card (Υ →* Oˣ) = Fintype.card Υ → ∀ x : MonoidAlgebra R Υ,
    Algebra.norm R x = ∏ η : Υ →* Oˣ, valAt ((Units.map j.toMonoidHom).comp η) x) ∧
  (∀ (R R' : Type) [CommRing R] [CommRing R'] (j : R →+* R') (x : MonoidAlgebra R Υ),
    j (Algebra.norm R x) = Algebra.norm R' (MonoidAlgebra.mapRingHom Υ j x)) ∧
  ∀ (p : ℕ) [Fact p.Prime], IsPGroup p Υ → ∀ (𝒪 ι : Type) [CommRing 𝒪] [IsLocalRing 𝒪] [Fintype ι], (p : 𝒪) ∈ nonunits 𝒪 →
    ∀ x : MonoidAlgebra (MvPowerSeries ι 𝒪) Υ,
      MvPowerSeries.map (residue 𝒪) (Algebra.norm (MvPowerSeries ι 𝒪) x) = bar x ^ Fintype.card Υ ∧
      (Associated (bar x ^ Fintype.card Υ) ((∏ z, MvPowerSeries.X z) ^ Fintype.card Υ) →
        Associated (bar x) (∏ z, MvPowerSeries.X z))
def hz {𝒪 ι : Type} [CommRing 𝒪] (z : ι) (u : 𝒪) : MvPowerSeries ι 𝒪 := 1 - (1 - MvPowerSeries.X z) * MvPowerSeries.C u
def CongruenceAlgebraLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (Υ 𝒪 : Type) [CommGroup Υ] [Fintype Υ] [CommRing 𝒪] [IsDomain 𝒪]
  [IsLocalRing 𝒪], IsCompleteNoetherianLocal₆ 𝒪 → IsPGroup p Υ → (p : 𝒪) ∈ nonunits 𝒪 → ∀ u : 𝒪, u - 1 ∈ nonunits 𝒪 →
  ∀ Θ Ξ : MonoidAlgebra (MvPowerSeries Unit 𝒪) Υ,
    Associated (Algebra.norm (MvPowerSeries Unit 𝒪) Θ * MvPowerSeries.X ())
      (Algebra.norm (MvPowerSeries Unit 𝒪) Ξ * hz () u) →
    Associated (bar Θ) (MvPowerSeries.X ()) → Associated (bar Ξ) (MvPowerSeries.X ()) →
    (Fintype.card Υ : 𝒪) ∣ u - 1

def DescentAlgebraLemma : Prop := ∀ (𝒪 H : Type) [CommRing 𝒪] [IsDomain 𝒪] [IsLocalRing 𝒪] [Fintype H], IsCompleteNoetherianLocal₆ 𝒪 →
  ∀ (e η₁ η₂ : H), η₁ ≠ η₂ → ∀ (Θ Ξ ss fs sf ff a b : H → MvPowerSeries (Fin 2) 𝒪) (x : H → Fin 2 → 𝒪) (u : Fin 2 → 𝒪),
  (∀ i, u i - 1 ∈ nonunits 𝒪) → (∀ η i, x η i ∈ nonunits 𝒪) → (∀ i, x e i = 0) → (∀ η ≠ e, ∀ i, x η i ≠ 0) →
  (∀ η, IsUnit (ss η) ∧ IsUnit (a η) ∧ IsUnit (b η) ∧ ss η * ff η - fs η * sf η = a η * b η) →
  (∀ η, Associated (Ξ η) (ss η * MvPowerSeries.X 0 * MvPowerSeries.X 1 +
    fs η * MvPowerSeries.C (x η 0) * MvPowerSeries.X 1 + sf η * MvPowerSeries.X 0 * MvPowerSeries.C (x η 1) +
    ff η * MvPowerSeries.C (x η 0) * MvPowerSeries.C (x η 1))) →
  Associated (MvPowerSeries.X 0 * MvPowerSeries.X 1 * ∏ η, Θ η) (hz 0 (u 0) * hz 1 (u 1) * ∏ η, Ξ η) →
  (∀ η, Associated (MvPowerSeries.map (residue 𝒪) (Θ η)) (MvPowerSeries.X 0 * MvPowerSeries.X 1)) →
  hz 0 (u 0) ∣ Θ η₁ → hz 1 (u 1) ∣ Θ η₂ → False

class IsO (p : outParam ℕ) [Fact p.Prime] (O : Type) [CommRing O] extends Algebra ℤ_[p] O where
  [dom : IsDomain O]
  [discreteValuationRing₂ : IsDiscreteValuationRing O]
  [cz : CharZero O]
  fin : Module.Finite ℤ_[p] O
attribute [instance] IsO.dom IsO.discreteValuationRing₂ IsO.cz IsO.fin
section frame
variable {O T : Type} [CommRing O] [CommRing T] {m : ℕ} [Algebra (MvPowerSeries (Fin m) O) T] (𝔓 : Ideal T) [𝔓.IsPrime]
abbrev und (O : Type) [CommRing O] (m : ℕ) [Algebra (MvPowerSeries (Fin m) O) T] : Ideal (MvPowerSeries (Fin m) O) :=
  𝔓.comap (algebraMap _ T)
variable (O m) in
structure Frame where
  σ : Hat (und 𝔓 O m) →+* Hat 𝔓
  hσ : IsHatMap (algebraMap _ T) (und 𝔓 O m) 𝔓 σ
  𝕂 : Type
  [fld : Field 𝕂]
  [ac : IsAlgClosed 𝕂]
  e : Hat 𝔓 →+* 𝕂
  inj : Function.Injective e
  alg : ∀ x : 𝕂, IsAlgebraic (e.comp σ).range x
  D : Fin m → Derivation ℤ 𝕂 𝕂
  pres : ∀ i, ∀ x ∈ (e.comp σ).range, D i x ∈ (e.comp σ).range
  ext : ∀ i s, D i (e (σ (toHat _ s))) = e (σ (toHat _ (CompatibilityTheory.MvPowerSeries.pderiv O i s)))
attribute [instance] Frame.fld Frame.ac
variable {𝔓}
def Frame.wedge (Φ : Frame O m 𝔓) {n : ℕ} (a : Fin n → Φ.𝕂) (i : Fin n → Fin m) : Φ.𝕂 :=
  (Matrix.of fun k l => Φ.D (i l) (a k)).det
def Frame.eT (Φ : Frame O m 𝔓) : T →+* Φ.𝕂 := Φ.e.comp (toHat 𝔓)
end frame
def Cover (O : Type) [CommRing O] (m : ℕ) (T : Type) [CommRing T] [Algebra (MvPowerSeries (Fin m) O) T] : Prop :=
  IsDomain T ∧ IsIntegrallyClosed T ∧ IsLocalRing T ∧ Module.Finite (MvPowerSeries (Fin m) O) T ∧
    Function.Injective (algebraMap (MvPowerSeries (Fin m) O) T)
def ForallCoverPrimesAboveP (P : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsO p O] (m : ℕ) (T : Type) [CommRing T]
    [Algebra (MvPowerSeries (Fin m) O) T] (𝔓 : Ideal T) [𝔓.IsPrime], Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsO p O] (m : ℕ) (T : Type) [CommRing T]
    [Algebra (MvPowerSeries (Fin m) O) T] (𝔓 : Ideal T) [𝔓.IsPrime], Cover O m T → (p : T) ∈ 𝔓 → P p O m T 𝔓
def FrameEx : Prop := CompleteLocalExcellence → HatBasic → HatFinite → ForallCoverPrimesAboveP fun _ _ O _ _ m T _ _ 𝔓 _ =>
  IsCompleteNoetherianLocal₆ T ∧ Nonempty (Frame O m 𝔓) ∧ ∀ (Φ Ψ : Frame O m 𝔓) (j : Φ.𝕂 →+* Ψ.𝕂), j.comp Φ.e = Ψ.e →
    ∀ i x, j (Φ.D i x) = Ψ.D i (j x)
def Cluster {T ι : Type} [CommRing T] (a : ℕ → ι → T) (a₀ : ι → T) : Prop :=
  ∀ n : ℕ, ∃ᶠ j in Filter.atTop, ∀ k, a j k - a₀ k ∈ Ring.jacobson T ^ n
def ExcellentCoverEtaleStep : Prop := CompleteLocalExcellence → HatBasic → HatFinite → ForallCoverPrimesAboveP fun p _ O _ _ m T _ _ 𝔓 _ =>
  ∀ (Φ : Frame O m 𝔓) (h : T), h ≠ 0 → Algebra.Etale (MvPowerSeries (Fin m) O) (Localization.Away h) →
  ∀ (N : ℕ) (x : Hat 𝔓) (d : T), IsUnit x → d ≠ 0 → ∀ a : ℕ → Fin N → T,
    (∀ j i, ∃ z, Φ.eT d * (Φ.e x)⁻¹ * Φ.wedge (Fin.cons (Φ.e x) fun k => Φ.eT (a j k)) i = (p : Φ.𝕂) ^ j * Φ.e z) →
    ∃ a₀, Cluster a a₀ ∧ ∀ i, Φ.wedge (Fin.cons (Φ.e x) fun k => Φ.eT (a₀ k)) i = 0
def IsUniv {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {d : ℕ}
    (θ : Multiplicative (Fin d → ℤ_[p]) →* (MvPowerSeries (Fin d) O)ˣ) : Prop :=
  (∀ i, (θ (.ofAdd (Pi.single i 1)) : MvPowerSeries (Fin d) O) = 1 + MvPowerSeries.X i) ∧
  ∀ x (n : ℕ), ∃ y, (θ (x ^ p ^ n) : MvPowerSeries (Fin d) O) - 1 = y ∧ y ∈ Ring.jacobson (MvPowerSeries (Fin d) O) ^ n
def ExcellentCoverAxisCoefficients : Prop := CompleteLocalExcellence → HatBasic → HatFinite → ForallCoverPrimesAboveP fun p _ O _ _ m T _ _ 𝔓 _ =>
  ∀ (Φ : Frame O m 𝔓) (d : ℕ) (ax : T →+* MvPowerSeries (Fin d) O) (θ : Multiplicative (Fin d → ℤ_[p]) →* _),
    IsUniv (O := O) θ → IsLocalHom ax → (∀ o, ax (algebraMap (MvPowerSeries (Fin m) O) T (MvPowerSeries.C o)) = MvPowerSeries.C o) →
  ∀ h : T, ax h ≠ 0 → Algebra.Etale (MvPowerSeries (Fin m) O) (Localization.Away h) →
  ∀ (N : ℕ) (ξ : Fin 2 × Fin N → Fin d → ℤ_[p]) (ψ : Fin 2 × Fin N → Oˣ) (a : Fin 2 → Fin N → T), LinearIndependent ℤ_[p] ξ →
    (∀ s k, ax (a s k) = (∏ j, (1 - C (MvPowerSeries.C (ψ (s, j) : O) * (θ (.ofAdd (ξ (s, j))) : MvPowerSeries (Fin d) O)) * X)).coeff (k + 1)) →
  ∀ x : Hat 𝔓, (∀ s i, Φ.wedge (Fin.cons (Φ.e x) fun k => Φ.eT (a s k)) i = 0) →
    (∀ i, Φ.D i (Φ.e x) = 0) ∧
    ((∃ q : T[X], q.Monic ∧ q.eval₂ (toHat 𝔓) x = 0) → ∃ q : O[X], q.Monic ∧
      q.eval₂ ((toHat 𝔓).comp ((algebraMap (MvPowerSeries (Fin m) O) T).comp MvPowerSeries.C)) x = 0)
def GroupElementNotIntegral : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsO p O] (d : ℕ)
  (θ : Multiplicative (Fin d → ℤ_[p]) →* (MvPowerSeries (Fin d) O)ˣ), IsUniv θ →
  (∀ x, IsIntegral O (θ x : MvPowerSeries (Fin d) O) → x = 1) ∧
  ∀ x, MvPowerSeries.map (residue O) (θ x : MvPowerSeries (Fin d) O) = 1 → x = 1
end ArtinGalois.ReciprocityTheoremAssembly
