import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.GaloisSide
import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.SpecialPrimeStatements
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
set_option genInjectivity false
set_option genSizeOf false
variable {p : ℕ} [Fact p.Prime]

structure PadicCoefficientRing₂ (p : ℕ) [Fact p.Prime] where
  O : Subring (PadicAlgCl p)
  [isO : IsO p O]
attribute [instance] PadicCoefficientRing₂.isO
abbrev WeightAlgebra (k : PadicCoefficientRing₂ p) (m : ℕ) : Type := MvPowerSeries (Fin m) k.O
abbrev PadicIntPower (p : ℕ) [Fact p.Prime] (m : ℕ) : Type := Multiplicative (Fin m → ℤ_[p])
def PowRoots {R : Type} [CommRing R] (N f : ℕ) (P Q : R[X]) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] (y : R →+* L), ∃ α : Fin N → L,
    P.map y = ∏ i, (1 - C (α i) * X) ∧ Q.map y = ∏ i, (1 - C (α i ^ f) * X)

structure Fam (D : Setting p) (k : PadicCoefficientRing₂ p) (m : ℕ) where
  T : Type
  [cr : CommRing T]
  [alg : Algebra (WeightAlgebra k m) T]
  cover : Cover k.O m T
  ram : Set (Place p)
  lev : Set (Place p)
  ram_le : ram ⊆ lev
  lev_tame : ∀ w ∈ lev, Tame w
  ram_set : IsPrimeSet D.F ram
  H : Place p → T[X]
  H_deg : ∀ w, Tame w → w ∉ lev → (H w).coeff 0 = 1 ∧ (H w).natDegree ≤ p
  H_smul : ∀ w ∉ D.pR ∪ lev, ∀ g ∈ D.K, H (g • w) = H w
  TW : Type
  [crW : CommRing TW]
  [cnl : CA.IsNormalCompleteNoetherianLocal TW]
  [algW : Algebra T TW]
  flat : Module.Flat T TW
  loc : IsLocalHom (algebraMap T TW)
attribute [instance] Fam.cr Fam.alg Fam.crW Fam.cnl Fam.algW
section
variable {D₀ D D' : Setting p} {k : PadicCoefficientRing₂ p} {m m' : ℕ}
def Fam.coefficientToHeckeAlgebra (X : Fam D k m) : k.O →+* X.T := (algebraMap (WeightAlgebra k m) X.T).comp MvPowerSeries.C

structure HeckeBaseChangeHom₃ (X' : Fam D' k m') (B : Fam D k m) (s : WeightAlgebra k m' →ₐ[k.O] WeightAlgebra k m) where
  b : X'.T →+* B.T
  bW : X'.TW →+* B.TW
  hb : ∀ a, b (algebraMap _ _ a) = algebraMap _ _ (s a)
  hW : ∀ a, bW (algebraMap _ _ a) = algebraMap _ _ (b a)
  locW : IsLocalHom bW
  pow : ∀ w, Tame w → w ∉ B.lev → w ∉ X'.lev → ∀ e, w.resDeg D'.K = e * w.resDeg D.K →
    PowRoots p e (B.H w) ((X'.H w).map b)

structure IsRho (X : Fam D k m) (ρ : Det D.GK (ZMod p) X.T) : Prop where
  cont : ∀ n, IsCont X.T fun g => (ρ.poly g).coeff n
  lev : ∀ g h : D.GK, (h : 𝔾 p) ∈ D.levelKer D.pR → ρ.poly (g * h) = ρ.poly g
  pol : ∀ g g' : D.GK, (g' : 𝔾 p) = D.c * g * D.c⁻¹ → ρ.poly g' = ρ.poly g⁻¹
  deep : ∀ w, D.Good w → w.IsDeep D.K → w ∉ D.R → ∀ g : D.GK, w.IsFrob D.K g → ρ.poly g = X.H w
structure DeterminantProperties (X : Fam D k m) (ρ : Det D.GK (ZMod p) X.T) : Prop where
  rho : IsRho X ρ
  uniq : ∀ ρ', IsRho X ρ' → ρ' = ρ
  rep : ∀ (𝔭 : Ideal X.T) [𝔭.IsPrime], ρ.IrreducibleAt ⊤ 𝔭 → ∃ r : MatRep D.GK (ZMod p) (Localization.AtPrime 𝔭),
    r.IsRep X.T D.pR ∧ (∀ g : D.GK, (g : 𝔾 p) ∈ D.levelKer D.pR → r g = 1) ∧ Det.of r = ρ.map (algebraMap _ _)

structure AxOn (D₀ : Setting p) (X : Fam D k m) (ρ : Det D.GK (ZMod p) X.T) where
  ext : Ext D₀ D
  hK : D.K.toSubgroup ≤ D₀.K
  θ : D₀.W →* (WeightAlgebra k D₀.d)ˣ
  univ : IsUniv θ
  ψ : ZMod p → 𝔾 p → k.Oˣ
  ψ_one : ∀ j, ∀ g ∈ D₀.K, (ψ j g : k.O) - 1 ∈ nonunits k.O
  ψ_cont : ∀ j, IsCont k.O fun g : D₀.GK => (ψ j g : k.O)
  ψ_unr : ∀ j, ∀ w ∉ pPlaces p, ∀ g ∈ w.I, g ∈ D₀.K1 → ψ j g = 1
  r : MatRep D₀.GK (ZMod p) (WeightAlgebra k D₀.d)
  hr : ∀ (g : D₀.GK) a b, r g a b = if a = D₀.act g b then (MvPowerSeries.C (ψ b g : k.O) : WeightAlgebra k D₀.d) * (θ (D₀.ξ b g) : WeightAlgebra k D₀.d) else 0
  ax : X.T →+* WeightAlgebra k D₀.d
  loc : IsLocalHom ax
  axO : ∀ o, ax (X.coefficientToHeckeAlgebra o) = MvPowerSeries.C o
  rho : ∀ g : D.GK, (ρ.poly g).map ax = (r ⟨g, hK g.2⟩).charpolyRev
  F2 : ∀ w, Tame w → ∀ g : D.GK, w.IsFrob D.K g → (X.H w).map ax = (r ⟨g, hK g.2⟩).charpolyRev
  wt : ∀ θS : PadicIntPower p m →* (WeightAlgebra k m)ˣ, IsUniv θS → ∃ n : ℕ, ∀ x, ∃ y, ax (algebraMap (WeightAlgebra k m) _ (θS y)) = θ (x ^ p ^ n)
  psi_eq : ∀ w φ (L : LimitField p), Tame w → L ≤ D₀.K1 → w.IsFrob L φ → ∀ i j, D₀.ξ i φ = D₀.ξ j φ → ψ i φ = ψ j φ
  dist : SplDist D₀
namespace AxOn
variable {X : Fam D k m} {ρ : Det D.GK (ZMod p) X.T} (a : AxOn D₀ X ρ)
def red : X.T →+* MvPowerSeries (Fin D₀.d) (ResidueField k.O) := (MvPowerSeries.map (residue k.O)).comp a.ax
def P : Ideal X.T := RingHom.ker a.red
instance : a.P.IsPrime := RingHom.ker_isPrime _
def seed : Ideal X.T := RingHom.ker (MvPowerSeries.constantCoeff.comp a.ax)
instance : a.seed.IsPrime := RingHom.ker_isPrime _
def IsPull {X' : Fam D' k m'} {ρ' : Det D'.GK (ZMod p) X'.T} (a' : AxOn D₀ X' ρ') (b : X'.T →+* X.T) : Prop :=
  a'.ax = a.ax.comp b ∧ a'.ψ = a.ψ
end AxOn

structure IsGam {X' : Fam D' k m'} {X : Fam D k m} {s : WeightAlgebra k m' →ₐ[k.O] WeightAlgebra k m} (β : HeckeBaseChangeHom₃ X' X s) (f : ℕ) [NeZero f]
    (τ : 𝔾 p) (γ : X'.T ≃+* X'.T) : Prop where
  H : ∀ w ∉ D'.pR, (X'.H w).map γ.toRingHom = X'.H (τ • w)
  inv : ∀ a, β.b (γ a) = β.b a
  coord : ∃ e : WeightAlgebra k m' ≃ₐ[k.O] FA.B0 k.O m f, (∀ a, FA.diag k.O m f (e a) = s a) ∧
    ∀ a, γ (algebraMap _ _ a) = algebraMap (WeightAlgebra k m') X'.T (e.symm (FA.cyclicVariableShift k.O m f (e a)))
def Twists {X' : Fam D' k m'} {B : Fam D k m} {s : WeightAlgebra k m' →ₐ[k.O] WeightAlgebra k m} (β : HeckeBaseChangeHom₃ X' B s) {f : ℕ} (C : Cyc D.F f)
    (E : Place p → (D.GK →* k.Oˣ) → B.T[X] → Prop) : Prop :=
  ∃ Hη : Place p → (Multiplicative (ZMod f) →* k.Oˣ) → B.T[X], ∀ z, Tame z → C.TotRam z →
    (X'.H z).map β.b = ∏ᶠ η, Hη z η ∧ (z ∈ B.ram → ∃ η ≠ 1, 0 < (Hη z η).natDegree) ∧
    (∀ η, (Hη (D.c • z) η⁻¹).natDegree = (Hη z η).natDegree) ∧
    ∀ η, E z (η.comp (C.π.comp (Subgroup.inclusion D.K_le_F))) (Hη z η)
def Fam.op (B : Fam D k m) (t : Place p × ℕ →₀ ℤ) : B.T := t.sum fun x c => c • (B.H x.1).coeff x.2
end

structure FamilySystem (p : ℕ) [Fact p.Prime] where
  I : Type
  D : I → Setting p
  m : I → ℕ
  Kf : Type
  cf : Kf → PadicCoefficientRing₂ p
  J : I → Kf → Type
  X : ∀ i k, J i k → Fam (D i) (cf k) (m i)
  seed : ∀ i k, J i k
  ρ : ∀ i k, Det (D i).GK (ZMod p) (X i k (seed i k)).T
  ax : ∀ i k, AxOn (D i) (X i k (seed i k)) (ρ i k)
  le : I → I → Prop
  sm : ∀ {i' i}, le i' i → ∀ k, WeightAlgebra (cf k) (m i') →ₐ[(cf k).O] WeightAlgebra (cf k) (m i)
  isBC : ∀ {i' i} (h : le i' i) k j, HeckeBaseChangeHom₃ (X i' k (seed i' k)) (X i k j) (sm h k) → Prop
  bc : ∀ {i' i} (h : le i' i) k, HeckeBaseChangeHom₃ (X i' k (seed i' k)) (X i k (seed i k)) (sm h k)
  eul : ∀ i k j, Place p → ((D i).GK →* (cf k).Oˣ) → (X i k j).T[X] → Prop
  enl : ∀ i {k k'}, (cf k).O ≤ (cf k').O → ((X i k (seed i k)).T →+* (X i k' (seed i k')).T)
namespace FamilySystem
variable (𝓦 : FamilySystem p)
abbrev Y (i : 𝓦.I) (k : 𝓦.Kf) : Fam (𝓦.D i) (𝓦.cf k) (𝓦.m i) := 𝓦.X i k (𝓦.seed i k)
def Descends {i' i : 𝓦.I} (h : 𝓦.le i' i) (k : 𝓦.Kf) {f : ℕ} (C : Cyc (𝓦.D i).F f) {L : Type} [Field L]
    (σ : WeightAlgebra (𝓦.cf k) (𝓦.m i) →+* L) (y : (𝓦.Y i' k).T →+* L) (j : 𝓦.J i k) (β : HeckeBaseChangeHom₃ (𝓦.Y i' k) (𝓦.X i k j) (𝓦.sm h k))
    (ι : (𝓦.X i k j).T →+* L) : Prop :=
  𝓦.isBC h k j β ∧ Function.Injective ι ∧ ι.comp (algebraMap _ _) = σ ∧ ι.comp β.b = y ∧
    (∀ w ∈ (𝓦.X i k j).lev, ¬ C.Unr w) ∧ Twists β C (𝓦.eul i k j)

structure Laws : Prop where
  lev : ∀ i k, (𝓦.Y i k).lev = ∅
  r01 : ∀ i k, DeterminantProperties (𝓦.Y i k) (𝓦.ρ i k)
  et : ∀ i k, Algebra.IsEtaleAt (WeightAlgebra (𝓦.cf k) (𝓦.m i)) (𝓦.ax i k).seed
  und : ∀ i k, ∃ J : Set (Fin (𝓦.m i)), (𝓦.ax i k).P.comap (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i)) _) =
    (maximalIdeal (𝓦.cf k).O).map MvPowerSeries.C ⊔ Ideal.span (MvPowerSeries.X '' J)
  ext : ∀ {i' i}, 𝓦.le i' i → Ext (𝓦.D i) (𝓦.D i')
  cyc : ∀ i n (C : Cyc (𝓦.D i).F (p ^ n)), ∃ i', 𝓦.le i' i ∧ C.Cuts (𝓦.D i').F
  deg : ∀ i w, Tame w → ∀ n, 0 < n → ∃ i', 𝓦.le i' i ∧ IsGaloisExt (𝓦.D i).F.toSubgroup (𝓦.D i').F ∧
    n * w.resDeg (𝓦.D i).F.toSubgroup ∣ w.resDeg (𝓦.D i').F.toSubgroup
  bc : ∀ {i' i} (h : 𝓦.le i' i) k, 𝓦.isBC h k _ (𝓦.bc h k)
  smo : ∀ {i' i} (h : 𝓦.le i' i) k (θ' : PadicIntPower p (𝓦.m i') →* (WeightAlgebra (𝓦.cf k) (𝓦.m i'))ˣ) (θ : PadicIntPower p (𝓦.m i) →* (WeightAlgebra (𝓦.cf k) (𝓦.m i))ˣ),
    IsUniv θ' → IsUniv θ → ∃ n : ℕ, ∀ x, ∃ y, 𝓦.sm h k (θ' y) = θ (x ^ p ^ n)
  rho : ∀ {i' i} (h : 𝓦.le i' i) k (g' : (𝓦.D i').GK) (g : (𝓦.D i).GK), (g : 𝔾 p) = g' →
    ((𝓦.ρ i' k).poly g').map (𝓦.bc h k).b = (𝓦.ρ i k).poly g
  enl : ∀ i k k' (h : (𝓦.cf k).O ≤ (𝓦.cf k').O), Function.Injective (𝓦.enl i h) ∧
    (∀ s : WeightAlgebra (𝓦.cf k) (𝓦.m i), 𝓦.enl i h (algebraMap _ _ s) = algebraMap (WeightAlgebra (𝓦.cf k') (𝓦.m i)) _ (MvPowerSeries.map (Subring.inclusion h) s)) ∧
    (∀ w, Tame w → ((𝓦.Y i k).H w).map (𝓦.enl i h) = (𝓦.Y i k').H w) ∧
    (∀ g, ((𝓦.ρ i k).poly g).map (𝓦.enl i h) = (𝓦.ρ i k').poly g) ∧
    ∀ t, (𝓦.ax i k').ax (𝓦.enl i h t) = MvPowerSeries.map (Subring.inclusion h) ((𝓦.ax i k).ax t)
  f12 : ∀ {i' i} (h : 𝓦.le i' i) n (C : Cyc (𝓦.D i).F (p ^ n)), C.Cuts (𝓦.D i').F → (∀ v ∈ pPlaces p, C.Split v) →
    (∀ v, ¬ C.Unr v → v.Split (𝓦.D i).F (𝓦.D i).K1) →
    ∀ τ : (𝓦.D i).GK, C.π ⟨τ, (𝓦.D i).K_le_F τ.2⟩ = .ofAdd 1 → ∀ k₀, ∃ k, (𝓦.cf k₀).O ≤ (𝓦.cf k).O ∧
      Nat.card (Multiplicative (ZMod (p ^ n)) →* (𝓦.cf k).Oˣ) = p ^ n ∧ ∃ γ, IsGam (𝓦.bc h k) (p ^ n) τ γ ∧
      (∀ (Q : Ideal (𝓦.Y i' k).T) [Q.IsPrime], Q.comap (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i')) _) = RingHom.ker (𝓦.sm h k) →
        Q ≤ (𝓦.ax i k).P.comap (𝓦.bc h k).b → Algebra.IsEtaleAt (WeightAlgebra (𝓦.cf k) (𝓦.m i')) Q) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (σ : WeightAlgebra (𝓦.cf k) (𝓦.m i) →+* L) (y : (𝓦.Y i' k).T →+* L),
        Function.Injective σ → (∀ s, y (algebraMap _ _ s) = σ (𝓦.sm h k s)) → (∀ a, y (γ a) = y a) →
        RingHom.ker y ≤ (𝓦.ax i k).P.comap (𝓦.bc h k).b → ∃ j β ι, 𝓦.Descends h k C σ y j β ι
  existsMonicPolynomial : ∀ i k₀ u, Tame u → ∃ (P : (WeightAlgebra (𝓦.cf k₀) (𝓦.m i))[X]) (t : Place p × ℕ →₀ ℤ), P.Monic ∧
    (∀ x ∈ t.support, Tame x.1 ∧ x.1 ∉ u.prime (𝓦.D i).F) ∧ aeval ((𝓦.Y i k₀).op t) P = 0 ∧
    aeval ((𝓦.Y i k₀).op t) (derivative P) ≠ 0 ∧
    ∀ k (hk : (𝓦.cf k₀).O ≤ (𝓦.cf k).O) (L : Type) [Field L] (ι₀ : (𝓦.Y i k).T →+* L) j (ι : (𝓦.X i k j).T →+* L),
      (𝓦.X i k j).ram = ∅ → (∀ x ∈ t.support, x.1 ∉ (𝓦.X i k j).lev) → Function.Injective ι₀ → Function.Injective ι →
      ι.comp (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i)) _) = ι₀.comp (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i)) _) →
      P.eval₂ (ι₀.comp ((algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i)) _).comp (MvPowerSeries.map (Subring.inclusion hk)))) (ι ((𝓦.X i k j).op t)) = 0 ∧
      (ι ((𝓦.X i k j).op t) = ι₀ ((𝓦.Y i k).op t) → ∀ i' (h : 𝓦.le i' i) β, 𝓦.isBC h k j β →
        ι.comp β.b = ι₀.comp (𝓦.bc h k).b)

def Match : Prop := ∀ i k w, Tame w → ∀ g : (𝓦.D i).GK, w.IsFrob (𝓦.D i).K g →
  ∀ (L : Type) [Field L] [IsAlgClosed L] (y : (𝓦.Y i k).T →+* L), Function.Injective y →
  ∃ α β : ZMod p → L, ((𝓦.Y i k).H w).map y = ∏ l, (1 - C (α l) * Polynomial.X) ∧
    ((𝓦.ρ i k).poly g).map y = ∏ l, (1 - C (β l) * Polynomial.X) ∧
    ∀ l, α l ^ (𝓦.D i).K1.toSubgroup.relIndex (w.D ⊓ (𝓦.D i).K) = β l ^ (𝓦.D i).K1.toSubgroup.relIndex (w.D ⊓ (𝓦.D i).K)
end FamilySystem
end ArtinGalois.ReciprocityTheoremAssembly
