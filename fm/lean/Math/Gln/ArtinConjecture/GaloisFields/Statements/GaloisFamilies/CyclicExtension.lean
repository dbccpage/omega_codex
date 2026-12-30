import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CompletedRepresentations
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
set_option genInjectivity false
set_option genSizeOf false
variable {p : ℕ} [Fact p.Prime]

structure CyclicExtensionSetting (𝓦 : FamilySystem p) where
  i : 𝓦.I
  i' : 𝓦.I
  h : 𝓦.le i' i
  k : 𝓦.Kf
  n : ℕ
  pos : 0 < n
  C : Cyc (𝓦.D i).F (p ^ n)
  cuts : C.Cuts (𝓦.D i').F
  splitAboveP : ∀ v ∈ pPlaces p, C.Split v
  z : Place p
  spl : Spl (𝓦.D i) z
  tot : C.TotRam z
  unr : ∀ v ∉ z.prime (𝓦.D i).F, C.Unr v
  τ : (𝓦.D i).GK
  tau : z.IsTau (𝓦.D i).K τ
  gen : C.π ⟨τ, (𝓦.D i).K_le_F τ.2⟩ = .ofAdd 1
  mu : Nat.card (Multiplicative (ZMod (p ^ n)) →* (𝓦.cf k).Oˣ) = p ^ n
  γ : (𝓦.Y i' k).T ≃+* (𝓦.Y i' k).T
  gam : IsGam (𝓦.bc h k) (p ^ n) τ γ
  a' : AxOn (𝓦.D i) (𝓦.Y i' k) (𝓦.ρ i' k)
  pull : (𝓦.ax i k).IsPull a' (𝓦.bc h k).b
  et : ∀ (Q : Ideal (𝓦.Y i' k).T) [Q.IsPrime], Q.comap (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i')) _) = RingHom.ker (𝓦.sm h k) →
    Q ≤ a'.P → Algebra.IsEtaleAt (WeightAlgebra (𝓦.cf k) (𝓦.m i')) Q
  desc : ∀ (L : Type) [Field L] [IsAlgClosed L] (σ : WeightAlgebra (𝓦.cf k) (𝓦.m i) →+* L) (y : (𝓦.Y i' k).T →+* L),
    Function.Injective σ → (∀ s, y (algebraMap _ _ s) = σ (𝓦.sm h k s)) → (∀ a, y (γ a) = y a) →
    RingHom.ker y ≤ a'.P → ∃ j β ι, 𝓦.Descends h k C σ y j β ι
  γh : Hat a'.P →+* Hat a'.P
  hγ : IsHatMap γ.toRingHom a'.P a'.P γh
  σ' : Hat (und a'.P (𝓦.cf k).O (𝓦.m i')) →+* Hat a'.P
  hσ' : IsHatMap (algebraMap _ _) _ _ σ'
  sh : Hat (und a'.P (𝓦.cf k).O (𝓦.m i')) →+* Hat (und (𝓦.ax i k).P (𝓦.cf k).O (𝓦.m i))
  hsh : IsHatMap (𝓦.sm h k).toRingHom _ _ sh
  bh : Hat a'.P →+* Hat (𝓦.ax i k).P
  hbh : IsHatMap (𝓦.bc h k).b _ _ bh
  Φ : Frame (𝓦.cf k).O (𝓦.m i) (𝓦.ax i k).P
  r' : MatRep (𝓦.D i').GK (ZMod p) (Hat a'.P)
  hr' : HatRep a' r'
namespace CyclicExtensionSetting
variable {𝓦 : FamilySystem p} (𝔰 : CyclicExtensionSetting 𝓦)
def Sheet (y : Hat 𝔰.a'.P →+* 𝔰.Φ.𝕂) : Prop :=
  y.comp 𝔰.σ' = (𝔰.Φ.e.comp 𝔰.Φ.σ).comp 𝔰.sh ∧ y.comp 𝔰.γh = y
def y₀ : Hat 𝔰.a'.P →+* 𝔰.Φ.𝕂 := 𝔰.Φ.e.comp 𝔰.bh
def CharPolyConjugationIdentity : Prop := ∀ g g' : (𝓦.D 𝔰.i').GK, (g' : 𝔾 p) = 𝔰.τ * g * (𝔰.τ : 𝔾 p)⁻¹ →
  ((𝓦.ρ 𝔰.i' 𝔰.k).poly g).map 𝔰.γ.toRingHom = (𝓦.ρ 𝔰.i' 𝔰.k).poly g'
def Trace : Prop := {y | 𝔰.Sheet y}.Finite ∧ 𝔰.Sheet 𝔰.y₀ ∧ ∀ (j : ℕ) (a : Fin j → Hat 𝔰.a'.P), (∀ l, 𝔰.γh (a l) = a l) →
  ∀ (e : Hat 𝔰.a'.P) (ix : Fin j → Fin (𝓦.m 𝔰.i)), ∃ s,
    ∑ᶠ y ∈ {y | 𝔰.Sheet y}, y e * 𝔰.Φ.wedge (fun l => y (a l)) ix = ((p : 𝔰.Φ.𝕂) ^ 𝔰.n) ^ j * 𝔰.Φ.e (𝔰.Φ.σ s)
structure IsPolarisedExtension {R : Type} [CommRing R] (f : Hat 𝔰.a'.P →+* R) (r : MatRep (𝓦.D 𝔰.i).GK (ZMod p) R) : Prop where
  res : ∀ (g : (𝓦.D 𝔰.i).GK) (g' : (𝓦.D 𝔰.i').GK), (g : 𝔾 p) = g' → r g = (𝔰.r' g').map f
  pol : ∀ g g' : (𝓦.D 𝔰.i).GK, (g' : 𝔾 p) = (𝓦.D 𝔰.i).c * g * (𝓦.D 𝔰.i).c⁻¹ → (r g').trace = (r g⁻¹).trace
  red : IsResidualReduction (𝓦.D 𝔰.i) le_rfl r
abbrev 𝔻 : Type := Hat 𝔰.a'.P ⧸ Ideal.span (Set.range fun a => 𝔰.γh a - a)
def UniquePolarisedExtension : Prop := ∀ (R : Type) [CommRing R], IsCompleteNoetherianLocal₆ R → ∀ f : Hat 𝔰.a'.P →+* R, IsLocalHom f → f.comp 𝔰.γh = f →
  ∃! r, 𝔰.IsPolarisedExtension f r
def Unram (y : Hat 𝔰.a'.P →+* 𝔰.Φ.𝕂) : Prop := ∀ r, 𝔰.IsPolarisedExtension (Ideal.Quotient.mk _ : _ →+* 𝔰.𝔻) r →
  ∀ x : Matrix (ZMod p) (ZMod p) (Hat 𝔰.a'.P), x.map (Ideal.Quotient.mk _) = r 𝔰.τ → x.map y = 1
def Mult : Prop := 𝔰.Unram 𝔰.y₀ ∧ ∃ e, ∀ y, 𝔰.Sheet y → y e = if 𝔰.Unram y then ((p : 𝔰.Φ.𝕂) ^ 𝔰.n) ^ p else 0
def Down : Prop := ∀ y, 𝔰.Sheet y → 𝔰.Unram y → ∀ σ j β ι,
  𝓦.Descends 𝔰.h 𝔰.k 𝔰.C σ (y.comp (toHat _)) j β ι → σ = ((𝔰.Φ.e.comp 𝔰.Φ.σ).comp (toHat _)) →
  (𝓦.X 𝔰.i 𝔰.k j).ram = ∅
end CyclicExtensionSetting
def ForallCyclicExtensionSettings (P : ∀ (p : ℕ) [Fact p.Prime] (𝓦 : FamilySystem p), CyclicExtensionSetting 𝓦 → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (𝓦 : FamilySystem p), 𝓦.Laws → ∀ 𝔰, P p 𝓦 𝔰

def R14_Eq : Prop := SIn → ForallCyclicExtensionSettings fun _ _ _ 𝔰 => 𝔰.CharPolyConjugationIdentity
def CyclicExtensionSettingExists : Prop := Alg → CompletedRepresentationExists → AxisBaseChange → R14_Eq → ∀ (p : ℕ) [Fact p.Prime] (𝓦 : FamilySystem p), 𝓦.Laws →
  ∀ i k₀ n, 0 < n → ∀ (C : Cyc (𝓦.D i).F (p ^ n)) z, (∀ v ∈ pPlaces p, C.Split v) → Spl (𝓦.D i) z → C.TotRam z →
    (∀ v ∉ z.prime (𝓦.D i).F, C.Unr v) →
    ∃ 𝔰 : CyclicExtensionSetting 𝓦, ∃ _ : 𝔰.i = i, 𝔰.n = n ∧ 𝔰.z = z ∧ (𝓦.cf k₀).O ≤ (𝓦.cf 𝔰.k).O ∧
      ∀ g : (𝓦.D i).F.toSubgroup, C.π g = 1 ↔ (g : 𝔾 p) ∈ (𝓦.D 𝔰.i').F
def CyclicExtensionTrace : Prop := Alg → FA.TwistedTraceHypothesesSpecialPrime → FA.TwistedTraceLemmaSpecialPrime → ForallCyclicExtensionSettings fun _ _ _ 𝔰 => 𝔰.Trace
def PolarisedExtensionExistsUnique : Prop := Alg → AbstractGroupExtensionLemma → ForallCyclicExtensionSettings fun _ _ _ 𝔰 => 𝔰.CharPolyConjugationIdentity → 𝔰.UniquePolarisedExtension
def R14_2 : Prop := Alg → CompletedRepresentationExists → FiniteOrderMatrixSum → ForallCyclicExtensionSettings fun _ _ _ 𝔰 => 𝔰.UniquePolarisedExtension → 𝔰.Mult
def CyclicExtensionSetting.Step1 {𝓦 : FamilySystem p} (𝔰 : CyclicExtensionSetting 𝓦) : Prop := ∀ y, 𝔰.Sheet y → 𝔰.Unram y → ∀ j β ι,
  𝓦.Descends 𝔰.h 𝔰.k 𝔰.C ((𝔰.Φ.e.comp 𝔰.Φ.σ).comp (toHat _)) (y.comp (toHat _)) j β ι →
  ∃ δ : Desc 𝔰.a' (𝓦.X 𝔰.i 𝔰.k j) (𝓦.sm 𝔰.h 𝔰.k) 𝔰.n 𝔰.C, δ.β = β ∧
    ∀ g : (𝓦.D 𝔰.i).GK, ((g : 𝔾 p) ∈ 𝔰.z.I ∨ (g : 𝔾 p) ∈ ((𝓦.D 𝔰.i).c • 𝔰.z).I) → δ.r g = 1
def R14_3a : Prop := Alg → ForallCyclicExtensionSettings fun _ _ _ 𝔰 => 𝔰.UniquePolarisedExtension → 𝔰.Step1
def CyclicExtensionSetting.One {𝓦 : FamilySystem p} (𝔰 : CyclicExtensionSetting 𝓦) : Prop :=
  ∀ (w : Place p) (g : (𝓦.D 𝔰.i).GK) α β (l : ZMod p) (x : Hat (𝓦.ax 𝔰.i 𝔰.k).P), Spl (𝓦.D 𝔰.i) w →
    w.IsFrob (𝓦.D 𝔰.i).K g → Roots (𝓦.ax 𝔰.i 𝔰.k) w g α β → x * β l = α l → 𝔰.C.Inert w →
  ∀ (P : (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i))[X]) (t : Place p × ℕ →₀ ℤ), P.Monic → (∀ v ∈ t.support, Tame v.1 ∧ 𝔰.C.Split v.1) →
    aeval ((𝓦.Y 𝔰.i 𝔰.k).op t) P = 0 →
    (∀ j (ι : (𝓦.X 𝔰.i 𝔰.k j).T →+* 𝔰.Φ.𝕂), (𝓦.X 𝔰.i 𝔰.k j).ram = ∅ →
      (∀ v ∈ t.support, v.1 ∉ (𝓦.X 𝔰.i 𝔰.k j).lev) → Function.Injective ι →
      ι.comp (algebraMap (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i)) _) = 𝔰.Φ.eT.comp (algebraMap _ _) →
      P.eval₂ (𝔰.Φ.eT.comp (algebraMap _ _)) (ι ((𝓦.X 𝔰.i 𝔰.k j).op t)) = 0 ∧
      (ι ((𝓦.X 𝔰.i 𝔰.k j).op t) = 𝔰.Φ.eT ((𝓦.Y 𝔰.i 𝔰.k).op t) → ∀ β', 𝓦.isBC 𝔰.h 𝔰.k j β' →
        ι.comp β'.b = 𝔰.Φ.eT.comp (𝓦.bc 𝔰.h 𝔰.k).b)) →
  ∀ ix, ∃ s, 𝔰.Φ.eT (aeval ((𝓦.Y 𝔰.i 𝔰.k).op t) (derivative P)) * (𝔰.Φ.e x)⁻¹ *
    𝔰.Φ.wedge (Fin.cons (𝔰.Φ.e x) fun b : Fin p => 𝔰.Φ.eT (((𝓦.Y 𝔰.i 𝔰.k).H 𝔰.z).coeff (b + 1))) ix =
      (p : 𝔰.Φ.𝕂) ^ 𝔰.n * 𝔰.Φ.e s
def R15_1a : Prop := Alg → SplitFrobeniusRootsExist → ForallCyclicExtensionSettings fun _ _ 𝓦 𝔰 => 𝓦.Cong → 𝔰.CharPolyConjugationIdentity → 𝔰.Trace → 𝔰.Mult → 𝔰.Down → 𝔰.One
def FamilySystem.One (𝓦 : FamilySystem p) : Prop := ∀ i k (w : Place p) (g : (𝓦.D i).GK) α β (l : ZMod p) (x : Hat (𝓦.ax i k).P),
  Spl (𝓦.D i) w → w.IsFrob (𝓦.D i).K g → Roots (𝓦.ax i k) w g α β → x * β l = α l →
  ∃ (d : (𝓦.Y i k).T) (S₀ : Set (Place p)), d ≠ 0 ∧ IsPrimeSet (𝓦.D i).F S₀ ∧ (∀ v ∈ S₀, v.IsFixed) ∧ w ∉ S₀ ∧
    ∀ (Φ : Frame (𝓦.cf k).O (𝓦.m i) (𝓦.ax i k).P) S z n (C : Cyc (𝓦.D i).F (p ^ n)), 0 < n → S₀ ∪ pPlaces p ⊆ S →
      Spl (𝓦.D i) z → C.Shape S w z → ∀ ix, ∃ s, Φ.eT d * (Φ.e x)⁻¹ *
        Φ.wedge (Fin.cons (Φ.e x) fun b : Fin p => Φ.eT (((𝓦.Y i k).H z).coeff (b + 1))) ix = (p : Φ.𝕂) ^ n * Φ.e s
def DescentFromLargeCoefficients : Prop := Alg → SplitFrobeniusRootsExist → R14_Eq → CyclicExtensionSettingExists → CompletedRepresentationExists → AxisBaseChange → ∀ (p : ℕ) [Fact p.Prime] (𝓦 : FamilySystem p), 𝓦.Laws →
  (∀ 𝔰 : CyclicExtensionSetting 𝓦, 𝔰.One) → 𝓦.One
def FamilySystem.Const (𝓦 : FamilySystem p) : Prop := ∀ i k (w : Place p) (g : (𝓦.D i).GK) α β (l : ZMod p) (x : Hat (𝓦.ax i k).P),
  Spl (𝓦.D i) w → w.IsFrob (𝓦.D i).K g → Roots (𝓦.ax i k) w g α β → x * β l = α l →
  ∃ q : (𝓦.cf k).O[X], q.Monic ∧ q.eval₂ ((toHat _).comp (𝓦.Y i k).coefficientToHeckeAlgebra) x = 0
def R15_2 : Prop := Alg → NormalCoverEtaleStep → NormalCoverAxisCoefficients → AuxiliaryPrimeLemma → ChebFix → ∀ (p : ℕ) [Fact p.Prime] (𝓦 : FamilySystem p), 𝓦.Laws →
  𝓦.One → 𝓦.Const
def R15_3 : Prop := Alg → SplitFrobeniusRootsExist → ∀ (p : ℕ) [Fact p.Prime] (𝓦 : FamilySystem p), 𝓦.Laws → 𝓦.Const → 𝓦.Match
def R0_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (𝓦 : FamilySystem p), 𝓦.Laws → 𝓦.Cong → (∀ 𝔰 : CyclicExtensionSetting 𝓦, 𝔰.Step1 → 𝔰.Down) → 𝓦.Match
def N_R0_2 : Prop := Alg → FA.TwistedTraceHypothesesSpecialPrime → FA.TwistedTraceLemmaSpecialPrime → AbstractGroupExtensionLemma → FiniteOrderMatrixSum → NormalCoverEtaleStep → NormalCoverAxisCoefficients → ChebFix → AuxiliaryPrimeLemma → CompletedRepresentationExists →
  SplitFrobeniusRootsExist → AxisBaseChange → R14_Eq → CyclicExtensionSettingExists → CyclicExtensionTrace → PolarisedExtensionExistsUnique → R14_2 → R14_3a → R15_1a → DescentFromLargeCoefficients → R15_2 → R15_3 → R0_2
end ArtinGalois.ReciprocityTheoremAssembly
