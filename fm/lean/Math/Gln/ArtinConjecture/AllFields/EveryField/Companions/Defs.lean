import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Statement
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Boundary
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]

variable (p) in
structure CompleteFieldOverPadicComplex where
  C : Type
  [i₁ : NormedField C] [i₂ : NormedAlgebra ℂ_[p] C] [i₃ : NormedAlgebra (PadicAlgCl p) C] [i₄ : IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  [i₅ : CompleteSpace C] [i₆ : IsUltrametricDist C] [i₇ : IsAlgClosed C]
attribute [instance] CompleteFieldOverPadicComplex.i₁ CompleteFieldOverPadicComplex.i₂ CompleteFieldOverPadicComplex.i₃ CompleteFieldOverPadicComplex.i₄ CompleteFieldOverPadicComplex.i₅ CompleteFieldOverPadicComplex.i₆ CompleteFieldOverPadicComplex.i₇
instance : CoeSort (CompleteFieldOverPadicComplex p) Type := ⟨CompleteFieldOverPadicComplex.C⟩

structure FiniteBanachAlgebra (C : CompleteFieldOverPadicComplex p) where
  A : Type
  [i₁ : NormedCommRing A] [i₂ : NormedAlgebra C A] [i₃ : NormedAlgebra ℂ_[p] A] [i₄ : IsScalarTower ℂ_[p] C A] [i₅ : CompleteSpace A]
  [i₆ : IsUltrametricDist A] [i₇ : Module.Finite C A] [i₈ : NormOneClass A]
attribute [instance] FiniteBanachAlgebra.i₁ FiniteBanachAlgebra.i₂ FiniteBanachAlgebra.i₃ FiniteBanachAlgebra.i₄ FiniteBanachAlgebra.i₅ FiniteBanachAlgebra.i₆ FiniteBanachAlgebra.i₇ FiniteBanachAlgebra.i₈
instance {C : CompleteFieldOverPadicComplex p} : CoeSort (FiniteBanachAlgebra C) Type := ⟨FiniteBanachAlgebra.A⟩

variable (K) in
structure Torus where
  G : Type
  [i₁ : CommGroup G] [i₂ : TopologicalSpace G] [i₃ : IsFiniteZpModule p G] [i₄ : IsMulTorsionFree G]
  π : K.fixingSubgroup →ₜ* G
  onto : Function.Surjective π
  ker : ∀ g, π g = 1 → ∀ l : K.fixingSubgroup →ₜ* Multiplicative ℤ_[p], l g = 1
  E : Edge p G
  top : E.D = ⊤
  d : G →* Multiplicative ℤ_[p]
  d_π : ∀ g, d (π g) = unitLog₂ (fixingCyclotomicCharacter g)
  ℓ_eq : ∀ g, ((d g).toAdd : ℚ_[p]) = (E.ℓ g).toAdd
  S : Vec.Site K E
  π_eq : S.π = onUnits π
  E₀ : Edge p G
  S₀ : Vec.Site K E₀
  alone : An.IsAlone S₀
  ℓ₀ : E₀.ℓ = E.ℓ
  π₀ : S₀.π = S.π
attribute [instance] Torus.i₁ Torus.i₂ Torus.i₃ Torus.i₄

section
variable (𝔈) (𝒯 : Torus K) (t : Bool) (C : CompleteFieldOverPadicComplex p) (m : Emb p K → ℤ)

theorem Torus.π_recip (s) : 𝒯.S.π (recip s) = 𝒯.π (weilToGalois s) := by rw [𝒯.π_eq, Blk.onUnits_recip]
theorem Torus.hom : 𝒯.E₀.IsHom 𝒯.E (.id _) := ⟨fun _ _ => by simp [𝒯.top], fun _ _ => by rw [𝒯.ℓ₀]; rfl⟩
abbrev Torus.an : An.Torus K := ⟨𝒯.G, 𝒯.E₀, 𝒯.S₀, 𝒯.alone, 𝒯.d, 𝒯.ℓ₀ ▸ 𝒯.ℓ_eq, fun s => by rw [𝒯.π₀, 𝒯.π_recip, 𝒯.d_π]⟩

abbrev Torus.hyp : Set (Chars 𝒯.G C) := An.hyp C 𝒯.S.π (cmType K t) m

def Torus.far : Filter (Vec.Pt K × Chars 𝒯.G C) := 𝒯.S.far 𝔈 C ⊓
  (⨆ r < (1 : ℝ), comap (·.1.n) atTop ⊓ 𝓟 {y | ∀ g, ‖(y.2 g : C) - algebraMap _ C (Vec.ex 𝔈 ((𝒯.E.ℓ g).toAdd / (p : ℚ_[p]) ^ y.1.n))‖ ≤ r}) ⊓
  𝓟 {y | y.1.η = 1 ∧ y.2 ∈ 𝒯.hyp t C m ∧ ∀ u, (y.2 (𝒯.S.π u) : C) = algebraMap ℂ_[p] C (y.1.χ u)}

structure Dir where
  κ : Chars 𝒯.G ℂ_[p]
  mem : ∀ g, (κ g).1 ∈ CompletedUnramifiedIntegers p K
  inf : ¬ IsOfFinOrder κ
  type : ∃ k, OfType (κ.comp 𝒯.S.π) k ∧ ∀ σ ∈ cmType K t, k σ = 0

structure Path extends Dir 𝒯 t where
  χ : Chars 𝒯.G C
  centre : OfType (χ.comp 𝒯.S.π) m

def Coll : Prop := ∑ σ, m σ = 0 ∧ ∀ σ ∉ cmType K t, m σ ≤ 0
def collisionCount {ν : Type} [Fintype ν] (w : ν → ℤ) : ℕ := ∑ i, if Coll t (m · + w i) then 1 else 0
def High {ν : Type} (w : ν → ℤ) : Prop := ∀ σ ∈ cmType K t, ∀ i, 2 ≤ m σ + w i

structure IsComp (𝔰 : Emb p K) (w₁ : ℤ) : Prop where
  moves : 𝔰 ∉ cmType K t
  one : m 𝔰 + w₁ = 1
  le : ∀ σ ∉ cmType K t, σ ≠ 𝔰 → m σ + w₁ ≤ 0
end

variable {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ} {Λ A : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ]

def Path.pt (γ : Path 𝒯 t C m) (x : C) : Chars 𝒯.G C := γ.χ * An.expChar (x • fun g => algebraMap ℂ_[p] C (P.padicLogarithm (γ.κ g).1))

def Path.jet [NormedCommRing A] [NormedAlgebra C A] (γ : Path 𝒯 t C m) (f : Chars 𝒯.G C → A) : A⟦X⟧ :=
  Classical.epsilon fun a : A⟦X⟧ => ∀ᶠ x : C in 𝓝 0, HasSum (fun n => x ^ n • a.coeff n) (f (γ.pt x))

section
variable {ν σ k Γ : Type} [Fintype ν] [DecidableEq ν] (t) (V : MatRep K.fixingSubgroup ν C)

def InPos (χ : Chars 𝒯.G C) (z : K.fixingSubgroup → ν → C) : Prop := (z ∈ Blk.cocycles fun g => (χ (𝒯.π g) : C) • V g) ∧
  ∀ ρ : Blk.ContinuousWeilRep K C ν, (∀ w, (χ (𝒯.π (weilToGalois w)) : C) • V (weilToGalois w) = ρ w) → Blk.ofGal ρ z ∈ Blk.pos ρ 0 t

variable (m) in
structure IsExps (Fr : Blk.Frame K) (w : ν → ℤ) (e : Chars 𝒯.G C → cmType K t × ν → K.fixingSubgroup → ν → C) : Prop where
  hol : ∀ a g i, HolOn (𝒯.hyp t C m) (e · a g i)
  pos : ∀ χ ∈ 𝒯.hyp t C m, ∀ a, InPos t V χ (e χ a)
  tri : ∀ χ a g i, w i < w a.2 → e χ a g i = 0
  diag : ∀ χ ∈ 𝒯.hyp t C m, ∀ (a : cmType K t × ν) (δ : Kˣ →ₜ* Cˣ), (∀ s, (δ (recip s) : C) = χ (𝒯.π (weilToGalois s)) * V (weilToGalois s) a.2 a.2) →
    CharacterCase.cl δ (e χ a · a.2) = Fr.exp δ a.1

variable {t} (𝔈) in
def Path.IsLim (γ : Path 𝒯 t C m) (c : Form K.fixingSubgroup ν C⟦X⟧) : Prop := ∃ (s : Finset _) (h : Chars 𝒯.G C → Form K.fixingSubgroup ν C),
  (∀ χ, (h χ).support ⊆ s) ∧ (∀ a, HolOn (𝒯.hyp t C m) (h · a) ∧ c a = γ.jet (h · a)) ∧ ∀ᶠ y in 𝒯.far 𝔈 t C m, ∀ z, InPos t V y.2 z → (h y.2).val z = 0

def grRank [Group Γ] [TopologicalSpace Γ] [Field k] [LT ν] (f : Λ →+* k) (r : MatRep Γ ν Λ) (c : σ → Form Γ ν k) (i : ν) : ℕ :=
  Set.finrank k ((fun z : Γ → ν → k => (z · i)) '' {z | z ∈ Submodule.span k (Set.range fun (z : contCocycles Λ r.lin ∅) g => f ∘ z.1 g) ∧
    (∀ s, (c s).val z = 0) ∧ ∀ g j, i < j → z g j = 0})
end

variable (C) in
def IsFin [CommRing A] [Algebra C A] (ι : Λ →+* A) (I : Ideal Λ) : Prop :=
  ∃ (O : Type) (_ : CommRing O) (_ : IsCNL O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (i : O →+* Λ) (e : O →+* C),
    ι.comp i = (algebraMap C A).comp e ∧ ((Ideal.Quotient.mk I).comp i).Finite

variable [Algebra (Z2 p) Λ] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] (j : CompletedUnramifiedIntegers p K →+* Λ)

structure IsCoefficientCompatiblePoint (ι : Λ →+* A) : Prop extends IsPt p ι where
  wi : ∀ a, ι (j a) = algebraMap ℂ_[p] A a

abbrev ctr {R : Type} [CommRing R] (ι : Λ →+* R⟦X⟧) : Λ →+* R := PowerSeries.constantCoeff.comp ι

structure IsArc (ι : Λ →+* C⟦X⟧) : Prop extends IsPt p (ctr ι) where
  wi : ∀ a, ι (j a) = .C (algebraMap ℂ_[p] C a)
  fin : IsFin C ι (RingHom.ker (ctr ι))

variable (M : Loc.Model 𝔈 K) (w : Fin N → ℤ) (ω : Λ) (θ : 𝒯.E.𝔸 Λ)

variable (t m) in
def Ext (ι : Λ →+* A) (g : Chars 𝒯.G C → C) (f : Chars 𝒯.G C → A) : Prop := HolOn (𝒯.hyp t C m) g ∧ HolOn (𝒯.hyp t C m) f ∧
  ∃ b l c, (∀ σ ∈ cmType K t, b ≤ m σ) ∧ An.IsScal C M 𝒯.S t b ι l c (An.ref Λ w) ∧ (l * θ).IsOver ∧ ∀ᶠ y in 𝒯.far 𝔈 t C m,
    f y.2 = g y.2 • (((y.2 (𝒯.S.π primeUnit₂) : C) ^ N • ι ω) ^ (y.1.n / 2) * c y.1 * 𝒯.E.val ι (l * θ) y.2)

variable (t m) in
def ArcExt (ι : Λ →+* C⟦X⟧) (f : ℕ → Chars 𝒯.G C → C) : Prop := (∀ k, HolOn (𝒯.hyp t C m) (f k)) ∧
  ∀ (A : FiniteBanachAlgebra C) (q : C⟦X⟧ →ₐ[C] A), Ext t m M w ω θ (q.toRingHom.comp ι) 1 fun χ => q (.mk (f · χ))

def HasOrderLEAlong (ι : Λ →+* C) (γ : Path 𝒯 t C m) (k : ℕ) : Prop := ∃ g f, Ext t m M w ω θ ι g f ∧ g γ.χ ≠ 0 ∧ ¬ PowerSeries.X ^ (k + 1) ∣ γ.jet f

variable (m) in
structure IsCentre (η : 𝒯.G →* Λˣ) : Prop where
  small : ∀ g, (η g).1 - 1 ∈ maximalIdeal Λ
  type : ∀ (u : Kˣ) (a : CompletedUnramifiedIntegers p K), ‖(u : K)‖ = 1 → a.1 = Blk.mono m u → (η (𝒯.S.π u)).1 = j a

variable (t) (b : ℤ)

structure Continues : Prop where
  ext : ∀ m, (∀ σ ∈ cmType K t, b ≤ m σ) → ∀ (C : CompleteFieldOverPadicComplex p) (A : FiniteBanachAlgebra C) (ι : Λ →+* A), IsCoefficientCompatiblePoint j ι → ∃ f, Ext (C := C) t m M w ω θ ι 1 f
  isOpen : ∀ m, (∀ σ ∈ cmType K t, b ≤ m σ) → ∀ η : 𝒯.G →* Λˣ, IsCentre m j η → ∀ d k, ∃ J : Ideal Λ, 
    ∀ (C : CompleteFieldOverPadicComplex p) (A : FiniteBanachAlgebra C) (ι : Λ →+* A) (γ : Path 𝒯 t C m) f, IsCoefficientCompatiblePoint j ι → γ.toDir = d → (∀ g, ι (η g) = algebraMap C A (γ.χ g)) →
      Ext (C := C) t m M w ω θ ι 1 f → (PowerSeries.X ^ (k + 1) ∣ γ.jet f ↔ J ≤ RingHom.ker ι)

variable (C) in
def CompZero (𝔰 : Emb p K) (ι : Λ →+* A) (δ : K.fixingSubgroup → A) : Prop := ∀ m (γ : Path 𝒯 t C m), (∀ σ ∈ cmType K t, b ≤ m σ) → IsComp t m 𝔰 (w 0) →
  (∀ s, (γ.χ (𝒯.π (weilToGalois s)) : C) • δ (weilToGalois s) = algebraMap ℂ_[p] A (Blk.mono (m · + w ⊤) (recip s))) → ∃ f, Ext t m M w ω θ ι 1 f ∧ f γ.χ = 0

def IsExact {σ : Type} (δ : 𝒯.G →* Λˣ) (k : ℤ) (c : σ → Form K.fixingSubgroup Unit (𝒯.E.𝔸 Λ)) (β : 𝒯.E.𝔸 Λ) : Prop :=
  ∃ (_ : IsLocalHom j) (h : _) (Fr : Blk.Frame K) (D : Blk.Bd Fr) (κ : _) (V : Vec.Vectors M .one) (b : _) (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr K))
    (e : σ ≃ cmType K !t) (φ : Vec.lat K Λ .one), CharacterCase.Scales Fr 𝔈.toRoots κ ∧ CharacterCase.IsPair D κ V 𝒯.S b ∧ φ.1 = (Vec.cpt K 1).indicator 1 ∧
    (∀ i g, c i (g, ()) = 𝒯.E.twist δ h (𝒯.E.spec j (H.c (e i) g))) ∧
    ∀ α, β * 𝒯.E.twist δ h (𝒯.E.spec j (b t) * V.a 𝒯.S Λ t φ α) = EF.Op.mu M t 𝒯.S Λ (algebraMap Λ _ ∘ An.ref Λ ![k]) α

end ArtinAllFields.EF.Companions₂
