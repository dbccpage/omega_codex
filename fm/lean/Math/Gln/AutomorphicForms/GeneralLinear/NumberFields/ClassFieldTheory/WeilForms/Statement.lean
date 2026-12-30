import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Statement
import Gln.GaussianModel.SteinbergRankThree.Shimura.Ideles.Defs
open NumberField Filter RamanujanSelberg Matrix
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Ideles (primeClass atFin)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
abbrev IC (E : Type) [Field E] [NumberField E] : Type := GaussianFoundations.Ideles.Class E
variable {K N E : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [Field E] [NumberField E] {p : Nat.Primes} {m : ℕ}
def inc (f : E →+* N) : IC E →ₜ* IC N := (Maass.Legs.ReciprocityClassField.ClassField.exists_class f).choose
def heckeCharacterSystem (χ : IC E →ₜ* Circle) : Sys E := ch fun v => χ (primeClass v)

structure Pre : Type 1 where
  W : Type
  [grp : Group W]
  [top : TopologicalSpace W]
  [tg : IsTopologicalGroup W]
  [t2 : T2Space W]
  gal : W →ₜ* GalQ
  a : ∀ {E : Type} [Field E] [NumberField E], (E →+* Qbar) → W → IC E
attribute [instance] Pre.grp Pre.top Pre.tg Pre.t2
namespace Pre
variable (F : Pre)
def act (w : F.W) (i : E →+* Qbar) : E →+* Qbar := (F.gal w : Qbar →+* Qbar).comp i
def H (i : E →+* Qbar) : Subgroup F.W := (⨅ x, MulAction.stabilizer GalQ (i x)).comap F.gal.toMonoidHom
def Over (i : N →+* Qbar) (w : F.W) (σ : Gal(N/K)) : Prop := ∀ x, i (σ x) = F.gal w (i x)
def Kills (i : E →+* Qbar) (w : F.W) : Prop := w ∈ F.H i ∧ F.a i w = 1
def pos (w : F.W) : ℝ := GaussianFoundations.Ideles.pos (F.a (algebraMap ℚ Qbar) w)
structure Ab (i : E →+* Qbar) : Prop where
  mul : ∀ w ∈ F.H i, ∀ w' ∈ F.H i, F.a i (w * w') = F.a i w * F.a i w'
  proper : IsProperMap fun w : F.H i => F.a i w
  onto : ∀ c, ∃ w ∈ F.H i, F.a i w = c
  ker : ∀ w, F.Kills i w ↔ w ∈ (⁅F.H i, F.H i⁆ : Subgroup F.W).topologicalClosure
  conj : ∀ y, ∀ w ∈ F.H i, F.a (F.act y i) (y * w * y⁻¹) = F.a i w
def Basic : Prop := Function.Surjective F.gal ∧ ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar), F.Ab i
structure Ok : Prop where
  basic : F.Basic
  artin : ∀ (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (i : N →+* Qbar), (∀ σ τ : Gal(N/K), σ * τ = τ * σ) →
    ∀ᶠ Q : Pl N in cofinite, ∀ w (σ : Gal(N/K)), F.Over i w σ → F.a (i.comp (algebraMap K N)) w = primeClass (Q.under (𝓞 K)) → IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K))) σ
  transfer : ∀ (E N : Type) [Field E] [NumberField E] [Field N] [NumberField N] (f : E →+* N) (i : N →+* Qbar) (y : (N →+* Qbar) → F.W), (∀ j, F.act (y j) i = j) →
    ∀ w ∈ F.H (i.comp f), inc f (F.a (i.comp f) w) = ∏ j : N →+* Qbar with j.comp f = i.comp f, F.a i ((y (F.act w j))⁻¹ * w * y j)
def IsWeil : Prop := F.Ok ∧ ∀ w, (∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar), F.Kills i w) → w = 1
def Keeps (F' : Pre) (θ : F.W → F'.W) : Prop := (∀ w, F'.gal (θ w) = F.gal w) ∧ ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar), ∀ w ∈ F.H i, F'.a i (θ w) = F.a i w
def IsLocal (e : Qbar →+* PadicAlgCl p) (d : ℕ) (w : F.W) : Prop := ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar) (v : Pl E), w ∈ F.H i → PlaceOf (e.comp i) v →
  ∃ x : (v.adicCompletion E)ˣ, F.a i w = (atFin v x : IC E) ∧ ‖x.val‖ = (((p : ℕ) : ℝ) ^ d)⁻¹
def Matches (R : Family) (e : Qbar →+* PadicAlgCl p) (g : LG p) (w : F.W) : Prop := (∀ x, e (F.gal w x) = g.1 • e x) ∧
  ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar) (χ : IC E →ₜ* Circle), w ∈ F.H i → (χ (F.a i w) : ℂ) = R (e.comp i) (heckeCharacterSystem χ) g
def MatchesInf (A : ArchFamily) (e : Qbar →+* ℂ) (g : RealWeilGroup) (w : F.W) : Prop := (∀ x, e (F.gal w x) = ac g (e x)) ∧
  ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar) (χ : IC E →ₜ* Circle), w ∈ F.H i → (χ (F.a i w) : ℂ) = A (e.comp i) (heckeCharacterSystem χ) g
def HasPlaces (R : Family) (A : ArchFamily) : Prop := (∀ e : Qbar →+* ℂ, ∃ l : RealWeilGroup →ₜ* F.W, ∀ g, F.MatchesInf A e g (l g)) ∧
  ∀ (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p), ∃ l : LG p →ₜ* F.W, ∀ g, F.Matches R e g (l g) ∧ ∀ d : ℕ, QuaternionForms.WeilGroup.deg g.1 = d → F.IsLocal e d (l g)

variable (D : Datum K N) (i : N →+* Qbar)
def WeilFormLGroup : Subgroup (D.L × F.W) where
  carrier := {G | F.Over i G.2 G.1.right}
  one_mem' x := by simp
  mul_mem' {G G'} h h' x := by simp [h _, h' x]
  inv_mem' {G} h x := (F.gal G.2).injective (by rw [← h _]; simp)
instance : TopologicalSpace (F.WeilFormLGroup D i) := .induced (fun G => (G.1.1.left, G.1.2)) inferInstance
variable {F D i}
def IsSatake (e : Qbar →+* PadicAlgCl p) (Q : Pl N) (G : F.WeilFormLGroup D i) : Prop := PlaceOf (e.comp i) Q ∧ (∃ a, D.Good Q a ∧ D.Cls Q a 1 G.1.1) ∧ F.IsLocal e (primeDegreeK (Q.under (𝓞 K))) G.1.2
def IsInertia (e : Qbar →+* PadicAlgCl p) (G : F.WeilFormLGroup D i) : Prop := G.1.1.left = 1 ∧ F.IsLocal e 0 G.1.2
def Val (R : Family) (e : Qbar →+* PadicAlgCl p) (g : LG p) (G : F.WeilFormLGroup D i) : Prop := D.Value R (e.comp i) g G.1.1 ∧ F.Matches R e g G.1.2
def ValInf (A : ArchFamily) (e : Qbar →+* ℂ) (g : RealWeilGroup) (G : F.WeilFormLGroup D i) : Prop := D.ValueInf A (e.comp i) g G.1.1 ∧ F.MatchesInf A e g G.1.2
structure IsLift (R : Family) (A : ArchFamily) (r : Param (F.WeilFormLGroup D i) m) (Y : RealIsobaricSum K) (γ : Sys K) : Prop where
  has : Has Y γ ∧ Y.rank = m
  sat : ∀ (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) Q G, IsSatake e Q G → ∀ b, Y.HasIsobaricSatakeParameters (Q.under (𝓞 K)) b ↔ b = (r G).val.charpoly.roots ∧ ∀ I, IsInertia e I → r I = 1
  fin : ∀ (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) g G, Val R e g G → R ((e.comp i).comp (algebraMap K N)) γ g = (r G).val.trace
  inf : ∀ e g G, ValInf A e g G → A ((e.comp i).comp (algebraMap K N)) γ g = (r G).val.trace
variable (F D i)
structure Lifts (R : Family) (A : ArchFamily) : Prop where
  satake : ∀ (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) Q a, PlaceOf (e.comp i) Q → D.Good Q a → ∃ G : F.WeilFormLGroup D i, IsSatake e Q G
  fin : ∀ (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p), ∃ l : CompletionLanglandsSubgroup ((e.comp i).comp (algebraMap K N)) →ₜ* F.WeilFormLGroup D i, ∀ g, Val R e (Subtype.val g) (l g)
  inf : ∀ (e : Qbar →+* ℂ) g, (Outer g → ComplexEmbedding.IsReal ((e.comp i).comp (algebraMap K N))) → ∃ G : F.WeilFormLGroup D i, ValInf A e g G
  lift : ∃ S : Subgroup (F.WeilFormLGroup D i), (∀ w ∈ F.H (i.comp (algebraMap K N)), ∃ G ∈ S, G.1.2 = w) ∧ ∀ (m : ℕ) (r : Param (F.WeilFormLGroup D i) m), ∃ Y γ, IsLift R A r Y γ ∧
    (Y.r = 1 ↔ 0 < m ∧ ∀ X : Matrix (Fin m) (Fin m) ℂ, (∀ G ∈ S, Commute X (r G).val) → ∃ c : ℂ, X = c • 1)
def Unbounded : Prop := ∀ (m : ℕ) (r : F.WeilFormLGroup D i →ₜ* GL (Fin m) ℂ),
  (∃ s : Multiset (ℝ × (d : ℕ) × Param (F.WeilFormLGroup D i) d), ∀ G, (r G).val.charpoly.roots = s.bind fun x => (x.2.2 G).val.charpoly.roots.map (· * (Real.exp (-x.1 * F.pos G.1.2) : ℂ))) ∧
  ∃ Y : RealIsobaricSum K, Y.rank = m ∧ (∀ᶠ v in cofinite, ∃ b, Y.HasIsobaricSatakeParameters v b) ∧ ∀ (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) Q G, IsSatake e Q G →
    ∀ b, Y.HasIsobaricSatakeParameters (Q.under (𝓞 K)) b ↔ b = (r G).val.charpoly.roots ∧ ∀ I, IsInertia e I → r I = 1
def ArtinWeil (R : Family) (A : ArchFamily) (i : K →+* Qbar) : Prop := ∀ (m : ℕ) (r : Param (F.H i) m), ∃ (Y : RealIsobaricSum K) (γ : Sys K), Has Y γ ∧ Y.rank = m ∧ (Y.r = 1 ↔ Schur r) ∧
  (∀ e g (w : F.H i), F.MatchesInf A e g w → A (e.comp i) γ g = (r w).val.trace) ∧ ∀ (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) (w : F.H i),
    (∀ g, F.Matches R e g w → R (e.comp i) γ g = (r w).val.trace) ∧
    ∀ v, PlaceOf (e.comp i) v → F.IsLocal e (primeDegreeK v) w → ∀ b, Y.HasIsobaricSatakeParameters v b ↔ b = (r w).val.charpoly.roots ∧ ∀ u : F.H i, F.IsLocal e 0 u → r u = 1
end Pre

def EndWeil : Prop := (∃ F : Pre, F.IsWeil) ∧ (∀ F F' : Pre, F.IsWeil → F'.IsWeil → ∃ θ : F.W ≃ₜ* F'.W, F.Keeps F' θ) ∧
  ∃ (R : Family) (A : ArchFamily), IsRec R ∧ (∀ (K : Type) [Field K] [NumberField K], IsArch (A (K := K))) ∧ ∀ F : Pre, F.IsWeil → F.HasPlaces R A ∧
    ∀ (K : Type) [Field K] [NumberField K], (∀ i : K →+* Qbar, F.ArtinWeil R A i) ∧
      ∀ (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N) (i : N →+* Qbar), F.Lifts D i R A ∧ F.Unbounded D i
def JoinWeil : Prop := AdelicTransferComparison.Transfers → EndWeil
end GeneralLinearForms.WeilForms
