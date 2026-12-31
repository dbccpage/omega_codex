import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Rings
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra
variable {p : ℕ} [Fact p.Prime] {G A : Type} [CommGroup G] [TopologicalSpace G] [CommRing A]

def Dense (P : (A →+* Ultra ℂ_[p]) → Prop) : Prop := ∀ a, (∀ x, P x → x a = 0) → a = 0

theorem Dense.mono {P Q : (A →+* Ultra ℂ_[p]) → Prop} (h : Dense P) (k : ∀ x, P x → Q x) : Dense Q :=
  fun a z => h a fun x hx => z x (k x hx)

variable [IsLocalRing A] [IsFiniteZpModule p G]

variable (p A) in
structure Pt where
  C : Coef p
  f : A →+* C.WW
  [loc : IsLocalHom f]

attribute [instance] Pt.loc

def Pt.x (y : Pt p A) : A →+* Ultra ℂ_[p] := y.C.WW.subtype.comp y.f

abbrev Pt.up (y : Pt p A) {C : Coef p} (h : y.C ≤ C) : Pt p A := ⟨C, (Coef.inclusionUltralimitRing h).comp y.f⟩

variable (E : Edge p G) (x : A →+* Ultra ℂ_[p])

def OverAt (Θ : E.𝔸 A) : Prop := ∃ y : Pt p A, y.x = x ∧ (E.spec y.f Θ).IsOver

def EqAt (Θ Θ' : E.𝔸 A) : Prop := ∃ y : Pt p A, y.x = x ∧ E.spec y.f Θ = E.spec y.f Θ'

open Classical in
def valAt {C : Type} [NormedField C] [NormedAlgebra C (Ultra ℂ_[p])] (Θ : E.𝔸 A) (χ : Chars G C) : Ultra ℂ_[p] :=
  if h : OverAt E x Θ then E.val h.choose.C.WW.subtype (E.spec h.choose.f Θ) χ else 0

def eul (P : Polynomial A) (g : G) : E.𝔸 A := algebraMap (Iwasawa A G) _ (Polynomial.aeval (Iwasawa.of A g) P)

def Regular (Θ : E.𝔸 A) : Prop :=
  ∀ F, Θ * F ∈ (maximalIdeal A).map (algebraMap A (E.𝔸 A)) → F ∈ (maximalIdeal A).map (algebraMap A (E.𝔸 A))

section
variable [IsNoetherianRing A] [PComplete p A] (Θ Θ' : Bool → E.𝔸 A)

def Sim : Prop := ∃ (b : Bool → E.units.𝔸 A) (u : Aˣ), b true * b false = algebraMap A _ u ∧ ∀ t, Θ' t = E.ofD A (b t) * Θ t


end

structure Sharp (z : Roots p ℂ_[p]) (δ : Bool → ℕ → Chars G ℂ_[p]) (Θ : Bool → E.𝔸 A)
    (V : Bool → ℕ → Chars G ℂ_[p] → Ultra ℂ_[p] → Prop) : Prop where
  overAt : ∀ t, OverAt E x (Θ t)
  val : ∃ (c : Bool → ℕ → Chars G ℂ_[p] → Ultra ℂ_[p]) (u : Ultra ℂ_[p]), ‖u‖ = 1 ∧ (∀ t j, Chars.SeesOnly E.D (c t j)) ∧
    ∀ η, IsOfFinOrder η → ∀ᶠ j : ℕ in atTop,
      let χ t i := E.θ z j.factorial * (δ t i * η)
      (∀ t i, V t j (χ t i) (c t j (χ t i) * valAt E x (Θ t) (χ t i))) ∧
        Tendsto (fun i => c true j (χ true i) * c false j (χ false i)) atTop (nhds u)

def IsLimit {C : Coef p} (Θs : ℕ → E.𝔸 C.Br) (Θ : E.𝔸 C.WW) : Prop :=
  ∃ (c m : ℕ) (bs : ℕ → ℕ → Iwasawa C.Br G) (b : ℕ → Iwasawa C.WW G), Bdry.HasExp c m Θ b ∧
    (∀ᶠ j in hyperfilter ℕ, Bdry.HasExp c m (Θs j) (bs j)) ∧
    ∀ k U g, HasLim (fun j => ((Iwasawa.proj U (bs j k)).coeff g).1) ((Iwasawa.proj U (b k)).coeff g).1

structure Coord where
  U : OpenSubgroup G
  fn : ∀ C : Coef p, E.𝔸 C.Br →ₗ[C.Br] C.Br
  spec : ∀ (C C' : Coef p) (h : C ≤ C') Θ, fn C' (E.spec (Coef.inclusionBreveRing h) Θ) = Coef.inclusionBreveRing h (fn C Θ)
  inv : ∀ (C : Coef p) Θ, ∀ g ∈ U, E.ℓ g = 1 → fn C ((E.univ C.Br g).1 * Θ) = fn C Θ

end ArtinSoluble.L.Fam
