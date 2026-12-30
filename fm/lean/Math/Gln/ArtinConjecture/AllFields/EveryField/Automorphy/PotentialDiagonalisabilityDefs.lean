import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamiliesDefs
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def IsCrys (𝒦 : PField p) (m : PadicAbsoluteGaloisGroup₂ p → Fin n → ℤ) (V : PadicHodge.LRep p n) : Prop :=
  PadicHodge.Crys 𝒦.fixingSubgroup V ∧ ∀ γ, PadicHodge.HasHT 𝒦.fixingSubgroup V γ (Finset.univ.val.map (m γ))

variable (C : Const p) (w : ℕ)
open Classical in
def hodge (γ : PadicAbsoluteGaloisGroup₂ p) (i : Fin C.N) : ℤ := -C.h i - if i = 0 ∧ γ (C.B.j C.B.root) = C.B.j C.B.root then (w : ℤ) else 0

structure Unbroken (𝒦 : PField p) (V : PadicHodge.LRep p C.N) : Prop where
  root : C.B.j C.B.root ∈ 𝒦
  crys : IsCrys 𝒦 (hodge C w) V
  slope : ∃ f A, EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦.fixingSubgroup f ∧ EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦.fixingSubgroup V f A ∧ ∀ s ≤ A.charpoly.roots, 0 < s.card → s.card < C.N →
    ‖s.prod‖ ^ 2 < (p : ℝ) ^ ((f : ℤ) * (w + 2 * ∑ i : Fin C.N with i.val < s.card, C.h i))

def Connects (𝒦 : PField p) (m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ) (V V' : PadicHodge.LRep p (n + 1)) : Prop :=
  ∀ E₀ : PField p, FiniteDimensional ℚ_[p] E₀ → ∃ E ≥ E₀, ∃ (B : Dom E) (ρ : 𝒦.fixingSubgroup → Gal.Mat n B), IsLift ρ ∧
    (∀ b : B.Pt, ∃ U, IsCrys 𝒦 m U ∧ ∀ s, (ρ s).map b.f = U s) ∧ ∀ U ∈ ({V, V'} : Set _), ∃ b : B.Pt, ∀ s, (ρ s).map b.f = (U s).val

def PlainPotentiallyDiagonalisable : Prop := ∀ (𝒦 : PField p) (V V' : PadicHodge.LRep p C.N), Plain 𝒦 → Unbroken C w 𝒦 V → Unbroken C w 𝒦 V' →
  IsLiftQ (fun s : 𝒦.fixingSubgroup => (V s).val) → IsLiftQ (fun s : 𝒦.fixingSubgroup => (V' s).val) →
  ∃ 𝒦', IsGaloisTower₂ 𝒦 𝒦' ∧ Plain 𝒦' ∧ Connects 𝒦' (hodge C w) V V'

structure KPlain (𝒦 : PField p) : Prop extends Plain 𝒦 where
  kummer : ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s 0 ∧ PadicHodge.σF s (PadicHodge.pb p) = PadicHodge.pb p ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ epsL s - 1

end ArtinAllFields.EF.EveryFieldAutomorphy
