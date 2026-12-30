import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElement
noncomputable section
namespace ArtinAllFields.EF.MC.GreenLemmaOverField
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Gal
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {ι Λ A Q k : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [CommRing A] [CommRing Q] [Field k] {ρ : MatRep F.G ι Λ} {S T : F.Lev} {g : F.G} {q : F.Prime}
variable (ρ S T g q)

def IsGreen (f : Λ →+* A) (c : Conds B F ι A) (e w : ι → A) : Prop := letI := f.toAlgebra
  ∃ z ∈ tames T, ∃ b ∈ ρ.H1 Λ (T.set ∪ q.place.prime F.G) (tames T) A,
    (∀ i, (c.glue i).val (fun g => b (z, g • z)) = 0) ∧ b (z, tau q • z) = e ∧ b (z, frob q • z) = w

structure Adm : Prop where
  deep : Deep q
  out : q ∉ T.primes
  cl : T.toCl (frob q) = T.toCl g
  conj : ∀ (G : Type) [Group G] [Finite G] (f : F.G →* G), IsPGroup p G → IsLocallyConstant f → inertiaOff F.G S.set ≤ f.ker → IsConj (f (frob q)) (f g)

structure Centre (f : Λ →+* k) (c : Conds B F ι k) : Prop where
  isRep : ρ.IsRep Λ T.set
  le : S ≤ T
  ne : (tames T).Nonempty
  reg : IsReg B f ρ
  cond : ∀ v, IsCond f (cpt ρ v) (c v)
  xi : xi f ρ T c ≠ 0
  irr : Submodule.span k (Set.range (ρ.map f)) = ⊤
  scalar : ∃ s ∈ inertiaOff F.G S.set, ∃ a : k, (ρ s).map f = a • 1 ∧ a ^ 2 ≠ 1
  eps : F.ε g = 1
  simple : ((ρ g).map f).charpoly.derivative.eval 1 ≠ 0

end ArtinAllFields.EF.MC.GreenLemmaOverField
