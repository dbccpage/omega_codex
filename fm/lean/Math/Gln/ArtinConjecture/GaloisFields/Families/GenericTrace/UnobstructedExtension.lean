import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.SpacesAtPoint
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.BoundaryPreservingTrace
open ArtinGalois.Fam ArtinGalois.Fam.F8t_gen ArtinGaloisProofs.F8F_rec ArtinGaloisProofs.f7_74
open DworkFamily.St (AbsGaloisRat)

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H)
variable {L : Type} [Field L] (y : bT D c →+* L)

def hR (i r : ℕ) (h : H) : Matrix (Fin r) (Fin r) L := matrixAtPointOfRanks y r r fun n => C.opH n h i

def gen (i r : ℕ) (j : H ⊕ {g : AbsGaloisRat // GalK D g}) : Matrix (Fin r) (Fin r) L :=
  Sum.elim (fun h => matrixAtPointOfRanks y r r fun n => C.opH n h i) (fun g => matrixAtPointOfRanks y r r fun n => C.opG n g.1 i) j

def SpR (i r : ℕ) : Prop := SpansEndomorphismsModulo (hR C y i r) (Submodule.span L (GeneralisedEigenvectorsOfRank C y i r)) (BoundariesOfRank C y i r)

def IvR (i r r' : ℕ) : Prop := HasInjectiveVanishingPolynomial (gen C y i r) (gen C y (i + 1) r') (Submodule.span L (GeneralisedEigenvectorsOfRank C y i r)) (BoundariesOfRank C y i r)
  (Submodule.span L (GeneralisedEigenvectorsOfRank C y (i + 1) r')) (BoundariesOfRank C y (i + 1) r')

theorem unobstructed_iff (β : ℕ) : C.IsUnobstructed₂ β y ↔
    ((∀ i < β, ¬ C.OccursInDegree i y) ∧ C.OccursInDegree β y ∧ SpR C y β (rankAtPoint y fun n => C.rk n β)) ∧
    (∀ g, GalK D g → InvAt g y) ∧
    IvR C y β (rankAtPoint y fun n => C.rk n β) (rankAtPoint y fun n => C.rk n (β + 1)) := by
  unfold Cx.IsUnobstructed₂ Cx.Simple SpR IvR SpansEndomorphismsModulo HasInjectiveVanishingPolynomial
  simp only [genEigenspace_rankAtPoint_eq, boundaries_rankAtPoint_eq, span_GE]
  exact Iff.rfl

theorem gen_bd (i : ℕ) (j : H ⊕ {g : AbsGaloisRat // GalK D g}) :
    ∀ x ∈ BoundariesOfRank C y i (rankAtPoint y fun n => C.rk n i), gen C y i (rankAtPoint y fun n => C.rk n i) j *ᵥ x ∈
      BoundariesOfRank C y i (rankAtPoint y fun n => C.rk n i) := by
  rw [boundaries_rankAtPoint_eq]
  intro x hx
  rcases j with h | g
  · exact chain_bd C y (T := fun n i => C.opH n h i) (fun n => C.opHc n h) hx
  · exact chain_bd C y (T := fun n i => C.opG n g.1 i) (fun n => C.opGc n g.1) hx

variable {k : Type} [Field k] [Algebra k L] (z : bT D c →+* k)

theorem gen_comp (i r : ℕ) :
    gen C ((algebraMap k L).comp z) i r = fun j => (gen C z i r j).map (algebraMap k L) := by
  funext j
  rcases j with h | g <;> rfl

theorem spanning_comp_algebraMap_iff (i r : ℕ) : SpR C ((algebraMap k L).comp z) i r ↔ SpR C z i r := by
  rw [SpR, SpR, span_GS_algebraMap_comp_eq_ext, BR_algebraMap_comp_eq_ext]
  exact spansEndomorphismsModulo_map (hR C z i r) _ _

theorem invertibility_comp_algebraMap_iff [CharZero k] (β : ℕ) :
    IvR C ((algebraMap k L).comp z) β (rankAtPoint z fun n => C.rk n β) (rankAtPoint z fun n => C.rk n (β + 1)) ↔
      IvR C z β (rankAtPoint z fun n => C.rk n β) (rankAtPoint z fun n => C.rk n (β + 1)) := by
  rw [IvR, IvR, span_GS_algebraMap_comp_eq_ext, span_GS_algebraMap_comp_eq_ext, BR_algebraMap_comp_eq_ext, BR_algebraMap_comp_eq_ext, gen_comp, gen_comp]
  exact hasInjectiveVanishingPolynomial_map _ _ _ _ _ _ (gen_bd C z β)

theorem unobstructed_comp_algebraMap_iff [CharZero k] (β : ℕ) : C.IsUnobstructed₂ β ((algebraMap k L).comp z) ↔ C.IsUnobstructed₂ β z := by
  rw [unobstructed_iff, unobstructed_iff, rankAtPoint_comp_fieldHom₂, rankAtPoint_comp_fieldHom₂, spanning_comp_algebraMap_iff, invertibility_comp_algebraMap_iff]
  simp only [occurs_comp_iff, InvAt, RingHom.coe_comp, Function.comp_apply, (algebraMap k L).injective.eq_iff]

theorem chain_comp (i : ℕ) {R : ℕ → Type} [∀ n, CommRing (R n)] (l : (∀ n, R n) →+* k)
    (U : ∀ n, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (R n)) :
    ChainAt C i ((algebraMap k L).comp z) (matrixFamilyImage ((algebraMap k L).comp l) _ _ U) ↔ ChainAt C i z (matrixFamilyImage l _ _ U) := by
  show (∀ x ∈ CyclesOfRank C ((algebraMap k L).comp z) i (rankAtPoint ((algebraMap k L).comp z) fun n => C.rk n i),
      matrixFamilyImage ((algebraMap k L).comp l) _ _ U *ᵥ x ∈
        CyclesOfRank C ((algebraMap k L).comp z) i (rankAtPoint ((algebraMap k L).comp z) fun n => C.rk n i)) ↔
    ∀ x ∈ CyclesOfRank C z i (rankAtPoint z fun n => C.rk n i), matrixFamilyImage l _ _ U *ᵥ x ∈ CyclesOfRank C z i (rankAtPoint z fun n => C.rk n i)
  rw [rankAtPoint_comp_fieldHom₂, ZR_algebraMap_comp_eq_ext]
  exact stable_map _ (matrixFamilyImage l _ _ U)

end ArtinGaloisProofs.BoundaryPreservingTrace
