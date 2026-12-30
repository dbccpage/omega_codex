import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.CochainLinearForms
open ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}

theorem fin_lt_top_of_ne {j : Fin N} (h : j ≠ ⊤) : j < ⊤ := lt_of_le_of_ne le_top h

section
variable {V : MatRep K.fixingSubgroup (Fin N) C} {w : Fin N → ℤ} (o : IsOrd V w) (anti : StrictAnti w)
include o anti

theorem last_row_eq_zero_of_ne_top (g : K.fixingSubgroup) {j : Fin N} (hj : j ≠ ⊤) : V g ⊤ j = 0 := o.tri g ⊤ j (anti (fin_lt_top_of_ne hj))

theorem last_mulVec (g : K.fixingSubgroup) (v : Fin N → C) : (V g *ᵥ v) ⊤ = V g ⊤ ⊤ * v ⊤ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⊤ (fun j _ hj => by rw [last_row_eq_zero_of_ne_top o anti g hj, zero_mul]) (by simp)]

theorem last_diagonal_entry_mul (g h : K.fixingSubgroup) : V (g * h) ⊤ ⊤ = V g ⊤ ⊤ * V h ⊤ ⊤ := by
  rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single ⊤ (fun j _ hj => by rw [last_row_eq_zero_of_ne_top o anti g hj, zero_mul]) (by simp)]

end

def lastDiagonalCharacter {V : MatRep K.fixingSubgroup (Fin N) C} {w : Fin N → ℤ} (o : IsOrd V w) (anti : StrictAnti w) (χ : Chars 𝒯.G C) :
    K.fixingSubgroup →ₜ* Matrix Unit Unit C where
  toFun g := Matrix.of fun _ _ => (χ (𝒯.π g) : C) * V g ⊤ ⊤
  map_one' := by ext i j; simp
  map_mul' g h := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]
    rw [last_diagonal_entry_mul o anti, map_mul, map_mul, Units.val_mul]; ring
  continuous_toFun := continuous_pi fun _ => continuous_pi fun _ => (RigidExponentials.cont χ).mul (o.cont.matrix_elem ⊤ ⊤)

section
variable {V : MatRep K.fixingSubgroup (Fin N) C} {w : Fin N → ℤ} (o : IsOrd V w) (anti : StrictAnti w) (χ : Chars 𝒯.G C)
include o anti

theorem lastDiagonalCharacter_apply (g : K.fixingSubgroup) (i j : Unit) : lastDiagonalCharacter o anti χ g i j = (χ (𝒯.π g) : C) * V g ⊤ ⊤ := rfl

theorem last_cob (v : Fin N → C) (g : K.fixingSubgroup) :
    cob (𝒯 := 𝒯) V χ v g ⊤ = ((χ (𝒯.π g) : C) * V g ⊤ ⊤ - 1) * v ⊤ := by
  simp only [cob, tw, Pi.sub_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, last_mulVec o anti]; ring

theorem last_coordinate_mem_cocycles {z : K.fixingSubgroup → Fin N → C} (hz : z ∈ Blk.cocycles (tw (𝒯 := 𝒯) V χ)) :
    (fun g (_ : Unit) => z g ⊤) ∈ Blk.cocycles (lastDiagonalCharacter o anti χ) := by
  refine ⟨continuous_pi fun _ => (continuous_apply ⊤).comp hz.1, fun g h => ?_⟩
  funext i
  have e := congrFun (hz.2 g h) ⊤
  simp only [tw, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, last_mulVec o anti] at e
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, lastDiagonalCharacter_apply]
  rw [e]; ring
end

theorem ofGal_sum {R n ι' : Type} [NormedCommRing R] [Algebra (Blk.Unr p) R] [Blk.Coef p R] [Fintype n] [DecidableEq n]
    {r : K.fixingSubgroup →ₜ* Matrix n n R} {ρ : Blk.ContinuousWeilRep K R n} (h : ∀ w, r (weilToGalois w) = ρ w) (s : Finset ι') (a : ι' → R)
    (z : ι' → K.fixingSubgroup → n → R) (hz : ∀ i, z i ∈ Blk.cocycles r) :
    Blk.ofGal ρ (∑ i ∈ s, a i • z i) = ∑ i ∈ s, a i • Blk.ofGal ρ (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Blk.ofGal_eq_zero h (zero_mem _)).2 ⟨0, fun g => by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Blk.ofGal_add h (Submodule.smul_mem _ _ (hz i))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hz j)), Blk.ofGal_smul h (hz i), ih]

end ArtinAllFieldsProofs.CochainLinearForms
