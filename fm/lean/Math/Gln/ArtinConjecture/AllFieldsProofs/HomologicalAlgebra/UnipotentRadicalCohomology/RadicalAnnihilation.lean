import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.KoszulCohomologyStatements
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.KoszulEquivariance
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosQ
namespace ArtinAllFieldsLemmas.RadicalAnnihilation₂

section coc
variable {T ℳ κ δ : Type} [CommRing T] [Algebra ℂ T] [Group ℳ] [Fintype κ] [LinearOrder κ] [Fintype δ]
  [DecidableEq δ] {L : ArithmeticGroupCohomology.Level ℂ ℳ} (a : L.Act T) (U : (κ → ℝ) → Matrix δ δ ℂ) (i : ℕ)

def Z : Submodule ℂ (Finset κ × δ → ℂ) where
  carrier := {v | Deg i v ∧ (koszulDifferentialMatrix U).mulVec v = 0}
  add_mem' {v w} hv hw := ⟨fun S r h => by simp [hv.1 S r h, hw.1 S r h], by
    rw [Matrix.mulVec_add, hv.2, hw.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, Matrix.mulVec_zero _⟩
  smul_mem' c v hv := ⟨fun S r h => by simp [hv.1 S r h], by rw [Matrix.mulVec_smul, hv.2, smul_zero]⟩

theorem transl_in {N : Type} [AddCommGroup N] [Module ℂ N] (P : Submodule ℂ N) (t : MonoidAlgebra ℂ ℳ)
    (f : ℳ → N) (hf : ∀ x, f x ∈ P) (g : ℳ) : ArithmeticGroupCohomology.transl N t f g ∈ P := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => rw [map_add]; exact P.add_mem hs ht
  | single h c => rw [ArithmeticGroupCohomology.transl_single]; exact P.smul_mem c (hf _)

def CocycleValuedFunctions : Submodule T (ArithmeticGroupCohomology.Fn a (Finset κ × δ → ℂ)) where
  carrier := {F | ∀ x, F.val x ∈ Z U i}
  add_mem' hF hG x := (Z U i).add_mem (hF x) (hG x)
  zero_mem' _ := (Z U i).zero_mem
  smul_mem' t F hF x := by rw [ArithmeticGroupCohomology.Fn.smul_val]; exact transl_in (Z U i) _ _ hF x

end coc

theorem deg_act {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ]
    (A : Matrix κ κ ℝ) (B : Matrix δ δ ℂ) (i : ℕ) (v : Finset κ × δ → ℂ) (hv : Deg i v) :
    Deg i ((Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam A)) B).mulVec v) := by
  intro S r hS
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
  refine Finset.sum_eq_zero fun Tc _ => ?_
  obtain ⟨T, c⟩ := Tc
  by_cases h : T.card = S.card
  · rw [hv T c (h ▸ hS), mul_zero]
  · simp [UnitaryBaseChange.Lam, h]

theorem two_onto {T X Y Y' : Type} [CommRing T] [AddCommGroup X] [Module T X] [AddCommGroup Y] [Module T Y]
    [AddCommGroup Y'] [Module T Y'] (P : Submodule T X) (f : X →ₗ[T] Y) (g : X →ₗ[T] Y')
    (hf : ∀ y, ∃ x ∈ P, f x = y) (hg : ∀ y, ∃ x ∈ P, g x = y) (h : ∀ x ∈ P, (f x = 0 ↔ g x = 0)) :
    ∃ φ : Y ≃ₗ[T] Y', ∀ x ∈ P, φ (f x) = g x := by
  choose s hs hfs using hf
  have key : ∀ x ∈ P, g (s (f x)) = g x := by
    intro x hx
    rw [← sub_eq_zero, ← map_sub, ← h _ (P.sub_mem (hs _) hx), map_sub, hfs, sub_self]
  let φ : Y →ₗ[T] Y' :=
    { toFun := fun y => g (s y)
      map_add' := fun y y' => by
        have := key _ (P.add_mem (hs y) (hs y'))
        simpa only [map_add, hfs] using this
      map_smul' := fun t y => by
        have := key _ (P.smul_mem t (hs y))
        simpa only [map_smul, hfs, RingHom.id_apply] using this }
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    rw [← hfs y]
    exact (h _ (hs y)).2 hy
  have surj : Function.Surjective φ := by
    intro y
    obtain ⟨x, hx, rfl⟩ := hg y
    exact ⟨f x, key x hx⟩
  exact ⟨LinearEquiv.ofBijective φ ⟨inj, surj⟩, key⟩

end ArtinAllFieldsLemmas.RadicalAnnihilation₂

open ArtinAllFieldsLemmas.RadicalAnnihilation₂ in
set_option backward.isDefEq.respectTransparency false in
theorem ArtinAllFieldsProofs.P3_11.cutNKill_holds : ArtinAllFieldsProofs.P3_11.CutNKill := by
  unfold ArtinAllFieldsProofs.P3_11.CutNKill ArtinAllFieldsProofs.P3_11.QuotientCohomologyAnnihilation
  intro hN hF T Q M 𝒬 ℳ κ δ δ' _ _ _ _ _ _ _ _ _ _ _ _ ι ι' π σ p K W ad u U W' W'' z a a' t i b hA hW' ha hM hkill x
  obtain ⟨ψ, ψsurj, ψker, ψeq⟩ := hN T Q M 𝒬 ℳ κ δ ι ι' π σ p K W ad u U W' a a' i hA hW' ha
  obtain ⟨ζ, -, ζsurj, ζker, ζeq⟩ := hF T M ℳ κ δ δ' ι' (K.map p) a' U W' i W'' z hM
  obtain ⟨-, hcomm⟩ := ArtinAllFieldsProofs.P3_11.kosEqv_holds Q M 𝒬 ℳ κ δ ι ι' π σ p K W ad u U W' hA hW'
  obtain ⟨φ, hφ⟩ := two_onto (CocycleValuedFunctions a' U i) ψ ζ ψsurj ζsurj fun F hx => (ψker F hx).trans (ζker F hx).symm
  have hρ : ∀ m (F : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)), F ∈ CocycleValuedFunctions a' U i →
      ((AutomorphicCohomology.coefficientModule a' (AutomorphicCohomology.matRep W') ι').ρ m F : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)) ∈ CocycleValuedFunctions a' U i := by
    intro m F hF' g
    show (W' m).mulVec (F.val _) ∈ Z U i
    refine ⟨?_, ?_⟩
    · rw [hW' m]; exact deg_act _ _ i _ (hF' _).1
    · rw [Matrix.mulVec_mulVec, ← hcomm m, ← Matrix.mulVec_mulVec, (hF' _).2, Matrix.mulVec_zero]
  let e : Q ⧸ π.ker ≃* M := QuotientGroup.quotientKerEquivOfSurjective π fun m => ⟨σ m, hA.sec m⟩
  have hint : ∀ γ y, φ ((ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep π.ker (AutomorphicCohomology.coefficientModule a (AutomorphicCohomology.matRep W) ι) i).ρ γ y) =
      (AutomorphicCohomology.coefficientModule a' (AutomorphicCohomology.matRep W'') ι').ρ (e γ) (φ y) := by
    intro γ y
    induction γ using QuotientGroup.induction_on with
    | H q =>
      obtain ⟨F, hFZ, rfl⟩ := ψsurj y
      exact (congrArg φ (ψeq q F hFZ)).symm.trans
        ((hφ _ (hρ (π q) F hFZ)).trans ((ζeq (π q) F hFZ).trans
          (congrArg ((AutomorphicCohomology.coefficientModule a' (AutomorphicCohomology.matRep W'') ι').ρ (π q)) (hφ F hFZ).symm)))
  obtain ⟨E⟩ := AutomorphicCohomology.cohIso_holds.1 T (Q ⧸ π.ker) M e (ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep π.ker (AutomorphicCohomology.coefficientModule a (AutomorphicCohomology.matRep W) ι) i)
    (AutomorphicCohomology.coefficientModule a' (AutomorphicCohomology.matRep W'') ι') φ hint b
  apply E.injective
  rw [map_smul, map_zero]
  exact hkill (E x)
