import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.FiniteModel
import Gln.ArtinConjecture.GaloisFields.Families.FreeLimit.ReductionRelations
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KonigRetractReduction
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n j cc : ℕ}
  {F : FinMod D c W0 n j cc} {C : Cx D c (RamifiedHeckeFunction D c W0)}

set_option maxHeartbeats 800000 in
theorem topK_red (hH : HomotopyReducesModIdeal) (hS : RedSurj) (hL : LimTopW) (hT : TwAt D c W0 n (aFree D c n j) cc)
    (k : ℕ) (e : FiniteModelRetractData F C (aK D c n j k) (freeIdeal_le_indexedIdeal D c n j k))
    (e' : FiniteModelRetractData F C (aK D c n j (k + 1)) (freeIdeal_le_indexedIdeal D c n j (k + 1)))
    (hr : e.RedTo (aK_succ_le_aK D c n j k) e') (he' : e'.CommutesWithReducedHeckeOperators) : e.CommutesWithReducedHeckeOperators := by
  intro w kk ψ0 ψ h0 _ hc
  obtain ⟨ψ', hψ'T, hψ'S, hψ'0⟩ := hL B D c W0 n j cc w kk ψ0 hT h0
  obtain ⟨H⟩ := he' w kk ψ0 (ψ' (k + 1)) h0 (hψ'T (k + 1)) (hψ'0 (k + 1))
  have heq : ∀ q y', ((cochainMapOfHom D ψ).f q).hom y' = ((cochainMapOfHom D (ψ' k)).f q).hom y' := by
    intro q y'
    obtain ⟨y, hy⟩ := hS B D c W0 n j cc k hT q y'
    exact ArtinGaloisProofs.FreeComplexLimit.relC_unique W0 cc _ (hc q y' y hy) (hψ'0 k q y' y hy)
  refine ⟨(hH B D c W0 C n j cc F _ _ (freeIdeal_le_indexedIdeal D c n j (k + 1)) (aK_succ_le_aK D c n j k) _ _
    (C.opA n (aK D c n j k) _ (C.opT_isChain n (T D c n w (kk.val + 1))) ≫ e.i)
    (e.i ≫ F.a _ (freeIdeal_le_indexedIdeal D c n j k) ≫ cochainMapOfHom D ψ ≫ F.b _ (freeIdeal_le_indexedIdeal D c n j k)) ?_ ?_ H).choose⟩
  · intro q x' x hx
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    exact hr.1 q _ _ (ArtinGaloisProofs.FreeComplexLimit.relB_opA C _ _ _ q hx)
  · intro q x' x hx
    have h1 := hr.1 q x' x hx
    have h2 := F.ra _ _ (freeIdeal_le_indexedIdeal D c n j (k + 1)) (aK_succ_le_aK D c n j k) q _ _ h1
    have h3 := hψ'S k q _ _ h2
    have h4 := F.rb _ _ (freeIdeal_le_indexedIdeal D c n j (k + 1)) (aK_succ_le_aK D c n j k) q _ _ h3
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [heq]
    exact h4

theorem main (hFin : RetFFin) (hRed : RetFRed) (hH : HomotopyReducesModIdeal) (hS : RedSurj) (hL : LimTopW) (hAK : AugmentedPowerIdealsOpen)
    (hOF : OpenFin) (hT : TwAt D c W0 n (aFree D c n j) cc)
    (hex : ∀ k, ∃ e : FiniteModelRetractData F C (aK D c n j k) (freeIdeal_le_indexedIdeal D c n j k), e.CommutesWithReducedHeckeOperators) :
    ∃ e : ∀ k, FiniteModelRetractData F C (aK D c n j k) (freeIdeal_le_indexedIdeal D c n j k),
      (∀ k, (e k).CommutesWithReducedHeckeOperators) ∧ ∀ k, (e k).RedTo (aK_succ_le_aK D c n j k) (e (k + 1)) := by
  let X : ℕ → Type := fun k => {e : FiniteModelRetractData F C (aK D c n j k) (freeIdeal_le_indexedIdeal D c n j k) // e.CommutesWithReducedHeckeOperators}
  have hred : ∀ k (e' : X (k + 1)), ∃ e : X k, e.1.RedTo (aK_succ_le_aK D c n j k) e'.1 := by
    intro k e'
    obtain ⟨e, he⟩ := hRed B D c W0 C n j cc F _ _ (freeIdeal_le_indexedIdeal D c n j (k + 1)) (aK_succ_le_aK D c n j k) e'.1
    exact ⟨⟨e, topK_red hH hS hL hT k e e'.1 he e'.2⟩, he⟩
  let f : ∀ k, X (k + 1) → X k := fun k e' => (hred k e').choose
  let G : ℕᵒᵖ ⥤ Type := Functor.ofOpSequence (X := X) (fun k => TypeCat.ofHom (f k))
  have hfinX : ∀ k, Finite (X k) := fun k => by
    have := (hFin B D c W0 C n j cc F (aK D c n j k) (freeIdeal_le_indexedIdeal D c n j k)
      ((hOF B D c n _ (hAK B D c n j k)).2)).1
    exact Subtype.finite
  have hneX : ∀ k, Nonempty (X k) := fun k => by
    obtain ⟨e, he⟩ := hex k
    exact ⟨⟨e, he⟩⟩
  have : ∀ k : ℕᵒᵖ, Finite (G.obj k) := fun k => hfinX k.unop
  have : ∀ k : ℕᵒᵖ, Nonempty (G.obj k) := fun k => hneX k.unop
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system G
  let t : ∀ k, X k := fun k => s (Opposite.op k)
  refine ⟨fun k => (t k).1, fun k => (t k).2, fun k => ?_⟩
  have h1 := hs (homOfLE (Nat.le_add_right k 1)).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at h1
  have h3 : t k = f k (t (k + 1)) := h1.symm
  show FiniteModelRetractData.RedTo _ (t k).1 (t (k + 1)).1
  rw [h3]
  exact (hred k (t (k + 1))).choose_spec
end ArtinGaloisProofs.KonigRetractReduction
