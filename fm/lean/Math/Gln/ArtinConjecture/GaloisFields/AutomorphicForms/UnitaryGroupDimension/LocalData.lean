import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupDimension.PlaceRepresentatives
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical Matrix
open NumberField
open AutomorphicComparison (Rp)
noncomputable section
namespace ArtinGaloisProofs.UnitaryFormDimension
open DefiniteUnitaryGroup UnitaryBaseChange.UnitaryDescentAscent

section fam
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {S : Finset (AutomorphyLiftingStatement.Pl k)}

structure Dat (F : Frame (2 * n + 1) B (UnitaryLift.cA k) S) (κ : Type) [Fintype κ] [DecidableEq κ]
    (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) → κ → ℂ)) where
  hinv : ∀ g, ∀ f ∈ π, act UnitaryBaseChange.t1 g f ∈ π
  w₁ : AutomorphyLiftingStatement.Pl k
  h₁ : w₁ ∉ S
  hs₁ : AutomorphyLiftingStatement.conjPlace k w₁ ≠ w₁
  hSs : ∀ w ∈ S, AutomorphyLiftingStatement.conjPlace k w ≠ w
  T₁ : Finset (AutomorphyLiftingStatement.Pl k)
  Q : ∀ u : AutomorphyLiftingStatement.Pl k, Subgroup (LocalAlgebraAt B u)ˣ
  hT₁ : ∀ u, u ∈ T₁ ↔ u = w₁ ∨ (u ∈ S ∧ rep w₁ u = u)
  σ : ∀ w : AutomorphyLiftingStatement.Pl k, Rp (AutomorphicComparison.GLv (Fin (2 * n + 1)) w)
  hσ : ∀ w (hw : w ∉ S), AutomorphyLiftingStatement.conjPlace k w ≠ w → Comp UnitaryBaseChange.t1 π (F.ψ w hw) (σ w)
  schurSplit : ∀ w, w ∉ S → AutomorphyLiftingStatement.conjPlace k w ≠ w → IsSchurIrreducible (σ w)
  fdσ : ∀ w, w ∉ S → AutomorphyLiftingStatement.conjPlace k w ≠ w → ∀ J : Subgroup (AutomorphicComparison.GLv (Fin (2 * n + 1)) w),
    IsOpen (J : Set (AutomorphicComparison.GLv (Fin (2 * n + 1)) w)) → FiniteDimensional ℂ (UnitaryBaseChange.fx (σ w) J)
  Jv₁ : Subgroup (AutomorphicComparison.GLv (Fin (2 * n + 1)) w₁)
  levelLeIntegral : Jv₁ ≤ SymplecticTransfer.IntegralGLSubgroup w₁ (Fin (2 * n + 1))
  isOpenLevel : IsOpen (Jv₁ : Set (AutomorphicComparison.GLv (Fin (2 * n + 1)) w₁))
  hQ₁ : Q w₁ = Jv₁.comap (eψ F h₁).symm.toMonoidHom
  dS : AutomorphyLiftingStatement.Pl k → ℕ
  rS : ∀ w, (LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat (dS w) ℂ
  riS : ∀ w ∈ S, WeilDeligneTheory.Irred (rS w)
  jS : ∀ w, (Fin (dS w) → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) → κ → ℂ)
  jS0 : ∀ w ∈ S, jS w ≠ 0
  jSπ : ∀ w y, jS w y ∈ π
  jSh : ∀ w ∈ S, ∀ g ∈ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w, ∀ y, jS w (rS w (prG (UnitaryLift.cA k) w g) *ᵥ y) = act UnitaryBaseChange.t1 g (jS w y)
  hQS : ∀ w ∈ S, Q w = MaximalOrderUnits₂ F w ⊓ kerS (rS w)
  Z : UnitaryBaseChange.Fr k n B
  M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k B)
  Φ : M.Y →ₗ[ℂ] (UnitaryBaseChange.DefiniteUnitaryForms₃.GG k B → κ → ℂ)
  rz : UnitaryBaseChange.DefiniteUnitaryForms₃.IsFormRealisation M Φ
  σI : ∀ w : AutomorphyLiftingStatement.Pl k, Rp (UnitaryLift.LocalOddUnitary n (UnitaryLift.orb w))
  hlI : ∀ w (hc : AutomorphyLiftingStatement.conjPlace k w = w), UnitaryBaseChange.IsInertLocalComponent Z M (π.comap Φ) (UnitaryBaseChange.AdelicMatching.orb_inert hc) (σI w)
  schurInert : ∀ w, AutomorphyLiftingStatement.conjPlace k w = w → IsSchurIrreducible (σI w)
  fdI : ∀ w (hc : AutomorphyLiftingStatement.conjPlace k w = w), FiniteDimensional ℂ (UnitaryBaseChange.fx (σI w) ((F.K ⊓ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w).comap (iI Z hc)))
  v₀ : (RightTranslationRepresentation₃ π hinv).Y
  h0 : v₀ ≠ 0

variable {F : Frame (2 * n + 1) B (UnitaryLift.cA k) S} {κ : Type} [Fintype κ] [DecidableEq κ]
  {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) → κ → ℂ)} (D : Dat F κ π)

theorem Dat.notMem_places_of_conj_eq {p : AutomorphyLiftingStatement.Pl k} (hc : AutomorphyLiftingStatement.conjPlace k p = p) : p ∉ D.T₁ := fun h => by
  rcases (D.hT₁ p).1 h with rfl | ⟨hS, -⟩
  · exact D.hs₁ hc
  · exact D.hSs p hS hc

theorem Dat.ncT {p : AutomorphyLiftingStatement.Pl k} (ha : rep D.w₁ p = p) (hc : AutomorphyLiftingStatement.conjPlace k p ≠ p) : AutomorphyLiftingStatement.conjPlace k p ∉ D.T₁ := fun h => by
  rcases (D.hT₁ _).1 h with e | ⟨-, e⟩
  · have : rep D.w₁ p = D.w₁ := by rw [← rep_c, e, rep_w₁]
    rw [ha] at this
    exact hc (e.trans this.symm)
  · rw [rep_c, ha] at e
    exact hc e.symm

theorem Dat.w1T : D.w₁ ∈ D.T₁ := (D.hT₁ _).2 (.inl rfl)

theorem Dat.notMem_places_of_ne_of_notMem {p : AutomorphyLiftingStatement.Pl k} (h1 : p ≠ D.w₁) (hS : p ∉ S) : p ∉ D.T₁ := fun h =>
  ((D.hT₁ p).1 h).elim h1 fun c => hS c.1

def Dat.L1 (H : FrameFacts F) : LocalComponentDatum (RightTranslationRepresentation₃ π D.hinv) (Jof F D.T₁ D.Q) :=
  Lgl H D.hs₁ D.h₁ D.T₁ D.Q (D.ncT (rep_w₁ _) D.hs₁) π D.hinv (D.σ D.w₁) (D.hσ _ D.h₁ D.hs₁) D.Jv₁
    (mem_level_iff_integral_at_place D.h₁ D.T₁ D.Q D.Jv₁ D.levelLeIntegral D.w1T D.hQ₁) (D.schurSplit _ D.h₁ D.hs₁) (D.fdσ _ D.h₁ D.hs₁ _ D.isOpenLevel)

def Dat.LocalComponentAt (H : FrameFacts F) (p : AutomorphyLiftingStatement.Pl k) : LocalComponentDatum (RightTranslationRepresentation₃ π D.hinv) (Jof F D.T₁ D.Q) :=
  if hc : AutomorphyLiftingStatement.conjPlace k p = p then
    Lin D.Z hc H D.T₁ D.Q (D.notMem_places_of_conj_eq hc) π D.hinv D.M D.Φ D.rz (D.σI p) (D.hlI p hc) (D.schurInert p hc) (D.fdI p hc)
  else if ha : rep D.w₁ p = p then
    if h1 : p = D.w₁ then D.L1 H
    else if hS : p ∈ S then
      Ldv H hc D.T₁ D.Q (D.ncT ha hc) π D.hinv (D.rS p) (D.riS p hS) (D.jS p) (D.jS0 p hS) (D.jSπ p)
        (D.jSh p hS) ((D.hT₁ p).2 (.inr ⟨hS, ha⟩)) (D.hQS p hS)
    else
      Lgl H hc hS D.T₁ D.Q (D.ncT ha hc) π D.hinv (D.σ p) (D.hσ p hS hc) (SymplecticTransfer.IntegralGLSubgroup p (Fin (2 * n + 1)))
        (mem_level_iff_of_split hS D.T₁ D.Q (D.notMem_places_of_ne_of_notMem h1 hS)) (D.schurSplit p hS hc) (D.fdσ p hS hc _ SymplecticTransfer.integralGLSubgroup_open)
  else triv D.v₀ D.h0

theorem rep_inert (w₁ : AutomorphyLiftingStatement.Pl k) (hs₁ : AutomorphyLiftingStatement.conjPlace k w₁ ≠ w₁) {p : AutomorphyLiftingStatement.Pl k} (hc : AutomorphyLiftingStatement.conjPlace k p = p) :
    rep w₁ p = p := by
  have a : ¬ (p = w₁ ∨ p = AutomorphyLiftingStatement.conjPlace k w₁) := by
    rintro (rfl | rfl)
    · exact hs₁ hc
    · rw [AutomorphyLiftingStatement.cPl_cPl] at hc; exact hs₁ hc.symm
  unfold rep pick
  rw [if_neg a]
  split_ifs
  · exact hc
  · rfl

theorem Dat.localComponentAt_firstPlace (H : FrameFacts F) : D.LocalComponentAt H D.w₁ = D.L1 H := by
  rw [Dat.LocalComponentAt, dif_neg D.hs₁, dif_pos (rep_w₁ _), dif_pos rfl]

theorem Dat.sup (H : FrameFacts F) (p : AutomorphyLiftingStatement.Pl k) (ap : rep D.w₁ p = p) : Sup p (D.LocalComponentAt H p).e := by
  by_cases hc : AutomorphyLiftingStatement.conjPlace k p = p
  · rw [Dat.LocalComponentAt, dif_pos hc]
    exact sup_in D.Z hc
  · rw [Dat.LocalComponentAt, dif_neg hc, dif_pos ap]
    by_cases h1 : p = D.w₁
    · subst h1
      rw [dif_pos rfl]
      exact sup_gen H D.hs₁ (eψ F D.h₁)
    · rw [dif_neg h1]
      by_cases hS : p ∈ S
      · rw [dif_pos hS]
        exact sup_gen H hc (MulEquiv.refl _)
      · rw [dif_neg hS]
        exact sup_gen H hc (eψ F hS)

theorem Dat.one (H : FrameFacts F) (p : AutomorphyLiftingStatement.Pl k) (ap : ¬ rep D.w₁ p = p) (g : FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k)) :
    (D.LocalComponentAt H p).e g = 1 := by
  have hc : AutomorphyLiftingStatement.conjPlace k p ≠ p := fun hc => ap (rep_inert _ D.hs₁ hc)
  rw [Dat.LocalComponentAt, dif_neg hc, dif_neg ap]
  rfl

theorem Dat.auxiliaryObject₂ (H : FrameFacts F) : IsPlaceDecomposition (fun p => rep D.w₁ p = p) (rep D.w₁) (fun p => (D.LocalComponentAt H p).e) :=
  ⟨fun u => ⟨rep_rep _ u, rep_cov _ u⟩, fun p u ap h => rep_eq _ ap h, fun p ap => D.sup H p ap,
    fun p ap g => D.one H p ap g⟩

theorem Dat.fr_S (H : FrameFacts F) {p : AutomorphyLiftingStatement.Pl k} (hS : p ∈ S) (ap : rep D.w₁ p = p) :
    Module.finrank ℂ (UnitaryBaseChange.fx (D.LocalComponentAt H p).σ (D.LocalComponentAt H p).Jv) = D.dS p := by
  have h1 : p ≠ D.w₁ := fun e => D.h₁ (e ▸ hS)
  rw [Dat.LocalComponentAt, dif_neg (D.hSs p hS), dif_pos ap, dif_neg h1, dif_pos hS]
  exact finrank_fixed_maximalOrderUnits_inf_ker (D.rS p)

theorem Dat.fr_other (H : FrameFacts F) {p : AutomorphyLiftingStatement.Pl k} (h1 : p ≠ D.w₁) (hS : ¬ (p ∈ S ∧ rep D.w₁ p = p))
    (hfinI : ∀ (hc : AutomorphyLiftingStatement.conjPlace k p = p), UnitaryBaseChange.fx (D.σI p) ((F.K ⊓ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) p).comap (iI D.Z hc)) ≠ ⊥ →
      Module.finrank ℂ (UnitaryBaseChange.fx (D.σI p) ((F.K ⊓ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) p).comap (iI D.Z hc))) = 1) :
    UnitaryBaseChange.fx (D.LocalComponentAt H p).σ (D.LocalComponentAt H p).Jv ≠ ⊥ → Module.finrank ℂ (UnitaryBaseChange.fx (D.LocalComponentAt H p).σ (D.LocalComponentAt H p).Jv) = 1 := by
  by_cases hc : AutomorphyLiftingStatement.conjPlace k p = p
  · rw [Dat.LocalComponentAt, dif_pos hc]
    exact hfinI hc
  · by_cases ap : rep D.w₁ p = p
    · have hS' : p ∉ S := fun h => hS ⟨h, ap⟩
      rw [Dat.LocalComponentAt, dif_neg hc, dif_pos ap, dif_neg h1, dif_neg hS']
      show UnitaryBaseChange.fx (D.σ p) (SymplecticTransfer.IntegralGLSubgroup p (Fin (2 * n + 1))) ≠ ⊥ →
        Module.finrank ℂ (UnitaryBaseChange.fx (D.σ p) (SymplecticTransfer.IntegralGLSubgroup p (Fin (2 * n + 1)))) = 1
      intro ne
      have g := (D.hσ p hS' hc).1
      exact le_antisymm (UnitaryBaseChange.UQ.sph_le_one _ g) (Nat.one_le_iff_ne_zero.2 fun e => ne (by
        have := D.fdσ p hS' hc _ SymplecticTransfer.integralGLSubgroup_open
        exact Submodule.finrank_eq_zero.1 e))
    · rw [Dat.LocalComponentAt, dif_neg hc, dif_neg ap]
      exact fun _ => finrank_fixed_trivialRep

end fam
end ArtinGaloisProofs.UnitaryFormDimension
