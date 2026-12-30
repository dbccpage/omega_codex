import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisBaseChange.UnshiftedIsobaricSums
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.BaseChangeGaloisConductor
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)

section
variable {F : Type} [Field F] [NumberField F]
variable (hM : Main) (hOps : Ops) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
include hOps hL

theorem ofSum_single_iff (f : RamanujanSelberg.Form F) (φ : Fam F) : OfSum r (single f) φ ↔ OfForm r f φ :=
  (hOps.1 a ε r hL F F).2.2.2.2.2 f φ

omit hOps hL in
theorem sph_of_ofForm {f : RamanujanSelberg.Form F} {φ : Fam F} (h : OfForm r f φ) : Sph f.φ := by
  obtain ⟨-, π, -, hr, -⟩ := h
  exact Filter.Eventually.mono hr.2.2 fun v ⟨b, hb, _⟩ => ⟨b, hb⟩

omit hOps hL in
theorem isSum_single {f : RamanujanSelberg.Form F} (hf : Sph f.φ) : IsSum (single f) := ⟨fun _ => rfl, fun _ => hf⟩

include hM in
theorem exists_ofForm {f : RamanujanSelberg.Form F} (hf : Sph f.φ) : ∃ φ, OfForm r f φ := by
  obtain ⟨φ, hφ⟩ := (hM.comp a ε r hL F (single f) (fun _ => hf)).1
  exact ⟨φ, (ofSum_single_iff hOps hL f φ).1 hφ⟩

include hM in
theorem small_of_ofForm {f : RamanujanSelberg.Form F} {φ : Fam F} (h : OfForm r f φ) : Small φ :=
  hM.small a ε r hL F (single f) φ (isSum_single (sph_of_ofForm h)) ((ofSum_single_iff hOps hL f φ).2 h)

theorem poly_of_small {φ : Fam F} (h : Small φ) : Poly φ :=
  ((hOps.2.1 a ε r hL F F).2.2.2.2.1 φ φ).2.2 h

include hM in
theorem nice_sum (φ' : Fam F) (hφ' : Poly φ') :
    ∀ (k : ℕ) (f : Fin (k + 1) → RamanujanSelberg.Form F), (∀ i, Sph (f i).φ) →
      (∀ i θ ζ, OfForm r (f i) θ → IsTensorFamily₃ φ' θ ζ → Nice ε ζ) →
      ∀ Y ζ, OfSum r (isobaricNoShift (k + 1) f) Y → IsTensorFamily₃ φ' Y ζ → Nice ε ζ := by
  have hEx := hOps.1 a ε r hL F F
  have hKeep := hOps.2.1 a ε r hL F F
  have hCharacterProjectionTrace := hOps.2.2.1 F F
  have hFE := hOps.2.2.2.2 a ε r hL F F
  intro k
  induction k with
  | zero =>
    intro f _ hmem Y ζ hY hζ
    have e : isobaricNoShift 1 f = single (f 0) := by
      simp only [isobaricNoShift, single]; congr; funext i; rw [Fin.fin_one_eq_zero i]
    rw [e, ofSum_single_iff hOps hL] at hY
    exact hmem 0 Y ζ hY hζ
  | succ k ih =>
    intro f hsph hmem Y ζ hY hζ
    obtain ⟨Y', hY'⟩ := (hM.comp a ε r hL F (isobaricNoShift (k + 1) fun i => f i.castSucc) (fun i => hsph _)).1
    obtain ⟨θ, hθ⟩ := exists_ofForm hM hOps hL (hsph (Fin.last (k + 1)))
    obtain ⟨Z, hZ⟩ := (hEx.1 Y' θ).2.2.1
    have hZs : OfSum r (isobaricNoShift (k + 2) f) Z := ofSum_snoc r f Y' θ Z hY' hθ hZ
    have hsum : IsSum (isobaricNoShift (k + 2) f) := ⟨fun _ => rfl, hsph⟩
    have hsum' : IsSum (isobaricNoShift (k + 1) fun i => f i.castSucc) := ⟨fun _ => rfl, fun i => hsph _⟩
    have hZY : IsLocallyIsomorphicFamily Z Y := by
      obtain ⟨-, -, -, h4⟩ := (hM.comp a ε r hL F _ hsph).2 Z hZs
      exact h4 Y hY
    obtain ⟨ζ1, h1⟩ := (hEx.1 φ' Y').1
    obtain ⟨ζ2, h2⟩ := (hEx.1 φ' θ).1
    obtain ⟨ζ3, h3⟩ := (hEx.1 φ' Z).1
    have n1 : Nice ε ζ1 := ih (fun i => f i.castSucc) (fun i => hsph _)
      (fun i θ ζ hθ hζ => hmem _ θ ζ hθ hζ) Y' ζ1 hY' h1
    have n2 : Nice ε ζ2 := hmem _ θ ζ2 hθ h2
    have pY' : Poly Y' := poly_of_small hOps hL (hM.small a ε r hL F _ Y' hsum' hY')
    have pθ : Poly θ := poly_of_small hOps hL (small_of_ofForm hM hOps hL hθ)
    have p1 : Poly ζ1 := (hKeep.2.2.1 φ' Y' ζ1 h1).2.1 hφ' pY'
    have p2 : Poly ζ2 := (hKeep.2.2.1 φ' θ ζ2 h2).2.1 hφ' pθ
    have hadd : Add ζ1 ζ2 ζ3 := hCharacterProjectionTrace.2.2.2.1 Y' θ Z φ' ζ1 ζ2 ζ3 hZ
      ((hEx.2.2.1 φ' Y' ζ1 ζ1).1 h1).2 ((hEx.2.2.1 φ' θ ζ2 ζ2).1 h2).2 ((hEx.2.2.1 φ' Z ζ3 ζ3).1 h3).2
    have n3 : Nice ε ζ3 := (hFE.2.1 ζ1 ζ2 ζ3).2.1 hadd p1 p2 n1 n2
    have t3 : IsTensorFamily₃ Y φ' ζ3 := ((hEx.2.2.1 Z Y φ' ζ3).2.2 hZY).2.2.1 ((hEx.2.2.1 φ' Z ζ3 ζ3).1 h3).2
    have tζ : IsTensorFamily₃ Y φ' ζ := ((hEx.2.2.1 φ' Y ζ ζ).1 hζ).2
    have hiso : IsLocallyIsomorphicFamily ζ3 ζ := ((hEx.2.2.1 Y φ' ζ3 ζ).1 t3).1.1 tζ
    exact (hFE.2.1 ζ3 ζ ζ).1 hiso n3
end
end ArtinGaloisProofs.BaseChangeGaloisConductor
