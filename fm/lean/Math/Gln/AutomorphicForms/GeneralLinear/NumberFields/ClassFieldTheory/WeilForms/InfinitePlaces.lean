import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.CharacterSeparation

open NumberField Filter RamanujanSelberg Topology
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Ideles (primeClass atFin)
open Automorphic (IsChar)
open Automorphic.Curve (extend)

noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open IntermediateField

namespace WeilFormInfinitePlaces
variable {M : Model} {P : RealPlace M} (n : P.Natural) {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

variable (P) in
def β (i : E →+* Qbar) : E →+* ℂ := P.b E (CharacterSeparation₂.exists_y M i).choose
instance instNumberFieldSubtypeQbarMemIntermediateFieldRatAdjoinCoeFinset (s : Finset Qbar) : NumberField (adjoin ℚ (s : Set Qbar)) := { to_finiteDimensional := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x }
variable (P) in
def β₀ (a : Qbar) : ℂ := β P (adjoin ℚ (({a} : Finset Qbar) : Set Qbar)).val.toRingHom ⟨a, subset_adjoin _ _ (by simp)⟩

include n
theorem b_eq (i : E →+* Qbar) (g : K →+* E) {y : M.Z} (h : ∀ a, M.gal y (M.ε K a) = i (g a)) (a) : β P i (g a) = P.b K y a :=
  RingHom.congr_fun (n.comp K E g _ y fun a => ((CharacterSeparation₂.exists_y M i).choose_spec _).trans (h a).symm) a
theorem β₀_eq (L : IntermediateField ℚ Qbar) [NumberField L] (a : L) : β₀ P a = β P L.val.toRingHom a :=
  (b_eq n L.val.toRingHom (inclusion (adjoin_le_iff.2 (by simp) : adjoin ℚ (({a.1} : Finset Qbar) : Set Qbar) ≤ L)).toRingHom (CharacterSeparation₂.exists_y M _).choose_spec _).symm
theorem two (a b : Qbar) : ∃ (L : Type) (_ : Field L) (i : L →+* Qbar) (τ : L →+* ℂ) (a' b' : L), i a' = a ∧ i b' = b ∧ ∀ c, β₀ P (i c) = τ c := by
  classical
  let L := adjoin ℚ (({a, b} : Finset Qbar) : Set Qbar)
  exact ⟨L, _, L.val.toRingHom, β P L.val.toRingHom, ⟨a, subset_adjoin _ _ (by simp)⟩, ⟨b, subset_adjoin _ _ (by simp)⟩, rfl, rfl, β₀_eq n L⟩

theorem exists_emb : ∃ e : Qbar →+* ℂ, ∀ (E : Type) [Field E] [NumberField E] (y : M.Z) a, P.b E y a = e (M.gal y (M.ε E a)) := by
  refine ⟨⟨⟨⟨β₀ P, ?_⟩, fun a b => ?_⟩, ?_, fun a b => ?_⟩, fun E _ _ y a => ?_⟩
  · obtain ⟨L, _, i, τ, -, -, -, -, h⟩ := two n 0 0
    simpa using h 1
  · obtain ⟨L, _, i, τ, a, b, rfl, rfl, h⟩ := two n a b
    simp only [← map_mul, h]
  · obtain ⟨L, _, i, τ, -, -, -, -, h⟩ := two n 0 0
    simpa using h 0
  · obtain ⟨L, _, i, τ, a, b, rfl, rfl, h⟩ := two n a b
    simp only [← map_add, h]
  · let i := ((M.gal y : Qbar →+* Qbar).comp (M.ε E)).toRatAlgHom
    have : NumberField i.fieldRange := { to_finiteDimensional := (AlgEquiv.ofInjectiveField i).toLinearEquiv.finiteDimensional }
    exact ((β₀_eq n i.fieldRange (AlgEquiv.ofInjectiveField i a)).trans (b_eq n i.fieldRange.val.toRingHom (AlgEquiv.ofInjectiveField i).toRingEquiv.toRingHom (y := y) (fun _ => rfl) a :)).symm
end WeilFormInfinitePlaces

theorem s_infty (h2 : St_hecke) : St_infty := fun M P A F θ n G T B e => by
  obtain ⟨e₀, h⟩ := WeilFormInfinitePlaces.exists_emb n
  obtain ⟨x, hx⟩ : ∃ x, ∀ a, e₀ (M.gal x a) = e a := by
    let := e₀.toAlgebra
    have : IsScalarTower ℚ Qbar ℂ := .of_algebraMap_eq' (Subsingleton.elim ..)
    obtain ⟨x, hx⟩ := M.onto (e.toRatAlgHom.restrictNormal' Qbar)
    exact ⟨x, fun a => hx ▸ e.toRatAlgHom.restrictNormal_commutes Qbar a⟩
  have b (E : Type) [Field E] [NumberField E] (y : M.Z) (a) : P.b E ↑(x * y) a = e (M.gal y (M.ε E a)) := by simp [h, hx]
  refine ⟨x, b, fun g => ⟨fun a => ?_, fun E _ _ i χ m => ?_⟩⟩
  · obtain ⟨y, hy⟩ := CharacterSeparation₂.exists_y M (adjoin ℚ (({a} : Finset Qbar) : Set Qbar)).val.toRingHom
    have := RingHom.congr_fun (n.act _ (x * y) g) (⟨a, subset_adjoin _ _ (by simp)⟩ : adjoin ℚ (({a} : Finset Qbar) : Set Qbar))
    rw [RingHom.comp_apply, b, h] at this
    simpa [T.gal, ← hx, hy] using this
  · obtain ⟨y, hy⟩ := CharacterSeparation₂.exists_y M i
    obtain ⟨ξ, t⟩ := CharacterSeparation₂.tr h2 M χ
    rw [CharacterSeparation₂.char_extend T hy B t m, show e.comp i = P.b E ↑(x * y) from RingHom.ext fun a => by rw [b, hy]; rfl, G E ξ _ t]
    simp [mul_assoc]

end GeneralLinearForms.WeilForms
