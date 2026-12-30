import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Lemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Functoriality

open NumberField Filter RamanujanSelberg Topology
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar)
open Automorphic.Curve (extend)

noncomputable section
namespace GeneralLinearForms.WeilForms.CharacterSeparation₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
variable {E : Type} [Field E] [NumberField E] {M : Model} {F : Pre} {θ : M.Z →ₜ* F.W}

theorem proper_pos : IsProperMap (GaussianFoundations.Ideles.pos : IC E → ℝ) := isProperMap_iff_isCompact_preimage.2 ⟨GaussianFoundations.Ideles.continuous_pos, fun _ => GaussianFoundations.Ideles.instFacts.5⟩
theorem isProperMap_positivePart : IsProperMap fun u : M.H E => M.Z.pos u := M.Z.isProperMap_pos.comp (Subgroup.isClosed_of_isOpen _ (M.isOpen E)).isProperMap_subtypeVal

theorem mem (h2 : St_hecke) {B : Subgroup (IC E)} (hB : IsClosed (B : Set (IC E))) {c : IC E} (h : ∀ χ : IC E →ₜ* Circle, (∀ b ∈ B, χ b = 1) → χ c = 1) : c ∈ B := by
  by_contra n
  obtain ⟨χ, a, b⟩ := h2.1 (IC E) (MonoidHom.mk' (fun c => .ofAdd (GaussianFoundations.Ideles.pos c)) GaussianFoundations.Ideles.pos_mul) B proper_pos (fun t => ⟨_, GaussianFoundations.Ideles.pos_real t⟩) hB
    (by simp [commutator_eq_bot]) c n
  exact a (h χ b)

theorem ext (h2 : St_hecke) {c c' : IC E} (h : ∀ χ : IC E →ₜ* Circle, χ c = χ c') : c = c' :=
  div_eq_one.1 (Subgroup.mem_bot.1 (mem h2 (B := ⊥) isClosed_singleton fun χ _ => by rw [map_div, h, div_self']))

theorem ext' (h2 : St_hecke) {c c' : IC E} (h : ∀ χ : IC E →ₜ* Circle, (χ c : ℂ) = χ c') : c = c' := ext h2 fun χ => Circle.ext (h χ)

theorem mem_of_forall_character_eq_one₂ (h2 : St_hecke) {B : Subgroup (M.H E)} (hB : IsClosed (B : Set (M.H E))) (hc : commutator _ ≤ B) {u : M.H E}
    (h : ∀ χ : M.H E →ₜ* Circle, (∀ b ∈ B, χ b = 1) → χ u = 1) : u ∈ B := by
  by_contra n
  obtain ⟨χ, a, b⟩ := h2.1 (M.H E) (M.Z.posHom.comp (M.H E).subtype) B isProperMap_positivePart (fun t => ⟨⟨_, Automorphic.Curve.real_mem (M.isOpen E) t⟩, M.Z.pos_real t⟩) hB hc u n
  exact a (h χ b)

theorem wa (h2 : St_hecke) (M : Model) (χ : IC E →ₜ* Circle) : IsWeaklyAutomorphic (heckeCharacterSystem χ) :=
  have ⟨Y, h, _⟩ := ((h2.2 E).2 χ).2.1
  (((liftingCondition M).rules E).1.sat Y _ h).1

theorem tr (h2 : St_hecke) (M : Model) (χ : IC E →ₜ* Circle) : ∃ ξ, M.Tr ξ (heckeCharacterSystem χ) := (M.aut E _).1 (wa h2 M χ)

theorem exists_y (M : Model) (i : E →+* Qbar) : ∃ y : M.Z, ∀ a, M.gal y (M.ε E a) = i a :=
  have ⟨σ, e⟩ := exists_gal (M.ε E) i
  have ⟨y, e'⟩ := M.onto σ
  ⟨y, fun a => by rw [e', e]⟩

variable (T : Tied M F θ) {i : E →+* Qbar} {y : M.Z} (hy : ∀ a, M.gal y (M.ε E a) = i a)
include T hy
theorem act_eq : F.act (θ y) (M.ε E) = i := RingHom.ext fun a => by rw [Pre.act_apply, T.gal, hy]
theorem mem_H {z : M.Z} : θ z ∈ F.H i ↔ y⁻¹ * z * y ∈ M.H E := by
  rw [← T.mem, ← Pre.conj_mem_H (i := M.ε E) (θ y), act_eq T hy]
  simp [mul_assoc]
theorem char (B : F.Basic) {χ : IC E →ₜ* Circle} {ξ} (t : M.Tr ξ (heckeCharacterSystem χ)) (u : M.H E) : (χ (F.a i (θ (y * u * y⁻¹))) : ℂ) = ξ u := by
  rw [← T.char E χ ξ t, ← (B.2 E _).conj (θ y) _ (T.mem.2 u.2), act_eq T hy, map_mul, map_mul, map_inv]
theorem char_extend (B : F.Basic) {χ : IC E →ₜ* Circle} {ξ} (t : M.Tr ξ (heckeCharacterSystem χ)) {z : M.Z} (h : θ z ∈ F.H i) : (χ (F.a i (θ z)) : ℂ) = extend ξ (y⁻¹ * z * y) := by
  rw [extend, dite_eq_left ((mem_H T hy).1 h), ← char T hy B t]
  simp [mul_assoc]

end GeneralLinearForms.WeilForms.CharacterSeparation₂
