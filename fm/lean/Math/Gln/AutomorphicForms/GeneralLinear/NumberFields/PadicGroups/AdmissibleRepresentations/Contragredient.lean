import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Statement

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ}

def smoothPart {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLv v n) V) : Subrepresentation ρ where
  toSubmodule :=
    { carrier := {x | SmoothVector ρ x}
      add_mem' := fun a b => have ⟨e, i⟩ := smoothVector_iff.1 a; have ⟨e', j⟩ := smoothVector_iff.1 b; have ⟨d, p, q⟩ := e.exists_le e'
        smoothVector_iff.2 ⟨d, (fixedBy ρ _).add_mem (i.mono (Level.mono p)) (j.mono (Level.mono q))⟩
      zero_mem' := (Level.nonempty v).elim fun e => smoothVector_iff.2 ⟨e, (fixedBy ρ _).zero_mem⟩
      smul_mem' := fun c _ a => smoothVector_iff.2 ((smoothVector_iff.1 a).imp fun _ => (fixedBy ρ _).smul_mem c) }
  apply_mem_toSubmodule g _ a := have ⟨e, i⟩ := smoothVector_iff.1 a; smoothVector_iff.2 ((e.exists_conj g).imp fun _ j => i.move j.2)
theorem smooth_smoothPart {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLv v n) V) : Smooth (smoothPart ρ).toRepresentation :=
  smooth_iff_level.2 fun x => (smoothVector_iff.1 x.2).imp fun _ a g hg => Subtype.ext (a g hg)

namespace Adm
variable (π : Adm v n) {e : Level v}
theorem fixed_smoothDual {l : (smoothPart π.ρ.dual).toSubmodule} : Fixed (smoothPart π.ρ.dual).toRepresentation (e.grp n) l ↔ ∀ κ ∈ e.grp n, ∀ x, l.1 (π.ρ κ x) = l.1 x :=
  (forall₂_congr fun _ _ => Subtype.ext_iff).trans (fixed_dual (C := e.sub n))
theorem functional_ext {l l' : Module.Dual ℂ π.V} (a : ∀ κ ∈ e.grp n, ∀ x, l (π.ρ κ x) = l x) (b : ∀ κ ∈ e.grp n, ∀ x, l' (π.ρ κ x) = l' x) (h : ∀ x : π.fixed e, l x = l' x) : l = l' :=
  LinearMap.ext fun x => by rw [← π.apply_avg e l fun κ c => a κ c x, ← π.apply_avg e l' fun κ c => b κ c x]; exact h (π.toFixed e x)
abbrev dual : Adm v n := ⟨(smoothPart π.ρ.dual).toSubmodule, (smoothPart π.ρ.dual).toRepresentation, isAdmissible_iff.2 ⟨smooth_smoothPart _, fun e =>
  .of_injective ((π.fixed e).subtype.dualMap ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _) fun l l' c =>
    Subtype.ext (Subtype.ext (π.functional_ext (π.fixed_smoothDual.1 l.2) (π.fixed_smoothDual.1 l'.2) (LinearMap.congr_fun c)))⟩⟩
@[simp] theorem dual_ρ (g : GLv v n) (l : π.dual.V) (x : π.V) : (π.dual.ρ g l).1 x = l.1 (π.ρ g⁻¹ x) := rfl
def pairing : π.V →ₗ[ℂ] π.dual.V →ₗ[ℂ] ℂ := (Submodule.subtype _).flip
@[simp] theorem pairing_apply (x : π.V) (l : π.dual.V) : π.pairing x l = l.1 x := rfl
theorem dual_avg (e : Level v) (l : π.dual.V) (x : π.V) : (π.dual.avg e l).1 x = l.1 (π.avg e x) := by
  rw [← π.apply_avg e _ fun κ c => π.fixed_smoothDual.1 (π.dual.avg_fixed e l) κ c x]
  exact π.dual.apply_avg e (π.pairing _) fun κ c => congrArg l.1 (π.avg_fixed e x _ (Level.inv_mem c))
end Adm

namespace Irr
variable (π : Irr v n) {π' σ σ' : Irr v n}
theorem pairing_ne_zero : π.pairing ≠ 0 := fun c => have ⟨x, a⟩ := exists_ne (0 : π.V); have ⟨l, i, j⟩ := π.exists_smooth_functional a
  one_ne_zero (j.symm.trans (LinearMap.congr_fun₂ c x ⟨l, i⟩))
theorem irreducible_dual : π.toAdm.dual.ρ.IsIrreducible := by
  refine isIrreducible_iff.2 ⟨not_subsingleton_iff_nontrivial.1 fun _ => π.pairing_ne_zero (Subsingleton.elim _ _), fun S hS => sub_eq_top.2 fun l => ?_⟩
  obtain ⟨l₀, a, b⟩ := sub_ne_bot.1 hS
  obtain ⟨e, he⟩ := π.toAdm.dual.exists_level l
  have : S.toSubmodule.map ((π.fixed e).subtype.dualMap ∘ₗ Submodule.subtype _) = ⊤ := (Submodule.span_eq _).symm.trans <| Submodule.span_eq_top_of_ne_zero fun x hx =>
    have ⟨g, c⟩ := π.exists_apply_ne (ℓ := l₀.1) (fun c => b (Subtype.ext c)) (x := x) fun c => hx (Subtype.ext c)
    ⟨_, ⟨_, S.apply_mem_toSubmodule g⁻¹ a, rfl⟩, c⟩
  obtain ⟨l', i, j⟩ := Submodule.eq_top_iff'.1 this ((π.fixed e).subtype.dualMap l.1)
  refine Set.mem_of_eq_of_mem (Subtype.ext (π.functional_ext (π.fixed_smoothDual.1 he) (π.fixed_smoothDual.1 (π.toAdm.dual.avg_fixed e l')) fun x => ?_)) (π.toAdm.dual.avg_mem e i)
  rw [Adm.dual_avg, π.avg_of_fixed e x.2]
  exact (LinearMap.congr_fun j x).symm
abbrev dual : Irr v n := ⟨π.toAdm.dual, π.pos, π.irreducible_dual⟩
theorem dual_dual : π.IsContragredient π.dual := ⟨π.pairing, π.pairing_ne_zero, fun g x l => congrArg l.1 (π.ρ.inv_self_apply g x)⟩
variable {π}
theorem IsContragredient.symm (h : π.IsContragredient π') : π'.IsContragredient π := have ⟨b, i, j⟩ := h; ⟨b.flip, fun c => i (LinearMap.flip_inj c), fun g x y => j g y x⟩
theorem IsContragredient.congr_left (h : π.IsContragredient π') (a : π.Iso σ) : σ.IsContragredient π' := have ⟨b, i, j⟩ := h; have ⟨f, k⟩ := iso_iff.1 a.symm
  ⟨b ∘ₗ f.toLinearMap, fun c => i (LinearMap.ext (f.surjective.forall.2 (LinearMap.congr_fun c))), fun g x y => (congrArg (b · _) (k g x)).trans (j g _ y)⟩
theorem IsContragredient.congr (h : π.IsContragredient π') (a : π.Iso σ) (b : π'.Iso σ') : σ.IsContragredient σ' := ((h.congr_left a).symm.congr_left b).symm
theorem dual_iff : π.IsContragredient π' ↔ π.dual.Iso π' := by
  refine ⟨fun ⟨b, i, j⟩ => ?_, π.dual_dual.congr (.refl _)⟩
  have k (g x y) : b x (π'.ρ g y) = b (π.ρ g⁻¹ x) y := by rw [← j g (π.ρ g⁻¹ x), π.ρ.self_inv_apply]
  refine (iso_of_ne_zero (π' := π.dual) (f := b.flip.codRestrict _ fun y => smooth_dual_iff.2 ((π'.exists_level y).imp fun e a κ c x => ?_))
    (fun g y => Subtype.ext (LinearMap.ext fun x => k g x y)) fun c => i (LinearMap.ext₂ fun x y => congrArg (·.1 x) (LinearMap.congr_fun c y))).symm
  exact (congrArg _ (a κ c).symm).trans (j κ x y)
theorem IsContragredient.iso_iff (h : π.IsContragredient π') (h' : σ.IsContragredient σ') : π.Iso σ ↔ π'.Iso σ' :=
  ⟨fun a => (dual_iff.1 (h.congr_left a)).symm.trans (dual_iff.1 h'), fun a => (dual_iff.1 (h.symm.congr_left a)).symm.trans (dual_iff.1 h'.symm)⟩
theorem IsContragredient.twist {χ : (kv v)ˣ → ℂ} (h : π.IsContragredient π') (a : π.Twist σ χ) (a' : π'.Twist σ' χ⁻¹) : σ.IsContragredient σ' := have ⟨b, i, j⟩ := h; have ⟨f, k⟩ := a; have ⟨f', k'⟩ := a'
  ⟨b.compl₁₂ f.symm.toLinearMap f'.symm.toLinearMap, fun c => i (LinearMap.ext₂ fun x y => by simpa using LinearMap.congr_fun₂ c (f x) (f' y)),
    fun g => f.surjective.forall.2 fun x => f'.surjective.forall.2 fun y => by simp [k, k', j, a.ne_zero g]⟩
end Irr

end GeneralLinearForms.LocalBijection
