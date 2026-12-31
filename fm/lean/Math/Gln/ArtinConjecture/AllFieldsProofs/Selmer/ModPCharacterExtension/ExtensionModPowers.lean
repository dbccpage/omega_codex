import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.WildClassExtensionModP

abbrev ModP (p : ℕ) (G : Type) [CommGroup G] : Type := Additive (G ⧸ (powMonoidHom p : G →* G).range)

theorem nsmul_modP_eq_zero (p : ℕ) (G : Type) [CommGroup G] (x : ModP p G) : p • x = 0 := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    change ((g : G ⧸ (powMonoidHom p : G →* G).range) ^ p : G ⧸ (powMonoidHom p : G →* G).range) = 1
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨g, rfl⟩

instance modPModule (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] : Module (ZMod p) (ModP p G) :=
  AddCommGroup.zmodModule (nsmul_modP_eq_zero p G)

def toModP (p : ℕ) (G : Type) [CommGroup G] : Additive G →+ ModP p G :=
  MonoidHom.toAdditive (QuotientGroup.mk' _)

variable {p : ℕ} [hp : Fact p.Prime]

theorem ext_through {U G : Type} [CommGroup U] [CommGroup G] (r : U →* G) (φ : U →* Multiplicative (ZMod p))
    (h : ∀ u, (∃ g, r u = g ^ p) → φ u = 1) : ∃ θ : G →* Multiplicative (ZMod p), ∀ u, θ (r u) = φ u := by
  classical
  let π : Additive U →+ ModP p G := (toModP p G).comp (MonoidHom.toAdditive r)
  let φ' : Additive U →+ ZMod p :=
    { toFun := fun u => Multiplicative.toAdd (φ (Additive.toMul u)), map_zero' := (by simp), map_add' := fun a b => (by simp) }
  have hle : π.ker ≤ φ'.ker := by
    intro u hu
    have : (QuotientGroup.mk' (powMonoidHom p : G →* G).range) (r (Additive.toMul u)) = 1 := hu
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
    obtain ⟨g, hg⟩ := this
    show Multiplicative.toAdd (φ (Additive.toMul u)) = 0
    rw [h _ ⟨g, hg.symm⟩]; rfl
  let g0 : π.range →+ ZMod p :=
    (QuotientAddGroup.lift π.ker φ' hle).comp (QuotientAddGroup.quotientKerEquivRange π).symm.toAddMonoidHom
  let Wm : Submodule (ZMod p) (ModP p G) := π.range.toZModSubmodule p
  let g0' : Wm →+ ZMod p :=
    { toFun := fun x => g0 ⟨x.1, x.2⟩, map_zero' := g0.map_zero, map_add' := fun x y => g0.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ }
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (g0'.toZModLinearMap p)
  refine ⟨MonoidHom.mk' (fun x => Multiplicative.ofAdd (g (toModP p G (Additive.ofMul x)))) (fun x y => by simp [ofMul_mul]), fun u => ?_⟩
  have e := LinearMap.congr_fun hg ⟨π (Additive.ofMul u), ⟨Additive.ofMul u, rfl⟩⟩
  have k : (QuotientAddGroup.quotientKerEquivRange π).symm ⟨π (Additive.ofMul u), ⟨Additive.ofMul u, rfl⟩⟩ =
      ((Additive.ofMul u : Additive U) : Additive U ⧸ π.ker) := by
    rw [AddEquiv.symm_apply_eq]; rfl
  change Multiplicative.ofAdd (g (π (Additive.ofMul u))) = φ u
  rw [show g (π (Additive.ofMul u)) = g0 ⟨π (Additive.ofMul u), ⟨Additive.ofMul u, rfl⟩⟩ from e]
  simp only [g0, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, k, QuotientAddGroup.lift_mk]
  rfl

end ArtinAllFieldsProofs.WildClassExtensionModP
