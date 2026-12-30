import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.Defs
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.FullSupport.Domination
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]

def generalLinearListSystem (X : Side p K) (𝒮 : Submodule R (GA K N → W)) : Sys R (GeneralLinearOver K N) (GeneralLinearOver K N) (GA K N → W) :=
  ⟨fun γ g => γ * g, fun γ f a => f ((X.emb γ)⁻¹ * a), fun _ => 𝒮, fun _ => ⊥⟩

variable (X : Side p K) (𝒮 : Submodule R (GA K N → W))

theorem null_univ {s : List (SubspaceFlagVertex K N)} {a : GA K N → W} (h : a ∈ (X.sys 𝒮 Set.univ).null s) : a = 0 := by
  funext y
  exact h y (by intro F _; exact Or.inr (Or.inr (Set.mem_univ _)))

theorem valid_gsys_of_valid_univ (v : (X.sys 𝒮 Set.univ).Valid) : (generalLinearListSystem X 𝒮).Valid where
  act_one i := one_mul i
  act_mul γ γ' i := mul_assoc γ γ' i
  free γ i h := mul_right_cancel (h.trans (one_mul i).symm)
  lin γ := v.lin γ
  ρ_one a := v.ρ_one a
  ρ_mul γ γ' a := v.ρ_mul γ γ' a
  sub_anti _ _ _ _ := le_rfl
  null_anti _ _ _ _ := le_rfl
  sub_act γ _ a ha := v.sub_act γ [default] a ha
  null_act γ s a ha := by
    have : a = 0 := ha
    subst this
    exact zero_mem _

theorem isMap_g : (X.sys 𝒮 Set.univ).IsMap (generalLinearListSystem X 𝒮) id Vx.g id where
  act _ _ := rfl
  lin _ _ := ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  eqv _ _ _ _ _ := rfl
  sub _ _ _ ha := ha
  null _ _ a _ ha := (null_univ X 𝒮 ha : a = 0)

theorem isMap_plain : (generalLinearListSystem X 𝒮).IsMap (X.sys 𝒮 Set.univ) id Vx.plain id where
  act γ i := Vx.ext rfl (by change ∅ = (CoordSubspace.move γ) '' ∅; exact (Set.image_empty _).symm)
  lin _ _ := ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  eqv _ _ _ _ _ := rfl
  sub _ _ _ ha := ha
  null _ _ a _ ha := by
    have : a = 0 := ha
    subst this
    exact zero_mem _

theorem dom_sys_univ_of_dom_gsys (v : (X.sys 𝒮 Set.univ).Valid) (D : Dom R (generalLinearListSystem X 𝒮).Ch) : Dom R (X.sys 𝒮 Set.univ).Ch := by
  have w := valid_gsys_of_valid_univ X 𝒮 v
  refine D.of_retract ((isMap_g X 𝒮).isHom v w) ((isMap_plain X 𝒮).isHom w v) ?_
  refine (isMap_g X 𝒮).htpy_retract (isMap_plain X 𝒮) v (fun _ => rfl) fun s _ a ha => ⟨rfl, ha, fun hn => ?_⟩
  rw [null_univ X 𝒮 hn]; exact zero_mem _

end ArtinAllFieldsProofs.NeatLevelResolution
