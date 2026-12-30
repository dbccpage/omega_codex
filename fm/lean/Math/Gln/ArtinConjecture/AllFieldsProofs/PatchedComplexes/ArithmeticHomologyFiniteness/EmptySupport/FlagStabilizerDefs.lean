import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

def flagStabilizer (σ : Set (CoordSubspace K N)) : Subgroup (GeneralLinearOver K N) := ⨅ F ∈ σ, par F

omit [NumberField K] in
theorem mem_flagStabilizer {σ : Set (CoordSubspace K N)} {γ : GeneralLinearOver K N} : γ ∈ flagStabilizer σ ↔ ∀ F ∈ σ, F.map γ.val.mulVecLin = F := by
  simp only [flagStabilizer, Subgroup.mem_iInf]; rfl

def colSys {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (S : Set (Pl K)) (π : Submodule R (GA K N → W))
    (σ : Set (CoordSubspace K N)) : Sys R (flagStabilizer σ) (SubspaceFlagVertex K N) (GA K N → W) :=
  { (X.sys (coef S (cong p K N) π) .univ).res (flagStabilizer σ).subtype with
    sub := fun s => if ∀ v ∈ s, σ ⊆ v.fl then coef S (cong p K N) π else ⊥ }

theorem valid_col {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (S : Set (Pl K)) (π : Submodule R (GA K N → W))
    (σ : Set (CoordSubspace K N)) : (colSys X S π σ).Valid := by
  have v₀ := X.valid_sys (S := S) (U := cong p K N) (π := π) (A := .univ)
  have v := v₀.res (flagStabilizer σ).subtype Subtype.val_injective
  refine ⟨v.act_one, v.act_mul, v.free, v.lin, v.ρ_one, v.ρ_mul, ?_, v.null_anti, ?_, v.null_act⟩
  · intro t s _ ts
    simp only [colSys]
    split_ifs with hs ht ht
    · exact le_rfl
    · exact absurd (fun w hw => hs w (ts hw)) ht
    · exact bot_le
    · exact bot_le
  · intro γ s a ha
    simp only [colSys] at ha ⊢
    split_ifs at ha with hs
    · have hγ := mem_flagStabilizer.1 γ.2
      have hm : ∀ w ∈ s.map ((colSys X S π σ).act γ), σ ⊆ w.fl := by
        intro w hw
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
        intro F hF
        refine ⟨F, hs u hu hF, ?_⟩
        exact hγ F hF
      split_ifs with hm'
      · exact v₀.sub_act γ.1 s a ha
      · exact absurd hm hm'
    · rw [Submodule.mem_bot] at ha
      subst ha
      rw [(v.lin γ).map_zero]
      exact zero_mem _

end ArtinAllFieldsProofs.NeatLevelResolution
