import Gln.AnabelianGeometry.CoveringTowers.Action.Defs
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Topology
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Transition
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Cover

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

open Filter Topology

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {X : Level p g k G} {𝒢 : Gerbe X}
  {U U₀ U₁ : Cover X} {e e' : X.group} {φ : (𝒢.complex U).module → (𝒢.complex U₀).module}

namespace Gerbe.IsMap

theorem map_smul (h : 𝒢.IsMap U U₀ e φ) (a : Iwasawa p (Layer U.subgroup)) (v) :
    φ (a • v) = push p U.subgroup U₀.subgroup e a • φ v := by
  obtain ⟨f, rfl⟩ := 𝒢.transition h
  exact f.semilinear a v

theorem continuous (h : 𝒢.IsMap U U₀ e φ) : Continuous φ := by
  obtain ⟨f, rfl⟩ := 𝒢.transition h
  exact f.isSemilinear.continuous

theorem cancel (h : 𝒢.IsMap U U₀ e φ) {a b : Iwasawa p (Layer U₀.subgroup)}
    (hab : ∀ v, a • φ v = b • φ v) : a = b := by
  obtain ⟨f, rfl⟩ := 𝒢.transition h
  obtain ⟨v, hv⟩ := f.exists_ne_zero
  have := (𝒢.complex U₀).isFree
  exact smul_left_injective _ hv (hab v)

theorem eq_of_comp (h : 𝒢.IsMap U U₀ e φ) {ψ ψ'} (hψ : 𝒢.IsMap U₀ U₁ e' ψ) (hψ' : 𝒢.IsMap U₀ U₁ e' ψ')
    (heq : ∀ v, ψ (φ v) = ψ' (φ v)) (v) : ψ v = ψ' v := by
  obtain ⟨a, -, ha⟩ := 𝒢.exists_smul hψ' hψ
  obtain rfl : a = 1 := (𝒢.comp hψ' h).cancel fun v => by
    rw [one_smul, Function.comp_apply, ← ha, heq]
  rw [ha, one_smul]

theorem exists_factor (h : 𝒢.IsMap U U₀ e φ) (he' : Carries e' U₀.subgroup U₁.subgroup) {θ}
    (hθ : 𝒢.IsMap U U₁ (e' * e) θ) : ∃ ψ, 𝒢.IsMap U₀ U₁ e' ψ ∧ ∀ v, ψ (φ v) = θ v := by
  obtain ⟨ψ, hψ⟩ := 𝒢.exists_isMap he'
  obtain ⟨a, ha, h⟩ := 𝒢.exists_smul (𝒢.comp hψ h) hθ
  exact ⟨_, 𝒢.smul a ha hψ, fun v => (h v).symm⟩

end Gerbe.IsMap

theorem exists_tendsto_mass {ι : Type*} (F : Ultrafilter ι) {a : ι → Iwasawa p (Layer U.subgroup)}
    (ha : ∀ᶠ i in F, Iwasawa.augmentation p _ (a i) = 1) :
    ∃ b, Iwasawa.augmentation p _ b = 1 ∧ Tendsto a F (𝓝 b) :=
  (isClosed_eq Iwasawa.continuous_augmentation continuous_const).isCompact.ultrafilter_le_nhds'
    (F.map a) ha

theorem Gerbe.exists_tendsto {ι : Type*} (F : Ultrafilter ι)
    {φ : ι → (𝒢.complex U).module → (𝒢.complex U₀).module} (h : ∀ᶠ i in F, 𝒢.IsMap U U₀ e (φ i)) :
    ∃ ψ, 𝒢.IsMap U U₀ e ψ ∧
      ∀ (v : ι → _) v₀, Tendsto v F (𝓝 v₀) → Tendsto (fun i => φ i (v i)) F (𝓝 (ψ v₀)) := by
  obtain ⟨i₀, h₀⟩ := h.exists
  obtain ⟨a, ha⟩ := (h.mono fun i hi => 𝒢.exists_smul h₀ hi).choice
  obtain ⟨b, hb, hab⟩ := exists_tendsto_mass F (ha.mono fun _ h => h.1)
  exact ⟨_, 𝒢.smul b hb h₀, fun v v₀ hv =>
    (hab.smul ((h₀.continuous.tendsto _).comp hv)).congr' (ha.mono fun i h => (h.2 _).symm)⟩

end MainClauses.AnabelianReciprocity.Tower.Action
