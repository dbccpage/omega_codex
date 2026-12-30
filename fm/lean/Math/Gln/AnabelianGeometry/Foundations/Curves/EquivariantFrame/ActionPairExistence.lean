import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem compatibleActionPairExists_of (hLv0 : TowerLevelProperty) : CompatibleActionPairExists := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ hU1 hU2 N hLv hDp 𝓕 h𝓕
  obtain ⟨hNn, -⟩ := hDp
  obtain ⟨-, hfxE, hfxE', -⟩ := hLv0 p l K k hlp hfg 𝒯 hOK N hLv
  obtain ⟨hM, -, -, -, -, -, -, -, -, -, -, -, -, hZle, hZm, -, -, hγ, -⟩ := h𝓕
  choose γ hγAu γ' hγ'Au hP1 hP2 hP3 using hγ
  have hS : ∀ g : ↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')), (g : 𝒯.Pg) ∈ 𝒯.d.ker := fun g => by
    have := g.2; simpa [Sab] using this
  have uY := algEquiv_eq_of_eq_on_fieldRange 𝓕.M.C 𝓕.M.j _ hM.2.1.1.2.2.2.2.1 hM.2.2.2.2.1
  have uZ := algEquiv_eq_of_eq_on_fieldRange 𝓕.Zm.C 𝓕.Zm.j _ hZm.2.1.1.2.2.2.2.1 hZm.2.2.2.2.1
  have hmul' : ∀ (a b : 𝒯.Pg) (x : 𝒯.T'), 𝒯.ρ' (a * b) x = 𝒯.ρ' a (𝒯.ρ' b x) := fun a b x => by
    rw [map_mul]; rfl
  have hmul : ∀ (a b : 𝒯.Pg) (x : 𝒯.T), 𝒯.ρ (a * b) x = 𝒯.ρ a (𝒯.ρ b x) := fun a b x => by
    rw [map_mul]; rfl
  have hfix' : ∀ n ∈ N, ∀ x : fx k 𝒯.ρ' N, 𝒯.ρ' n x = x := fun n hn x => by
    have hx : (x : 𝒯.T') ∈ Fxd 𝒯.ρ' N := hfxE' ▸ x.2
    exact hx n hn
  have hfix : ∀ n ∈ N, ∀ z : 𝓕.Z, 𝒯.ρ n z = z := fun n hn z => by
    have hz : (z : 𝒯.T) ∈ Fxd 𝒯.ρ N := hfxE ▸ hZle z.2
    exact hz n hn
  have hstab : ∀ (h : 𝒯.Pg) (x : fx k 𝒯.ρ' N), 𝒯.ρ' h x ∈ fx k 𝒯.ρ' N := fun h x => by
    have : 𝒯.ρ' h x ∈ Fxd 𝒯.ρ' N := by
      intro n hn
      have hc : h⁻¹ * n * h ∈ N := by simpa using hNn.conj_mem n hn h⁻¹
      rw [← hmul', show n * h = h * (h⁻¹ * n * h) by group, hmul', hfix' _ hc x]
    rw [← hfxE'] at this
    exact this
  let ρY : ↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F) :=
    { toFun := fun g => γ g (hS g)
      map_one' := by
        apply uY
        intro x
        rw [hP1 _ (hS 1) x x (by simp)]
        rfl
      map_mul' := by
        intro g h
        apply uY
        intro x
        let x₁ : fx k 𝒯.ρ' N := ⟨𝒯.ρ' h x, hstab h x⟩
        let x₂ : fx k 𝒯.ρ' N := ⟨𝒯.ρ' g x₁, hstab g x₁⟩
        rw [AlgEquiv.mul_apply, hP1 _ (hS h) x x₁ rfl, hP1 _ (hS g) x₁ x₂ rfl,
          hP1 _ (hS (g * h)) x x₂ (by simp [x₂, x₁])] }
  let ρZ : ↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F) :=
    { toFun := fun g => γ' g (hS g)
      map_one' := by
        apply uZ
        intro z
        obtain ⟨z₁, hz₁, he⟩ := hP2 _ (hS 1) z
        have : z₁ = z := Subtype.ext (by simpa using hz₁)
        rw [he, this]
        rfl
      map_mul' := by
        intro g h
        apply uZ
        intro z
        obtain ⟨z₁, hz₁, he₁⟩ := hP2 _ (hS h) z
        obtain ⟨z₂, hz₂, he₂⟩ := hP2 _ (hS g) z₁
        obtain ⟨z₃, hz₃, he₃⟩ := hP2 _ (hS (g * h)) z
        have : z₃ = z₂ := Subtype.ext (by rw [hz₃, hz₂, hz₁]; simpa using hmul g h z)
        rw [AlgEquiv.mul_apply, he₁, he₂, he₃, this] }
  refine ⟨ρY, ρZ, ?_, ?_, fun g => hγAu _ (hS g), fun g => hγ'Au _ (hS g), fun g x x₁ hx => hP1 _ (hS g) x x₁ hx, ?_,
    fun g => hP3 _ (hS g)⟩
  · intro g hg
    apply uY
    intro x
    exact (hP1 _ (hS g) x x (hfix' _ hg x).symm).trans rfl
  · intro g hg
    apply uZ
    intro z
    obtain ⟨z₁, hz₁, he⟩ := hP2 _ (hS g) z
    have : z₁ = z := Subtype.ext (by rw [hz₁]; exact hfix _ hg z)
    show γ' _ (hS g) (𝓕.Zm.j z) = _
    rw [he, this]
    rfl
  · intro g z z₁ hz
    obtain ⟨z₂, hz₂, he⟩ := hP2 _ (hS g) z
    have : z₂ = z₁ := Subtype.ext (by rw [hz₂, hz])
    exact he.trans (by rw [this])

end PadicSections.G.Mv
