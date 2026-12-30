import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialModuleDefs

namespace AbsoluteGrothendieck.HolonomyTower.PlaneBlocks
open AbsoluteGrothendieck.HolonomyTower
noncomputable section

section
variable {k K V : Type} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module K V] [Module k V]
  [IsScalarTower k K V]

theorem mem_scaledSubmodule_iff {s : K} {U : Submodule k V} {v : V} : v ∈ sm s U ↔ ∃ u ∈ U, s • u = v := by
  simp [sm]

theorem mem_cap_iff {La : Submodule k V} {W : Submodule K V} {v : V} : v ∈ cap La W ↔ v ∈ La ∧ v ∈ W := by
  simp [cap]

theorem smul_mem_of_baseField {W : Submodule K V} (a : k) {v : V} (hv : v ∈ W) : a • v ∈ W := by
  rw [← algebraMap_smul K a v]; exact W.smul_mem _ hv

theorem smul_mem_cap {La : Submodule k V} {W : Submodule K V} (a : k) {v : V} (hv : v ∈ cap La W) :
    a • v ∈ cap La W := by
  rw [mem_cap_iff] at hv ⊢; exact ⟨La.smul_mem a hv.1, smul_mem_of_baseField a hv.2⟩

theorem scaledSubmodule_cap_le {s : K} {La : Submodule k V} (hs : ∀ g ∈ La, s • g ∈ La) (W : Submodule K V) :
    sm s (cap La W) ≤ cap La W := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := mem_scaledSubmodule_iff.1 hv
  rw [mem_cap_iff] at hu ⊢
  exact ⟨hs u hu.1, W.smul_mem s hu.2⟩

theorem stable_scaledSubmodule {EK : K → K} {Θ : V → V} (hΘ : Leib EK Θ) {s : K} (hs : EK s = s) {U : Submodule k V}
    (hU : IsStableSubmodule₈ Θ U) : IsStableSubmodule₈ Θ (sm s U) := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := mem_scaledSubmodule_iff.1 hv
  refine mem_scaledSubmodule_iff.2 ⟨u + Θ u, U.add_mem hu (hU u hu), ?_⟩
  rw [hΘ.2, hs, smul_add]

theorem stable_cap {Θ : V → V} {La : Submodule k V} {W : Submodule K V} (hLa : IsStableSubmodule₈ Θ La)
    (hW : ∀ v ∈ W, Θ v ∈ W) : IsStableSubmodule₈ Θ (cap La W) := by
  intro v hv
  rw [mem_cap_iff] at hv ⊢
  exact ⟨hLa v hv.1, hW v hv.2⟩

theorem leibniz_of_leibniz_extension {E : k → k} {EK : K → K} {Θ : V → V} (hΘ : Leib EK Θ)
    (hE : ∀ a, EK (algebraMap k K a) = algebraMap k K (E a)) : Leib E Θ := by
  refine ⟨hΘ.1, fun a v => ?_⟩
  rw [← algebraMap_smul K a v, hΘ.2, hE, algebraMap_smul, algebraMap_smul]

theorem occurs_mono {E : k → k} {Θ : V → V} {y : SimpleObjectsUpToShift E} {U' U U1' U1 : Submodule k V}
    (h : IsSubquotientOf E Θ y U' U) (hU : U ≤ U1) (h' : ∀ v ∈ U, v ∈ U1' → v ∈ U') : IsSubquotientOf E Θ y U1' U1 := by
  obtain ⟨S, A, π, hy, hA, hst, hπ, hπΘ, hπ0⟩ := h
  exact ⟨S, A, π, hy, hA.trans hU, hst, hπ, hπΘ, fun a ha ha' => hπ0 a ha (h' a (hA ha) ha')⟩

theorem occurs_lattice_of_occurs_cap {E : k → k} {Θ : V → V} {y : SimpleObjectsUpToShift E} {s : K} (hs : s ≠ 0) {La : Submodule k V}
    {W : Submodule K V} (h : IsSubquotientOf E Θ y (sm s (cap La W)) (cap La W)) : IsSubquotientOf E Θ y (sm s La) La := by
  refine occurs_mono h (fun v hv => (mem_cap_iff.1 hv).1) fun v hv hv' => ?_
  obtain ⟨u, hu, rfl⟩ := mem_scaledSubmodule_iff.1 hv'
  refine mem_scaledSubmodule_iff.2 ⟨u, mem_cap_iff.2 ⟨hu, ?_⟩, rfl⟩
  have := W.smul_mem s⁻¹ (mem_cap_iff.1 hv).2
  rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at this

theorem not_occurs_bot {E : k → k} {Θ : V → V} {y : SimpleObjectsUpToShift E} {U' : Submodule k V} (h : IsSubquotientOf E Θ y U' ⊥) : False := by
  obtain ⟨S, A, π, -, hA, -, hπ, -, -⟩ := h
  have hA0 : A = ⊥ := le_bot_iff.1 hA
  rw [hA0, Submodule.map_bot] at hπ
  have : (Pi.single (⟨0, S.pos⟩ : Fin S.t) (1 : k) : Fin S.t → k) ∈ (⊥ : Submodule k (Fin S.t → k)) := by
    rw [hπ]; trivial
  rw [Submodule.mem_bot] at this
  simpa using congrFun this ⟨0, S.pos⟩

theorem map_mem_iSup_iff {ι : Type} (G : V ≃+ V) (W W' : ι → Submodule K V) (hW : ∀ i g, G g ∈ W' i ↔ g ∈ W i)
    (g : V) : G g ∈ ⨆ i, W' i ↔ g ∈ ⨆ i, W i := by
  constructor
  · intro hg
    have key : ∀ h ∈ ⨆ i, W' i, G.symm h ∈ ⨆ i, W i := by
      intro h hh
      induction hh using Submodule.iSup_induction' with
      | mem i x hx =>
        exact Submodule.mem_iSup_of_mem i ((hW i _).1 (by simpa using hx))
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    simpa using key _ hg
  · intro hg
    induction hg using Submodule.iSup_induction' with
    | mem i x hx => exact Submodule.mem_iSup_of_mem i ((hW i x).2 hx)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
end

end
end AbsoluteGrothendieck.HolonomyTower.PlaneBlocks
