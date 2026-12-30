import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel

namespace AbsoluteGrothendieck.CurveGroupType.PlacesDoubleCosets
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.CrossedProductTowers.CP
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {X : Type} [MulAction G X] {π : G →* F} {U : Subgroup F}
  {n n1 : ℕ} {O : Fin n → X} {ν : Fin n → G} {P : Fin n1 → X → Prop} {cb : Fin n1 → Fin n} {t : Fin n1 → G}

omit [CompactSpace F] [TotallyDisconnectedSpace F] in
theorem doubleCoset_listing_of_orbit_representatives (hc : Continuous π) (hs : Function.Surjective π)
    (h0 : ∀ (c : Fin n) (g : G), g • O c = O c ↔ g ∈ Cyc (ν c))
    (h1 : ∀ j : Fin n1, P j (t j • O (cb j)))
    (h2 : ∀ (j : Fin n1) (A B : X), P j A → (P j B ↔ ∃ g : G, π g ∈ U ∧ g • A = B))
    (h3 : ∀ (c : Fin n) (g : G), ∃ j : Fin n1, P j (g • O c))
    (h4 : ∀ (j j' : Fin n1) (A : X), P j A → P j' A → j = j')
    (h5 : ∀ (c c' : Fin n) (g : G), g • O c = O c' → c = c') :
    ListsCuspDoubleCosets (fun c : Fin n => π (ν c)) U cb fun j : Fin n1 => π (t j) := by
  intro c f
  obtain ⟨g, rfl⟩ := hs f
  obtain ⟨j, hj⟩ := h3 c g
  obtain ⟨h, hU, e⟩ := (h2 j _ _ (h1 j)).1 hj
  have e1 : cb j = c := h5 _ _ (g⁻¹ * h * t j) (by rw [mul_smul, mul_smul, e, inv_smul_smul])
  subst e1
  refine ⟨j, ⟨rfl, π h, hU, π ((h * t j)⁻¹ * g), ?_, by simp [mul_assoc]⟩, ?_⟩
  · rw [← procyclic_map_of_continuous π hc]
    exact ⟨_, (h0 _ _).1 (by rw [mul_smul, ← e, ← mul_smul h, inv_smul_smul]), rfl⟩
  · rintro j' ⟨e2, u, hu, z, hz, e3⟩
    rw [← procyclic_map_of_continuous π hc] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    refine h4 _ _ _ ((h2 j' _ _ (h1 j')).2 ⟨g * w⁻¹ * (t j')⁻¹, ?_, ?_⟩) hj
    · have e4 : π (g * w⁻¹ * (t j')⁻¹) = u := by simp [e3]
      rwa [e4]
    · rw [mul_smul, inv_smul_smul, e2, mul_smul, (h0 _ _).2 (inv_mem hw)]

theorem exists_point_stabiliser_image_iff_mem_procyclic (hc : Continuous π) (hs : Function.Surjective π) (hU : IsOpen (U : Set F))
    (h0 : ∀ (c : Fin n) (g : G), g • O c = O c ↔ g ∈ Cyc (ν c))
    (h1 : ∀ j : Fin n1, P j (t j • O (cb j)))
    (h2 : ∀ (j : Fin n1) (A B : X), P j A → (P j B ↔ ∃ g : G, π g ∈ U ∧ g • A = B))
    (x : Fin n1 → U) (hx : IsConjCuspElements (fun c : Fin n => π (ν c)) U cb (fun j : Fin n1 => π (t j)) x) (j : Fin n1) :
    ∃ A : X, P j A ∧ ∀ f : U, (∃ g : G, g • A = A ∧ π g = f) ↔ f ∈ Cyc (x j) := by
  obtain ⟨u, hu⟩ := hx j
  obtain ⟨h, hh⟩ := hs u
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  refine ⟨h • t j • O (cb j), (h2 j _ _ (h1 j)).2 ⟨h, hh ▸ u.2, rfl⟩, fun f => ?_⟩
  have e1 : f ∈ Cyc (x j) ↔ (f : F) ∈ Cyc (x j : F) := by
    have := procyclic_map_of_continuous U.subtype continuous_subtype_val (x j)
    rw [Subgroup.coe_subtype] at this
    rw [← this]
    exact (Subgroup.mem_map_iff_mem U.subtype_injective).symm
  have e2 : (u : F)⁻¹ * f * u ∈ U := mul_mem (mul_mem (inv_mem u.2) f.2) u.2
  rw [e1, hu, mem_cyc_conj_iff_conj_mem_cyc, procyclic_cuspElement_eq_inf hU, Subgroup.mem_inf, and_iff_left e2, mem_cyc_conj_iff_conj_mem_cyc, ← procyclic_map_of_continuous π hc, ← hh]
  constructor
  · rintro ⟨g, hg, e⟩
    refine ⟨(t j)⁻¹ * (h⁻¹ * g * h) * t j, (h0 _ _).1 ?_, by simp [e]⟩
    simp only [mul_smul]
    rw [hg, inv_smul_smul, inv_smul_smul]
  · rintro ⟨w, hw, e⟩
    refine ⟨h * t j * w * (t j)⁻¹ * h⁻¹, ?_, by simp [e, mul_assoc]⟩
    simp only [mul_smul, inv_smul_smul]
    rw [(h0 _ _).2 hw]

end
end AbsoluteGrothendieck.CurveGroupType.PlacesDoubleCosets
