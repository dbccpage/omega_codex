import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.CorrespondingCusps

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.LevelTreeComparison AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.Lv AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
open AbsoluteGrothendieck.MarkedGraphOfGroups (IsPadicPower₄ as_symm_cont cyc_eq_of_padicPower_unit)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up ListsCuspDoubleCosets Img)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F']
  [T2Space F'] [TotallyDisconnectedSpace F'] {n : ℕ} {x : Fin n → F} {x' : Fin n → F'} {N : Subgroup F}
  {N2 : Subgroup F'} {φ : F ≃* F'} {L : Lv x N} {L2 : Lv x' N2}

def st_K (φ : F ≃* F') (L : Lv x N) (L2 : Lv x' N2) (κ : L.F1 ≃* L2.F1) : Prop :=
  Continuous φ ∧ N2 = N.map φ.toMonoidHom ∧ Continuous κ ∧
  ∀ (u : N) (u' : N2), (u' : F') = φ u → L2.q u' = κ (L.q u)

theorem st_map_mem {X : Subgroup F} {a : F} : φ a ∈ X.map φ.toMonoidHom ↔ a ∈ X :=
  Subgroup.mem_map_iff_mem (f := φ.toMonoidHom) φ.injective
theorem st_map_symm (X : Subgroup F) : (X.map φ.toMonoidHom).map φ.symm.toMonoidHom = X := by
  rw [Subgroup.map_map]
  exact (congrArg (X.map ·) (MonoidHom.ext φ.symm_apply_apply)).trans X.map_id
theorem st_map_Op (hφ : Continuous φ) (N : Subgroup F) :
    (Op p N).map φ.toMonoidHom = Op p (N.map φ.toMonoidHom) := by
  refine le_antisymm ?_ fun a ha => ⟨φ.symm a, ?_, φ.apply_symm_apply a⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact map_mem_proPResidual φ.toMonoidHom hφ rfl ha
  · exact map_mem_proPResidual φ.symm.toMonoidHom (as_symm_cont φ hφ) (st_map_symm N) ha

theorem st_lift (hφ : Continuous φ) (ho : IsOpen (N : Set F)) (h : Up p N L.q) (h2 : Up p N2 L2.q)
    (hN : N2 = N.map φ.toMonoidHom) : ∃ a : L.F1 →* L2.F1, Continuous a ∧
      ∀ (u : N) (u' : N2), (u' : F') = φ u → L2.q u' = a (L.q u) := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen ho).isCompact
  let ψ : N →* N2 := (φ.toMonoidHom.comp N.subtype).codRestrict N2 fun u => hN ▸ st_map_mem.2 u.2
  have hψ : Continuous ψ := (hφ.comp continuous_subtype_val).subtype_mk _
  obtain ⟨a, ha⟩ := ProfiniteSurfaceGroupLocal.ProLQuotients.gr_lift L.q h.2.1 (L2.q.comp ψ) fun u hu => (mem_proPResidual_iff_map_eq_one h2 (ψ u)).1
    (map_mem_proPResidual φ.toMonoidHom hφ hN.symm ((mem_proPResidual_iff_map_eq_one h u).2 hu))
  refine ⟨a, ?_, fun u u' hu => by rw [ha, show u' = ψ u from Subtype.ext hu]; rfl⟩
  rw [(h.1.isClosedMap.isQuotientMap h.1 h.2.1).continuous_iff, show a ∘ L.q = L2.q ∘ ψ from funext ha]
  exact h2.1.comp hψ

theorem st_kap (hφ : Continuous φ) (ho : IsOpen (N : Set F)) (ho2 : IsOpen (N2 : Set F')) (h : Up p N L.q)
    (h2 : Up p N2 L2.q) (hN : N2 = N.map φ.toMonoidHom) : ∃ κ : L.F1 ≃* L2.F1, st_K φ L L2 κ := by
  have hN' : N = N2.map φ.symm.toMonoidHom := by rw [hN, st_map_symm]
  obtain ⟨a, ha, h3⟩ := st_lift hφ ho h h2 hN
  obtain ⟨b, -, h4⟩ := st_lift (as_symm_cont φ hφ) ho2 h2 h hN'
  refine ⟨⟨⟨a, b, fun z => ?_, fun z => ?_⟩, a.map_mul⟩, hφ, hN, ha, h3⟩
  · obtain ⟨u, rfl⟩ := h.2.1 z
    rw [← h3 u ⟨_, hN ▸ st_map_mem.2 u.2⟩ rfl, ← h4 _ u (by simp)]
  · obtain ⟨u, rfl⟩ := h2.2.1 z
    rw [← h4 u ⟨_, hN' ▸ st_map_mem.2 u.2⟩ rfl, ← h3 _ u (by simp)]

variable {κ : L.F1 ≃* L2.F1}
theorem st_K_mem (k : st_K φ L L2 κ) (u : N) : φ u ∈ N2 := k.2.1 ▸ st_map_mem.2 u.2
theorem st_K_symm (k : st_K φ L L2 κ) : st_K φ.symm L2 L κ.symm :=
  ⟨as_symm_cont φ k.1, by rw [k.2.1, st_map_symm], as_symm_cont κ k.2.2.1, fun u u' hu => by
    rw [k.2.2.2 u' u (by rw [hu]; simp), MulEquiv.symm_apply_apply]⟩
theorem st_K_pre (k : st_K φ L L2 κ) (D : Subgroup L.F1) :
    L2.pre (D.map κ.toMonoidHom) = (L.pre D).map φ.toMonoidHom := by
  ext a
  obtain ⟨a, rfl⟩ := φ.surjective a
  rw [st_map_mem, mem_levelPreimage_iff, mem_levelPreimage_iff]
  constructor
  · rintro ⟨h, h2⟩
    have h3 : a ∈ N := st_map_mem.1 (k.2.1 ▸ h)
    exact ⟨h3, st_map_mem.1 (by rwa [k.2.2.2 ⟨a, h3⟩ ⟨_, h⟩ rfl] at h2)⟩
  · rintro ⟨h, h2⟩
    exact ⟨st_K_mem k ⟨a, h⟩, by rw [k.2.2.2 ⟨a, h⟩ _ rfl]; exact st_map_mem.2 h2⟩

theorem st_sig (hp : p ≠ 2) {a : ProfiniteInt₂ˣ} (hM : MkA x x' φ a) (ho : IsOpen (N : Set F)) (ho2 : IsOpen (N2 : Set F'))
    (hq : Continuous L2.q) (hP : ProP p L.F1) (hP2 : ProP p L2.F1) (hI : Img x L.q L.cb L.tb L.y)
    (hS : MarkSys p L.α1 L.β1 L.y) (hL2 : ListsCuspDoubleCosets x' N2 L2.cb L2.tb) (hI2 : Img x' L2.q L2.cb L2.tb L2.y)
    (k : st_K φ L L2 κ) : ∃ s : Fin L.n1 → Fin L2.n1, Function.Injective s ∧ ∀ j : Fin L.n1, ∃ f : L2.F1,
      IsPadicPower₄ p (L2.y (s j)) (Units.map (padicComponent p).toMonoidHom a : ℤ_[p]ˣ) (f⁻¹ * κ (L.y j) * f) := by
  have key : ∀ j : Fin L.n1, ∃ (b : Fin L2.n1) (f : L2.F1),
      IsPadicPower₄ p (L2.y b) (Units.map (padicComponent p).toMonoidHom a : ℤ_[p]ˣ) (f⁻¹ * κ (L.y j) * f) := fun j => by
    have hu := cu_mem_of_isOpen ho (L.tb j) (x (L.cb j))
    rw [← hI j ⟨_, hu⟩ rfl, ← k.2.2.2 ⟨_, hu⟩ ⟨_, st_K_mem k ⟨_, hu⟩⟩ rfl]
    obtain ⟨b, s, h⟩ := st_mark hM ho2 hq hL2 hI2 k.2.1 _ _ ⟨_, st_K_mem k ⟨_, hu⟩⟩ rfl
    exact ⟨b, s, padicPow_of_profinitePow hP2 h⟩
  choose s f hf using key
  refine ⟨s, fun i j hij => ?_, fun j => ⟨_, hf j⟩⟩
  by_contra hne
  refine (cuspDifferenceLowersWeight_holds₂ p hp L.F1 _ _ _ _ _ hP hS).2.1 i j hne ?_
  have h3 := (cyc_eq_of_padicPower_unit (hf i)).trans (hij ▸ (cyc_eq_of_padicPower_unit (hf j)).symm)
  have h4 : ConjCyc (κ (L.y i)) (κ (L.y j)) := ⟨f j * (f i)⁻¹, by
    have := cyc_conj_eq_of_cyc_eq (f j) h3.symm
    simpa [mul_assoc] using this⟩
  simpa using ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (κ.symm : L2.F1 →* L.F1) (st_K_symm k).2.2.1 h4

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
