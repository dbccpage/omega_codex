import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.Functoriality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.OpenSubgroupSignature

namespace AbsoluteGrothendieck.LevelTreeComparison.Lv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} [CompactSpace π.ker]
  {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} {N N2 : Subgroup π.ker}

def IsInducedByConj (e : E) (L : Lv x N) (L2 : Lv x N2) (κ : L.F1 ≃* L2.F1) : Prop := N2 = cE π e N ∧ Continuous κ ∧
  ∀ (u : N) (u' : N2), (u' : π.ker) = MulAut.conjNormal e (u : π.ker) → L2.q u' = κ (L.q u)

theorem exists_continuous_hom_induced_by_conj {e : E} {L : Lv x N} {L2 : Lv x N2} (h : L.IsProPLevelWithTree π) (h2 : L2.IsProPLevelWithTree π) (hN : N2 = cE π e N) :
    ∃ a : L.F1 →* L2.F1, Continuous a ∧
      ∀ (u : N) (u' : N2), (u' : π.ker) = MulAut.conjNormal e (u : π.ker) → L2.q u' = a (L.q u) := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen h.1).isCompact
  let φ : N →* N2 := ((MulAut.conjNormal e : MulAut π.ker).toMonoidHom.comp N.subtype).codRestrict N2
    fun u => hN ▸ (conjNormal_mem_cE_iff π e).2 u.2
  have hφ : Continuous φ := ((continuous_conjNormal_ker₂ π e).comp continuous_subtype_val).subtype_mk _
  obtain ⟨a, ha⟩ := ProfiniteSurfaceGroupLocal.ProLQuotients.gr_lift L.q h.2.1.2.1 (L2.q.comp φ) fun u hu => (mem_proPResidual_iff_map_eq_one h2.2.1 (φ u)).1 (by
    rw [show Op p N2 = cE π e (Op p N) by rw [hN, cE_Op_comm]]; exact (conjNormal_mem_cE_iff π e).2 ((mem_proPResidual_iff_map_eq_one h.2.1 u).2 hu))
  refine ⟨a, ?_, fun u u' hu => by rw [ha, show u' = φ u from Subtype.ext hu]; rfl⟩
  rw [(h.2.1.1.isClosedMap.isQuotientMap h.2.1.1 h.2.1.2.1).continuous_iff, show a ∘ L.q = L2.q ∘ φ from funext ha]
  exact h2.2.1.1.comp hφ

theorem exists_isInducedByConj {e : E} {L : Lv x N} {L2 : Lv x N2} (h : L.IsProPLevelWithTree π) (h2 : L2.IsProPLevelWithTree π) (hN : N2 = cE π e N) :
    ∃ κ : L.F1 ≃* L2.F1, IsInducedByConj e L L2 κ := by
  have hN' : N = cE π e⁻¹ N2 := by rw [hN, cE_inv_cE]
  obtain ⟨a, ha, h3⟩ := exists_continuous_hom_induced_by_conj h h2 hN
  obtain ⟨b, -, h4⟩ := exists_continuous_hom_induced_by_conj h2 h hN'
  refine ⟨⟨⟨a, b, fun z => ?_, fun z => ?_⟩, a.map_mul⟩, hN, ha, h3⟩
  · obtain ⟨u, rfl⟩ := h.2.1.2.1 z
    rw [← h3 u ⟨_, hN ▸ (conjNormal_mem_cE_iff π e).2 u.2⟩ rfl, ← h4 _ u (by simp)]
  · obtain ⟨u, rfl⟩ := h2.2.1.2.1 z
    rw [← h4 u ⟨_, hN' ▸ (conjNormal_mem_cE_iff π e⁻¹).2 u.2⟩ rfl, ← h3 _ u (by simp)]

variable {e : E} {L : Lv x N} {L2 : Lv x N2} {κ : L.F1 ≃* L2.F1}
theorem IsInducedByConj.mem (k : IsInducedByConj e L L2 κ) (u : N) : MulAut.conjNormal e (u : π.ker) ∈ N2 := k.1 ▸ (conjNormal_mem_cE_iff π e).2 u.2
theorem IsInducedByConj.symm (k : IsInducedByConj e L L2 κ) : IsInducedByConj e⁻¹ L2 L κ.symm :=
  ⟨by rw [k.1, cE_inv_cE], as_symm_cont κ k.2.1, fun u u' hu => by
    rw [k.2.2 u' u (by rw [hu]; simp), MulEquiv.symm_apply_apply]⟩
theorem IsInducedByConj.pre (k : IsInducedByConj e L L2 κ) (D : Subgroup L.F1) : L2.pre (D.map κ.toMonoidHom) = cE π e (L.pre D) := by
  ext a
  rw [mem_cE_iff, mem_levelPreimage_iff, mem_levelPreimage_iff]
  constructor
  · rintro ⟨h, d, hd, h2⟩
    refine ⟨k.symm.mem ⟨a, h⟩, ?_⟩
    rw [k.symm.2.2 ⟨a, h⟩ _ rfl, ← h2]; simpa using hd
  · rintro ⟨h, h2⟩
    exact ⟨k.1 ▸ (mem_cE_iff π).2 h, _, h2, (k.2.2 _ _ (by simp)).symm⟩

theorem exists_injective_cusp_map_cyclotomic_power (hp : p ≠ 2) (H : IsMarkedProfiniteSurfaceExtension p π α β x) (h : L.IsProPLevelWithTree π) (h2 : L2.IsProPLevelWithTree π) (k : IsInducedByConj e L L2 κ) :
    ∃ s : Fin L.n1 → Fin L2.n1, Function.Injective s ∧
      ∀ j : Fin L.n1, ∃ f : L2.F1, IsPadicPower₄ p (L2.y (s j)) (padicCyclotomicChar (π e : padicAbsGaloisGroup p) : ℤ_[p]ˣ) (f⁻¹ * κ (L.y j) * f) := by
  have key : ∀ j : Fin L.n1, ∃ (b : Fin L2.n1) (f : L2.F1),
      IsPadicPower₄ p (L2.y b) (padicCyclotomicChar (π e : padicAbsGaloisGroup p) : ℤ_[p]ˣ) (f⁻¹ * κ (L.y j) * f) := fun j => by
    have hu := cu_mem_of_isOpen h.1 (L.tb j) (x (L.cb j))
    rw [← h.2.2.2.2.1 j ⟨_, hu⟩ rfl, ← k.2.2 ⟨_, hu⟩ ⟨_, k.mem ⟨_, hu⟩⟩ rfl]
    exact exists_conj_cusp_cyclotomic_power p h2.2.2.1 H.2.2.2.2.2.2.1 h2.1 h2.2.1.1 h2.2.2.2.1 h2.2.2.2.2.1 e k.1 _ _ _ rfl
  choose s f hf using key
  refine ⟨s, fun i j hij => ?_, fun j => ⟨_, hf j⟩⟩
  by_contra hne
  refine (cuspDifferenceLowersWeight_holds₂ p hp L.F1 _ _ _ _ _ h.2.2.1 h.2.2.2.2.2.1).2.1 i j hne ?_
  have h3 := (cyc_eq_of_padicPower_unit (hf i)).trans (hij ▸ (cyc_eq_of_padicPower_unit (hf j)).symm)
  have h4 : ConjCyc (κ (L.y i)) (κ (L.y j)) := ⟨f j * (f i)⁻¹, by
    have := cyc_conj_eq_of_cyc_eq (f j) h3.symm
    simpa [mul_assoc] using this⟩
  simpa using ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (κ.symm : L2.F1 →* L.F1) k.symm.2.1 h4

theorem hasFiniteNormaliserOrbit_map (k : IsInducedByConj e L L2 κ) {z : L.F1} (hz : HasFiniteNormaliserOrbit π L.q z) : HasFiniteNormaliserOrbit π L2.q (κ z) := by
  classical
  obtain ⟨S, hS⟩ := hz
  refine ⟨S.image κ, fun γ hγ u u' h1 h2 => ?_⟩
  obtain ⟨s, hs, hc⟩ := hS (e⁻¹ * γ * e) (by
      rw [mem_extNormaliser_iff_conj_eq] at hγ ⊢; rw [cE_mul_left, cE_mul_left, ← k.1, hγ, k.1, cE_inv_cE])
    ⟨_, k.symm.mem u⟩ ⟨_, k.symm.mem u'⟩ (by rw [k.symm.2.2 u _ rfl, h1]; simp) (by simp [h2])
  refine ⟨κ s, Finset.mem_image_of_mem _ hs, ?_⟩
  rw [k.symm.2.2 u' _ rfl] at hc
  simpa using ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (κ : L.F1 →* L2.F1) k.2.1 hc

theorem exists_conjCyc_edge_map (hp : p ≠ 2) (H : IsMarkedProfiniteSurfaceExtension p π α β x) (h : L.IsProPLevelWithTree π) (h2 : L2.IsProPLevelWithTree π) (k : IsInducedByConj e L L2 κ) (i : Fin L.k) :
    ∃ i' : Fin L2.k, ConjCyc (L2.G.c i') (κ (L.G.c i)) := by
  obtain ⟨h3, h4⟩ := h.2.2.2.2.2.2.1.2.1.1 i
  refine (h2.2.2.2.2.2.2.2.2 _ (as_max κ k.2.1 h3) fun h5 => h4 ?_).1
    (hasFiniteNormaliserOrbit_map k ((h.2.2.2.2.2.2.2.2 _ h3 h4).2 ⟨i, UniformWeights₂.conjCyc_refl₂ _⟩))
  obtain ⟨s, -, hs⟩ := exists_injective_cusp_map_cyclotomic_power hp H h2 h k.symm
  obtain ⟨j, ht⟩ := as_cusp (x' := fun j => L.y (s j)) k.symm.2.1 hs h5
  exact ⟨s j, by simpa using ht⟩

theorem level_tree_conj_naturality (hPs : Pres_Cut p) (h0 : GraphOfGroupsFunctoriality p) (hp : p ≠ 2) (H : IsMarkedProfiniteSurfaceExtension p π α β x) (h : L.IsProPLevelWithTree π) (h2 : L2.IsProPLevelWithTree π)
    (k : IsInducedByConj e L L2 κ) (b : GraphFlag L.k L.n1) : ∃ (b' : GraphFlag L2.k L2.n1) (f : L2.F1), b'.isLeft = b.isLeft ∧
      (L.G.D (L.G.vx b)).map κ.toMonoidHom = cj f (L2.G.D (L2.G.vx b')) ∧
      IsPadicPower₄ p (L2.G.y b') (padicCyclotomicChar (π e : padicAbsGaloisGroup p) : ℤ_[p]ˣ) (f⁻¹ * κ (L.G.y b) * f) := by
  obtain ⟨s, hs, h3⟩ := exists_injective_cusp_map_cyclotomic_power hp H h h2 k
  obtain ⟨s', hs', -⟩ := exists_injective_cusp_map_cyclotomic_power hp H h2 h k.symm
  have hn : L.n1 = L2.n1 := le_antisymm (by simpa using Fintype.card_le_of_injective s hs)
    (by simpa using Fintype.card_le_of_injective s' hs')
  have a1 := ProfiniteSurfaceGroupLocal.ProLQuotients.gr_num p _ g n α β x N _ L.q _ _ _ _ _ H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2.1 h.1 h.2.1 h.2.2.2.2.2.1
  have a2 := ProfiniteSurfaceGroupLocal.ProLQuotients.gr_num p _ g n α β x N2 _ L2.q _ _ _ _ _ H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2.1 h2.1 h2.2.1
    h2.2.2.2.2.2.1
  have a3 : N2.index = N.index := k.1 ▸ Subgroup.index_map_of_bijective (MulAut.conjNormal e : MulAut π.ker).bijective N
  have hg : L.g1 = L2.g1 := by rw [a3, ← a1] at a2; omega
  refine exists_flag_map_vertexGroup_eq_conj hPs h0 hp κ _ (Equiv.ofBijective s ((Fintype.bijective_iff_injective_and_card s).2 ⟨hs, by simp [hn]⟩))
    h.2.2.1 h2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 (hg ▸ h2.2.2.2.2.2.2.1) k.2.1 h3 (exists_conjCyc_edge_map hp H h h2 k) (fun i => ?_) b
  obtain ⟨i', hi⟩ := exists_conjCyc_edge_map hp H h2 h k.symm i
  exact ⟨i', UniformWeights₂.conjCyc_symm₂ (by simpa using ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (κ : L.F1 →* L2.F1) k.2.1 hi)⟩
end
end AbsoluteGrothendieck.LevelTreeComparison.Lv
