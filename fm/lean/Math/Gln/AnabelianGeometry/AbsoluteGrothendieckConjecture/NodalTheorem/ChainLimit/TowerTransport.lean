import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RiemannHurwitz.SplitPlaces

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.ChainLimit
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (MapsPlaceTo)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂ (translatePlace movesPlace_translatePlace movesPlace_mul movesPlace_inv)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous mem_sup_iff_mulAut_mem_sup)

variable {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']

def lm_Cor (κ : G →* G') (N : Subgroup G) (N' : Subgroup G') {n n' : ℕ} (x : Fin n → G) (x' : Fin n' → G') : Prop :=
  Continuous κ ∧ (∀ f : G, f ∈ N ↔ κ f ∈ N') ∧ (∀ g' : G', ∃ g : G, (κ g)⁻¹ * g' ∈ N') ∧
  ∃ (σ : Fin n ≃ Fin n') (u : Fin n → G'), ∀ (c : Fin n) (f : G),
    f ∈ Cyc (x c) ⊔ N ↔ (u c)⁻¹ * κ f * u c ∈ Cyc (x' (σ c)) ⊔ N'

variable {κ : G →* G'} {N : Subgroup G} {N' : Subgroup G'} {n n' : ℕ} {x : Fin n → G} {x' : Fin n' → G'}

theorem lm_gt {k : Type} [Field k] [CharZero k] {KK : Type} [Field KK] [Algebra k KK] {af' : G' →* RingAut KK}
    {af : G →* RingAut KK} {g : ℕ} (h : lm_Cor κ N N' x x') (ha : ∀ f : G, af f = af' (κ f))
    (hT : IsGaloisTowerRamifiedAtCusps k af' N' x' g) : IsGaloisTowerRamifiedAtCusps k af N x g := by
  obtain ⟨hc, hN, hs, σ, u, hu⟩ := h
  obtain ⟨⟨l1, l2⟩, h1, ⟨M, i1, i2, i3, i4, i5, j, hj, hg⟩, O, o1, o2⟩ := hT
  have hs' : ∀ g' : G', ∃ g : G, af g = af' g' := fun g' => by
    obtain ⟨g, hg⟩ := hs g'
    refine ⟨g, ?_⟩
    have := (h1 _).2 hg
    rwa [map_mul, map_inv, inv_mul_eq_one, ← ha] at this
  have hM : ∀ (f : G) (P P' : Place k KK), MapsPlaceTo af f P P' ↔ MapsPlaceTo af' (κ f) P P' := fun f P P' => by
    unfold MapsPlaceTo; rw [ha]
  refine ⟨⟨fun f c => by rw [ha]; exact l1 _ c, fun z => ?_⟩, fun f => by rw [ha, h1, hN],
    ⟨M, i1, i2, i3, i4, i5, j, fun z => ?_, hg⟩, fun c => translatePlace l1 (u c) (O (σ c)), fun c f => ?_, fun P => ?_⟩
  · simp only [ha]
    exact (l2 z).preimage hc
  · rw [← hj z]
    refine ⟨fun h g' => ?_, fun h f => by rw [ha]; exact h _⟩
    obtain ⟨g, hg⟩ := hs' g'
    rw [← hg]; exact h g
  · have a := movesPlace_translatePlace l1 (u c) (O (σ c))
    rw [hM, hu, ← o1]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [mul_assoc]
      exact movesPlace_mul (movesPlace_mul a h) (movesPlace_inv a)
    · have := movesPlace_mul (movesPlace_mul (movesPlace_inv a) h) a
      rwa [show u c * ((u c)⁻¹ * κ f * u c * (u c)⁻¹) = κ f by group] at this
  · rcases o2 P with ⟨c', f', h⟩ | h
    · obtain ⟨c, rfl⟩ := σ.surjective c'
      obtain ⟨g, hg⟩ := hs' (f' * (u c)⁻¹)
      refine Or.inl ⟨c, g, ?_⟩
      have := movesPlace_mul (movesPlace_inv (movesPlace_translatePlace l1 (u c) (O (σ c)))) h
      unfold MapsPlaceTo at this ⊢
      rwa [hg]
    · exact Or.inr fun f hf => (hN f).2 (h _ ((hM _ _ _).1 hf))

theorem malnormal_of_correspondence (h : lm_Cor κ N N' x x') [hn : N'.Normal] (hcl : IsClosed (N' : Set G')) (hM : Mal N' x') :
    Mal N x := by
  obtain ⟨hc, hN, hs, σ, u, hu⟩ := h
  have hN0 : N = N'.comap κ := Subgroup.ext hN
  have hn0 : N.Normal := hN0 ▸ inferInstance
  have key : ∀ (c : Fin n), ∀ z' ∈ Cyc (x' (σ c)), ∃ z ∈ Cyc (x c) ⊔ N, ∃ m ∈ N', u c * z' * (u c)⁻¹ = κ z * m :=
    fun c z' hz' => by
      obtain ⟨z, hz⟩ := hs (u c * z' * (u c)⁻¹)
      refine ⟨z, (hu c z).2 ?_, _, hz, by group⟩
      have e : (u c)⁻¹ * κ z * u c = z' * ((u c)⁻¹ * ((κ z)⁻¹ * (u c * z' * (u c)⁻¹))⁻¹ * (u c)⁻¹⁻¹) := by group
      rw [e]
      exact Subgroup.mul_mem_sup hz' (hn.conj_mem _ (inv_mem hz) _)
  refine ⟨fun c hx => hM.1 (σ c) ?_, fun c c' f hf => ?_⟩
  · obtain ⟨z, hz, m, hm, e⟩ := key c _ (self_mem_procyclic _)
    have h1 : Cyc (x c) ≤ N := procyclic_le_of_isClosed₄ (hN0 ▸ hcl.preimage hc) hx
    rw [sup_eq_right.2 h1] at hz
    have := hn.conj_mem _ (mul_mem ((hN z).1 hz) hm) (u c)⁻¹
    rwa [← e, show (u c)⁻¹ * (u c * x' (σ c) * (u c)⁻¹) * (u c)⁻¹⁻¹ = x' (σ c) by group] at this
  · obtain ⟨h1, h2⟩ := hM.2 (σ c) (σ c') ((u c')⁻¹ * κ f * u c) fun z' hz' => by
      obtain ⟨z, hz, m, hm, e⟩ := key c z' hz'
      obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hz
      have h3 : f * (a * b) * f⁻¹ ∈ Cyc (x c') ⊔ N := by
        rw [show f * (a * b) * f⁻¹ = f * a * f⁻¹ * (f * b * f⁻¹) by group]
        exact mul_mem (hf a ha) (Subgroup.mem_sup_right (hn0.conj_mem b hb f))
      have h4 := mul_mem ((hu c' _).1 h3) (Subgroup.mem_sup_right (hn.conj_mem m hm ((u c')⁻¹ * κ f)))
      have e' : z' = (u c)⁻¹ * (κ (a * b) * m) * u c := by rw [← e]; group
      rw [e']
      convert h4 using 1
      simp only [map_mul, map_inv]
      group
    obtain rfl := σ.injective h1
    exact ⟨rfl, (hu c f).2 h2⟩

theorem lm_cor_iso [CompactSpace G] [T2Space G'] (hc : Continuous κ) (hb : Function.Bijective κ)
    (hN : ∀ f : G, f ∈ N ↔ f = 1) (σ : Fin n ≃ Fin n') (hx : ∀ c : Fin n, ConjCyc (x' (σ c)) (κ (x c))) :
    lm_Cor κ N ⊥ x x' := by
  obtain rfl : N = ⊥ := Subgroup.ext fun f => by rw [hN, Subgroup.mem_bot]
  choose u hu using hx
  refine ⟨hc, fun f => by simp [map_eq_one_iff κ hb.1], fun g' => (hb.2 g').imp fun g hg => by simp [hg],
    σ, u, fun c f => ?_⟩
  rw [sup_bot_eq, sup_bot_eq, ← Subgroup.mem_map_iff_mem hb.1, procyclic_map_of_continuous κ hc, hu]
  have key : ∀ t a z : G', z ∈ Cyc a → t * z * t⁻¹ ∈ Cyc (t * a * t⁻¹) := fun t a z hz =>
    procyclic_le_of_isClosed₄ (W := (Cyc (t * a * t⁻¹)).comap (MulAut.conj t).toMonoidHom)
      ((Subgroup.isClosed_topologicalClosure _).preimage (show Continuous fun w : G' => t * w * t⁻¹ by fun_prop))
      (self_mem_procyclic (t * a * t⁻¹)) hz
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [mul_assoc] using key (u c)⁻¹ _ _ h
  · simpa [mul_assoc] using key (u c) _ _ h

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.ChainLimit
