import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.Marking
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.ExtensionFunctoriality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.MarkedSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel

namespace AbsoluteGrothendieck.LevelTreeComparison.Lv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
  [TotallyDisconnectedSpace F']

theorem Cyc_conj_eq_cj (t a : F) : Cyc (t * a * t⁻¹) = cj t (Cyc a) := by
  ext z; rw [mem_cyc_conj_iff_conj_mem_cyc, mem_cj_iff]
theorem conjCyc_iff_exists_conj_eq {a b : F} : ConjCyc a b ↔ ∃ t : F, Cyc b = cj t (Cyc a) := by simp only [ConjCyc, Cyc_conj_eq_cj]
theorem mem_cusp_iff_exists_procyclic_le {n : ℕ} {x : Fin n → F} {a : F} : a ∈ Cusp x ↔ ∃ (j : Fin n) (t : F), Cyc a ≤ cj t (Cyc (x j)) := by
  simp only [Cusp, ← Cyc_conj_eq_cj, Set.mem_ofPred_eq]
  exact exists_congr fun j => exists_congr fun t => ⟨CuspGroups₂.grp_le_of_mem, fun h => h (self_mem_procyclic _)⟩

def relabelLegs {k n n' : ℕ} (G : CuspidalGraphOfGroups F' k n') (σ : Fin n ≃ Fin n') (yy : GraphFlag k n' → F') (h : ∀ b : GraphFlag k n', yy b ∈ G.D (G.vx b)) :
    CuspidalGraphOfGroups F' k n where
  r := G.r
  D := G.D
  vx := fun b => G.vx (Equiv.sumCongr (Equiv.refl _) σ b)
  y := fun b => yy (Equiv.sumCongr (Equiv.refl _) σ b)
  hy := fun _ => h _
  t := G.t
  gv := G.gv
  nv := G.nv
  α := G.α
  β := G.β
  z := G.z
  ev := fun v => (G.ev v).trans (Equiv.subtypeEquiv (Equiv.sumCongr (Equiv.refl _) σ) fun _ => Iff.rfl).symm

theorem relabelLegs_good (hPs : Pres_Cut p) {k n n' g : ℕ} {G : CuspidalGraphOfGroups F' k n'} {σ : Fin n ≃ Fin n'} {yy : GraphFlag k n' → F'}
    (h : ∀ b : GraphFlag k n', yy b ∈ G.D (G.vx b)) {x' : Fin n' → F'} {x : Fin n → F'} {α β : Fin g → F'} {u : ℤ_[p]ˣ}
    (hP : ProP p F') (hM : MarkSys p α β x) (hG : G.Good p x' g) (hy : ∀ b : GraphFlag k n', IsPadicPower₄ p (G.y b) u (yy b))
    (hx : ∀ j : Fin n, ∃ f : F', IsPadicPower₄ p (x' (σ j)) u (f⁻¹ * x j * f)) : (relabelLegs G σ yy h).Good p x g := by
  obtain ⟨⟨s1, s2, s3⟩, ⟨c1, c2⟩, hC, hN, -, ⟨w, m1⟩, m2⟩ := hG
  have hc : ∀ b : GraphFlag k n', Cyc (yy b) = Cyc (G.y b) := fun b => cyc_eq_of_padicPower_unit (hy b)
  have hev : ∀ (v : Fin ((relabelLegs G σ yy h).r + 1)) (j : Fin ((relabelLegs G σ yy h).nv v)),
      (relabelLegs G σ yy h).y ((relabelLegs G σ yy h).ev v j).1 = yy (G.ev v j).1 := fun v j =>
    congrArg yy (Equiv.apply_symm_apply _ _)
  have hl : ∀ j : Fin n, IsConj (yy (Sum.inr (σ j))) (x j) := fun j => by
    obtain ⟨f, hf⟩ := hx j
    obtain ⟨c, hc⟩ := isConj_iff.1 (m2 (σ j))
    have h1 := padicPower_conj c (hy (Sum.inr (σ j)))
    rw [hc] at h1
    exact isConj_iff.2 ⟨f * c, by rw [mul_inv_rev, show f * c * yy (Sum.inr (σ j)) * (c⁻¹ * f⁻¹) =
      f * (c * yy (Sum.inr (σ j)) * c⁻¹) * f⁻¹ by group, padicPower_unique h1 hf]; group⟩
  have hS : (relabelLegs G σ yy h).Str p x := by
    refine ⟨fun v => ⟨(s1 v).1, (s1 v).2.1, fun j => ?_⟩, fun e => ?_, fun j => ?_⟩
    · obtain ⟨d, hd, h2⟩ := (s1 v).2.2 j
      exact ⟨d, hd, by rw [hev, cyc_conj_eq_of_cyc_eq d (hc _)]; exact h2⟩
    · have h1 := padicPower_conj (G.t e) (hy (Sum.inl (e, false)))
      rw [eq_inv_of_mul_eq_one_left (s2 e)] at h1
      exact mul_eq_one_iff_eq_inv.2 (padicPower_unique h1 (padicPower_inv_inv (hy _)))
    · obtain ⟨c, hc⟩ := isConj_iff.1 (hl j).symm
      exact ⟨c, congrArg Cyc hc.symm⟩
  have hce : ∀ e : Fin k, Cyc ((relabelLegs G σ yy h).c e) = Cyc (G.c e) := fun e => hc (Sum.inl (e, true))
  refine ⟨hS, ⟨fun e => ⟨⟨fun h0 => (c1 e).1.1 ?_, fun c' => by rw [hce]; exact (c1 e).1.2 c'⟩, fun h0 => (c1 e).2 ?_⟩,
    fun e e' hne h0 => c2 e e' hne ?_⟩, hC, hN, hPs F' g n α β x k _ hP hM hS hC hN,
    ⟨fun v => u⁻¹ * w v, fun v j => ?_⟩, hl⟩
  · have h1 : G.c e ∈ Cyc (1 : F') := by rw [← h0, hce]; exact self_mem_procyclic _
    exact procyclic_le_of_isClosed₄ (W := ⊥) (by simp) (one_mem _) h1
  · obtain ⟨j, t, ht⟩ := mem_cusp_iff_exists_procyclic_le.1 h0
    obtain ⟨f, hf⟩ := hx j
    refine mem_cusp_iff_exists_procyclic_le.2 ⟨σ j, t * f, ?_⟩
    have h2 := Cyc_conj_eq_cj f⁻¹ (x j)
    rw [inv_inv] at h2
    rwa [cj_mul_left, ← cyc_eq_of_padicPower_unit hf, h2, cj_cj_inv₂, ← hce]
  · rwa [conjCyc_iff_exists_conj_eq, hce, hce, ← conjCyc_iff_exists_conj_eq] at h0
  · obtain ⟨d, hd, h2⟩ := m1 v j
    exact ⟨d, hd, by rw [hev]; exact padicPower_trans (padicPower_symm (hy _)) h2⟩

theorem exists_flag_map_vertexGroup_eq_conj (hPs : Pres_Cut p) (h0 : GraphOfGroupsFunctoriality p) (hp : p ≠ 2) {g n n' k k' : ℕ} {α β : Fin g → F} {x : Fin n → F} {x' : Fin n' → F'} {G : CuspidalGraphOfGroups F k n}
    {G' : CuspidalGraphOfGroups F' k' n'} (φ : F ≃* F') (u : ℤ_[p]ˣ) (σ : Fin n ≃ Fin n') (hP : ProP p F) (hP' : ProP p F')
    (hM : MarkSys p α β x) (hG : G.Good p x g) (hG' : G'.Good p x' g) (hφ : Continuous φ)
    (hx : ∀ j : Fin n, ∃ f : F', IsPadicPower₄ p (x' (σ j)) u (f⁻¹ * φ (x j) * f))
    (h1 : ∀ e : Fin k, ∃ e' : Fin k', ConjCyc (G'.c e') (φ (G.c e)))
    (h2 : ∀ e' : Fin k', ∃ e : Fin k, ConjCyc (G'.c e') (φ (G.c e))) (b : GraphFlag k n) :
    ∃ (b' : GraphFlag k' n') (f : F'), b'.isLeft = b.isLeft ∧ (G.D (G.vx b)).map φ.toMonoidHom = cj f (G'.D (G'.vx b')) ∧
      IsPadicPower₄ p (G'.y b') u (f⁻¹ * φ (G.y b) * f) := by
  have hex : ∀ b : GraphFlag k' n', ∃ w : F', IsPadicPower₄ p (G'.y b) u w := fun b => by
    obtain ⟨e, he, h⟩ := PuncturedLineInertia.ProPGroups.proPPadicPowers_holds p F' (G'.y b) hP'
    exact ⟨_, e, he, h, rfl⟩
  choose yy hy using hex
  have h : ∀ b : GraphFlag k' n', yy b ∈ G'.D (G'.vx b) := fun b => procyclic_le_of_isClosed₄ (hG'.1.1 _).1 (G'.hy b) (power_mem_aux (hy b))
  have hM' := marked_system_map_homeomorphic_iso φ hφ (as_symm_cont φ hφ) hM
  have hce : ∀ e : Fin k', Cyc ((relabelLegs G' σ yy h).c e) = Cyc (G'.c e) := fun e => cyc_eq_of_padicPower_unit (hy (Sum.inl (e, true)))
  obtain ⟨I, hI, f, n1, n2⟩ := h0 hp F g n α β x F' g _ _ _ k k' G (relabelLegs G' σ yy h) φ 1 hP hM hM' hG
    (relabelLegs_good hPs h hP' hM' hG' hy hx) hφ (fun j => ⟨1, by
      obtain ⟨e, he, h⟩ := PuncturedLineInertia.ProPGroups.proPPadicPowers_holds p F' (φ (x j)) hP'
      exact ⟨e, he, h, by simpa using h⟩⟩)
    (fun e => (h1 e).imp fun e' h => by rwa [conjCyc_iff_exists_conj_eq, hce, ← conjCyc_iff_exists_conj_eq]) fun e' => (h2 e').imp fun e h => by
      rwa [conjCyc_iff_exists_conj_eq, hce, ← conjCyc_iff_exists_conj_eq]
  obtain ⟨d, hd, h3⟩ := n2 b
  have h4 : G'.vx (Equiv.sumCongr (Equiv.refl _) σ (I.τ b)) = I.σ (G.vx b) := I.hvx b
  refine ⟨Equiv.sumCongr (Equiv.refl _) σ (I.τ b), f (G.vx b) * d, ?_, ?_, ?_⟩
  · rcases b with a | j
    · rcases hb : I.τ (Sum.inl a) with a' | j
      · rfl
      · rw [← hI j] at hb; exact absurd (I.τ.injective hb) (by simp)
    · rw [hI j]; rfl
  · rw [h4, cj_mul_left, cj_eq_self_of_mem (X := G'.D _) hd]
    ext z
    obtain ⟨z, rfl⟩ := φ.surjective z
    rw [mem_cj_iff]
    exact (Subgroup.mem_map_iff_mem φ.injective).trans (n1 _ z)
  · rw [eq_of_padicPower_one h3]; exact hy _
end
end AbsoluteGrothendieck.LevelTreeComparison.Lv
