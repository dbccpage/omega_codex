import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.MaximalProcyclic

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem eq_one_of_cyc {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) {d : F} (h : d ∈ Cyc (1 : F)) : d = 1 := by
  obtain ⟨u, hu⟩ := exists_padicPower_of_mem_cyc hP h
  exact padicPower_unique hu ⟨1, continuous_const, rfl, rfl⟩

theorem finite_orbit_lift (π : E →* Γ) (hπ : Continuous π) {g n : ℕ} {α β : Fin g → π.ker}
    {x : Fin n → π.ker} (hP : ProP p π.ker) (hM : MarkSys p α β x) {A B : Subgroup E}
    (hA : IsOpen (A : Set E)) (hAB : ∀ a ∈ A, ∃ b ∈ B, π a = π b) {c : π.ker} (hc : c ≠ 1)
    {S : Finset π.ker} (hS : ∀ γ ∈ B, ∃ s ∈ S, ConjCyc s (MulAut.conjNormal γ c))
    {z : π.ker} (hz : MaxCyc z) (hcz : c ∈ Cyc z) : HasFiniteConjClassOrbit π z := by
  classical
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hπ
  have hmalf := ProPTreeDecomposition.DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p π.ker g n α β x hP hM
  have : Finite (E ⧸ A) := Subgroup.quotient_finite_of_isOpen A hA
  have : Fintype (E ⧸ A) := Fintype.ofFinite _
  let m : π.ker → π.ker := fun s => if h : s = 1 then 1 else (hmalf.1 s h).choose
  have hm : ∀ s, s ≠ 1 → MaxCyc (m s) ∧ s ∈ Cyc (m s) := fun s hs => by
    simp only [m, dif_neg hs]
    exact (hmalf.1 s hs).choose_spec
  refine ⟨Finset.univ.image (fun q : (E ⧸ A) × S => MulAut.conjNormal (q.1.out) (m q.2)),
    fun γ c' hc' => ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul A γ
  obtain ⟨b, hb, hab⟩ := hAB _ (A.inv_mem h.2)
  let f : π.ker := ⟨(h : E)⁻¹ * b⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv π b, hab, mul_inv_cancel]⟩
  have hf : ((f : π.ker) : E) = (h : E)⁻¹ * b⁻¹ := rfl
  obtain ⟨s, hsS, hs⟩ := hS b hb
  have hbc : MulAut.conjNormal b c ≠ 1 := fun h0 => hc ((MulAut.conjNormal b).map_eq_one_iff.1 h0)
  obtain ⟨t, ht⟩ := hs
  have hs1 : s ≠ 1 := by
    rintro rfl
    apply hbc
    have h1 : MulAut.conjNormal b c ∈ Cyc (t * 1 * t⁻¹) := ht ▸ grp_self _
    rw [show t * 1 * t⁻¹ = 1 by group] at h1
    exact eq_one_of_cyc hP h1
  obtain ⟨hms, hsm⟩ := hm s hs1
  have hX : MaxCyc (MulAut.conjNormal b z) := ClosedSurfaceGroups.InertiaExtension.maxCyc_conjNormal p π b hz
  have hcX : MulAut.conjNormal b c ∈ Cyc (MulAut.conjNormal b z) :=
    grp_map_mem ((MulAut.conjNormal b : MulAut π.ker) : π.ker →* π.ker) (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π b) hcz
  have hd1 : t⁻¹ * MulAut.conjNormal b c * t⁻¹⁻¹ ∈ Cyc s := by
    have h1 := conj_mem_cyc_conj_of_mem₂ t⁻¹ (ht ▸ grp_self _ : MulAut.conjNormal b c ∈ Cyc (t * s * t⁻¹))
    rwa [show t⁻¹ * (t * s * t⁻¹) * t⁻¹⁻¹ = s by group] at h1
  have hdX := conj_mem_cyc_conj_of_mem₂ t⁻¹ hcX
  have hd0 : t⁻¹ * MulAut.conjNormal b c * t⁻¹⁻¹ ≠ 1 := fun h0 =>
    hbc (by rw [show MulAut.conjNormal b c = t * (t⁻¹ * MulAut.conjNormal b c * t⁻¹⁻¹) * t⁻¹ by group, h0]; group)
  have heq := max_uniq hP hM hms (maxCyc_conj_of_maxCyc t⁻¹ hX) hd0 (grp_le_of_mem hsm hd1) hdX
  have hcc1 : ConjCyc (m s) (MulAut.conjNormal b z) := by
    refine ⟨t, ?_⟩
    have h2 := cyc_conj_eq_cyc_conj t heq
    rwa [show t * (t⁻¹ * MulAut.conjNormal b z * t⁻¹⁻¹) * t⁻¹ = MulAut.conjNormal b z by group] at h2
  have hcc2 : ConjCyc (m s) (f * MulAut.conjNormal b z * f⁻¹) := conjCyc_trans hcc1 ⟨f, rfl⟩
  have hcc3 := conjCyc_map_of_continuous₂ ((MulAut.conjNormal (γ : E ⧸ A).out : MulAut π.ker) : π.ker →* π.ker)
    (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π _) hcc2
  refine ⟨_, Finset.mem_image.2 ⟨((γ : E ⧸ A), ⟨s, hsS⟩), Finset.mem_univ _, rfl⟩, ?_⟩
  have hc'eq : c' = MulAut.conjNormal (γ : E ⧸ A).out (f * MulAut.conjNormal b z * f⁻¹) := by
    apply Subtype.ext
    rw [hc', MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hf,
      MulAut.conjNormal_apply, hh]
    group
  rw [hc'eq]
  exact hcc3
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
