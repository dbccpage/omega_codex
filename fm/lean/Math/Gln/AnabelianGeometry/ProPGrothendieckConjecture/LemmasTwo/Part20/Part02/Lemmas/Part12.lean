import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part11

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ ProPGrothendieck.SO.M
section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] {k : ℕ} {G : CuspidalGraphOfGroups Q k 0} {x : Fin 0 → Q}
theorem conj_mem_procyclic_conj₃ {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] {x u : R} (s : R) (m : u ∈ Cyc x) : s * u * s⁻¹ ∈ Cyc (s * x * s⁻¹) :=
  map_mem_cyc_map₃ (MulAut.conj s).toMonoidHom (show Continuous fun y => s * y * s⁻¹ by fun_prop) m
theorem cyc_inv_eq {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] (x : R) : Cyc x⁻¹ = Cyc x := by rw [Cyc, Cyc, Subgroup.zpowers_inv]
theorem cyc_conj_y_eq_cyc_c (h : G.Str p x) (e : Fin k) : Cyc (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹) = Cyc (G.c e) := by
  rw [← cyc_inv_eq (G.c e)]
  exact congrArg Cyc (eq_inv_of_mul_eq_one_left (h.2.1 e))
theorem inConjugateEdgeGroup_conj_iff {y : Q} (g : Q) : inConjugateEdgeGroup G (g * y * g⁻¹) ↔ inConjugateEdgeGroup G y :=
  ⟨fun ⟨i, f, m⟩ => ⟨i, f * g, by simpa [mul_assoc] using m⟩, fun ⟨i, f, m⟩ => ⟨i, f * g⁻¹, by simpa [mul_assoc] using m⟩⟩
theorem isEdgeElem_of_mem_flagGroup (h : G.Str p x) (b : GraphFlag k 0) {q : Q} (m : q ∈ Cyc (G.y b)) : inConjugateEdgeGroup G q := by
  rcases b with ⟨e, _ | _⟩ | j
  · exact ⟨e, G.t e, cyc_conj_y_eq_cyc_c h e ▸ conj_mem_procyclic_conj₃ _ m⟩
  · exact ⟨e, 1, by simpa [CuspidalGraphOfGroups.c] using m⟩
  · exact j.elim0
theorem isEdgeElem_of_mem_cusp (h : G.Str p x) {v} {d : G.D v} (m : d ∈ Cusp (G.z v)) : inConjugateEdgeGroup G (d : Q) := by
  obtain ⟨c, t, m⟩ := m
  obtain ⟨d', -, e⟩ := (h.1 v).2.2 c
  have a0 := map_mem_cyc_map₃ (G.D v).subtype continuous_subtype_val m
  simp only [Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inv] at a0
  have a1 := inv_conj_mem_cyc_of_mem_cyc_conj a0
  rw [e] at a1
  have a2 := isEdgeElem_of_mem_flagGroup h _ (inv_conj_mem_cyc_of_mem_cyc_conj a1)
  have a3 : inConjugateEdgeGroup G ((t : Q)⁻¹ * d * t) := (inConjugateEdgeGroup_conj_iff d'⁻¹).1 (by simpa using a2)
  exact (inConjugateEdgeGroup_conj_iff (t : Q)⁻¹).1 (by simpa using a3)
theorem mem_cusp_of_conj_flagGroup (h : G.Str p x) (b : GraphFlag k 0) {d₀ f : Q} (m : d₀ ∈ Cyc (G.y b)) (hf : f ∈ G.D (G.vx b)) (hd : f⁻¹ * d₀ * f ∈ G.D (G.vx b)) : (⟨_, hd⟩ : G.D (G.vx b)) ∈ Cusp (G.z (G.vx b)) := by
  have : CompactSpace (G.D (G.vx b)) := isCompact_iff_compactSpace.1 (h.1 _).1.isCompact
  obtain ⟨d', hd', e⟩ := (h.1 (G.vx b)).2.2 ((G.ev (G.vx b)).symm ⟨b, rfl⟩)
  rw [Equiv.apply_symm_apply] at e
  have a := conj_mem_procyclic_conj₃ (f⁻¹ * d'⁻¹) (e ▸ conj_mem_procyclic_conj₃ d' m)
  refine ⟨(G.ev (G.vx b)).symm ⟨b, rfl⟩, ⟨f⁻¹ * d'⁻¹, mul_mem (inv_mem hf) (inv_mem hd')⟩, ?_⟩
  have b' : f⁻¹ * d₀ * f ∈ Cyc ((G.D (G.vx b)).subtype (⟨f⁻¹ * d'⁻¹, mul_mem (inv_mem hf) (inv_mem hd')⟩ * G.z (G.vx b) ((G.ev (G.vx b)).symm ⟨b, rfl⟩) * ⟨f⁻¹ * d'⁻¹, mul_mem (inv_mem hf) (inv_mem hd')⟩⁻¹)) := by
    rw [show f⁻¹ * d'⁻¹ * (d' * d₀ * d'⁻¹) * (f⁻¹ * d'⁻¹)⁻¹ = f⁻¹ * d₀ * f by group] at a
    exact a
  rw [grp_cyc_map _ continuous_subtype_val] at b'
  obtain ⟨q, hq, e1⟩ := b'
  exact (Subtype.ext e1 : q = ⟨_, hd⟩) ▸ hq
theorem mem_cusp_of_isEdgeElem (h : G.Str p x) (rg : G.Rig) {v} (d : G.D v) (m : inConjugateEdgeGroup G (d : Q)) : d ∈ Cusp (G.z v) := by
  by_cases d1 : d = 1
  · exact ⟨⟨0, (h.1 v).2.1.1⟩, 1, by rw [d1]; exact one_mem _⟩
  obtain ⟨i, g, m⟩ := m
  have e : g⁻¹ * (g * d * g⁻¹) * g = d := by group
  obtain ⟨rfl, hg⟩ | ⟨rfl, hg⟩ := rg.2.1 i v g _ (fun o => d1 (Subtype.ext (by simpa using o))) m (e.symm ▸ d.2)
  · exact (Subtype.ext e : (⟨_, e.symm ▸ d.2⟩ : G.D (G.vx (Sum.inl (i, true)))) = d) ▸ mem_cusp_of_conj_flagGroup h (Sum.inl (i, true)) m hg (e.symm ▸ d.2)
  · have e' : ((G.t i)⁻¹ * g)⁻¹ * ((G.t i)⁻¹ * (g * d * g⁻¹) * G.t i) * ((G.t i)⁻¹ * g) = d := by group
    exact (Subtype.ext e' : (⟨_, e'.symm ▸ d.2⟩ : G.D (G.vx (Sum.inl (i, false)))) = d) ▸ mem_cusp_of_conj_flagGroup h (Sum.inl (i, false)) (inv_conj_mem_cyc_of_mem_cyc_conj (cyc_conj_y_eq_cyc_c h i ▸ m)) hg (e'.symm ▸ d.2)
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
