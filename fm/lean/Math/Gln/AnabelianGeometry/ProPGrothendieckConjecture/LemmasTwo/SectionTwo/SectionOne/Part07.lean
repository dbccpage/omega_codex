import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.SectionOne.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SenTheoryCharts (Qb)
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MarkedSurfaceGroups AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
variable {p : ℕ} [Fact p.Prime]
section
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
theorem surface_relation_genus_zero_three_cusps {P : Type} [Group P] (a b : Fin 0 → P) (ξ : Fin 3 → P) : CuspedSurfaceGroupWeights.rel a b ξ = ξ 0 * ξ 1 * ξ 2 := by
  simp [CuspedSurfaceGroupWeights.rel, List.ofFn_succ, mul_assoc]
omit [Fact p.Prime] [IsTopologicalGroup D] in
theorem c1_rot {α β : Fin 0 → D} {z : Fin 3 → D} (h : CuspedSurfaceGroupWeights.MarkSys p α β z) : CuspedSurfaceGroupWeights.MarkSys p α β fun i => z (i + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : ∀ c : Fin 3, c + 1 + 2 = c := by decide
  have e2 : ∀ c : Fin 3, c + 2 + 1 = c := by decide
  have tn : ∀ {P : Type} [Group P] (x y w : P), x * y * w = 1 → y * w * x = 1 := fun x y w o => by
    rw [mul_assoc] at o
    rw [eq_inv_of_mul_eq_one_left o, mul_inv_cancel]
  refine ⟨h1, h2, ?_, fun P _ _ hP a b ξ hξ => ?_⟩
  · rw [surface_relation_genus_zero_three_cusps] at h3 ⊢
    exact tn _ _ _ h3
  · rw [surface_relation_genus_zero_three_cusps] at hξ
    obtain ⟨t, ht, ut⟩ := h4 P hP a b (fun i => ξ (i + 2)) (by rw [surface_relation_genus_zero_three_cusps]; exact tn _ _ _ (tn _ _ _ hξ))
    refine ⟨t, ⟨ht.1, ht.2.1, ht.2.2.1, fun c => by rw [ht.2.2.2, e1]⟩, fun t' h' => ut t' ⟨h'.1, h'.2.1, h'.2.2.1, fun c => ?_⟩⟩
    have : t' (z (c + 2 + 1)) = ξ (c + 2) := h'.2.2.2 (c + 2)
    rwa [e2] at this
theorem markSys_rotate {α β : Fin 0 → D} {z : Fin 3 → D} (h : CuspedSurfaceGroupWeights.MarkSys p α β z) (c : Fin 3) : CuspedSurfaceGroupWeights.MarkSys p α β fun i => z (i + c) := by
  have e : ∀ i : Fin 3, i + 1 + 1 = i + 2 := by decide
  obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide
  · simpa using h
  · exact c1_rot h
  · simpa only [e] using c1_rot (c1_rot h)
omit [IsTopologicalGroup D] in
theorem c1_mk [Pf D] {g m : ℕ} {α β : Fin g → D} {z : Fin m → D} (ms : CuspedSurfaceGroupWeights.MarkSys p α β z) (pro : ProP p D) (hg : g = 0) (hm : 3 = m) (c : Fin 3) :
    ∃ T : CuspidalExtension.ProPSurfaceGroup p 0 3 D, ∀ j, T.c j (ofAdd 1) = z ((j + c).cast hm) := by
  subst hg hm
  exact exists_genus_zero_surfaceGroup_of_markSys (markSys_rotate ms c) pro rfl rfl
end
variable {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] {k n : ℕ} {x : Fin n → Q}
theorem exists_tripod_marking_with_flag (G : CuspidalGraphOfGroups Q k n) (st : G.Str p x) (pro : ProP p Q) {u : Fin (G.r + 1) → ℤ_[p]ˣ} (hu : ∀ v (j : Fin (G.nv v)), ∃ d ∈ G.D v, MarkedGraphOfGroups.IsPadicPower₄ p (G.y (G.ev v j).1) (u v) (d⁻¹ * G.z v j * d))
    (v) [Pf (G.D v)] (g0 : G.gv v = 0) (n3 : G.nv v = 3) (f : {b // G.vx b = v}) (m : Fin 3) : ∃ (T : CuspidalExtension.ProPSurfaceGroup p 0 3 (G.D v)) (ε : Fin 3 ≃ {b // G.vx b = v}), ε m = f ∧ CuspGroups₄ T = VertexEdgeMarkGroups G v ∧
      ∀ j, ∃ d ∈ G.D v, MarkedGraphOfGroups.IsPadicPower₄ p (G.y (ε j).1) (u v) (d⁻¹ * (T.c j (ofAdd 1)).1 * d) := by
  obtain ⟨-, ms, cy⟩ := st.1 v
  obtain ⟨c, hc⟩ : ∃ c : Fin 3, m + c = ((G.ev v).symm f).cast n3 := ⟨_, add_sub_cancel _ _⟩
  obtain ⟨T, hT⟩ := c1_mk ms (proP_subgroup₂ pro _) g0 n3.symm c
  let ε : Fin 3 ≃ {b // G.vx b = v} := (Equiv.addRight c).trans ((finCongr n3.symm).trans (G.ev v))
  have hε : ∀ j, ε j = G.ev v ((j + c).cast n3.symm) := fun _ => rfl
  have key : ∀ j, ∃ d : G.D v, ∀ y : G.D v, (Set.range fun t => y * T.c j t * y⁻¹) = Subtype.val ⁻¹' Cyc ((y * d).1 * G.y (ε j).1 * (y * d).1⁻¹) := fun j => by
    obtain ⟨d, m, e⟩ := cy ((j + c).cast n3.symm)
    refine ⟨⟨d, m⟩, fun y => ?_⟩
    rw [range_conj_eq_cyc_conj, cyc_subtype_eq_preimage, hT]
    refine congrArg (fun H : Subgroup Q => (Subtype.val : G.D v → Q) ⁻¹' H) ((cyc_map_eq_of_cyc_eq (MulAut.conj y.1) (continuous_mulAut_conj₅ _) e).trans (congrArg Cyc ?_))
    show y.1 * (d * G.y (ε j).1 * d⁻¹) * y.1⁻¹ = y.1 * d * _ * (y.1 * d)⁻¹
    group
  refine ⟨T, ε, ?_, congrArg (insert _) (Set.ext fun H => ⟨?_, ?_⟩), fun j => ?_⟩
  · rw [hε, hc]
    simp
  · rintro ⟨j, y, rfl⟩
    obtain ⟨d, h⟩ := key j
    exact ⟨_, (ε j).2, _, (y * d).2, h y⟩
  · rintro ⟨f, hf, y, m, rfl⟩
    obtain ⟨j, hj⟩ := ε.surjective ⟨f, hf⟩
    obtain ⟨d, h⟩ := key j
    refine ⟨j, ⟨y, m⟩ * d⁻¹, Eq.trans ?_ (h _).symm⟩
    rw [inv_mul_cancel_right, hj]
  · rw [hT, hε]
    exact hu v _
end ProPGrothendieck.MotivicMarkedExtensions.G
