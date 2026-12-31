import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NormalisesCuspGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality

namespace AbsoluteGrothendieck.SmoothCurveNoNode.VertexCurve
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem conj_mem_cusp {n : ℕ} {x : Fin n → F} {d : F} (s : F) (h : d ∈ Cusp x) : s * d * s⁻¹ ∈ Cusp x := by
  obtain ⟨c, t, ht⟩ := h
  refine ⟨c, s * t, ?_⟩
  have := conj_mem_cyc_conj_of_mem₄ s ht
  simpa [mul_assoc] using this

theorem exists_edge_at_vertex {k n : ℕ} (G : MarkedGraphOfGroups.CuspidalGraphOfGroups F k n) (hk : k ≠ 0) (hC : G.Conn p) (v : Fin (G.r + 1)) :
    ∃ (e : Fin k) (s : Bool), G.vx (Sum.inl (e, s)) = v := by
  by_contra hn
  push Not at hn
  let e0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  have := hC (fun w _ => if w = v then 1 else 0) (fun _ => IsLocallyConstant.const _) (fun _ _ _ _ => rfl)
    (fun e f => by
      have a1 : G.vo e ≠ v := hn e false
      have a2 : G.vt e ≠ v := hn e true
      simp only [if_neg a1, if_neg a2]) v (G.vx (Sum.inl (e0, true))) 1 1
  simp only [if_neg (hn e0 true), if_true] at this
  exact one_ne_zero this

theorem exists_cusp_and_noncusp_flags {k n g : ℕ} (G : MarkedGraphOfGroups.CuspidalGraphOfGroups F k n) {x : Fin n → F} (hk : k ≠ 0) (hG : G.Good p x g) (j : Fin n)
    (hx : x j ≠ 1) : ∃ b1 b2 : MarkedGraphOfGroups.GraphFlag k n, G.vx b2 = G.vx b1 ∧ G.y b1 ≠ 1 ∧ G.y b1 ∈ Cusp x ∧ G.y b2 ∉ Cusp x := by
  obtain ⟨e, s, he⟩ := exists_edge_at_vertex G hk hG.2.2.1 (G.vx (Sum.inr j))
  obtain ⟨u, hu⟩ := isConj_iff.1 (hG.2.2.2.2.2.2 j).symm
  refine ⟨Sum.inr j, Sum.inl (e, s), he, fun k => hx ?_, ⟨j, u, hu ▸ self_cyc _⟩, fun k => (hG.2.1.1 e).2 ?_⟩
  · rw [← hu] at k
    simpa using k
  · cases s with
    | true => exact k
    | false =>
      obtain ⟨c, t, ht⟩ := conj_mem_cusp (G.t e) k
      have h1 : G.c e = (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right (hG.1.2.1 e)
      exact ⟨c, t, h1 ▸ inv_mem ht⟩

theorem mem_cyc_of_unit_power {y w : F} {u : ℤ_[p]ˣ} (h : MarkedGraphOfGroups.IsPadicPower₄ p y u w) : y ∈ Cyc w := by
  obtain ⟨e, he, rfl, rfl⟩ := h
  have := padicInt_hom_mem_cyc p (e.comp (padicMulHom p u)) (he.comp (padicMulHom_cont p u)) (Multiplicative.ofAdd (u⁻¹ : ℤ_[p]ˣ))
  change e (Multiplicative.ofAdd ((u : ℤ_[p]) * (u⁻¹ : ℤ_[p]ˣ))) ∈ Cyc (e (Multiplicative.ofAdd ((u : ℤ_[p]) * 1))) at this
  rwa [Units.mul_inv, mul_one] at this

theorem vertex_curve_exists_stable_places (hP : ProPCurveIsomorphisms.Plc_Cut p) [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {E J : Type} [Group E]
    [TopologicalSpace E] (C : MarkedGraphOfGroups.Cv p F E J) {ε : ℕ → Qb p} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p} {y : J → F}
    {u : ℤ_[p]ˣ} {g m : ℕ} (ev : Fin m ≃ J) (hε : CurveSurfaceGroup.Eps p ε) (h : C.IsCurveGaloisGroup ε ι pr y u g) :
    (∀ z : CrossedProductExtension.Fx C.π, (∀ d : F, C.Φ (ι d) z = z) ↔ ∃ a : C.M, algebraMap C.M (CrossedProductExtension.Fx C.π) a = z) ∧
    (∃ S : Finset (Place (Qb p) (CrossedProductExtension.Fx C.π)), ∀ (O : Place (Qb p) (CrossedProductExtension.Fx C.π)) (d : F), d ≠ 1 →
      (∀ z, z ∈ O.1 ↔ C.Φ (ι d) z ∈ O.1) → ∃ O0 ∈ S, ∃ f : F, ∀ z, z ∈ O0.1 ↔ C.Φ (ι f) z ∈ O.1) ∧
    ∀ c : J, ∃ (O : Place (Qb p) (CrossedProductExtension.Fx C.π)) (t : F), ∀ z, z ∈ O.1 ↔ C.Φ (ι (t * y c * t⁻¹)) z ∈ O.1 := by
  classical
  obtain ⟨-, a1, a2, a3, -, -, -, a4, -, -, a5⟩ := h
  choose γ w b1 b2 b3 using a5
  obtain ⟨-, -, k3, k4, k5, k6⟩ := (hP C.M F m (fun c => w (ev c)) (fun c => C.b (ev c)) C.S C.π ε a3 hε
    ⟨a1.comp ev.injective, fun V => (a2 V).trans ev.surjective.exists, fun c => ⟨_, b1 _, b3 _⟩⟩).2
    (C.Φ.comp ι) a4
  choose O0 h0 using k4
  refine ⟨k3, ⟨C.S.image O0, fun O d h1 h2 => ?_⟩, fun c => ?_⟩
  · obtain ⟨V, c1, c2, -⟩ := k6 O
    have hV : V ∈ C.S := by
      by_contra hV
      exact h1 (c2 hV d h2)
    obtain ⟨f, hf⟩ := k5 (O0 V) O ((h0 V).trans c1.symm)
    exact ⟨O0 V, Finset.mem_image_of_mem _ hV, f, hf⟩
  · obtain ⟨c, rfl⟩ := ev.surjective c
    obtain ⟨V, c1, -, c3⟩ := k6 (O0 (C.b (ev c)))
    obtain ⟨t, ht⟩ := c3 c (Subtype.ext (c1.symm.trans (h0 _)))
    exact ⟨_, t, (ht _).2 (conj_mem_cyc_conj_of_mem₄ t (mem_cyc_of_unit_power (b2 _)))⟩

end
end AbsoluteGrothendieck.SmoothCurveNoNode.VertexCurve
