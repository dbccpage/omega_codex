import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.CommonVertexKernel.GraphFixingElement

namespace AbsoluteGrothendieck.VertexKernelTriviality.CommonVertexKernel
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ}

theorem le_of_vertex_stabilisers_le {U N1 B : Subgroup F} [U.FiniteIndex] (X : LevelGraphWithLegs U n) {p g : ℕ} {x : Fin n → F} (hX : X.IsAdmissibleLevelGraph p x g)
    (h1 : N1 ≤ SubgroupNormaliser U) (hB : N1 ≤ SubgroupNormaliser B) (hUB : U ≤ B) (hab : ∀ s ∈ N1, ∀ t ∈ N1, s * t * s⁻¹ * t⁻¹ ∈ U)
    {y : F} (hy : y ∈ SubgroupNormaliser U) (hy1 : y ∈ SubgroupNormaliser N1) (hf : ∀ s ∈ N1, y * s * y⁻¹ * s⁻¹ ∈ U → s ∈ U)
    (hd : ∀ a : X.Dt, ∃ m ∈ N1, X.ad y a = X.ad m a) (v0 : X.V) {m0 : F} (hm0 : m0 ∈ N1)
    (h0 : X.av y v0 = X.av m0 v0) (hst : ∀ v : X.V, ∀ d ∈ X.VertexStabiliser v, d ∈ N1 → d ∈ B) : N1 ≤ B := by
  have key : ∀ v : X.V, ∃ m ∈ N1, X.av y v = X.av m v ∧ m0⁻¹ * m ∈ B := by
    intro v
    have hc := hX.2.2.2.2.1 v0 v
    induction hc with
    | refl => exact ⟨m0, hm0, h0, by simp⟩
    | tail _ hs ih =>
      obtain ⟨a, rfl, rfl, -⟩ := hs
      obtain ⟨m, hm, e, hb⟩ := ih
      obtain ⟨m', hm', e'⟩ := hd a
      refine ⟨m', hm', by rw [(hX.2.1 y hy a).2, (hX.2.1 m' (h1 hm') a).2, e'], ?_⟩
      have e2 : X.av m (X.src a) = X.av m' (X.src a) := by
        rw [← e, vertexAction_src X hX hy, vertexAction_src X hX (h1 hm'), e']
      have := B.mul_mem hb (hst _ _ (inv_mul_mem_stabiliser_of_vertexAction_eq X (h1 hm) (h1 hm') e2) (N1.mul_mem (N1.inv_mem hm) hm'))
      simpa [mul_assoc] using this
  have hall : ∀ k ∈ N1, y * k * y⁻¹ * k⁻¹ ∈ B := by
    intro k hk
    obtain ⟨m, hm, e, hb⟩ := key (X.av k v0)
    have hc : y * k * y⁻¹ ∈ N1 := conj_mem_of_mem_normaliser hy1 hk
    have e2 : X.av (m * k) v0 = X.av (y * k * y⁻¹ * m0) v0 := by
      rw [X.vertexActionMul _ (h1 hm) _ (h1 hk), ← e, X.vertexActionMul _ (h1 hc) _ (h1 hm0), ← h0, ← X.vertexActionMul _ (h1 hc) _ hy,
        inv_mul_cancel_right, X.vertexActionMul _ hy _ (h1 hk)]
    have hb2 := hst _ _ (inv_mul_mem_stabiliser_of_vertexAction_eq X (h1 (N1.mul_mem hm hk)) (h1 (N1.mul_mem hc hm0)) e2)
      (N1.mul_mem (N1.inv_mem (N1.mul_mem hm hk)) (N1.mul_mem hc hm0))
    have h3 := conj_mem_of_mem_normaliser (hB hm0) (B.mul_mem (B.mul_mem hb (conj_mem_of_mem_normaliser (hB hk) hb2)) (hUB (hab k hk _ (N1.inv_mem hm0))))
    convert h3 using 1
    group
  intro t ht
  obtain ⟨k, hk, h⟩ := commutator_map_surjective_mod h1 (fun k hk => conj_mem_of_mem_normaliser hy1 hk) hf ht
  simpa [mul_assoc] using B.mul_mem (hall k hk) (hUB h)

theorem openSubgroup_finiteIndex [CompactSpace F] (U : OpenSubgroup F) : (U : Subgroup F).FiniteIndex :=
  have := Subgroup.finiteIndex_of_finite_quotient (H := (U : Subgroup F))
  this
end

theorem vertexGroupsMeetQuotient_holds (p : ℕ) [Fact p.Prime] : VertexGroupsMeetQuotient p := by
  intro l _ F _ _ _ _ _ _ g n x S N A N1 N' _ hn hS hA h1 hA1 hP hC hF hZ hT hK v'
  obtain ⟨⟨hN', hN'1, -⟩, hab, hf⟩ := hZ
  have := openSubgroup_finiteIndex N'
  obtain ⟨s0, hs0, hs1, -⟩ := hF.2 ⟨0, hn⟩ 1
  obtain ⟨y, hy, hy1, hyd, hyl⟩ := exists_mem_notMem_fixing_edges_and_legs p hS hA h1 hA1 hP hC hF hs0 hs1
  have hyv := vertex_fixed_of_edges_fixed_of_vertex_fixed (S.X N1) (hS.1 N1) (h1.2 hy) (fun e => (hyd e).2) (hyl ⟨0, hn⟩ 1).2
  have h'1 : Nle N' N1 := ⟨hN'1, h1.1.trans hN'.2⟩
  obtain ⟨-, -, q3, q4, -, q6, -⟩ := hS.2.1 N' N1 h'1
  obtain ⟨q6a, -, q6c⟩ := q6 fun v w h k hk hk1 => hK v w h k hk (h1.1 hk1)
  obtain ⟨-, r2, -, r4, -, r6, -⟩ := hS.2.1 N' N hN'
  obtain ⟨r6a, r6b, -⟩ := r6 fun v _ _ k hk hk1 => (q6a v).elim fun u hu => hK v u hu k hk hk1
  have hyn : y ∈ SubgroupNormaliser (N' : Subgroup F) ⊓ SubgroupNormaliser (N1 : Subgroup F) := ⟨hN'.2 hy, h1.2 hy⟩
  have hv : ∀ v : (S.X N').V, ∃ m ∈ N1, (S.X N').av y v = (S.X N').av m v := by
    intro v
    obtain ⟨u, hu⟩ := q6a v
    have h2 := q3 y hyn v u hu
    rw [hyv] at h2
    obtain ⟨m, hm, e⟩ := q4 v _ u hu h2
    exact ⟨m, hm, e.symm⟩
  choose c hc using r2
  have hcj : ∀ v : (S.X N').V, ∃ w : (S.X N).V, ∃ u ∈ N, (S.X N').av u (c w) = v := by
    intro v
    obtain ⟨w, hw⟩ := r6a v
    exact ⟨w, r4 _ v w (hc w) hw⟩
  have hT' := hT (S.X N).V (fun w => (S.X N').VertexStabiliser (c w) ⊓ N) (S.X N).de (fun w => ⟨inf_le_right, fun h => by
      obtain ⟨m, hm, e⟩ := hv (c w)
      have h2 := h ⟨inv_mul_mem_stabiliser_of_vertexAction_eq _ (h'1.2 hm) hyn.1 e.symm, (N : Subgroup F).mul_mem ((N : Subgroup F).inv_mem (h1.1 hm)) hy⟩
      exact hy1 (by simpa using (N1 : Subgroup F).mul_mem hm h2),
      (hS.1 N).2.2.2.2.2.2.2.2.1 w, r6b _ w (hc w)⟩) (hS.1 N).2.2.2.2.2.2.2.2.2.le (by
    intro B hB hNB hD
    obtain ⟨m0, hm0, h0⟩ := hv v'
    refine le_of_vertex_stabilisers_le (S.X N') (hS.1 N') h'1.2 (h1.1.trans hNB) hB hab hyn.1 hyn.2 (hf y hy hy1) (fun a => ?_) v' hm0 h0
      fun v d hd hd1 => ?_
    · obtain ⟨e, he⟩ := q6c a
      exact he y hyn (hyd e).2
    · obtain ⟨w, u, hu, rfl⟩ := hcj v
      have h2 := conj_mem_stabiliser_vertexAction _ ((SubgroupNormaliser (N' : Subgroup F)).inv_mem (hN'.2 hu)) hd
      rw [vertexAction_inv_vertexAction _ (hN'.2 hu)] at h2
      have h3 : u⁻¹ * d * u⁻¹⁻¹ ∈ (N1 : Subgroup F) := conj_mem_of_mem_normaliser ((SubgroupNormaliser _).inv_mem (h1.2 hu)) hd1
      have h4 := conj_mem_of_mem_normaliser (hNB hu) (hD w ⟨⟨h2, h1.1 h3⟩, h3⟩)
      simpa [mul_assoc] using h4)
  obtain ⟨w, u, hu, rfl⟩ := hcj v'
  obtain ⟨d, hd, hdn⟩ := SetLike.not_le_iff_exists.mp (hT' w)
  refine ⟨u * d * u⁻¹, conj_mem_stabiliser_vertexAction _ (hN'.2 hu) hd.1.1, conj_mem_of_mem_normaliser (h1.2 hu) hd.2, fun h => hdn ?_⟩
  simpa [mul_assoc] using inv_conj_mem_of_mem_normaliser (hN'.2 hu) h

end AbsoluteGrothendieck.VertexKernelTriviality.CommonVertexKernel
