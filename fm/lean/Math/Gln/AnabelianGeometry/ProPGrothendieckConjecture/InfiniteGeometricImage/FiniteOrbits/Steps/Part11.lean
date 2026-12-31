import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Steps.Part13

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology MulAut Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups ProPGrothendieck.SO.M ProPGrothendieck.SO.C ProPGrothendieck.SO.SurfaceGraphMultiplier
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
open ProPGrothendieck.MarkedSurfaceGroups (MarkedGroupWithDouble)
theorem index_ne_zero_of_normal_of_sup_index_ne_zero {E : Type} [Group E] {N I A : Subgroup E} [nI : I.Normal] (B : Subgroup N) (hI : I ≤ A) (hB : ∀ b ∈ B, b.1 ∈ A) (h1 : B.index ≠ 0) (h2 : (N ⊔ I).index ≠ 0) : A.index ≠ 0 := by
  have : B.FiniteIndex := ⟨h1⟩
  let f : N ⧸ B → (N ⊔ I : Subgroup E) ⧸ A.subgroupOf (N ⊔ I) := Quotient.map' (fun n => ⟨n.1, (le_sup_left : N ≤ N ⊔ I) n.2⟩) fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢; exact hB _ h
  have sf : Function.Surjective f := fun z => by
    obtain ⟨⟨e, he⟩, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨n, hn, i, hi, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 he
    exact ⟨((⟨n, hn⟩ : N) : N ⧸ B), QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using hI hi)⟩
  have := Finite.of_surjective f sf
  have r : A.relIndex (N ⊔ I) ≠ 0 := Subgroup.index_ne_zero_of_finite
  simpa using Subgroup.relIndex_ne_zero_trans r (by simpa using h2 : (N ⊔ I).relIndex ⊤ ≠ 0)
variable {p : ℕ} [Fact p.Prime] {M : MarkedGroupWithDouble p}
theorem by_one_iff {s : MulAut M.Q} {τ} : M.RaisesMarksToPower s 1 τ ↔ Continuous s ∧ ∀ c, s (M.x c) = τ c * M.x c * (τ c)⁻¹ := by simp [MarkedGroupWithDouble.RaisesMarksToPower, (M.lop _).2]
theorem exists_by_one_mul {s s' : MulAut M.Q} (h : ∃ τ, M.RaisesMarksToPower s 1 τ) (h' : ∃ τ, M.RaisesMarksToPower s' 1 τ) : ∃ τ, M.RaisesMarksToPower (s * s') 1 τ := by
  obtain ⟨_, b⟩ := h; obtain ⟨_, b'⟩ := h'
  have := MarkedSurfaceGroups.actsOnSecondHomologyBy_mul b b'
  rw [one_mul] at this; exact ⟨_, this⟩
theorem actsOnSecondHomologyBy_one_inv {s : MulAut M.Q} (h : ∃ τ, M.RaisesMarksToPower s 1 τ) : ∃ τ, M.RaisesMarksToPower s⁻¹ 1 τ := by
  obtain ⟨_, b⟩ := h
  have := MarkedSurfaceGroups.actsOnSecondHomologyBy_inv b
  rw [inv_one] at this; exact ⟨_, this⟩
theorem conj_mem_cusp₃ {y : M.Q} (h : y ∈ Cusp M.x) (q : M.Q) : q * y * q⁻¹ ∈ Cusp M.x := by
  obtain ⟨c, t, h⟩ := h
  exact ⟨c, q * t, mem_cyc_conj_iff₅.2 (by simpa [mul_assoc] using mem_cyc_conj_iff₅.1 h)⟩
theorem exists_conj_of_mem_cusp {s : MulAut M.Q} (b : ∃ τ, M.RaisesMarksToPower s 1 τ) {y} (h : y ∈ Cusp M.x) : ∃ q, s y = q * y * q⁻¹ := by
  obtain ⟨τ, b⟩ := b
  obtain ⟨c, t, h⟩ := h
  obtain ⟨cs, b⟩ := by_one_iff.1 b
  refine ⟨s t * τ c * t⁻¹, (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (show _ ∈ MonoidHom.eqLocus s.toMonoidHom (conj (s t * τ c * t⁻¹)).toMonoidHom from ?_)) (isClosed_eq cs (continuous_mulAut_conj₃ _))) h⟩
  simp [MonoidHom.eqLocus, b, mul_assoc]
theorem mem_cyc_of_map_mem_cyc {Q Q' : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [Group Q'] [TopologicalSpace Q'] [IsTopologicalGroup Q'] [T2Space Q'] {ι : Q →* Q'} (b1 : Continuous ι) (b2 : Function.Injective ι) {z c : Q}
    (h : ι z ∈ Cyc (ι c)) : z ∈ Cyc c := by
  have : Cyc (ι c) ≤ (Cyc c).map ι := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ⟨c, self_mem_cyc₆ c, rfl⟩) ((Subgroup.isClosed_topologicalClosure _).isCompact.image b1).isClosed
  obtain ⟨w, m, e⟩ := this h
  exact b2 e ▸ m
theorem continuous_map_mem_cyc {Q Q' : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group Q'] [TopologicalSpace Q'] [IsTopologicalGroup Q'] {ι : Q →* Q'} (b1 : Continuous ι) {z c : Q} (h : z ∈ Cyc c) : ι z ∈ Cyc (ι c) :=
  (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (show c ∈ (Cyc (ι c)).comap ι from self_mem_cyc₆ _)) ((Subgroup.isClosed_topologicalClosure _).preimage b1)) h
theorem not_forall_finiteOrbit_iff_restrict_vertex {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {ι : M.Q →* Y.Q} (b1 : Continuous ι) (b2 : Function.Injective ι) {D : Subgroup Y.Q} (b3 : ι.range = D) (cD : IsClosed (D : Set Y.Q)) (ml : ∀ f y, f * ι y * f⁻¹ ∈ D → f ∈ D ∨ y ∈ Cusp M.x)
    {E : Type} [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] {α : E →* MulAut Y.Q} (cα : Continuous fun z : E × Y.Q => α z.1 z.2) (iα : conj.range ≤ α.range)
    (ev : ∀ᶠ e in 𝓝 1, ∃ f : Y.Q, (∀ d, d ∈ D ↔ f * α e d * f⁻¹ ∈ D) ∧ ∀ c, ∃ w, f * α e (ι (M.x c)) * f⁻¹ = ι (w * M.x c * w⁻¹)) :
    ¬ ForallProfiniteActions M.Q fun _ _ _ κ => (∀ e, ∃ τ, M.RaisesMarksToPower (κ e) 1 τ) → (IsLocallyInnerOn κ ⊤ → IsLocallyInnerOn α D) → ¬ ∀ y, HasFiniteCyclicOrbit κ y ↔ HasFiniteCyclicOrbit α (ι y) := by
  intro H
  have ck : ∀ e, Continuous (α e) := fun e => cα.comp (.prodMk_right e)
  have cy : ∀ y, Continuous (α · y) := fun y => cα.comp (.prodMk_left y)
  let N : Subgroup E := ⟨⟨⟨{e | ∃ s : MulAut M.Q, (∀ y, α e (ι y) = ι (s y)) ∧ ∃ τ, M.RaisesMarksToPower s 1 τ}, fun ⟨s, a, b⟩ ⟨s', a', b'⟩ => ⟨s * s', fun y => by simp [a, a'], exists_by_one_mul b b'⟩⟩,
    1, by simp, 1, by_one_iff.2 ⟨continuous_id, by simp⟩⟩, fun {e} ⟨s, a, b⟩ => ⟨s⁻¹, fun y => (α e).injective (by simp [a]), actsOnSecondHomologyBy_one_inv b⟩⟩
  have mN : ∀ e, e ∈ N ↔ (∀ y, α e (ι y) ∈ D ∧ α e⁻¹ (ι y) ∈ D) ∧ ∀ c, ∃ w, α e (ι (M.x c)) = ι (w * M.x c * w⁻¹) := fun e => ⟨fun m => let ⟨_, a, _, b⟩ := m; let ⟨_, a', _⟩ := inv_mem m
    ⟨fun y => ⟨b3.le ⟨_, (a y).symm⟩, b3.le ⟨_, (a' y).symm⟩⟩, fun c => ⟨_, (a _).trans (congrArg ι ((by_one_iff.1 b).2 c))⟩⟩, fun ⟨a, b⟩ => by
    choose s hs using fun y => b3.ge (a y).1
    choose s' hs' using fun y => b3.ge (a y).2
    choose τ b using b
    exact ⟨⟨⟨s, s', fun y => b2 (by simp [hs, hs']), fun y => b2 (by simp [hs, hs'])⟩, fun y z => b2 (by simp [hs])⟩, fun y => (hs y).symm, τ,
      by_one_iff.2 ⟨(b1.isClosedEmbedding b2).isInducing.continuous_iff.2 (((ck e).comp b1).congr fun y => (hs y).symm), fun c => b2 ((hs _).trans (b c))⟩⟩⟩
  have cN : IsClosed (N : Set E) := by
    rw [show (N : Set E) = (⋂ y, (α · (ι y)) ⁻¹' D ∩ (fun e => α e⁻¹ (ι y)) ⁻¹' D) ∩ ⋂ c, Prod.fst '' {z : E × M.Q | α z.1 (ι (M.x c)) = ι (z.2 * M.x c * z.2⁻¹)} from Set.ext fun e => (mN e).trans (by simp [-map_mul, -map_inv])]
    exact (isClosed_iInter fun y => (cD.preimage (cy _)).inter (cD.preimage ((cy _).comp continuous_inv))).inter (isClosed_iInter fun c => isClosedMap_fst_of_compactSpace _ (isClosed_eq ((cy _).comp continuous_fst)
      (b1.comp ((continuous_snd.mul continuous_const).mul continuous_snd.inv))))
  have pN : MeasureValuedCocycles.Pf N := { toCompactSpace := isCompact_iff_compactSpace.1 cN.isCompact }
  have iN : ∀ e q, α e = conj (ι q) → e ∈ N := fun e q h => ⟨conj q, fun y => by simp [h], fun _ => q, by_one_iff.2 ⟨continuous_mulAut_conj₃ q, fun _ => rfl⟩⟩
  choose s s1 s2 using fun e : N => e.2
  let κ : N →* MulAut M.Q := .mk' s fun a b => MulEquiv.ext fun y => b2 (by simp [← s1])
  have hκ : ∀ e y, ι (κ e y) = α e.1 (ι y) := fun e y => (s1 e y).symm
  have bκ : ∀ e, ∃ τ, M.RaisesMarksToPower (κ e) 1 τ := s2
  have cκ : Continuous fun z : N × M.Q => κ z.1 z.2 := (b1.isClosedEmbedding b2).isInducing.continuous_iff.2 (by
    simp only [Function.comp_def, hκ]; exact cα.comp ((continuous_subtype_val.comp continuous_fst).prodMk (b1.comp continuous_snd)))
  have iκ : conj.range ≤ κ.range := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨e, he⟩ := iα ⟨ι q, rfl⟩
    exact ⟨⟨e, iN e q he⟩, MulEquiv.ext fun y => b2 (by simp [hκ, he])⟩
  have nI : (conj : Y.Q →* _).range.Normal := ⟨by rintro _ ⟨q, rfl⟩ k; exact ⟨k q, MulEquiv.ext fun y => by simp⟩⟩
  let I : Subgroup E := (conj : Y.Q →* _).range.comap α
  have h2 : (N ⊔ I).index ≠ 0 := by
    have : ∀ᶠ e in 𝓝 1, e ∈ N ⊔ I := ev.mono fun e ⟨f, a, b⟩ => by
      obtain ⟨e₀, h₀⟩ := iα ⟨f, rfl⟩
      have m : e₀ * e ∈ N := (mN _).2 ⟨fun y => ⟨by simpa [h₀] using (a _).1 (b3.le ⟨y, rfl⟩), (a _).2 (by simpa [h₀, mul_assoc] using b3.le ⟨y, rfl⟩)⟩, fun c => by simpa [h₀] using b c⟩
      rw [show e = e₀⁻¹ * (e₀ * e) by group]
      exact mul_mem (Subgroup.mem_sup_right (inv_mem (show e₀ ∈ I from ⟨f, h₀.symm⟩))) (Subgroup.mem_sup_left m)
    have := (N ⊔ I).quotient_finite_of_isOpen ((N ⊔ I).isOpen_of_mem_nhds this)
    exact Subgroup.index_ne_zero_of_finite
  refine H N κ cκ iκ bκ (fun h => ?_) fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨Hk, a, b⟩ := k_C cκ ⊤
    obtain ⟨Ha, a', b'⟩ := k_C cα D
    refine a'.2 (index_ne_zero_of_normal_of_sup_index_ne_zero (I := I) Hk (fun e ⟨f, h⟩ => (b' e).2 ⟨f, fun d _ => by simp [← h]⟩) (fun e m => (b' _).2 ?_) (a.1 h) h2)
    obtain ⟨f, hf⟩ := (b e).1 m
    exact ⟨ι f, fun d hd => by obtain ⟨y, rfl⟩ := b3.ge hd; rw [← hκ, hf y trivial]; simp⟩
  · obtain ⟨Hk, a, b⟩ := k_H cκ y
    obtain ⟨Ha, a', b'⟩ := k_H cα (ι y)
    refine a'.2 (index_ne_zero_of_normal_of_sup_index_ne_zero (I := I) Hk (fun e ⟨f, h⟩ => (b' e).2 ⟨f, by rw [← h]; exact self_mem_cyc₆ _⟩) (fun e m => (b' _).2 ?_) (a.1 h) h2)
    obtain ⟨q, w⟩ := (b e).1 m
    exact ⟨ι q, by rw [← hκ]; simpa using continuous_map_mem_cyc b1 w⟩
  · by_cases hc : y ∈ Cusp M.x
    · exact .of_forall fun e => let ⟨q, o⟩ := exists_conj_of_mem_cusp (bκ e) hc; ⟨q, by rw [o]; exact self_mem_cyc₆ _⟩
    refine ((continuous_subtype_val.tendsto (1 : N)).eventually h).mono fun e ⟨q, w⟩ => ?_
    rw [← hκ] at w
    have cyD : Cyc (ι y) ≤ D := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (b3.le ⟨y, rfl⟩)) cD
    rcases ml q⁻¹ (κ e y) (by simpa using cyD (mem_cyc_conj_iff₅.1 w)) with m | m
    · obtain ⟨r, hr⟩ := b3.ge (inv_mem m)
      rw [inv_inv] at hr
      exact ⟨r, mem_cyc_of_map_mem_cyc b1 b2 (by simpa [hr] using w)⟩
    · obtain ⟨q', o⟩ := exists_conj_of_mem_cusp (bκ e⁻¹) m
      exact absurd (by simpa [← o] using conj_mem_cusp₃ m q') hc
theorem auxiliary_property_of (ml : VertexGroupMalnormalOffEdges) : ActionOnVertex := by
  intro p _ Y k G k0 hG hR E _ _ _ α cα iα kp v
  have pr := proP_surfaceGroup Y
  obtain ⟨c, ms, zy⟩ := hG.1.1 v
  have key : ∀ (s : MulAut Y.Q) (u : ℤ_[p]ˣ), Continuous s → KeepsFlagsWithExponent s u G → ∃ f : Y.Q, (∀ d, d ∈ G.D v ↔ (conj f * s) d ∈ G.D v) ∧ ∀ j, ∃ w ∈ G.D v, AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p (G.z v j).1 u (w⁻¹ * (conj f * s) (G.z v j) * w) := fun s u cs kp => by
    obtain ⟨f, a, b⟩ := keeps_flags_vertex_conjugators hG.1 kp
    refine ⟨(f v)⁻¹, by simpa using a v, fun j => ?_⟩
    obtain ⟨d, m, e⟩ := zy j
    obtain ⟨d', m', w⟩ := b (G.ev v j)
    rw [(G.ev v j).2] at m' w
    exact ⟨_, mul_mem (mul_mem ((a ..).1 m) m') (inv_mem m), by simpa [mul_assoc] using padicPower_conj d (as_ex pr (conj (f v * d')⁻¹ * s).toMonoidHom (show Continuous fun y => _ * s y * _ by fun_prop) (u := u) (by simpa [mul_assoc] using w) (mem_cyc_conj_iff₅.1 (e.le (b0_self _))))⟩
  obtain ⟨M, ι, b1, b2, b3, -, -, b6, b9⟩ := W.vertexCusp_a Y.odd pr c ms
  have ce : ∀ e, G.c e = G.t e * (G.y (.inl (e, false)))⁻¹ * (G.t e)⁻¹ := fun e => (eq_inv_of_mul_eq_one_right (hG.1.2.1 e)).trans (by group)
  have vt : IsVertexEmbedding G v M ι := by
    refine ⟨b1, b2, b3, fun y => ⟨?_, ?_⟩⟩
    · rintro ⟨c', t, h⟩
      obtain ⟨j, o⟩ := b6 c'
      obtain ⟨d, -, e⟩ := zy j
      have h1 : (ι t)⁻¹ * ι y * ι t ∈ Cyc (d * G.y (G.ev v j).1 * d⁻¹) := e.le (by rw [← o]; simpa using continuous_map_mem_cyc b1 (mem_cyc_conj_iff₅.1 h))
      have h2 := mem_cyc_conj_iff₅.1 h1
      rcases hb : (G.ev v j).1 with (⟨i, _ | _⟩) | i
      · rw [hb] at h2
        refine ⟨i, G.t i * (ι t * d)⁻¹, ?_⟩
        rw [ce]
        exact mem_cyc_conj_iff₅.2 (b0_min (by simpa using inv_mem (b0_self (G.y (.inl (i, false)))⁻¹)) (by simpa [mul_assoc] using h2))
      · rw [hb] at h2
        exact ⟨i, (ι t * d)⁻¹, show _ ∈ Cyc (G.y (.inl (i, true))) by simpa [mul_assoc] using h2⟩
      · exact i.elim0
    · rintro ⟨e, h, m⟩
      by_cases y1 : y = 1
      · subst y1; exact ⟨0, 1, one_mem _⟩
      have fl : ∀ b (_ : G.vx b = v), ∀ w ∈ G.D v, w * ι y * w⁻¹ ∈ Cyc (G.y b) → y ∈ Cusp M.x := fun b o w i j => by
        obtain ⟨d, l, r⟩ := zy ((G.ev v).symm ⟨b, o⟩)
        rw [Equiv.apply_symm_apply] at r
        exact b9 y _ _ (inv_mem (mul_mem l i)) (mem_cyc_conj_iff₅.2 (r.ge (mem_cyc_conj_iff₅.2 (by simpa [mul_assoc] using j))))
      obtain ⟨o, i⟩ | ⟨o, i⟩ := hR.2.1 e v h _ (by simpa [map_eq_one_iff ι b2] using y1) m (by simpa [mul_assoc] using b3.le ⟨y, rfl⟩)
      · exact fl _ o.symm h i m
      rw [ce] at m
      exact fl _ o.symm _ i (b0_min (inv_mem (b0_self _)) (by simpa [mul_assoc] using mem_cyc_conj_iff₅.1 m))
  refine ⟨M, ι, vt, not_forall_finiteOrbit_iff_restrict_vertex b1 b2 b3 c (fun f y h => (ml p Y k G k0 hG hR v f (ι y) (b3.le ⟨y, rfl⟩) h).imp_right fun ⟨i, g, w⟩ => (vt.2.2.2 y).2 ⟨i, g, w⟩) cα iα (kp.mono fun e h => ?_)⟩
  obtain ⟨f, a, b⟩ := key _ _ (cα.comp (.prodMk_right e)) h
  refine ⟨f, a, fun c' => ?_⟩
  obtain ⟨i, o⟩ := b6 c'
  obtain ⟨w, m, t⟩ := b i
  obtain ⟨w, rfl⟩ := b3.ge m
  have t' : (ι w)⁻¹ * (f * α e (ι (M.x c')) * f⁻¹) * ι w = ι (M.x c') := by rw [o]; exact eq_of_padicPower_one t
  exact ⟨w, by rw [map_mul, map_mul, map_inv]; exact eq_mul_inv_of_mul_eq (inv_mul_eq_iff_eq_mul.1 ((mul_assoc ..).symm.trans t'))⟩
end ProPGrothendieck.SO.FiniteOrbits₃
