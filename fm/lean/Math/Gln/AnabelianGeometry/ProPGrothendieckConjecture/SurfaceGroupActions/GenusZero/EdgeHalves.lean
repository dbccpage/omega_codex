import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.MovedGeneratorStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.ReductionContinuity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Combined
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TreeAndVertexCurves

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
theorem character_eq_one_of_genus_zero {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hM : MarkSys p α β x) (hg : g = 0) (l : F →* Multiplicative ℤ_[p]) (hl : Continuous l)
    (hx : ∀ c, l (x c) = 1) (q : F) : l q = 1 := by
  subst hg
  by_contra h
  have : TotallyDisconnectedSpace (Multiplicative ℤ_[p]) := inferInstanceAs (TotallyDisconnectedSpace ℤ_[p])
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := l q)) (Ne.symm h)
  have : Finite (_ ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have : DiscreteTopology (_ ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  obtain ⟨t, -, hu⟩ := hM.2.2.2 (_ ⧸ U.toSubgroup) (IsPGroup.iff_card.2 (MarkedLine.g1_pro U.toOpenSubgroup)) 1 1 1 (by simp [CuspedSurfaceGroupWeights.rel, List.prod_ofFn])
  have h1 := hu ((QuotientGroup.mk' U.toSubgroup).comp l) ⟨(IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp hl), fun i => i.elim0, fun i => i.elim0, fun c => by simp [hx]⟩
  have h2 := hu 1 ⟨IsLocallyConstant.const _, fun i => i.elim0, fun i => i.elim0, fun c => rfl⟩
  have h3 : l q ∈ U.toSubgroup := (QuotientGroup.eq_one_iff _).1 (DFunLike.congr_fun (h1.trans h2.symm) q)
  exact hU h3 rfl
variable {k n : ℕ} (G : CuspidalGraphOfGroups F k n)
def isEndVertex (v : Fin (G.r + 1)) : Prop := ∀ a b, G.vx (.inl a) = v → G.vx (.inl b) = v → a = b
omit [IsTopologicalGroup F] in
theorem exists_ne_isEndVertex (hC : G.Conn p) (hk : k = G.r) (k0 : k ≠ 0) (w : Fin (G.r + 1)) : ∃ v ≠ w, isEndVertex G v := by
  by_contra h
  push Not at h
  let c : Fin (G.r + 1) → ℕ := fun v => (Finset.univ.filter fun a : Fin k × Bool => G.vx (.inl a) = v).card
  have h1 : ∑ v, c v = 2 * G.r := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun a : Fin k × Bool => G.vx (.inl a)) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    simp [hk, mul_comm]
  have h2 : ∀ v ∈ Finset.univ.erase w, 2 ≤ c v := fun v hv => by
    have := h v (Finset.ne_of_mem_erase hv)
    unfold isEndVertex at this
    push Not at this
    obtain ⟨a, b, s, t, u⟩ := this
    exact Finset.one_lt_card.2 ⟨a, by simpa using s, b, by simpa using t, u⟩
  have h3 : _ ≤ ∑ v ∈ Finset.univ.erase w, c v := Finset.card_nsmul_le_sum _ _ _ h2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at h1
  rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
  have h4 : c w = 0 := by omega
  have h5 : ∀ a, G.vx (.inl a) ≠ w := fun a => by simpa using Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h4) (Finset.mem_univ a)
  exact h5 (⟨0, by omega⟩, true) (Ps.ps_conn_prop G hC (· = w) (fun e => iff_of_false (h5 _) (h5 _)) w _ rfl)
omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem exists_two_legs_of_isEndVertex {v} (h : isEndVertex G v) (h3 : 3 ≤ G.nv v) : ∃ i i', i ≠ i' ∧ G.vx (.inr i) = v ∧ G.vx (.inr i') = v := by
  by_contra hn
  push Not at hn
  have := Fintype.card_le_of_injective (fun j => (G.ev v j).1.isLeft) fun a b e => (G.ev v).injective (by
    beta_reduce at e
    revert e
    rcases G.ev v a with ⟨a | a, s⟩ <;> rcases G.ev v b with ⟨b | b, t⟩ <;> intro e
    · exact Subtype.ext (congrArg Sum.inl (h a b s t))
    · cases e
    · cases e
    · exact Subtype.ext (congrArg Sum.inr (by_contra fun u => hn a b u s t)))
  simp at this
  omega
theorem character_trivial_on_endVertex_group {x : Fin n → F} {v} (hS : G.Str p x) (hM : G.IsMarkedGraph p x) (h : isEndVertex G v) (h0 : G.gv v = 0) (l : F →* Multiplicative ℤ_[p]) (hl : Continuous l)
    (hx : ∀ j, G.vx (.inr j) = v → l (x j) = 1) : ∀ d ∈ G.D v, l d = 1 := fun d hd => by
  obtain ⟨⟨u, hu⟩, hc⟩ := hM
  have hm := (hS.1 v).2.1
  have h1 : ∀ j a, (G.ev v j).1 = .inr a → l (G.z v j) = 1 := fun j a e => by
    obtain ⟨s, -, hs⟩ := hu v j
    have h2 := MarkedLine.toAdd_map_padicPow_eq_mul hl hs
    obtain ⟨t, ht⟩ := isConj_iff.1 (hc a)
    have h3 := hx a (e ▸ (G.ev v j).2)
    rw [← ht] at h3
    rw [e, show l (G.y (.inr a)) = 1 by simpa using h3] at h2
    simpa using h2
  refine character_eq_one_of_genus_zero hm h0 (l.comp (G.D v).subtype) (hl.comp continuous_subtype_val) (fun j => ?_) ⟨d, hd⟩
  rcases e : (G.ev v j).1 with a | a
  · have h2 := congrArg (l.comp (G.D v).subtype) hm.2.2.1
    rw [Ps.ps_map_rel, map_one, CuspedSurfaceGroupWeights.rel, List.prod_ofFn, List.prod_ofFn, Finset.prod_eq_one (fun i _ => by simp), one_mul, Finset.prod_eq_single j] at h2
    · exact h2
    · intro j' _ hj
      rcases e' : (G.ev v j').1 with a' | a'
      · exact absurd ((G.ev v).injective (Subtype.ext (by rw [e, e', h a' a (e' ▸ (G.ev v j').2) (e ▸ (G.ev v j).2)]))) hj
      · exact h1 j' a' e'
    · simp
  · exact h1 j a e
end
theorem genusZero_NK_holds : NodeFourPointClassSplits := by
  intro p _ Γ E _ _ _ _ _ _ π n x o hp hH hN
  obtain ⟨k, G, ⟨hS, -, hC, hK, -, hM⟩, -, hNo, hE⟩ := markedTreeAction_holds p hp Γ E π 0 n _ _ x hH
  obtain ⟨-, πc, -, hP, hx, -⟩ := hH
  have k0 : k ≠ 0 := by
    rintro rfl
    exact hN fun c h1 h2 h3 => ((hNo c h1 h2).1 h3).elim fun e _ => e.elim0
  have hk := Ps.connected_graph_le_card_edges G hC
  unfold CuspidalGraphOfGroups.Cnt at hK
  have g0 : ∀ v, G.gv v = 0 := fun v => by
    have : G.gv v ≤ ∑ w, G.gv w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    omega
  have h3 : ∀ v, 3 ≤ G.nv v := fun v => by
    have := (hS.1 v).2.1.2.1
    have := g0 v
    omega
  obtain ⟨v, vo, hv⟩ := exists_ne_isEndVertex G hC (by omega) k0 (G.vx (.inr o))
  obtain ⟨w, wv, hw⟩ := exists_ne_isEndVertex G hC (by omega) k0 v
  obtain ⟨i, i', ii, hi, hi'⟩ := exists_two_legs_of_isEndVertex G hv (h3 v)
  obtain ⟨m, mo, hm⟩ : ∃ m ≠ o, G.vx (.inr m) = w := by
    obtain ⟨a, b, s, t, u⟩ := exists_two_legs_of_isEndVertex G hw (h3 w)
    by_cases e : a = o
    · exact ⟨b, e ▸ s.symm, u⟩
    · exact ⟨a, e, t⟩
  have hj : ∀ j, G.vx (.inr j) = v → j ≠ o ∧ j ≠ m := fun j e => ⟨fun s => vo (s ▸ e.symm), fun s => wv (hm ▸ s ▸ e)⟩
  have hO : MarkedLine.MarkIndicesDistinct i i' o m := ⟨(hj i hi).1, (hj i hi).2, hj i' hi'⟩
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage πc : IsClosed (π.ker : Set E)).isCompact
  have mk : ProPGrothendieck.IsProPPuncturedSphereGroup p x := ⟨by have := hx.2.1; omega, by simpa [CuspedSurfaceGroupWeights.rel] using hx.2.2.1, fun P _ _ h ξ e => by
    simpa [funext_iff] using hx.2.2.2 P h Fin.elim0 Fin.elim0 ξ (by simpa [CuspedSurfaceGroupWeights.rel] using e)⟩
  obtain ⟨-, hL, -, -, -, hA⟩ := MarkedLine.markedLine_G1 p π.ker n x mk (A.index_eq_prime_pow_of_proP hP)
  obtain ⟨l, hl⟩ := (hL o m).exists
  have hD := character_trivial_on_endVertex_group G hS hM hv (g0 v) l hl.1 fun j e => Multiplicative.toAdd.injective (by rw [hl.2, if_neg (hj j e).1, if_neg (hj j e).2]; simp)
  choose c hc using fun j => isConj_iff.1 (hM.2 j)
  refine ⟨i, i', m, (l (c i)).toAdd - (l (c i')).toAdd, ii, mo, hO, fun e => ?_⟩
  obtain ⟨I, hI, f, -, hf⟩ := hE e
  choose d hd hy using hf
  generalize hφ : MulAut.conjNormal (H := π.ker) e = φ at hy
  have φc : Continuous φ := hφ ▸ Continuous.subtype_mk (f := fun q : π.ker => e * q * e⁻¹) (by fun_prop) _
  have s : MarkedLine.ConjugatesMarksToPowers p x φ (chE π e) fun j => φ (c j) * (f (G.vx (.inr j)) * d (.inr j)) * (c j)⁻¹ := fun j => by
    have := padicPower_conj (c j) (hy (.inr j))
    rw [hI j, hc] at this
    change MarkedGraphOfGroups.IsPadicPower₄ p _ _ _
    convert this using 1
    rw [← hc j]
    simp only [map_mul, map_inv]
    group
  have W : ∀ q, (l (φ q)).toAdd = chE π e * (l q).toAdd := fun q => by
    have := character_eq_one_of_genus_zero hx rfl (l.comp φ.toMonoidHom / (MarkedLine.g1_m (chE π e)).comp l) ((hl.1.comp φc).div' ((MarkedLine.g1_mc _).comp hl.1))
      (fun j => div_eq_one.2 (Multiplicative.toAdd.injective (MarkedLine.g1_l hl.1 s j))) q
    exact congrArg Multiplicative.toAdd (div_eq_one.1 this)
  have z : ∀ j, G.vx (.inr j) = v → l (d (.inr j)) = 1 := fun j e => hD _ (by have := hd (.inr j); rwa [← I.hvx, hI j, e] at this)
  rw [(hA i i' o m hO).1 φ _ _ l s hl]
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, W, z i hi, z i' hi', hi, hi', toAdd_one]
  ring
end ProPGrothendieck.SurfaceGroupOuterActions.K
