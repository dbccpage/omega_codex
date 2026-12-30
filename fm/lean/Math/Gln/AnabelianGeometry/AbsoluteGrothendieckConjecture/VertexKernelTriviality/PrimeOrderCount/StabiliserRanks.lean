import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.PrimeOrderCount.InvertedEdges

namespace AbsoluteGrothendieck.LeglessGraphSystems.PrimeOrderCount
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ HasCharacterRank IsConjugacyRepresentatives)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem zpowers_mul_sup_of_mem {M : Subgroup F} {u c : F} (hu : u ∈ M) :
    Subgroup.zpowers (u * c) ⊔ M = Subgroup.zpowers c ⊔ M := by
  refine le_antisymm (sup_le (Subgroup.zpowers_le.2 (Subgroup.mul_mem _ (Subgroup.mem_sup_right hu)
    (Subgroup.mem_sup_left (Subgroup.mem_zpowers c)))) le_sup_right) (sup_le (Subgroup.zpowers_le.2 ?_) le_sup_right)
  have := Subgroup.mul_mem (Subgroup.zpowers (u * c) ⊔ M) (Subgroup.mem_sup_right (M.inv_mem hu))
    (Subgroup.mem_sup_left (Subgroup.mem_zpowers (u * c)))
  rwa [inv_mul_cancel_left] at this

theorem preserves_zpowers_sup {M : Subgroup F} {c : F} {φ : MulAut F} (h : PreservesSubgroup φ M) (hc : φ c * c⁻¹ ∈ M) :
    PreservesSubgroup φ (Subgroup.zpowers c ⊔ M : Subgroup F) := by
  rw [preserves_iff_autImage_eq, autImage_sup, preserves_iff_autImage_eq.1 h, ← zpowers_mul_sup_of_mem (c := c) hc, inv_mul_cancel_right]
  exact congrArg (· ⊔ M) (MonoidHom.map_zpowers _ c)

section
variable {S : Sys F 0} {a : Act S} (ok : a.Ok) {M : OpenSubgroup F} {e : a.E} (he : PreservesSubgroup (a.κ e) M)
include ok he

theorem operator_vertex_equivariant {s : F} (hs : s ∈ SubgroupNormaliser (M : Subgroup F)) (v : (S.X M).V) :
    a.ev M e ((S.X M).av s v) = (S.X M).av (a.κ e s) (a.ev M e v) := by
  have o : OperatorSystem a.E a.κ a.ι := ⟨ok.cont, ok.inn, ok.eqv⟩
  have hs' := (preserves_normalizer he s).2 hs
  rw [← ok.ev_ι M s hs, ← ok.ev_ι M _ hs', ← ok.ev_mul M _ _ he ((preserves_operator_inclusion_iff o).2 hs),
    ← ok.ev_mul M _ _ ((preserves_operator_inclusion_iff o).2 hs') he, ok.eqv, inv_mul_cancel_right]
theorem operator_dart_equivariant {s : F} (hs : s ∈ SubgroupNormaliser (M : Subgroup F)) (d : (S.X M).Dt) :
    a.ed M e ((S.X M).ad s d) = (S.X M).ad (a.κ e s) (a.ed M e d) := by
  have o : OperatorSystem a.E a.κ a.ι := ⟨ok.cont, ok.inn, ok.eqv⟩
  have hs' := (preserves_normalizer he s).2 hs
  rw [← ok.dartAction_inner M s hs, ← ok.dartAction_inner M _ hs', ← ok.dartAction_mul M _ _ he ((preserves_operator_inclusion_iff o).2 hs),
    ← ok.dartAction_mul M _ _ ((preserves_operator_inclusion_iff o).2 hs') he, ok.eqv, inv_mul_cancel_right]
theorem operator_vertex_injective : Function.Injective (a.ev M e) := by
  refine Function.LeftInverse.injective (g := a.ev M e⁻¹) fun v => ?_
  rw [← ok.ev_mul M _ _ (by rw [map_inv]; exact preserves_subgroup_inv he) he, inv_mul_cancel, ← map_one a.ι,
    ok.ev_ι M 1 (Subgroup.one_mem _), (S.X M).vertexAction_trivial 1 (Subgroup.one_mem _)]
theorem operator_dart_injective : Function.Injective (a.ed M e) := by
  refine Function.LeftInverse.injective (g := a.ed M e⁻¹) fun v => ?_
  rw [← ok.dartAction_mul M _ _ (by rw [map_inv]; exact preserves_subgroup_inv he) he, inv_mul_cancel, ← map_one a.ι,
    ok.dartAction_inner M 1 (Subgroup.one_mem _), (S.X M).ad_N 1 (Subgroup.one_mem _)]
theorem act_operator_vertex_eq_iff {c : F} (hc : c ∈ SubgroupNormaliser (M : Subgroup F)) (h : a.κ e c * c⁻¹ ∈ M) (v : (S.X M).V) :
    (S.X M).av c (a.ev M e v) = a.ev M e v ↔ (S.X M).av c v = v := by
  rw [← (operator_vertex_injective ok he).eq_iff (b := v), operator_vertex_equivariant ok he hc, ← inv_mul_cancel_right (a.κ e c) c,
    (S.X M).vertexActionMul _ (le_normaliser_self _ h) _ hc, (S.X M).vertexAction_trivial _ h]
theorem invertsDart_operator_iff {U : Subgroup F} (hU : U ≤ SubgroupNormaliser (M : Subgroup F)) (h : PreservesSubgroup (a.κ e) U) (d : (S.X M).Dt) :
    invertsDart (S.X M) U (a.ed M e d) ↔ invertsDart (S.X M) U d := by
  refine ⟨fun ⟨s, hs, q⟩ => ?_, fun ⟨s, hs, q⟩ => ⟨a.κ e s, (h s).2 hs, by
    rw [← operator_dart_equivariant ok he (hU hs), q, (ok.gr M e he d).1]⟩⟩
  have hs' := (preserves_subgroup_inv h s).2 hs
  refine ⟨_, hs', operator_dart_injective ok he ?_⟩
  rw [operator_dart_equivariant ok he (hU hs'), (ok.gr M e he d).1, ← q]
  simp
open Classical in
theorem sum_invertsDart_target_operator {U : Subgroup F} (hU : U ≤ SubgroupNormaliser (M : Subgroup F)) (h : PreservesSubgroup (a.κ e) U) (v : (S.X M).V) :
    ∑ d : (S.X M).Dt, (if (S.X M).tgt d = a.ev M e v ∧ invertsDart (S.X M) U d then (1 : ℤ) else 0) =
      ∑ d : (S.X M).Dt, (if (S.X M).tgt d = v ∧ invertsDart (S.X M) U d then (1 : ℤ) else 0) := by
  rw [← (Finite.injective_iff_bijective.1 (operator_dart_injective ok he)).sum_comp]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [invertsDart_operator_iff ok he hU h, ← (ok.gr M e he d).2, (operator_vertex_injective ok he).eq_iff]
end

variable [CompactSpace F] [T2Space F] {p : ℕ} [Fact p.Prime] {T : SubgroupTreeData F} {g : ℕ} {M : Subgroup F}

theorem rank_inf_normalizer_autImage {φ : MulAut F} (hc : Continuous φ) {U V : Subgroup F} (hM : PreservesSubgroup φ M) (hU : PreservesSubgroup φ U) {k : ℕ}
    (h : HasCharacterRank p (LevelTreeComparison.Op p M) (U ⊓ SubgroupNormaliser V) k) : HasCharacterRank p (LevelTreeComparison.Op p M) (U ⊓ SubgroupNormaliser (cA φ V)) k := by
  have := rank_autImage hc h
  rwa [autImage_pResidual_of_preserves hc hM, autImage_inf, preserves_iff_autImage_eq.1 hU, autImage_normalizer] at this

theorem rank_inf_normalizer_conj {U V : Subgroup F} (hU : U ≤ SubgroupNormaliser M) {s : F} (hs : s ∈ U) {k : ℕ}
    (h : HasCharacterRank p (LevelTreeComparison.Op p M) (U ⊓ SubgroupNormaliser V) k) : HasCharacterRank p (LevelTreeComparison.Op p M) (U ⊓ SubgroupNormaliser (cj s V)) k :=
  rank_inf_normalizer_autImage (φ := MulAut.conj s) (by
    show Continuous fun y : F => s * y * s⁻¹
    fun_prop) (preserves_conj_iff_mem_normalizer.2 (hU hs)) (preserves_conj_iff_mem_normalizer.2 (le_normaliser_self U hs)) h

theorem exists_stabiliser_rank_function (a : T.Ax1 p (nil F) g M) (rk : ∀ V ∈ T.VertexSubgroups M, HasCharacterRank p (LevelTreeComparison.Op p M) V (T.dg M V + 1)) {c : F} {l : ℕ}
    (hc : c ∈ SubgroupNormaliser M) (hl : l.Prime) (hp : l ≠ p) (h : c ^ l ∈ M) (hn : c ∉ M) : ∃ h : T.VertexClasses₂ M → ℕ,
    (∀ (V : Subgroup F) (hV : V ∈ T.VertexSubgroups M),
      HasCharacterRank p (LevelTreeComparison.Op p M) ((Subgroup.zpowers c ⊔ M) ⊓ SubgroupNormaliser V) (h (T.mv M V hV))) ∧
    ∀ v : T.VertexClasses₂ M, c ∈ (levelGraphOf a).K v → h v = (levelGraphOf a).de v + 1 := by
  have hU := zpowers_sup_le_normalizer hc
  have pw : ∀ w ∈ Subgroup.zpowers c ⊔ M, w ^ l ∈ M := fun w hw => relIndex_zpowers_sup_eq_prime hc hl h hn ▸ pow_relIndex_mem_of_le_normaliser hU hw
  have h1 : ∀ V ∈ T.VertexSubgroups M, V ≤ (Subgroup.zpowers c ⊔ M) ⊓ SubgroupNormaliser V := fun V hV =>
    le_inf (le_trans (a.sub V (Or.inl hV)).2.1 le_sup_right) (le_normaliser_self V)
  have h3 : ∀ V ∈ T.VertexSubgroups M, ∀ w ∈ M, w ∈ SubgroupNormaliser V → w ∈ V := fun V hV w b1 b2 =>
    (a.sub V (Or.inl hV)).2.2 ▸ (⟨b1, b2⟩ : w ∈ M ⊓ SubgroupNormaliser V)
  have h2 : ∀ V ∈ T.VertexSubgroups M, ∀ w ∈ (Subgroup.zpowers c ⊔ M) ⊓ SubgroupNormaliser V, w ^ l ∈ V := fun V hV w hw =>
    h3 V hV _ (pw w hw.1) (Subgroup.pow_mem _ hw.2 l)
  choose h hh using fun q : T.VertexClasses₂ M => exists_rank_of_pow_mem hl hp (h1 _ q.out.2) (h2 _ q.out.2) (rk _ q.out.2)
  have k1 : ∀ (V : Subgroup F) (hV : V ∈ T.VertexSubgroups M),
      HasCharacterRank p (LevelTreeComparison.Op p M) ((Subgroup.zpowers c ⊔ M) ⊓ SubgroupNormaliser V) (h (T.mv M V hV)) := fun V hV => by
    obtain ⟨u, hu, e⟩ := vertexClass_out_eq_conj V hV
    have := rank_inf_normalizer_conj hU (Subgroup.mem_sup_right (M.inv_mem hu)) (hh (T.mv M V hV))
    rwa [e, cj_inv_cj_eq_self] at this
  refine ⟨h, k1, fun v hv => ?_⟩
  obtain ⟨V, hV, rfl⟩ := exists_vertexClass_rep v
  obtain ⟨u, hu, hk⟩ := (mem_levelGraphOf_vertexKernel_iff a V hV c).1 hv
  refine Eq.trans ?_ (congrArg (· + 1) (lvOf_de_mv a V hV).symm)
  have hO := (a.sub V (Or.inl hV)).1.le
  have uc : u * c ∈ Subgroup.zpowers c ⊔ M := zpowers_mul_sup_of_mem (c := c) hu ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have hz : ∀ k ∈ Subgroup.zpowers (u * c), CentralisesModProPResidual p M V k := fun k hk' =>
    mem_Ks_iff_Kc.1 ((Subgroup.zpowers_le.2 (mem_Ks_iff_Kc.2 hk)) hk')
  refine character_rank_unique (k1 V hV) (rank_of_central_mod_extension (Z := Subgroup.zpowers (u * c)) hl hp (h1 V hV) (h2 V hV) hO
    (fun k hk' => ⟨a.kN V hV _ (pw k (Subgroup.zpowers_le.2 uc hk')) (hz _ (Subgroup.pow_mem _ hk' l)),
      (hz k hk').2⟩) (fun w hw => ?_) (rk V hV))
  obtain ⟨k, hk'⟩ := exists_mul_pow_inv_mem_of_mem_zpowers_sup hk.1 hl.pos (pw _ uc) (zpowers_mul_sup_of_mem (c := c) hu ▸ hw.1)
  have m1 := Subgroup.pow_mem _ (Subgroup.mem_zpowers (u * c)) k
  exact ⟨_, m1, h3 V hV _ hk' (Subgroup.mul_mem _ hw.2 (Subgroup.inv_mem _ (mem_Nm_of_Kc (hz _ m1) hO le_rfl)))⟩

end
end AbsoluteGrothendieck.LeglessGraphSystems.PrimeOrderCount
