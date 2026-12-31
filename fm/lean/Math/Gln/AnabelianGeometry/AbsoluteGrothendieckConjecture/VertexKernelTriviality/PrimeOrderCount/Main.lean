import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.PrimeOrderCount.StabiliserRanks

namespace AbsoluteGrothendieck.LeglessGraphSystems.PrimeOrderCount
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ HasCharacterRank IsConjugacyRepresentatives)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section

open Classical in
theorem sum_vertices_ite_fixed_mul_eq {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {p : ℕ} [Fact p.Prime] {T : SubgroupTreeData F}
    {g : ℕ} {M : Subgroup F} (a : T.Ax1 p (nil F) g M) {c : F} {l : ℕ} (hc : c ∈ SubgroupNormaliser M) (hl : l.Prime)
    (h : c ^ l ∈ M) {n : ℕ} {V : Fin n → Subgroup F} (rp : IsConjugacyRepresentatives (T.VertexSubgroups M) (Subgroup.zpowers c ⊔ M) V)
    (f : (levelGraphOf a).V → ℤ) (finv : ∀ q : (levelGraphOf a).V, f ((levelGraphOf a).av c q) = f q) :
    ∑ q : (levelGraphOf a).V, (if (levelGraphOf a).av c q = q then (l : ℤ) else 1) * f q =
      l * ∑ i : Fin n, f (T.mv M (V i) (rp.1 i)) := by
  have hU := zpowers_sup_le_normalizer hc
  refine sum_ite_fixed_mul_eq_of_zpowers_sup hc hl h (levelGraphOf a).av (levelGraphOf a).vertexActionMul (levelGraphOf a).vertexAction_trivial (fun i : Fin n => T.mv M (V i) (rp.1 i)) f finv
    (fun q _ => ?_) fun i j s hs e => ?_
  · obtain ⟨W, hW, rfl⟩ := exists_vertexClass_rep q
    obtain ⟨i, ⟨u, hu, rfl⟩, -⟩ := rp.2 W hW
    exact ⟨i, u, hu, (lvOf_av_mv a (hU hu) _ _).symm⟩
  · obtain ⟨u, hu, e1⟩ := vertexClass_eq_iff_conj.1 (e.trans (lvOf_av_mv a (hU hs) _ _))
    exact conj_representatives_index_inj rp hs (Subgroup.mem_sup_right hu) e1

theorem primeOrderCountFormula_holds (p : ℕ) [Fact p.Prime] : PrimeOrderCountFormula p := by
  intro F _ _ _ _ _ _ g T a E _ κ ι σ u b aok l M c hl hp hc hn h
  classical
  have a1 := a.1 M
  have b1 := b.one M
  have ok := levelGraphOf_singleLevel_properties M.isOpen a1
  have hU := zpowers_sup_le_normalizer hc
  have cU : c ∈ Subgroup.zpowers c ⊔ (M : Subgroup F) := Subgroup.mem_sup_left (Subgroup.mem_zpowers c)
  obtain ⟨H, H1, H2⟩ := exists_stabiliser_rank_function a1 b1.rk hc hl hp h hn
  let U : OpenSubgroup F := ⟨Subgroup.zpowers c ⊔ (M : Subgroup F), Subgroup.isOpen_mono le_sup_right M.isOpen⟩
  obtain ⟨n, V, rV⟩ : ∃ (n : ℕ) (V : Fin n → Subgroup F), IsConjugacyRepresentatives (T.VertexSubgroups M) (Subgroup.zpowers c ⊔ (M : Subgroup F)) V := by
    obtain ⟨r, V, h1, h2, -⟩ := a1.finV
    refine exists_conj_representatives_of_le le_sup_right (Set.finite_range V) fun W hW => ?_
    obtain ⟨i, hi, -⟩ := h2 W hW
    exact ⟨V i, ⟨i, rfl⟩, h1 i, hi⟩
  obtain ⟨m, C, rC⟩ : ∃ (n : ℕ) (V : Fin n → Subgroup F), IsConjugacyRepresentatives (T.Ed M) (Subgroup.zpowers c ⊔ (M : Subgroup F)) V := by
    obtain ⟨S, h1, h2⟩ := a1.finE
    refine exists_conj_representatives_of_le le_sup_right (h1.image fun t => t.1) fun W hW => ?_
    obtain ⟨V1, V2, e⟩ := b1.ends W hW
    obtain ⟨t, t1, t2, s, hs, e1, -⟩ := h2 _ _ _ e
    exact ⟨t.1, ⟨t, t1, rfl⟩, t2.1, s, hs, e1⟩
  have eqa := (b.two M U ⟨le_sup_right, hU⟩).eqa n m V C (fun i => H (T.mv M (V i) (rV.1 i))) rV rC
    fun i => H1 _ _
  have s1 : ∑ v : (levelGraphOf a1).V, (levelGraphOf a1).de v = (M : Subgroup F).index * (2 * g - 2) := ok.2.2.2.2.2.2.2.2.2
  have s2 := sum_vertices_ite_fixed_mul_eq a1 hc hl h rV (fun v => (H v : ℤ) - 1) fun q => by
    obtain ⟨W, hW, rfl⟩ := exists_vertexClass_rep q
    exact congrArg (fun y : ℕ => (y : ℤ) - 1) ((congrArg H (lvOf_av_mv a1 hc W hW)).trans
      (character_rank_unique (H1 _ (a1.eqV c hc W hW)) (rank_inf_normalizer_conj hU cU (H1 W hW))))
  have s3 := sum_invertsDart_eq_mul_card_invertsEdge a1 ok hc hl h b1.ends rC
  have ix : l * (Subgroup.zpowers c ⊔ (M : Subgroup F)).index = (M : Subgroup F).index := by
    rw [← Subgroup.relIndex_mul_index (le_sup_right : (M : Subgroup F) ≤ Subgroup.zpowers c ⊔ M), relIndex_zpowers_sup_eq_prime hc hl h hn]
  refine ⟨fun v : (levelGraphOf a1).V => l * ((levelGraphOf a1).de v : ℤ) - (if (levelGraphOf a1).av c v = v then (l : ℤ) else 1) *
    ((H v : ℤ) - 1) + ∑ d : (levelGraphOf a1).Dt, (if (levelGraphOf a1).tgt d = v ∧
      invertsDart (levelGraphOf a1) (Subgroup.zpowers c ⊔ M) d then (1 : ℤ) else 0), fun e he hec v => ?_, ?_⟩
  · have kU := preserves_zpowers_sup he hec
    have q1 := sum_invertsDart_target_operator aok he hU kU v
    have q2 := act_operator_vertex_eq_iff aok he hc hec v
    obtain ⟨W, hW, rfl⟩ := exists_vertexClass_rep v
    have q0 := operator_apply_vertex_mk a b M he W hW
    have hW' := b1.eV e he W hW
    have q3 : (levelGraphOf a1).de ((actOf a b).ev M e (T.mv M W hW)) = (levelGraphOf a1).de (T.mv M W hW) := by
      have r := rank_autImage (b.operatorDatum.cont e) (b1.rk W hW)
      rw [autImage_pResidual_of_preserves (b.operatorDatum.cont e) he] at r
      exact (congrArg _ q0).trans ((lvOf_de_mv a1 _ hW').trans
        ((Nat.succ_injective (character_rank_unique (b1.rk _ hW') r)).trans (lvOf_de_mv a1 W hW).symm))
    have q4 : H ((actOf a b).ev M e (T.mv M W hW)) = H (T.mv M W hW) :=
      (congrArg H q0).trans (character_rank_unique (H1 _ hW') (rank_inf_normalizer_autImage (b.operatorDatum.cont e) he kU (H1 W hW)))
    exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg (fun y : ℕ => (l : ℤ) * y) q3)
      (congrArg₂ (· * ·) (if_congr q2 rfl rfl) (congrArg (fun y : ℕ => (y : ℤ) - 1) q4))) q1
  · refine (Finset.sum_filter_of_ne (p := fun v : (levelGraphOf a1).V => c ∉ (levelGraphOf a1).K v)
      fun v _ hv hk => hv ?_).trans ?_
    · rw [if_pos ((ok.2.2.2.2.2.1 v).2.1 hk).2, H2 v hk, Finset.sum_eq_zero]
      · push_cast; ring
      · intro d _
        refine if_neg fun ⟨e, hd⟩ => act_dart_ne_of_invertsDart a1 hc hl.pos h hd ((ok.2.2.2.2.2.2.1 d).1 c ?_)
        rw [e]; exact hk
    · have s4 : ∑ v : (levelGraphOf a1).V, ∑ d : (levelGraphOf a1).Dt, (if (levelGraphOf a1).tgt d = v ∧
          invertsDart (levelGraphOf a1) (Subgroup.zpowers c ⊔ M) d then (1 : ℤ) else 0) = _ :=
        Finset.sum_comm.trans ((Finset.sum_congr rfl fun d _ => by
          simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]).trans s3)
      have s5 := congrArg (Nat.cast : ℕ → ℤ) eqa
      have s6 := congrArg (Nat.cast : ℕ → ℤ) s1
      have s7 := congrArg (Nat.cast : ℕ → ℤ) ix
      rw [Finset.sum_sub_distrib] at s2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at s2
      rw [Nat.cast_sum] at s5 s6
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul] at s5
      rw [Nat.cast_mul] at s7
      refine (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) ((Finset.sum_sub_distrib _ _).trans
        (congrArg₂ (· - ·) ((Finset.mul_sum _ _ _).symm.trans (congrArg _ s6)) s2)) s4)).trans ?_
      rw [s5, Nat.cast_mul, ← s7]
      ring

end
end AbsoluteGrothendieck.LeglessGraphSystems.PrimeOrderCount
