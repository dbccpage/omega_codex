import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.LevelGraphLemmas

namespace AbsoluteGrothendieck.VertexKernelTriviality
open AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem mem_procyclic_conj_iff₂ (h z y : F) : y ∈ Cyc (h * z * h⁻¹) ↔ h⁻¹ * y * h ∈ Cyc z := by
  have key : ∀ (h z y : F), y ∈ Cyc z → h * y * h⁻¹ ∈ Cyc (h * z * h⁻¹) := by
    intro h z y hy
    have hc : IsClosed {y : F | h * y * h⁻¹ ∈ Cyc (h * z * h⁻¹)} :=
      (Subgroup.isClosed_topologicalClosure _).preimage (f := fun y : F => h * y * h⁻¹) (by fun_prop)
    refine closure_minimal (s := (Subgroup.zpowers z : Set F)) ?_ hc hy
    rintro _ ⟨i, rfl⟩
    exact Subgroup.le_topologicalClosure _ ⟨i, by simp [conj_zpow]⟩
  constructor
  · intro hy; simpa [mul_assoc] using key h⁻¹ _ _ hy
  · intro hy; simpa [mul_assoc] using key h _ _ hy

theorem procyclic_mul_comm {z s t : F} [T2Space F] (hs : s ∈ Cyc z) (ht : t ∈ Cyc z) : s * t = t * s := by
  let c := Subgroup.commGroupTopologicalClosure (Subgroup.zpowers z) fun a b => by
    obtain ⟨_, i, rfl⟩ := a
    obtain ⟨_, j, rfl⟩ := b
    exact Subtype.ext (zpow_mul_comm z i j)
  exact congrArg Subtype.val (c.mul_comm ⟨s, hs⟩ ⟨t, ht⟩)

theorem cuspGroupAtLevel_mul_le_conj {p : ℕ} {N : Subgroup F} {h : F} (hh : h ∈ SubgroupNormaliser N) (z f : F) {V : Subgroup F} (hV : CuspGroupAtLevel p N z f ≤ V) :
    CuspGroupAtLevel p N z (h * f) ≤ cj h V := by
  refine sup_le (fun y hy => mem_cj_iff_conj_mem.2 (hV (Subgroup.mem_sup_left ⟨?_, ?_⟩)))
    fun y hy => mem_cj_iff_conj_mem.2 (hV (Subgroup.mem_sup_right ?_))
  · have := hy.1
    rw [show h * f * z * (h * f)⁻¹ = h * (f * z * f⁻¹) * h⁻¹ by group] at this
    exact (mem_procyclic_conj_iff₂ _ _ _).1 this
  · simpa using conj_mem_of_mem_normaliser₃ ((SubgroupNormaliser N).inv_mem hh) hy.2
  · simpa using memProPResidual_conj_mem ((SubgroupNormaliser N).inv_mem hh) hy

variable {p : ℕ} [Fact p.Prime] {T : SubgroupTreeData F} {n : ℕ} {x : Fin n → F} {g : ℕ} {N : Subgroup F}

theorem coprime_relIndex_of_pow_mem [CompactSpace F] (hN : IsOpen (N : Set F)) {K : Subgroup F} (hK : K ≤ SubgroupNormaliser N)
    (h : ∀ k ∈ K, ∃ m : ℕ, Nat.Coprime p m ∧ k ^ m ∈ N) : Nat.Coprime p (N.relIndex K) := by
  have hn : (N.subgroupOf K).Normal := ⟨fun u hu g => by
    rw [Subgroup.mem_subgroupOf] at hu ⊢
    exact conj_mem_of_mem_normaliser₃ (hK g.2) hu⟩
  have hi : N.index ≠ 0 := by
    have : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen _ hN
    exact Subgroup.index_ne_zero_of_finite
  have hr : (N.subgroupOf K).index ≠ 0 := fun h0 => hi (Subgroup.index_eq_zero_of_relIndex_eq_zero h0)
  have : Finite (K ⧸ N.subgroupOf K) := Nat.finite_of_card_ne_zero hr
  refine (Nat.Prime.coprime_iff_not_dvd Fact.out).2 fun hd => ?_
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := K ⧸ N.subgroupOf K) p hd
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨m, hm, hk⟩ := h k.1 k.2
  have h1 : (k : K ⧸ N.subgroupOf K) ^ m = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]; exact hk
  have h2 := orderOf_dvd_of_pow_eq_one h1
  rw [hq] at h2
  exact (Fact.out : p.Prime).one_lt.ne' (hm.eq_one_of_dvd h2)

theorem pow_mem_of_mul_pow_mem {k u : F} (hk : k ∈ SubgroupNormaliser N) (hu : u ∈ N) (m : ℕ) (h : (u * k) ^ m ∈ N) : k ^ m ∈ N := by
  have hkl : ∀ i : ℕ, (u * k) ^ i * (k ^ i)⁻¹ ∈ N := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := N.mul_mem hu (conj_mem_of_mem_normaliser₃ hk ih)
      convert this using 1
      rw [pow_succ', pow_succ]
      group
  simpa using N.mul_mem (N.inv_mem (hkl m)) h

theorem levelGraphOf_singleLevel_properties [CompactSpace F] [T2Space F] (hN : IsOpen (N : Set F)) (a : T.Ax1 p x g N) : (levelGraphOf a).IsAdmissibleLevelGraph p x g := by
  have hKn : ∀ (V : Subgroup F) (u k : F), u ∈ N → CentralisesModProPResidual p N V (u * k) → k ∈ SubgroupNormaliser N := fun V u k hu h => by
    simpa using (SubgroupNormaliser N).mul_mem ((SubgroupNormaliser N).inv_mem (le_normaliser_self N hu)) h.1
  have hfix : ∀ (X : Subgroup F) (u k : F), u * k ∈ SubgroupNormaliser X → X = cj u (cj k X) := fun X u k h => by
    rw [← cj_mul_eq_cj_cj, mem_Nm_iff_cj_eq.1 h]
  refine ⟨fun d => ?_, fun h hh d => ?_, fun h hh j f => ?_, fun j f z hz => ?_, fun v v' => ?_, fun v => ?_,
    fun d => ?_, fun j f k hk => ?_, fun v => ?_, ?_⟩
  · obtain ⟨C, U, U', hC, rfl⟩ := exists_eq_md d
    rfl
  · obtain ⟨C, U, U', hC, rfl⟩ := exists_eq_md d
    rw [levelGraphOf_dartAction_mk a hh]
    exact ⟨levelGraphOf_dartAction_mk a hh _ _ _ _, lvOf_av_mv a hh _ _⟩
  · obtain ⟨V, hV, hc⟩ := (a.leg j f).exists
    rw [levelGraphOf_leg_eq_of_cuspGroup_le a j f V hV hc, lvOf_av_mv a hh, levelGraphOf_leg_eq_of_cuspGroup_le a j (h * f) _ _ (cuspGroupAtLevel_mul_le_conj hh _ _ hc)]
  · obtain ⟨V, hV, hc⟩ := (a.leg j f).exists
    rw [levelGraphOf_leg_eq_of_cuspGroup_le a j f V hV hc]
    refine levelGraphOf_leg_eq_of_cuspGroup_le a j _ V hV ?_
    have h1 : z * x j = x j * z := procyclic_mul_comm hz (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
    unfold CuspGroupAtLevel at hc ⊢
    rwa [show f * z * x j * (f * z)⁻¹ = f * (z * x j) * z⁻¹ * f⁻¹ by group, h1,
      show f * (x j * z) * z⁻¹ * f⁻¹ = f * x j * f⁻¹ by group]
  · obtain ⟨V, hV, rfl⟩ := exists_vertexClass_rep v
    obtain ⟨V', hV', rfl⟩ := exists_vertexClass_rep v'
    have := a.conn (fun W => ∃ hW : W ∈ T.VertexSubgroups N, (levelGraphOf a).JoinedByStableDarts N (fun _ : F => False) (T.mv N V hV) (T.mv N W hW))
      (fun W hW u hu ⟨_, b⟩ => ⟨a.eqV u (le_normaliser_self N hu) W hW, by
        rwa [← (vertexClass_eq_iff_conj (h := hW) (h' := a.eqV u (le_normaliser_self N hu) W hW)).2 ⟨u, hu, rfl⟩]⟩)
      (fun C V1 V2 hC ⟨_, b⟩ => ⟨hC.2.2.1, b.tail ⟨T.md N C V1 V2 hC, rfl, rfl, fun _ h => h.elim⟩⟩)
      V hV V' hV' ⟨hV, Relation.ReflTransGen.refl⟩
    exact this.2
  · obtain ⟨V, hV, rfl⟩ := exists_vertexClass_rep v
    have hs := a.sub V (Or.inl hV)
    refine ⟨le_sup_left, fun k hk => ?_, coprime_relIndex_of_pow_mem hN (fun k hk => ?_) fun k hk => ?_, fun h hh k hk => ?_⟩
    · obtain ⟨u, hu, h⟩ := (mem_levelGraphOf_vertexKernel_iff a V hV k).1 hk
      refine ⟨hKn V u k hu h, ?_⟩
      rw [lvOf_av_mv a (hKn V u k hu h)]
      exact vertexClass_eq_iff_conj.2 ⟨u, hu, hfix V u k (mem_Nm_of_Kc h hs.1.le le_rfl)⟩
    · obtain ⟨u, hu, h⟩ := (mem_levelGraphOf_vertexKernel_iff a V hV k).1 hk
      exact hKn V u k hu h
    · obtain ⟨u, hu, h⟩ := (mem_levelGraphOf_vertexKernel_iff a V hV k).1 hk
      obtain ⟨m, m1, m2⟩ := a.kp V hV _ h
      exact ⟨m, m1, pow_mem_of_mul_pow_mem (hKn V u k hu h) hu m m2⟩
    · obtain ⟨u, hu, h1⟩ := (mem_levelGraphOf_vertexKernel_iff a V hV k).1 hk
      rw [lvOf_av_mv a hh, mem_levelGraphOf_vertexKernel_iff]
      refine ⟨h * u * h⁻¹, conj_mem_of_mem_normaliser₃ hh hu, ?_⟩
      convert Kc_cj_conj hh h1 using 1
      group
  · obtain ⟨C, U, U', hC, rfl⟩ := exists_eq_md d
    rw [levelGraphOf_tgt_mk]
    have hst : ∀ s ∈ SubgroupNormaliser N, (levelGraphOf a).ad s (T.md N C U U' hC) = T.md N C U U' hC →
        ∃ u ∈ N, u * s ∈ SubgroupNormaliser N ⊓ SubgroupNormaliser C ⊓ SubgroupNormaliser U' := fun s hs h => by
      rw [levelGraphOf_dartAction_mk a hs] at h
      obtain ⟨u, hu, e1, -, e3⟩ := md_eq_md_iff.1 h
      exact ⟨u, hu, ⟨(SubgroupNormaliser N).mul_mem (le_normaliser_self N hu) hs, mem_Nm_iff_cj_eq.2 (by rw [cj_mul_eq_cj_cj, ← e1])⟩,
        mem_Nm_iff_cj_eq.2 (by rw [cj_mul_eq_cj_cj, ← e3])⟩
    refine ⟨fun k hk => ?_, fun s hs t ht h1 h2 => ?_⟩
    · obtain ⟨u, hu, h⟩ := (mem_levelGraphOf_vertexKernel_iff a U' _ k).1 hk
      have n1 := mem_Nm_of_Kc h (a.sub C (Or.inr hC.1)).1.le hC.2.2.2.2.2
      have n2 := mem_Nm_of_Kc h (a.sub U' (Or.inl hC.2.2.1)).1.le le_rfl
      rw [levelGraphOf_dartAction_mk a (hKn U' u k hu h)]
      refine md_eq_md_iff.2 ⟨u, hu, hfix C u k n1, ?_, hfix U' u k n2⟩
      rw [← cj_mul_eq_cj_cj]
      have he := conjSubgroupTriple_mem_Ds a (u * k) h.1 (C, U, U') hC
      rcases a.two C U U' hC _ he.2.1 (by
        have := cj_le_cj_of_le (u * k) hC.2.2.2.2.1
        rwa [mem_Nm_iff_cj_eq.1 n1] at this) with e | e
      · exact e.symm
      · exact absurd (e.trans (mem_Nm_iff_cj_eq.1 n2).symm) he.2.2.2.1
    · obtain ⟨u, hu, s1⟩ := hst s hs h1
      obtain ⟨u', hu', t1⟩ := hst t ht h2
      rw [mem_levelGraphOf_vertexKernel_iff]
      refine ⟨(u * s) * (u' * t) * (u * s)⁻¹ * (u' * t)⁻¹ * (s * t * s⁻¹ * t⁻¹)⁻¹, ?_, by
        rw [inv_mul_cancel_right]; exact a.kcm C U U' hC _ s1 _ t1⟩
      have c1 := conj_mem_of_mem_normaliser₃ hs hu'
      have c2 := conj_mem_of_mem_normaliser₃ ((SubgroupNormaliser N).mul_mem ((SubgroupNormaliser N).mul_mem hs ht) ((SubgroupNormaliser N).inv_mem hs)) (N.inv_mem hu)
      have c3 := conj_mem_of_mem_normaliser₃ ((SubgroupNormaliser N).mul_mem ((SubgroupNormaliser N).mul_mem ((SubgroupNormaliser N).mul_mem hs ht) ((SubgroupNormaliser N).inv_mem hs))
        ((SubgroupNormaliser N).inv_mem ht)) (N.inv_mem hu')
      convert N.mul_mem (N.mul_mem (N.mul_mem hu c1) c2) c3 using 1
      group
  · obtain ⟨V, hV, hc⟩ := (a.leg j f).exists
    rw [levelGraphOf_leg_eq_of_cuspGroup_le a j f V hV hc, mem_levelGraphOf_vertexKernel_iff] at hk
    obtain ⟨u, hu, h⟩ := hk
    obtain ⟨u', hu', h'⟩ := a.legK j f V hV hc _ h
    exact ⟨u' * u, N.mul_mem hu' hu, by rwa [mul_assoc]⟩
  · obtain ⟨V, hV, rfl⟩ := exists_vertexClass_rep v
    rw [lvOf_de_mv]; exact a.pos V hV
  · obtain ⟨r, V, h1, h2, h3⟩ := a.finV
    rw [← h3]
    let φ : Fin r → (levelGraphOf a).V := fun i : Fin r => T.mv N (V i) (h1 i)
    refine (Fintype.sum_bijective φ ⟨fun i j e => ?_, fun v => ?_⟩ _ _ fun i => (lvOf_de_mv a _ _).symm).symm
    · exact (h2 (V j) (h1 j)).unique (vertexClass_eq_iff_conj.1 e) ⟨1, N.one_mem, (cj_one_eq_self _).symm⟩
    · obtain ⟨W, hW, rfl⟩ := exists_vertexClass_rep v
      obtain ⟨i, hi, -⟩ := h2 W hW
      exact ⟨i, vertexClass_eq_iff_conj.2 hi⟩

end
end AbsoluteGrothendieck.VertexKernelTriviality
