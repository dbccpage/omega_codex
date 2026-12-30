import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part11

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open AbsoluteGrothendieck
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)
open AbsoluteGrothendieck.CurveGroupType (Kill)
theorem sq_rel {G G' : Type} [Group G] [Group G'] (t : G →* G') {g n : ℕ} (α β : Fin g → G) (x : Fin n → G) : CuspedSurfaceGroupWeights.rel (fun i => t (α i)) (fun i => t (β i)) (fun c => t (x c)) = t (CuspedSurfaceGroupWeights.rel α β x) := by
  simp [CuspedSurfaceGroupWeights.rel, map_list_prod, List.map_ofFn, Function.comp_def]
section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
theorem exists_open_normal_subgroup_subset_nhds_one [TotallyDisconnectedSpace F] {W : Set F} (o : IsOpen W) (h : (1 : F) ∈ W) : ∃ N : Subgroup F, N.Normal ∧ IsOpen (N : Set F) ∧ (N : Set F) ⊆ W := by
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o h
  exact ⟨H.toSubgroup, H.isNormal', H.isOpen, hH⟩
omit [IsTopologicalGroup F] [CompactSpace F] in
theorem sq_ext (pa : PreAll α β x) {T : Type} [Group T] [Finite T] {t t' : F →* T} (h : IsLocallyConstant t) (h' : IsLocallyConstant t') (a : ∀ i, t (α i) = t' (α i)) (b : ∀ i, t (β i) = t' (β i))
    (c : ∀ i, t (x i) = t' (x i)) : t = t' :=
  (pa.2 T _ _ _ ((sq_rel t' α β x).trans ((congrArg t' pa.1).trans (map_one t')))).unique ⟨h, a, b, c⟩ ⟨h', fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem sq_op (pa : PreAll α β x) (V : Subgroup F) (hV : IsOpen (V : Set F)) (a : ∀ i, α i ∈ V) (b : ∀ i, β i ∈ V) (c : ∀ i, x i ∈ V) (f : F) : f ∈ V := by
  have : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have hl := CurveGroupType.SchreierSpanningTrees.sc_lc_perm (CurveGroupType.SchreierSpanningTrees.sc_lc_pt V hV _ (CurveGroupType.SchreierSpanningTrees.sc_quot_b V) (CurveGroupType.SchreierSpanningTrees.sc_quot_tr V))
  let l := MulAction.toPermHom F (F ⧸ V)
  obtain ⟨t, ⟨ht, ta, tb, tc⟩, -⟩ := pa.2 (V.map l) (fun i => ⟨_, Subgroup.mem_map_of_mem _ (a i)⟩) (fun i => ⟨_, Subgroup.mem_map_of_mem _ (b i)⟩) (fun i => ⟨_, Subgroup.mem_map_of_mem _ (c i)⟩)
    (Subtype.ext ((sq_rel (V.map l).subtype _ _ _).symm.trans ((sq_rel l α β x).trans ((congrArg l pa.1).trans (map_one l)))))
  have h := sq_ext pa (t := (Subgroup.subtype _).comp t) (t' := l) (by rw [MonoidHom.coe_comp]; exact ht.comp _) hl (fun i => by rw [MonoidHom.comp_apply, ta]; rfl) (fun i => by rw [MonoidHom.comp_apply, tb]; rfl)
    fun i => by rw [MonoidHom.comp_apply, tc]; rfl
  obtain ⟨v, hv, hvf⟩ := (t f).2
  have h3 : v • ((1 : F) : F ⧸ V) = f • ((1 : F) : F ⧸ V) := DFunLike.congr_fun (hvf.trans (DFunLike.congr_fun h f)) ((1 : F) : F ⧸ V)
  rw [← CurveGroupType.SchreierSpanningTrees.sc_quot_b, ← h3, CurveGroupType.SchreierSpanningTrees.sc_quot_b]
  exact hv
theorem sq_dn [TotallyDisconnectedSpace F] (pa : PreAll α β x) (D : Subgroup F) (hD : IsClosed (D : Set F)) (a : ∀ i, α i ∈ D) (b : ∀ i, β i ∈ D) (c : ∀ i, x i ∈ D) (f : F) : f ∈ D := by
  by_contra hf
  obtain ⟨N, _, oN, hN⟩ := exists_open_normal_subgroup_subset_nhds_one (W := (fun n => f * n) ⁻¹' (D : Set F)ᶜ) (hD.isOpen_compl.preimage (by fun_prop)) (by simpa using hf)
  obtain ⟨d, hd, m, hm, e⟩ := Subgroup.mem_sup_of_normal_right.1 (sq_op pa (D ⊔ N) (Subgroup.isOpen_mono le_sup_right oN) (fun i => Subgroup.mem_sup_left (a i)) (fun i => Subgroup.mem_sup_left (b i)) (fun i => Subgroup.mem_sup_left (c i)) f)
  exact hN (inv_mem hm) (show f * m⁻¹ ∈ D by rw [← e, mul_inv_cancel_right]; exact hd)
end
theorem sq_q {F P : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] {g : ℕ} {α β : Fin g → F} {x : Fin 1 → F} (pa : PreAll α β x) {a b : Fin g → P} {y : Fin 0 → P} (pb : PreAll a b y) : ∃ q : F →* P, Kill (Set.range x) q := by
  classical
  have r0 : ∀ {T : Type} [Group T] (m : P →* T) (ξ : Fin 1 → T), ξ 0 = 1 → CuspedSurfaceGroupWeights.rel (fun i => m (a i)) (fun i => m (b i)) ξ = 1 := fun m ξ h => by
    have := (sq_rel m a b y).trans ((congrArg m pb.1).trans (map_one m))
    simp only [CuspedSurfaceGroupWeights.rel, List.ofFn_zero, List.prod_nil, mul_one] at this
    simp [CuspedSurfaceGroupWeights.rel, this, h]
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (F × P), Γ = (Subgroup.closure (Set.range (fun i => (α i, a i)) ∪ Set.range (fun i => (β i, b i)) ∪ {(x 0, 1)})).topologicalClosure := ⟨_, rfl⟩
  have cΓ : IsClosed (Γ : Set (F × P)) := hΓ ▸ Subgroup.isClosed_topologicalClosure _
  have sΓ : ∀ z ∈ Set.range (fun i => (α i, a i)) ∪ Set.range (fun i => (β i, b i)) ∪ {(x 0, (1 : P))}, z ∈ Γ := fun z m => hΓ ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_closure m)
  have gα : ∀ i, (α i, a i) ∈ Γ := fun i => sΓ _ (.inl (.inl ⟨i, rfl⟩))
  have gβ : ∀ i, (β i, b i) ∈ Γ := fun i => sΓ _ (.inl (.inr ⟨i, rfl⟩))
  have gx : (x 0, (1 : P)) ∈ Γ := sΓ _ (.inr rfl)
  have lev : ∀ N : Subgroup P, N.Normal → IsOpen (N : Set P) → ∃ K : Subgroup F, IsOpen (K : Set F) ∧ ∀ z ∈ Γ, z.1 ∈ K → z.2 ∈ N := fun N _ oN => by
    have := N.quotient_finite_of_isOpen oN
    obtain ⟨t, ⟨lt, ta, tb, tc⟩, -⟩ := pa.2 (P ⧸ N) (fun i => QuotientGroup.mk' N (a i)) (fun i => QuotientGroup.mk' N (b i)) (fun _ => 1) (r0 (QuotientGroup.mk' N) (fun _ => 1) rfl)
    have lm := sq_lc (QuotientGroup.mk' N) (by rw [QuotientGroup.ker_mk']; exact oN)
    have le : Γ ≤ (t.comp (MonoidHom.fst F P)).eqLocus ((QuotientGroup.mk' N).comp (MonoidHom.snd F P)) := by
      rw [hΓ]
      refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) ?_
      · rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
        exacts [ta i, tb i, (tc 0).trans (map_one (QuotientGroup.mk' N)).symm]
      · have : (((t.comp (MonoidHom.fst F P)).eqLocus ((QuotientGroup.mk' N).comp (MonoidHom.snd F P)) : Subgroup (F × P)) : Set (F × P)) = ⋃ c : P ⧸ N, {f | t f = c} ×ˢ {u | QuotientGroup.mk' N u = c} := by
          ext z
          exact ⟨fun h => Set.mem_iUnion.2 ⟨_, rfl, Eq.symm h⟩, fun h => (Set.mem_iUnion.1 h).elim fun c k => k.1.trans k.2.symm⟩
        rw [this]
        exact isClosed_iUnion_of_finite fun c => (lt.isClosed_fiber c).prod (lm.isClosed_fiber c)
    exact ⟨t.ker, lt.isOpen_fiber 1, fun z m k => (QuotientGroup.eq_one_iff _).1 ((le m).symm.trans k)⟩
  have one : ∀ z ∈ Γ, z.1 = 1 → z.2 = 1 := fun z m k => by
    by_contra h
    obtain ⟨N, nN, oN, hN⟩ := exists_open_normal_subgroup_subset_nhds_one (W := ({z.2} : Set P)ᶜ) isOpen_compl_singleton (fun o => h (Eq.symm o))
    obtain ⟨K, -, hK⟩ := lev N nN oN
    exact hN (hK z m (k ▸ K.one_mem)) rfl
  have uq : ∀ {f u v}, (f, u) ∈ Γ → (f, v) ∈ Γ → u = v := fun {f u v} h k => inv_mul_eq_one.1 (one _ (mul_mem (inv_mem h) k) (inv_mul_cancel f))
  have kΓ : IsCompact (Γ : Set (F × P)) := cΓ.isCompact
  have ex : ∀ f, ∃ u, (f, u) ∈ Γ := fun f => by
    obtain ⟨z, m, rfl⟩ := sq_dn pa (Γ.map (MonoidHom.fst F P)) (kΓ.image continuous_fst).isClosed (fun i => ⟨_, gα i, rfl⟩) (fun i => ⟨_, gβ i, rfl⟩) (fun i => ⟨_, Subsingleton.elim 0 i ▸ gx, rfl⟩) f
    exact ⟨z.2, m⟩
  have ex' : ∀ u, ∃ f, (f, u) ∈ Γ := fun u => by
    obtain ⟨z, m, rfl⟩ := sq_dn pb (Γ.map (MonoidHom.snd F P)) (kΓ.image continuous_snd).isClosed (fun i => ⟨_, gα i, rfl⟩) (fun i => ⟨_, gβ i, rfl⟩) (fun i => i.elim0) u
    exact ⟨z.1, m⟩
  choose q hq using ex
  let Q : F →* P := MonoidHom.mk' q fun f f' => uq (hq _) (mul_mem (hq f) (hq f'))
  have Qe : ∀ {f u}, (f, u) ∈ Γ → Q f = u := fun h => uq (hq _) h
  have Qc : Continuous Q := continuous_of_continuousAt_one Q (by
    intro W hW
    rw [map_one] at hW
    obtain ⟨W', s, o, m⟩ := mem_nhds_iff.1 hW
    obtain ⟨N, nN, oN, hN⟩ := exists_open_normal_subgroup_subset_nhds_one o m
    obtain ⟨K, oK, hK⟩ := lev N nN oN
    exact Filter.mem_map.2 (Filter.mem_of_superset (oK.mem_nhds K.one_mem) fun f k => s (hN (hK _ (hq f) k))))
  refine ⟨Q, Qc, fun u => (ex' u).imp fun f h => Qe h, ?_, fun T _ _ t lt ht f hf => ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact Qe (Subsingleton.elim 0 c ▸ gx)
  · have r1 := (sq_rel t α β x).trans ((congrArg t pa.1).trans (map_one t))
    obtain ⟨s, ⟨ls, sa, sb, -⟩, -⟩ := pb.2 T (fun i => t (α i)) (fun i => t (β i)) Fin.elim0 (by
      simp only [CuspedSurfaceGroupWeights.rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, ht _ ⟨0, rfl⟩] at r1
      simpa [CuspedSurfaceGroupWeights.rel] using r1)
    have := sq_ext pa (t := s.comp Q) (t' := t) (ls.comp_continuous Qc) lt (fun i => (congrArg s (Qe (gα i))).trans (sa i)) (fun i => (congrArg s (Qe (gβ i))).trans (sb i))
      fun i => (congrArg s (Qe (Subsingleton.elim 0 i ▸ gx))).trans ((map_one s).trans (ht _ ⟨i, rfl⟩).symm)
    rw [← this]
    exact (congrArg s hf).trans (map_one s)
end ProPGrothendieck.MotivicMarkedExtensions.T1
