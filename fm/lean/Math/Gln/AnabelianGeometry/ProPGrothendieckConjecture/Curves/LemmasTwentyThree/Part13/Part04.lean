import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.A.P Multiplicative
theorem exists_isRetractionOfRank_ker_eq {p : ℕ} [hp : Fact p.Prime] (Y : A.P.Su p) (g : ℕ) (g1 : 1 ≤ g) (I : Subgroup Y.Q) (nI : I.Normal) (cI : IsClosed (I : Set Y.Q)) (hc : ∀ O : OpenSubgroup Y.Q, I ≤ O →
    Nat.card {l : O.toSubgroup →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d : O.toSubgroup, d.1 ∈ I → l d = 1} = p ^ (O.toSubgroup.index * (g - 1) + 1)) : ∃ t : Y.Q →* Y.Q, IsRetractionOfRank g t ∧ t.ker = I := by
  obtain ⟨S, hS⟩ : ∃ S : OpenSubgroup Y.Q, S.toSubgroup ⊔ I = ⊤ := ⟨⊤, top_sup_eq _⟩
  obtain ⟨z, hz⟩ := a6_sep hp.out (fun s : S.toSubgroup => (MonoidHom.eval (⟨s.1, trivial⟩ : (⊤ : Subgroup Y.Q))).ker) g (bfL Y I ⊤)
    (((hc ⊤ le_top).trans (by rw [show (⊤ : OpenSubgroup Y.Q).toSubgroup.index = 1 from Subgroup.index_top, one_mul, Nat.sub_add_cancel g1])).dvd) fun l m a => MonoidHom.ext fun x => by
      have : S.toSubgroup ⊔ I ≤ l.ker.map (Subgroup.subtype ⊤) := sup_le (fun s h => ⟨_, a ⟨s, h⟩, rfl⟩) fun s h => ⟨⟨s, trivial⟩, m.2 _ h, rfl⟩
      obtain ⟨y, b, c⟩ := this (hS.ge x.2)
      exact Subtype.ext c ▸ b
  let H := (Subgroup.closure (Set.range fun i => (z i : Y.Q))).topologicalClosure
  have mn : ∀ K : Subgroup Y.Q, IsClosed (K : Set Y.Q) → (∀ i, (z i).1 ∈ K) → H ≤ K := fun K c a =>
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 a)) c
  have zH : ∀ i, (z i).1 ∈ H := fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)
  have cH : IsClosed (H : Set Y.Q) := Subgroup.isClosed_topologicalClosure _
  have : CompactSpace H := isCompact_iff_compactSpace.1 cH.isCompact
  let π := (QuotientGroup.mk' I).comp H.subtype
  have cπ : Continuous π := QuotientGroup.continuous_mk.comp continuous_subtype_val
  have cl : ∀ U : Subgroup H, IsClosed (U : Set H) → IsClosed ((U.map π).comap (QuotientGroup.mk' I) : Set Y.Q) := fun U c =>
    (c.isCompact.image cπ).isClosed.preimage QuotientGroup.continuous_mk
  have le : ∀ U : Subgroup H, I ≤ (U.map π).comap (QuotientGroup.mk' I) := fun U => (QuotientGroup.ker_mk' I).ge.trans (MonoidHom.ker_le_comap _ _)
  have sj : Function.Surjective π := by
    have e := ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨_, cl ⊤ isClosed_univ⟩
    have t : ((⊤ : Subgroup H).map π).comap (QuotientGroup.mk' I) = ⊤ := e.trans (sInf_eq_top.2 fun N ⟨o, hN⟩ => by
      by_contra n
      obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o N.one_mem
      obtain ⟨l, c, a, b⟩ := exists_continuous_character_le_ker_ne_top Y (.id _) continuous_id V N hV n
      have := hz (l.comp (Subgroup.subtype ⊤)) ⟨c.comp continuous_subtype_val, fun d m => a (hN (le ⊤ m))⟩ fun i => a (hN ⟨⟨_, zH i⟩, trivial, rfl⟩)
      exact b (top_unique fun x _ => (DFunLike.congr_fun this ⟨x, trivial⟩ :)))
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, -, h⟩ := t.ge (Subgroup.mem_top x)
    exact ⟨y, h⟩
  have ij : Function.Injective π := (injective_iff_map_eq_one π).2 fun n hn => by
    by_contra n1
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := n.1)) fun o => n1 (Subtype.ext (Eq.symm o))
    let U := π.ker ⊔ V.toSubgroup.comap H.subtype
    have oU : IsOpen (U : Set H) := Subgroup.isOpen_mono le_sup_right (V.isOpen.preimage continuous_subtype_val)
    have := U.quotient_finite_of_isOpen oU
    have := U.finiteIndex_of_finite_quotient
    let O := (U.map π).comap (QuotientGroup.mk' I)
    have ix : O.index = U.index := by
      rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective I), ← Subgroup.index_comap_of_surjective _ sj, Subgroup.comap_map_eq_self le_sup_left]
    have : O.FiniteIndex := ⟨ix ▸ Subgroup.FiniteIndex.index_ne_zero⟩
    have c := hc ⟨O, O.isOpen_of_isClosed_of_finiteIndex (cl U (U.isClosed_of_isOpen oU))⟩ (le U)
    obtain ⟨f, b⟩ := card_continuous_characters_mul_pow_index_le (A := Multiplicative (ZMod p)) (fun i => (⟨_, zH i⟩ : H)) (fun K k a => top_unique fun x _ => by
      obtain ⟨y, s, t⟩ := mn (K.map H.subtype) (k.isCompact.image continuous_subtype_val).isClosed (fun i => ⟨_, a i, rfl⟩) x.2
      exact Subtype.ext t ▸ s) U oU
    rw [Nat.card_congr toAdd, Nat.card_zmod, show U.index * g + 1 = O.index * (g - 1) + 1 + U.index by rw [ix, add_right_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel g1], pow_add] at b
    let j : U →* O := (H.subtype.comp U.subtype).codRestrict O fun u => ⟨u.1, u.2, rfl⟩
    have cj : Continuous j := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    let ρ : bfL Y I O → {l : U →* Multiplicative (ZMod p) // Continuous l} := fun l => ⟨l.1.comp j, l.2.1.comp cj⟩
    have iρ : Function.Injective ρ := fun l m e => Subtype.ext (MonoidHom.ext fun o => by
      obtain ⟨u, s, t⟩ := o.2
      have r : ((j ⟨u, s⟩)⁻¹ * o).1 ∈ I := QuotientGroup.eq.1 t
      have r' : l.1 (j ⟨u, s⟩) = m.1 (j ⟨u, s⟩) := DFunLike.congr_fun (congrArg Subtype.val e) ⟨u, s⟩
      rw [← mul_inv_cancel_left (j ⟨u, s⟩) o, map_mul, map_mul m.1, l.2.2 _ r, m.2.2 _ r, r'])
    have bρ := iρ.bijective_of_nat_card_le ((Nat.le_of_mul_le_mul_right b (pow_pos hp.out.pos _)).trans c.ge)
    obtain ⟨l, c, a, b⟩ := exists_continuous_character_le_ker_ne_top Y (H.subtype.comp U.subtype) (continuous_subtype_val.comp continuous_subtype_val) V _ le_rfl fun o =>
      hV (o.ge (Subgroup.mem_top ⟨n, Subgroup.mem_sup_left hn⟩)) rfl
    obtain ⟨m, hm⟩ := bρ.2 ⟨l, c⟩
    obtain rfl : m.1.comp j = l := congrArg Subtype.val hm
    have : U ≤ (m.1.comp j).ker.map U.subtype := sup_le (fun s h => ⟨⟨s, Subgroup.mem_sup_left h⟩, m.2.2 _ ((QuotientGroup.eq_one_iff _).1 h), rfl⟩)
      fun s h => ⟨⟨s, Subgroup.mem_sup_right h⟩, a h, rfl⟩
    refine b (top_unique fun x _ => ?_)
    obtain ⟨y, s, t⟩ := this x.2
    exact Subtype.ext t ▸ s
  let E := MulEquiv.ofBijective π ⟨ij, sj⟩
  have cE : Continuous E.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := E.toEquiv) cπ
  let t := (H.subtype.comp E.symm.toMonoidHom).comp (QuotientGroup.mk' I)
  have fx : ∀ h : H, t h = h := fun h => congrArg Subtype.val (E.symm_apply_apply h)
  have r : t.range = H := le_antisymm (by rintro _ ⟨x, rfl⟩; exact Subtype.prop _) fun h m => ⟨h, fx ⟨h, m⟩⟩
  refine ⟨t, ⟨continuous_subtype_val.comp (cE.comp QuotientGroup.continuous_mk), fun y => fx _, _, congrArg _ r⟩, ?_⟩
  ext x
  simp [t]
end ProPGrothendieck.CurveTowers.W
