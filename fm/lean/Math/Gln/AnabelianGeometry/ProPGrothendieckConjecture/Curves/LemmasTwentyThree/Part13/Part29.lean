import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part28
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part57

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.T.B
open ProPGrothendieck.CurveTowers.A.P (isFreeProPOn_of_surfaceGroup_with_cusp exists_hom_cusp_eq_ite exists_equiv_fin_sum_zero_one)
open scoped Classical
set_option maxHeartbeats 800000 in
theorem gr_holds : FreeLayersOverBase := by
  rintro p hp Y γ r S t ⟨g2, ⟨ct, tt, z, hz⟩, tc, cd⟩ B J a _ ⟨tB, ba⟩ ne di rfl
  have : Pf Y.Q := {}
  have := profinite_of_isOpen_subgroup_torsion _ B.isOpen
  obtain ⟨γ, rfl⟩ := Nat.exists_eq_add_of_le' g2
  obtain ⟨kB, nK⟩ := gr_nm S B J a
  obtain ⟨g, k, T, A, ε, a0, lg, ng, hK, c1, c2, ea, ct'⟩ := gr_mk S B a ba ne di
  obtain ⟨n, hn⟩ : ∃ n : Fin (k + 1) → ℕ, ∀ b, (if b ∈ A then 0 else p ^ ε b : ℤ_[p]) = n b := ⟨fun b => if b ∈ A then 0 else p ^ ε b, fun b => by beta_reduce; split_ifs <;> simp⟩
  have cK : IsClosed ((Kf S B J a).subgroupOf B : Set B.toSubgroup) := hK ▸ Subgroup.isClosed_topologicalClosure _
  have mK : ∀ i, T.c i (ofAdd 1) ^ n i ∈ (Kf S B J a).subgroupOf B := fun i => hK ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (by exact ⟨i, by simp only [hn, sh_nat]⟩))
  have kn : ∀ (R : Subgroup B.toSubgroup) [R.Normal], IsClosed (R : Set B.toSubgroup) → (∀ i ∉ A, T.c i (ofAdd 1) ^ n i ∈ R) → (Kf S B J a).subgroupOf B ≤ R := fun R _ c m =>
    hK ▸ Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 fun i => (em (i ∈ A)).elim (fun o => by simp [o]) fun o => by rw [hn, sh_nat]; exact m i o)) c
  have rz : ∀ R : Subgroup Y.Q, IsClosed (R : Set Y.Q) → (∀ i, z i ∈ R) → t.range ≤ R := fun R c m x o => closure_minimal ((Subgroup.closure_le R).2 (Set.range_subset_iff.2 m)) c (hz.le o)
  have zr : ∀ i, z i ∈ t.range := fun i => hz.ge (subset_closure (Subgroup.subset_closure ⟨i, rfl⟩))
  have mm : ∀ {H : Subgroup Y.Q} (R : Subgroup H) d, d.1 ∈ R.map H.subtype ↔ d ∈ R := fun R d => Subgroup.mem_map_iff_mem Subtype.val_injective
  let t' : B.toSubgroup →* B.toSubgroup := (t.comp B.toSubgroup.subtype).codRestrict _ fun x => tB ⟨x, rfl⟩
  have ct1 : Continuous t' := (ct.comp continuous_subtype_val).subtype_mk _
  replace tc : ∀ i s, t' (T.c i (ofAdd s)) = 1 := fun i s => let ⟨j, o, x, e⟩ := c2 i s; Subtype.ext ((congrArg t e).trans (by
    simp [show t (S.c j (ofAdd x)) = 1 from padicHom_mem_of_isClosed_of_one_mem _ t.ker (isClosed_singleton.preimage ct) (by simpa [cu] using tc j 1) x]))
  obtain ⟨l, l1, l2⟩ := exists_two_independent_classes_killing T fun i => if h : i.1 < γ + 2 then ⟨z ⟨i, h⟩, tB (zr _)⟩ else 1
  have lc : ∀ k i s, l k (T.c i (ofAdd s)) = 1 := fun k i => padicHom_mem_of_isClosed_of_one_mem _ (l k).ker (isClosed_singleton.preimage (l1 k).1) ((l1 k).2.2 i)
  choose e he using fun i => exists_hom_cusp_eq_ite T i 0
  let f := fun i => (e i).toMonoidHom / (e i).toMonoidHom.comp t'
  let R := (⨅ k, (l k).ker) ⊓ ⨅ i, (Ideal.span {(p : ℤ_[p]) ^ ε i}).toAddSubgroup.toSubgroup.comap (f i)
  have hR : ∀ x, x ∈ R ↔ (∀ k, l k x = 1) ∧ ∀ i, (p : ℤ_[p]) ^ ε i ∣ (e i x).toAdd - (e i (t' x)).toAdd := fun x => and_congr Subgroup.mem_iInf (Subgroup.mem_iInf.trans (forall_congr' fun _ => Ideal.mem_span_singleton))
  have oR : IsOpen (R : Set B.toSubgroup) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf, Subgroup.coe_iInf]
    refine (isOpen_iInter_of_finite fun k => (isOpen_discrete {1}).preimage (l1 k).1).inter (isOpen_iInter_of_finite fun i => ?_)
    convert (to_op (pow_ne_zero (ε i) (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : ℤ_[p]) ≠ 0))).isClosed.isOpen_compl.preimage (continuous_toAdd.comp ((e i).continuous.div' ((e i).continuous.comp ct1))) using 1
    exact Set.ext fun x => Ideal.mem_span_singleton.trans not_not.symm
  have : R.Normal := ⟨fun x m y => by simpa [hR] using m⟩
  have n0 : ∀ i ∉ A, i ≠ 0 := fun i o h => o (h ▸ a0)
  obtain ⟨D, _, _, _, φ, φs, φk⟩ := exists_profinite_quotient_ker_eq _ nK cK
  have pr : OrbifoldSurfaceGroup.IsCuspPowerQuotient T φ fun b => if b ∈ A then 0 else p ^ ε b := ⟨φs, by rw [φk, hK]; rfl⟩
  let σ : Fin (k + 2 * g + 2 + 2) ≃ Fin k ⊕ Fin (g + 2) ⊕ Fin (g + 2) := Fintype.equivOfCardEq (by simp; omega)
  have kn' : ∀ (R : Subgroup B.toSubgroup) [R.Normal], IsClosed (R : Set B.toSubgroup) → (∀ i : Fin k, T.c i.succ (ofAdd 1) ^ n i.succ ∈ R) → (Kf S B J a).subgroupOf B ≤ R := fun R _ c m => kn R c (Fin.cases (absurd a0) fun i _ => m i)
  refine ⟨?_, ⟨R.map B.toSubgroup.subtype, B.isOpen.isOpenMap_subtype_val _ oR⟩, sup_le (fun x o => (mm R ⟨x, kB o⟩).2 (kn R (R.isClosed_of_isOpen oR) (fun i o => (hR _).2 ⟨by simp [lc], fun j => by
      rw [← sh_nat, ← hn, if_neg o, tc, he _ _ _ (n0 i o)]; split_ifs with h <;> simp [h]⟩) o)) (by
    rintro _ ⟨x, rfl⟩
    exact (mm R ⟨_, tB ⟨x, rfl⟩⟩).2 ((hR _).2 ⟨fun k => (mm _ _).1 (rz ((l k).ker.map B.toSubgroup.subtype) (B.isClosed.isClosedMap_subtype_val _ (isClosed_singleton.preimage (l1 k).1))
      (fun i => ⟨_, (l1 k).2.1 (i.castLE (by omega)), congrArg Subtype.val (dif_pos i.2)⟩) ⟨x, rfl⟩), fun i => by rw [show t' ⟨t x, _⟩ = ⟨t x, tB ⟨x, rfl⟩⟩ from Subtype.ext (tt x), sub_self]; exact dvd_zero _⟩)), Subgroup.map_subtype_le _, fun H hH => ?_⟩
  · convert norm_surjective_mod_basis_part_of_free_quotient (.id B.toSubgroup) continuous_id Function.surjective_id B.isOpen (Fe_cusps_succ_and_surface_generators T σ) (Sum.elim (fun i => n i.succ) 0 ∘ σ)
    rw [Subgroup.comap_id, ← le_antisymm (@kn' _ (Subgroup.is_normal_topologicalClosure _) (Subgroup.isClosed_topologicalClosure _) fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (by exact ⟨σ.symm (.inl i), by simp⟩)))
      (Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 (σ.symm.surjective.forall.2 (by rintro (i | i) <;> simp [mK])))) cK), Subgroup.map_subgroupOf_eq_of_le kB]
  by_cases kH : Kf S B J a ≤ H.toSubgroup
  swap
  · exact ⟨fun o => (kH (le_sup_left.trans o)).elim, fun L _ _ _ _ _ k => (kH k).elim⟩
  have hB : H.toSubgroup ≤ B.toSubgroup := le_trans hH (Subgroup.map_subtype_le _)
  replace hH : ∀ x ∈ H.toSubgroup.subgroupOf B, _ := fun x o => (hR x).1 ((mm R x).1 (hH o))
  have oH : IsOpen (H.toSubgroup.subgroupOf B : Set B.toSubgroup) := H.isOpen.preimage continuous_subtype_val
  let O := (H.toSubgroup.subgroupOf B).map φ.toMonoidHom
  have cm : O.comap φ.toMonoidHom = H.toSubgroup.subgroupOf B := Subgroup.comap_map_eq_self (φk ▸ Subgroup.comap_mono kH)
  have oO : IsOpen (O : Set D) := φ.toMonoidHom.isOpenMap_of_sigmaCompact φs φ.continuous _ oH
  have := profinite_of_isOpen_subgroup_torsion O oO
  obtain ⟨h, m, T', gh, ⟨κ, k1, k2⟩, k3⟩ := exists_layer_index_formula_cusp_conj a0 Y.odd pr O oO (fun i n x s o => by simpa [tc, he _ _ _ (n0 i n)] using (hH _ (cm.le o)).2 i) (l 0) (fun c => by
    obtain ⟨x, o⟩ : ∃ x, (l 0 x).toAdd ≠ 0 := by_contra fun n => one_ne_zero (l2 1 0 fun x => by simpa using not_exists.1 n x).1
    exact ⟨x ^ (c.toAdd / (l 0 x).toAdd).val, toAdd.injective (by simp [o])⟩) (fun x o => (hH _ (cm.le o)).1 0) fun s => lc 0 0 s.toAdd
  let q : H.toSubgroup →* O := (φ.toMonoidHom.comp (Subgroup.inclusion hB)).codRestrict _ fun d => ⟨_, d.2, rfl⟩
  have cq : Continuous q := (φ.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have sq : Function.Surjective q := by rintro ⟨_, d, o, rfl⟩; exact ⟨⟨d, o⟩, rfl⟩
  have kq : ∀ d, q d = 1 ↔ d.1 ∈ Kf S B J a := fun d => Subtype.ext_iff.trans (SetLike.ext_iff.1 φk (Subgroup.inclusion hB d))
  obtain ⟨η, -⟩ := exists_equiv_fin_sum_zero_one h m
  have fe := isFreeProPOn_of_surfaceGroup_with_cusp T' η
  refine ⟨fun o => ?_, ?_⟩
  · have bj := (Nat.bijective_iff_injective_and_card fun (c : {l : Y.Q →* Multiplicative (ZMod p) // Continuous l ∧ t.ker ≤ l.ker}) i => c.1 (z i)).2 ⟨fun c c' k => Subtype.ext (MonoidHom.ext fun x => by
      have u : ∀ c : {l : Y.Q →* Multiplicative (ZMod p) // Continuous l ∧ t.ker ≤ l.ker}, c.1 x = c.1 (t x) := fun c => by simpa [mul_inv_eq_one] using c.2.2 (show x * (t x)⁻¹ ∈ t.ker by simp [tt])
      rw [u, u]; exact rz (c.1.eqLocus c'.1) (isClosed_eq c.2.1 c'.2.1) (congrFun k) ⟨x, rfl⟩), by simp [cd]⟩
    choose χ hχ using fun i => bj.2 (Pi.mulSingle i (ofAdd 1))
    obtain ⟨N, H', n1, n2, n3, n4, n5, n6, n7, n8⟩ := cuspImage_a Y.pro H q cq sq fe (by omega) (fun i => ⟨z i, o (Subgroup.mem_sup_right (zr i))⟩) (fun i => (χ i).1.comp H.toSubgroup.subtype) fun i =>
      ⟨(χ i).2.1.comp continuous_subtype_val, fun d k => (χ i).2.2 (congrArg Subtype.val (kn t'.ker (isClosed_singleton.preimage ct1) (by simp [tc]) (x := Subgroup.inclusion hB d) ((kq d).1 k))),
        fun j => (congrFun (hχ i) j).congr_left.trans (by simp [Pi.mulSingle_apply])⟩
    exact ⟨N, H', sup_le (fun x k => n2 ⟨x, kH k⟩ ((kq _).2 k)) (rz N n1 n3), n4, n5, n6, fun c k => ⟨n4.trans n5, k.2.1, n7 c k.2.1 (fun d u => k.2.2 d (Subgroup.mem_sup_left ((kq d).1 u))) fun i => k.2.2 _ (Subgroup.mem_sup_right (zr i))⟩,
      fun I _ k U u _ x _ => n8 I (fun x => k x trivial) U u x⟩
  rintro ⟨U, K, τ, Nn, a', cl⟩ I eU eK e' nn - sτ cI on
  obtain rfl : a = a' := e'.symm
  obtain rfl : B = U := OpenSubgroup.toSubgroup_injective eU.symm
  obtain rfl : _ = K := eK.symm
  have tk : ∀ b, τ.ker.map B.toSubgroup.subtype ≤ CurveTowers.T.B.CharacterLevelSubgroup₂ τ b := fun b => Subgroup.map_mono (Subgroup.ker_le_comap _ _)
  obtain ⟨s, s1, s2⟩ := exists_locallyConstant_character_toZMod τ cl.1.2.1
  have ks : (CurveTowers.T.B.CharacterLevelSubgroup₂ τ 1).subgroupOf B ≤ s.ker := fun x o => toAdd.injective (by obtain ⟨_, c, k⟩ := (mem_Lk_iff τ 1 x).1 o; rw [s2, show (τ x).toAdd = _ from k, map_mul, pow_one, map_natCast, ZMod.natCast_self, zero_mul]; rfl)
  have ts : τ.ker ≤ s.ker := fun x o => ks (tk 1 ⟨x, o, rfl⟩)
  replace on : ∀ b, ∀ u ∈ B, ∃ d ∈ I ⊓ B, u * d⁻¹ ∈ H.toSubgroup ⊓ CurveTowers.T.B.CharacterLevelSubgroup₂ τ b := fun b u m => (on b u trivial).imp fun d o => ⟨⟨o.1, by simpa using mul_mem (inv_mem (hB o.2.1)) m⟩, o.2⟩
  obtain ⟨x, x1, b, b1, x2, b2, ⟨j, b3⟩, xb⟩ := exists_two_elements_forall_mul_pow_ne_one T.pro τ cl.1.2.1 sτ s s2 l (fun k => (l1 k).1) l2 (I.subgroupOf B) (cI.preimage continuous_subtype_val) fun u => let ⟨d, o, v⟩ := on 1 u u.2
    ⟨⟨d, o.2⟩, o.1, Eq.symm (by simpa [mul_inv_eq_one] using ks (x := u * ⟨d, o.2⟩⁻¹) v.2), fun k => Eq.symm (by simpa [mul_inv_eq_one] using (hH (u * ⟨d, o.2⟩⁻¹) v.1).1 k)⟩
  obtain ⟨ν, ι, hι⟩ := exists_fin_embedding_mem_range_iff fun i : Fin k => i.succ ∉ A
  obtain ⟨y, y1, y2, y3⟩ := exists_isFreeProPOn_exchange (Fe_cusps_succ_and_surface_generators T σ) (l j) (l1 j).1 (Set.range (σ.symm ∘ .inl)) (by rintro _ ⟨i, rfl⟩; simp [lc]) b b3 (σ.symm (.inr (.inr 0))) (by simp)
  replace y3 : ∀ i, y (σ.symm (.inl i)) = T.c i.succ (ofAdd 1) := fun i => (y3 _ ⟨i, rfl⟩).trans (by simp)
  obtain ⟨w, w1, w2, w3⟩ := exists_isFreeProPOn_exchange y1 s s1.continuous (insert (σ.symm (.inr (.inr 0))) (Set.range fun i => σ.symm (.inl (ι i)))) (by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [y2 ▸ ts b2, (congrArg s (y3 _)).trans (ts ((pow_eq_one_iff_left fun o => by simpa [o, (hι _).1 ⟨i, rfl⟩, hp.out.ne_zero] using hn (ι i).succ).1 ((map_pow τ _ _).symm.trans (cl.1.2.2 _ (mK _)))))]) x x2 (σ.symm (.inr (.inl 0))) (by simp)
  have w4 : ∀ i, w (σ.symm (.inl (ι i))) = T.c (ι i).succ (ofAdd 1) := fun i => (w3 _ (.inr ⟨i, rfl⟩)).trans (y3 _)
  have co := exists_cocycle_with_prescribed_values w1 (k := σ.symm (.inr (.inr 0))) (k' := σ.symm (.inr (.inl 0))) (by simp) (fun i => σ.symm (.inl (ι i))) (by simp) cK (fun i => n (ι i).succ) (fun i => w4 i ▸ mK _) fun R _ c m => kn R c (Fin.cases (absurd a0) fun i o => by
    obtain ⟨i, rfl⟩ := (hι i).2 o
    exact w4 i ▸ m i)
  rw [w2, w3 _ (.inl rfl), y2] at co
  obtain ⟨z', d₀, d₁, i, j, z1, c₀, c₁, e₀, e₁⟩ := exists_isFreeProPOn_conj_pow_pair co oH (Subgroup.comap_mono kH) (φ.toMonoidHom.subgroupMap _) ((φ.continuous.comp continuous_subtype_val).subtype_mk _) (φ.toMonoidHom.subgroupMap_surjective _)
    (fun d o => φk.le (congrArg Subtype.val o)) fe fun i o => (xb i).elim fun k n => n ((hH _ o).1 k)
  have bJ : b ∈ I.subgroupOf B ⊓ τ.ker := ⟨b1, b2⟩
  have xJ : x * b * x⁻¹ ∈ I.subgroupOf B ⊓ τ.ker := ⟨I.mul_mem (I.mul_mem x1 b1) (I.inv_mem x1), by simp [b2]⟩
  have cu' : ∀ (d : H.toSubgroup) i o s, d.1 = o * S.c i s * o⁻¹ → ∃ b v s, q d = v * T'.c b (ofAdd s) * v⁻¹ := fun d i o s k => let ⟨b, v, s, e⟩ := c1 (Subgroup.inclusion hB d) i o s k; k3 b v s _ (congrArg φ e)
  refine ⟨⟨H, O, _, z', q, ⟨z1, cq, sq, le_antisymm (by rintro _ ⟨d, o, rfl⟩; exact (kq d).1 o) fun d o => ⟨⟨d, kH o⟩, (kq _).2 o, rfl⟩, hB⟩, not_commutator_le_topologicalClosure_closure T' _ (by rintro _ ⟨d, ⟨i, o, s, k⟩, rfl⟩; exact cu' d i o s k),
    fun V => ⟨?_, fun d y i o s k1 k2 k3 => exists_continuousHom_ne_one_of_conj_cusp T' V.toSubgroup y k2 (cu' d i o s k1) k3⟩⟩, rfl, fun W C rd hC => ?_⟩
  · obtain ⟨k, y, y1, y2, y3⟩ := exists_Fe_openSubgroup_rank_eq T' V
    refine ⟨k, y, y1, y2, show _ * p ^ a = Nn * ((H.toSubgroup.subgroupOf B).index * _) from ?_⟩
    have : (∑ i ∈ Aᶜ, κ i) * p ^ a = O.index * ∑ i ∈ Aᶜ, p ^ (a - ε i) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i o => by rw [← k1 i (Finset.mem_compl.1 o), mul_assoc, ← pow_add, Nat.add_sub_cancel' (ea i)]
    rw [y3, show (H.toSubgroup.subgroupOf B).index = O.index from (congrArg Subgroup.index cm).symm.trans (Subgroup.index_comap_of_surjective _ φs)]
    change Nn + _ + _ = _ at nn
    generalize ∑ i ∈ Aᶜ, κ i = s₁, ∑ i ∈ Aᶜ, p ^ (a - ε i) = s₂ at this k2 ct'
    zify at this k2 nn ng ct' ⊢
    linear_combination (V.toSubgroup.index : ℤ) * ((p : ℤ) ^ a * k2 - this - O.index * (nn + ct' - (p : ℤ) ^ a * ng))
  replace hC : C = (W.toSubgroup.comap q).map H.toSubgroup.subtype := hC
  have := W.isNormal'
  refine ⟨fun n u m => hC ▸ exists_mul_inv_mem_map_comap_inf (I := I ⊓ B) (A := (I.subgroupOf B ⊓ τ.ker).map B.toSubgroup.subtype) q W.toSubgroup (d₀ := ⟨d₀.1, d₀.2⟩) (d₁ := ⟨d₁.1, d₁.2⟩) (by rw [show q _ = _ from c₀, show q _ = _ from c₁]; exact rd)
    ⟨d₀, by rw [e₀, ← conj_pow]; exact pow_mem xJ _, rfl⟩ ⟨d₁, e₁ ▸ pow_mem bJ _, rfl⟩ (by rintro _ ⟨d, o, rfl⟩; exact ⟨⟨o.1, d.2⟩, tk n ⟨d, o.2, rfl⟩⟩) (on n u m), ?_⟩
  rintro _ rfl _ ⟨cI, c, cτ, rfl⟩ cC
  have kC : Kf S B J a ≤ C ⊓ CurveTowers.T.B.CharacterLevelSubgroup₂ τ 1 := le_inf (fun d o => hC.ge ⟨⟨d, kH o⟩, Subgroup.ker_le_comap _ _ ((kq _).2 o), rfl⟩) fun d o => tk 1 ⟨⟨d, kB o⟩, cl.1.2.2 _ o, rfl⟩
  obtain ⟨F, f, cF, kF, d, d1, d2, ne⟩ := exists_cocycle_separating_cosets co (H := (C ⊓ CurveTowers.T.B.CharacterLevelSubgroup₂ τ 1).subgroupOf B) ((IsOpen.inter (hC ▸ H.isOpen.isOpenMap_subtype_val _ (W.isOpen.preimage cq)) (isOpen_Lk cl.1.2.1 1)).preimage continuous_subtype_val)
    (Subgroup.comap_mono kC) s (fun _ o => ks o.2) x2 _ (inf_le_right.trans ts) bJ xJ (γ := c) ⟨cI.1, cτ⟩ fun o => cC o.1
  obtain ⟨E, e1, e2⟩ := exists_isClassKillingSubgroup_cocycle_invariant kC (inf_le_right.trans (Subgroup.map_subtype_le _)) (.id _) continuous_id f cF (1 : B.toSubgroup) (fun d o => QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using o)) fun d o => congrFun (kF _ o) _
  exact ⟨1, E, d, ⟨⟨d1.1, d.2⟩, d, d1.2, rfl⟩, e1, fun v m => (d2 ⟨v, m⟩).1, fun o => ne (e2 c d (Equiv.congr_fun ((Subgroup.normalCore_eq_ker _).le (inv_mem d2))) o)⟩
end ProPGrothendieck.CurveTowers.W
