import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part28
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.T.B
open ProPGrothendieck.CurveTowers.A.P (isFreeProPOn_of_surfaceGroup_with_cusp exists_hom_cusp_eq_ite exists_equiv_fin_sum_zero_one M2c m2_c1 m2_ci cocycle_conj_eq_smul cocycle_pow_eq_one)
open scoped Classical
set_option maxHeartbeats 600000 in
theorem auxiliary_group_statement_holds : FreeLayersLemma := by
  intro p hp Y γ r S t ⟨g2, ⟨ct, tt, z, hz⟩, tc, cd⟩ a
  have : Pf Y.Q := {}
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' g2
  have cK : IsClosed (CuspidalMarkPowerSubgroup S a : Set Y.Q) := Subgroup.isClosed_topologicalClosure _
  have nK : (CuspidalMarkPowerSubgroup S a).Normal := Subgroup.is_normal_topologicalClosure _
  have mK : ∀ i : Fin r, S.c i.succ (ofAdd 1) ^ p ^ a ∈ CuspidalMarkPowerSubgroup S a := fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, rfl⟩)
  have kn : ∀ (R : Subgroup Y.Q) [R.Normal], IsClosed (R : Set Y.Q) → (∀ i : Fin r, S.c i.succ (ofAdd 1) ^ p ^ a ∈ R) → CuspidalMarkPowerSubgroup S a ≤ R := fun R _ c m =>
    Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 m)) c
  have rz : ∀ R : Subgroup Y.Q, IsClosed (R : Set Y.Q) → (∀ i, z i ∈ R) → t.range ≤ R := fun R c m x o => closure_minimal ((Subgroup.closure_le R).2 (Set.range_subset_iff.2 m)) c (hz.le o)
  have zr : ∀ i, z i ∈ t.range := fun i => hz.ge (subset_closure (Subgroup.subset_closure ⟨i, rfl⟩))
  replace tc : ∀ i s, t (S.c i (ofAdd s)) = 1 := fun i => padicHom_mem_of_isClosed_of_one_mem _ t.ker (isClosed_singleton.preimage ct) (by simpa [cu] using tc i 1)
  obtain ⟨l, l1, l2⟩ := exists_two_independent_classes_killing S z
  have lc : ∀ k i s, l k (S.c i (ofAdd s)) = 1 := fun k i => padicHom_mem_of_isClosed_of_one_mem _ (l k).ker (isClosed_singleton.preimage (l1 k).1) ((l1 k).2.2 i)
  choose e he using fun i : Fin r => exists_hom_cusp_eq_ite S i.succ 0
  let f : Fin r → Y.Q →* Multiplicative ℤ_[p] := fun i => (e i).toMonoidHom / (e i).toMonoidHom.comp t
  let R := (⨅ k, (l k).ker) ⊓ ⨅ i, (Ideal.span {(p : ℤ_[p]) ^ a}).toAddSubgroup.toSubgroup.comap (f i)
  have hR : ∀ x, x ∈ R ↔ (∀ k, l k x = 1) ∧ ∀ i, (p : ℤ_[p]) ^ a ∣ (e i x).toAdd - (e i (t x)).toAdd := fun x => and_congr Subgroup.mem_iInf (Subgroup.mem_iInf.trans (forall_congr' fun _ => Ideal.mem_span_singleton))
  have oR : IsOpen (R : Set Y.Q) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf, Subgroup.coe_iInf]
    refine (isOpen_iInter_of_finite fun k => (isOpen_discrete {1}).preimage (l1 k).1).inter (isOpen_iInter_of_finite fun i => ?_)
    convert (to_op (pow_ne_zero a (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : ℤ_[p]) ≠ 0))).isClosed.isOpen_compl.preimage (continuous_toAdd.comp ((e i).continuous.div' ((e i).continuous.comp ct))) using 1
    exact Set.ext fun x => Ideal.mem_span_singleton.trans not_not.symm
  have : R.Normal := ⟨fun x m y => by simpa [hR] using m⟩
  obtain ⟨D, _, _, _, φ, φs, φk⟩ := exists_profinite_quotient_ker_eq _ nK cK
  have pr : OrbifoldSurfaceGroup.IsCuspPowerQuotient S φ (Fin.cons 0 fun _ => p ^ a) := ⟨φs, by
    rw [φk]
    exact congrArg _ (le_antisymm (@kn _ (Subgroup.is_normal_topologicalClosure _) (Subgroup.isClosed_topologicalClosure _) fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (by exact ⟨i.succ, by simp [← sh_nat]⟩)))
      (Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 (Fin.cases (by simp) fun i => by simpa [← sh_nat] using mK i))) cK))⟩
  refine ⟨⟨R, oR⟩, sup_le (kn R (R.isClosed_of_isOpen oR) fun i => (hR _).2 ⟨by simp [lc], fun j => by simp [tc]⟩) (by
    rintro _ ⟨x, rfl⟩; exact (hR _).2 ⟨fun k => rz (l k).ker (isClosed_singleton.preimage (l1 k).1) (l1 k).2.1 ⟨x, rfl⟩, by simp [tt]⟩), fun H hH => ?_⟩
  by_cases kH : CuspidalMarkPowerSubgroup S a ≤ H.toSubgroup
  swap
  · exact ⟨fun o => (kH (le_sup_left.trans o)).elim, fun L _ _ o _ _ k => (kH (o ▸ k)).elim⟩
  let O := H.toSubgroup.map φ.toMonoidHom
  have cm : O.comap φ.toMonoidHom = H.toSubgroup := Subgroup.comap_map_eq_self (φk ▸ kH)
  have oO : IsOpen (O : Set D) := φ.toMonoidHom.isOpenMap_of_sigmaCompact φs φ.continuous _ H.isOpen
  have := profinite_of_isOpen_subgroup_torsion O oO
  obtain ⟨h, m, T, gh, ⟨κ, k1, k2⟩, k3⟩ := exists_layer_marks_totally_ramified (a := fun _ => a) Y.odd pr O oO (fun i x s o => by simpa [tc, he] using ((hR _).1 (hH (cm.le o))).2 i) (l 0) (fun c => by
    obtain ⟨x, o⟩ : ∃ x, (l 0 x).toAdd ≠ 0 := by_contra fun n => one_ne_zero (l2 1 0 (by simpa using n)).1
    exact ⟨x ^ (c.toAdd / (l 0 x).toAdd).val, toAdd.injective (by simp [o])⟩) (fun x o => ((hR _).1 (hH (cm.le o))).1 0) fun s => lc 0 0 s.toAdd
  let q := φ.toMonoidHom.subgroupMap H.toSubgroup
  have cq : Continuous q := (φ.continuous.comp continuous_subtype_val).subtype_mk _
  have sq := φ.toMonoidHom.subgroupMap_surjective H.toSubgroup
  have kq : ∀ d, q d = 1 ↔ d.1 ∈ CuspidalMarkPowerSubgroup S a := fun d => Subtype.ext_iff.trans (SetLike.ext_iff.1 φk d.1)
  obtain ⟨ε, -⟩ := exists_equiv_fin_sum_zero_one h m
  have fe := isFreeProPOn_of_surfaceGroup_with_cusp T ε
  refine ⟨fun o => ?_, ?_⟩
  · have bj := (Nat.bijective_iff_injective_and_card fun (c : {l : Y.Q →* Multiplicative (ZMod p) // Continuous l ∧ t.ker ≤ l.ker}) i => c.1 (z i)).2 ⟨fun c c' k => Subtype.ext (MonoidHom.ext fun x => by
      have u : ∀ c : {l : Y.Q →* Multiplicative (ZMod p) // Continuous l ∧ t.ker ≤ l.ker}, c.1 x = c.1 (t x) := fun c => by simpa [mul_inv_eq_one] using c.2.2 (show x * (t x)⁻¹ ∈ t.ker by simp [tt])
      rw [u, u]; exact rz (c.1.eqLocus c'.1) (isClosed_eq c.2.1 c'.2.1) (congrFun k) ⟨x, rfl⟩), by simp [cd]⟩
    choose χ hχ using fun i => bj.2 (Pi.mulSingle i (ofAdd 1))
    obtain ⟨N, H', n1, n2, n3, n4, n5, n6, n7, n8⟩ := cuspImage_a Y.pro H q cq sq fe (by omega) (fun i => ⟨z i, o (Subgroup.mem_sup_right (zr i))⟩) (fun i => (χ i).1.comp H.toSubgroup.subtype) fun i =>
      ⟨(χ i).2.1.comp continuous_subtype_val, fun d k => (χ i).2.2 (kn t.ker (isClosed_singleton.preimage ct) (by simp [tc]) ((kq d).1 k)), fun j => (congrFun (hχ i) j).congr_left.trans (by simp [Pi.mulSingle_apply])⟩
    exact ⟨N, H', sup_le (fun x k => n2 ⟨x, kH k⟩ ((kq _).2 k)) (rz N n1 n3), n4, n5, n6, fun c k => ⟨n4.trans n5, k.2.1, n7 c k.2.1 (fun d u => k.2.2 d (Subgroup.mem_sup_left ((kq d).1 u))) fun i => k.2.2 _ (Subgroup.mem_sup_right (zr i))⟩,
      fun I _ k U u _ x _ => n8 I (fun x => k x trivial) U u x⟩
  rintro ⟨_, _, τ₀, Nn, a', cl⟩ I rfl rfl ea nn - sτ cI on
  obtain rfl : a = a' := ea.symm
  let τ : Y.Q →* Multiplicative ℤ_[p] := τ₀.comp ((MonoidHom.id _).codRestrict _ fun _ => trivial)
  have cτ : Continuous τ := cl.1.2.1.comp (continuous_id.subtype_mk _)
  have mτ : ∀ (B : Subgroup _) x, x ∈ (B.comap τ₀).map (Subgroup.subtype _) ↔ τ x ∈ B := fun B x => ⟨by rintro ⟨_, o, rfl⟩; exact o, fun o => ⟨⟨x, trivial⟩, o, rfl⟩⟩
  have kτ : τ₀.ker.map (Subgroup.subtype _) = τ.ker := Subgroup.ext (mτ ⊥)
  have tk : ∀ b, τ.ker ≤ CurveTowers.T.B.CharacterLevelSubgroup₂ τ₀ b := fun b => kτ ▸ Subgroup.map_mono (Subgroup.ker_le_comap _ _)
  have Kτ : CuspidalMarkPowerSubgroup S a ≤ τ.ker := fun x o => cl.1.2.2 ⟨x, trivial⟩ o
  obtain ⟨s, s1, s2⟩ := exists_locallyConstant_character_toZMod τ cτ
  have ks : CurveTowers.T.B.CharacterLevelSubgroup₂ τ₀ 1 ≤ s.ker := fun x o => toAdd.injective (by obtain ⟨_, c, k⟩ := (mem_Lk_iff τ₀ 1 x).1 o; rw [s2, show (τ x).toAdd = _ from k, map_mul, pow_one, map_natCast, ZMod.natCast_self, zero_mul]; rfl)
  obtain ⟨x, x1, b, b1, x2, b2, ⟨k, b3⟩, xb⟩ := exists_two_elements_forall_mul_pow_ne_one Y.pro τ cτ (fun c => (sτ c).elim fun d o => ⟨d, o⟩) s s2 l (fun k => (l1 k).1) l2 I cI fun u => (on 1 u trivial).imp fun d o =>
    ⟨o.1, Eq.symm (by simpa [mul_inv_eq_one] using ks o.2.2), fun k => Eq.symm (by simpa [mul_inv_eq_one] using ((hR _).1 (hH o.2.1)).1 k)⟩
  let σ : Fin (r + 2 * g + 2 + 2) ≃ Fin r ⊕ Fin (g + 2) ⊕ Fin (g + 2) := Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨y, y1, y2, y3⟩ := exists_isFreeProPOn_exchange (Fe_cusps_succ_and_surface_generators S σ) (l k) (l1 k).1 (Set.range (σ.symm ∘ .inl)) (by rintro _ ⟨i, rfl⟩; simp [lc]) b b3 (σ.symm (.inr (.inr 0))) (by simp)
  replace y3 : ∀ i, y (σ.symm (.inl i)) = S.c i.succ (ofAdd 1) := fun i => (y3 _ ⟨i, rfl⟩).trans (by simp)
  obtain ⟨w, w1, w2, w3⟩ := exists_isFreeProPOn_exchange y1 s s1.continuous (insert (σ.symm (.inr (.inr 0))) (Set.range (σ.symm ∘ .inl))) (by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [y2 ▸ ks (tk 1 b2), y3 i ▸ ks (tk 1 ((pow_eq_one_iff_left (pow_ne_zero a hp.out.ne_zero)).1 ((map_pow τ _ _).symm.trans (Kτ (mK i)))))]) x x2 (σ.symm (.inr (.inl 0))) (by simp)
  have co : ∀ B : Subgroup Y.Q, IsOpen (B : Set Y.Q) → CuspidalMarkPowerSubgroup S a ≤ B → ∀ α, ∃ F : Y.Q → Y.Q ⧸ B → Multiplicative ℤ_[p], M2c F ∧ Continuous F ∧ F b = α ∧ F x = 1 ∧ ∀ k ∈ CuspidalMarkPowerSubgroup S a, F k = 1 := fun B o le α => by
    have : DiscreteTopology (Y.Q ⧸ B) := QuotientGroup.discreteTopology o
    obtain ⟨F, f, c, v⟩ := exists_continuous_cocycle_basis_values (X := Y.Q ⧸ B) w1 (Pi.mulSingle (σ.symm (.inr (.inr 0))) α)
    let K : Subgroup Y.Q := ⟨⟨⟨{k | k ∈ CuspidalMarkPowerSubgroup S a ∧ F k = 1}, fun a b => ⟨mul_mem a.1 b.1, funext fun y => by rw [f, a.2, b.2]; simp⟩⟩, one_mem (CuspidalMarkPowerSubgroup S a), funext (m2_c1 f)⟩, fun {k} u => ⟨inv_mem u.1, funext fun y => by simpa [u.2] using m2_ci f k y⟩⟩
    have : K.Normal := ⟨fun k u g => ⟨nK.conj_mem _ u.1 g, funext fun y => by simpa [u.2] using cocycle_conj_eq_smul f (g := g⁻¹) (x := y) (Equiv.congr_fun (B.normalCore_eq_ker.le (Subgroup.normal_le_normalCore.2 le (inv_mem u.1))) _)⟩⟩
    exact ⟨F, f, c, by rw [← y2, ← w3 _ (.inl rfl), v, Pi.mulSingle_eq_same], by rw [← w2, v]; simp, fun k m => (kn K (cK.inter (isClosed_eq c continuous_const))
      (fun i => ⟨mK i, funext (cocycle_pow_eq_one f (by rw [← y3, ← w3 (σ.symm (.inl i)) (.inr ⟨i, rfl⟩), v]; simp) _)⟩) m).2⟩
  obtain ⟨z', d₀, d₁, i, j, z1, c₀, c₁, e₀, e₁⟩ := exists_isFreeProPOn_conj_pow_pair co H.isOpen kH q cq sq (fun d => (kq d).1) fe fun i o => (xb i).elim fun k n => n (((hR _).1 (hH o)).1 k)
  have bJ : b ∈ I ⊓ τ.ker := ⟨b1, b2⟩
  have xJ : x * b * x⁻¹ ∈ I ⊓ τ.ker := ⟨I.mul_mem (I.mul_mem x1 b1) (I.inv_mem x1), by simp [b2]⟩
  have cu' : ∀ (d : H.toSubgroup) i o s, d.1 = o * S.c i s * o⁻¹ → ∃ b v s, q d = v * T.c b (ofAdd s) * v⁻¹ := fun d i o s k => k3 i o s.toAdd _ (congrArg φ k)
  refine ⟨⟨H, O, _, z', q, ⟨z1, cq, sq, le_antisymm (by rintro _ ⟨d, o, rfl⟩; exact (kq d).1 o) fun d o => ⟨⟨d, kH o⟩, (kq _).2 o, rfl⟩, le_top⟩, not_commutator_le_topologicalClosure_closure T _ (by rintro _ ⟨d, ⟨i, o, s, k⟩, rfl⟩; exact cu' d i o s k),
    fun V => ⟨?_, fun d y i o s k1 k2 k3 => ?_⟩⟩, rfl, fun W B rd hB => ?_⟩
  · obtain ⟨k, y, y1, y2, y3⟩ := exists_Fe_openSubgroup_rank_eq T V
    refine ⟨k, y, y1, y2, show _ * p ^ a = Nn * (H.toSubgroup.relIndex ⊤ * _) from ?_⟩
    have : (∑ i, κ i) * p ^ a = r * O.index := by simp [Finset.sum_mul, k1]
    rw [y3, Subgroup.relIndex_top_right, show H.toSubgroup.index = O.index from cm ▸ Subgroup.index_comap_of_surjective _ φs]
    change Nn + _ + _ = _ at nn
    zify at this k2 nn ⊢
    linear_combination (V.toSubgroup.index : ℤ) * ((p : ℤ) ^ a * k2 - this - O.index * nn)
  · exact exists_continuousHom_ne_one_of_conj_cusp T V.toSubgroup y k2 (cu' d i o s k1) k3
  replace hB : B = (W.toSubgroup.comap q).map H.toSubgroup.subtype := hB
  have := W.isNormal'
  refine ⟨fun n u _ => ?_, fun J hJ c cJ cB => ?_⟩
  · exact hB ▸ exists_mul_inv_mem_map_comap_inf (A := I ⊓ τ.ker) q W.toSubgroup (d₀ := d₀) (d₁ := d₁) (by rw [c₀, c₁]; exact rd) (by rw [e₀, ← conj_pow]; exact pow_mem xJ _) (e₁ ▸ pow_mem bJ _) (inf_le_inf_left _ (tk n)) (on n u trivial)
  obtain rfl : J = ↑(I ⊓ τ.ker) := kτ ▸ hJ
  have kB : CuspidalMarkPowerSubgroup S a ≤ B ⊓ CurveTowers.T.B.CharacterLevelSubgroup₂ τ₀ 1 := le_inf (fun d o => hB.ge ⟨⟨d, kH o⟩, Subgroup.ker_le_comap _ _ ((kq _).2 o), rfl⟩) (Kτ.trans (tk 1))
  obtain ⟨F, f, cF, kF, d, d1, d2, ne⟩ := exists_cocycle_separating_cosets co (IsOpen.inter (hB ▸ H.isOpen.isOpenMap_subtype_val _ (W.isOpen.preimage cq)) (isOpen_Lk cl.1.2.1 1)) kB s (inf_le_right.trans ks) x2 _ (inf_le_right.trans ((tk 1).trans ks)) bJ xJ cJ fun o => cB o.1
  obtain ⟨E, e1, e2⟩ := exists_isClassKillingSubgroup_cocycle_invariant kB le_top (Subgroup.subtype ⊤) continuous_subtype_val f cF (1 : Y.Q) (fun d o => QuotientGroup.eq.2 (by simpa using o)) fun d o => congrFun (kF _ o) _
  exact ⟨1, E, d, d1, e1, fun v _ => (d2 v).1, fun o => ne (e2 ⟨c, trivial⟩ ⟨d, trivial⟩ (Equiv.congr_fun ((Subgroup.normalCore_eq_ker _).le (inv_mem d2))) o)⟩
end ProPGrothendieck.CurveTowers.W
