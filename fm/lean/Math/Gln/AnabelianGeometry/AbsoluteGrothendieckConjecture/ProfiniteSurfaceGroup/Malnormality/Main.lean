import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.CP
variable (p : ℕ) [Fact p.Prime]

theorem malnormality_of_proL_quotient (hUp : Up_Cut) : Mal_Cut p := by
  intro hp F _ _ _ _ _ _ n x U F1 _ _ _ _ _ _ q g1 n1 α1 β1 y cb tb hU hN hq hL hI hM
  obtain ⟨hP, hcl, -, u4, -⟩ := (hUp p F U hU).2 F1 q hq
  have hNn : (QuotientKernel q).Normal := ⟨fun m hm f => by
    have h1 : ∀ z : F, MulAut.conj f z ∈ U ↔ z ∈ U := fun z =>
      ⟨fun hz => by simpa [mul_assoc] using hN.conj_mem _ hz f⁻¹, fun hz => hN.conj_mem z hz f⟩
    obtain ⟨κ, -, hκ⟩ := u4 (MulAut.conj f) ((continuous_const.mul continuous_id).mul continuous_const) h1
    exact (mem_quotientKernel_iff_mulAut_mem _ κ h1 hκ m).1 hm⟩
  have hy : ∀ b : Fin n1, y b ≠ 1 := fun b => (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max p hp hP hM b).1
  have hC : ∀ (c : Fin n) (f : F), ∃ v : U, (v : F) ∈ Cyc (f * x c * f⁻¹) ∧ q v ≠ 1 := fun c f => by
    obtain ⟨b, ⟨rfl, u, hu, z, hz, rfl⟩, -⟩ := hL c f
    obtain ⟨v, hv⟩ := hq.2.1 (q ⟨u, hu⟩ * y b * (q ⟨u, hu⟩)⁻¹)
    have h1 := (map_mem_procyclic_conj_image_iff hU hq.1 hI b ⟨u, hu⟩ hz v).1 (hv ▸ self_mem_procyclic _)
    obtain ⟨w, hw, m, hm, h⟩ := Subgroup.mem_sup_of_normal_right.1 h1
    have hmU := quotientKernel_le hm
    have hwU : w ∈ U := by
      rw [eq_mul_inv_of_mul_eq h]
      exact U.mul_mem v.2 (U.inv_mem hmU)
    refine ⟨⟨w, hwU⟩, hw, fun h0 => hy b ?_⟩
    rw [show v = ⟨w, hwU⟩ * ⟨m, hmU⟩ from Subtype.ext h.symm, map_mul, (coe_mem_quotientKernel_iff ⟨m, hmU⟩).1 hm, h0] at hv
    simpa using hv.symm
  refine ⟨⟨fun c hc => ?_, fun c c' f hf => ?_⟩, map_mem_procyclic_image_iff hU hq.1 hI, fun ψ κ _ h1 hK h2 => ?_⟩
  · obtain ⟨v, v1, v2⟩ := hC c 1
    rw [one_mul, inv_one, mul_one] at v1
    exact v2 ((coe_mem_quotientKernel_iff v).1 (procyclic_le_of_isClosed₄ hcl hc v1))
  · obtain ⟨v, v1, v2⟩ := hC c f
    have v3 : (v : F) ∈ Cyc (1 * x c' * 1⁻¹) ⊔ QuotientKernel q := by
      simpa [mul_assoc] using hf _ ((mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 v1)
    obtain ⟨b, ⟨rfl, u, hu, z, hz, rfl⟩, -⟩ := hL c f
    obtain ⟨b', ⟨rfl, u', hu', z', hz', e1⟩, -⟩ := hL c' 1
    rw [e1] at v3
    obtain ⟨rfl, k⟩ := cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p hp hP hM b b' _ _ _ v2 ((map_mem_procyclic_conj_image_iff hU hq.1 hI b ⟨u, hu⟩ hz v).2 (Subgroup.mem_sup_left v1))
      ((map_mem_procyclic_conj_image_iff hU hq.1 hI b' ⟨u', hu'⟩ hz' v).2 v3)
    rw [← map_inv, ← map_mul, map_mem_procyclic_image_iff hU hq.1 hI, mem_procyclic_conj_sup_iff] at k
    refine ⟨rfl, ?_⟩
    have e2 : u * tb b * z = z'⁻¹ * ((tb b)⁻¹ * (u⁻¹ * u') * tb b)⁻¹ * z := by
      rw [show z'⁻¹ = u' * tb b from inv_eq_of_mul_eq_one_left e1.symm]
      group
    rw [e2]
    exact mul_mem (mul_mem (inv_mem (Subgroup.mem_sup_left hz')) (inv_mem k)) (Subgroup.mem_sup_left hz)
  · have hD : ∀ (c : Fin n), ∃ f : F, ∀ t v : F, v ∈ Cyc (t * x c * t⁻¹) ⊔ QuotientKernel q ↔
        ψ v ∈ Cyc ((ψ t * f) * x c * (ψ t * f)⁻¹) ⊔ QuotientKernel q := fun c => by
      obtain ⟨f, hf⟩ := hK c
      refine ⟨f, fun t v => mem_sup_iff_mulAut_mem_sup ψ _ _ _ (fun z => ?_) (mem_quotientKernel_iff_mulAut_mem ψ κ h1 h2) v⟩
      rw [mem_cyc_conj_iff_conj_mem_cyc, hf, mem_cyc_conj_iff_conj_mem_cyc, mem_cyc_conj_iff_conj_mem_cyc]
      simp [mul_assoc]
    constructor
    · intro b
      obtain ⟨f, hf⟩ := hD (cb b)
      obtain ⟨b', ⟨e0, u, hu, z, hz, e1⟩, -⟩ := hL (cb b) (ψ (tb b) * f)
      refine ⟨b', q ⟨u, hu⟩, fun w => ?_⟩
      obtain ⟨v, rfl⟩ := hq.2.1 w
      rw [← e0] at hz
      rw [map_mem_procyclic_image_iff hU hq.1 hI, hf, ← h2 v ⟨_, (h1 v).2 v.2⟩ rfl, map_mem_procyclic_conj_image_iff hU hq.1 hI b' ⟨u, hu⟩ hz, e1, e0]
    · intro b'
      obtain ⟨f, hf⟩ := hD (cb b')
      obtain ⟨b, ⟨e0, u, hu, z, hz, e1⟩, -⟩ := hL (cb b') (ψ.symm (tb b' * f⁻¹))
      refine ⟨b, (κ (q ⟨u, hu⟩))⁻¹, fun w => ?_⟩
      obtain ⟨v, hv⟩ := hq.2.1 (q ⟨u, hu⟩ * w * (q ⟨u, hu⟩)⁻¹)
      rw [← e0] at hz
      have k1 := map_mem_procyclic_conj_image_iff hU hq.1 hI b ⟨u, hu⟩ hz v
      have k2 := hf (ψ.symm (tb b' * f⁻¹)) v
      have k3 := map_mem_procyclic_image_iff hU hq.1 hI b' ⟨_, (h1 v).2 v.2⟩
      rw [h2 v ⟨_, (h1 v).2 v.2⟩ rfl, hv] at k3
      rw [MulEquiv.apply_symm_apply, inv_mul_cancel_right, e1] at k2
      rw [hv, mem_cyc_conj_iff_conj_mem_cyc, e0] at k1
      rw [mem_cyc_conj_iff_conj_mem_cyc, inv_inv, ← map_inv, ← map_mul, ← map_mul, k3, ← k2, ← k1]
      simp [mul_assoc]

theorem mem_procyclic_of_forall_open_normal {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {w x : F}
    (h : ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∃ a : ℕ, w * (x ^ a)⁻¹ ∈ N) : w ∈ Cyc x := by
  change w ∈ closure ((Subgroup.zpowers x : Subgroup F) : Set F)
  rw [mem_closure_iff]
  intro O hO hw
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hO.preimage (continuous_inv.mul continuous_const : Continuous fun m : F => m⁻¹ * w)) (by simpa using hw)
  obtain ⟨a, ha⟩ := h N.toSubgroup N.isNormal' N.isOpen
  exact ⟨x ^ a, by simpa using hN ha, Subgroup.npow_mem_zpowers x a⟩

theorem malnormality_statement_holds : MarkedExtensionKeepsCuspClasses p := by
  intro Γ E _ _ _ _ _ _ π n x hπ hM e c
  have := TowerChain.as_cpt p hπ
  obtain ⟨f, hf⟩ := hM e c
  have key : ∀ N : Subgroup π.ker, N.Normal → IsOpen (N : Set π.ker) → ∃ a : ℕ, a.Coprime N.index ∧
      f * MulAut.conjNormal e (x c) * f⁻¹ * (x c ^ a)⁻¹ ∈ N := fun N hN hO => by
    have : Finite (π.ker ⧸ N) := N.quotient_finite_of_isOpen hO
    have h0 : N.index ≠ 0 := N.index_ne_zero_of_finite
    have : NeZero N.index := ⟨h0⟩
    have : NeZero ((N.index : ℕ) : Qb p) := ⟨Nat.cast_ne_zero.2 h0⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) N.index
    have h1 : IsPrimitiveRoot ((π e : padicAbsGaloisGroup p) ζ) N.index := hζ.map_of_injective (π e : padicAbsGaloisGroup p).injective
    obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one h1.pow_eq_one
    refine ⟨a, (hζ.pow_iff_coprime (Nat.pos_of_ne_zero h0) a).1 (ha ▸ h1), hf N hN hO a fun ξ hξ => ?_⟩
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
    rw [map_pow, ← ha, ← pow_mul, ← pow_mul, mul_comm]
  have h1 : f * MulAut.conjNormal e (x c) * f⁻¹ ∈ Cyc (x c) :=
    mem_procyclic_of_forall_open_normal fun N hN hO => (key N hN hO).imp fun _ h => h.2
  have h2 : x c ∈ Cyc (f * MulAut.conjNormal e (x c) * f⁻¹) := mem_procyclic_of_forall_open_normal fun N hN hO => by
    obtain ⟨a, a1, a2⟩ := key N hN hO
    have : Finite (π.ker ⧸ N) := N.quotient_finite_of_isOpen hO
    obtain ⟨a', ha'⟩ := Nat.exists_mul_mod_eq_of_coprime 1 a1 (N.index_ne_zero_of_finite)
    refine ⟨a', (QuotientGroup.eq_one_iff _).1 ?_⟩
    have k := (QuotientGroup.eq_one_iff _).2 a2
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at k ⊢
    rw [QuotientGroup.mk_pow, k, QuotientGroup.mk_pow, ← pow_mul]
    have k1 : ((x c : π.ker) : π.ker ⧸ N) ^ N.index = 1 := pow_card_eq_one'
    have k2 : a * a' ≡ 1 [MOD N.index] := by
      first | exact ha' | exact ha'.2
    rw [pow_eq_pow_mod _ k1, k2, ← pow_eq_pow_mod _ k1, pow_one]
  have h3 : Cyc (f * MulAut.conjNormal e (x c) * f⁻¹) = Cyc (x c) :=
    le_antisymm (procyclic_le_of_isClosed₄ (Subgroup.isClosed_topologicalClosure _) h1) (procyclic_le_of_isClosed₄ (Subgroup.isClosed_topologicalClosure _) h2)
  have h4 := procyclic_map_of_continuous (MulAut.conjNormal e : MulAut π.ker).toMonoidHom (TowerChain.as_cont p π e) (x c)
  refine ⟨f⁻¹, fun z => ?_⟩
  have h5 : MulAut.conjNormal e z ∈ Cyc (f⁻¹ * x c * f⁻¹⁻¹) ↔ MulAut.conjNormal e z ∈ Cyc (MulAut.conjNormal e (x c)) := by
    rw [mem_cyc_conj_iff_conj_mem_cyc, ← h3, mem_cyc_conj_iff_conj_mem_cyc]
    simp only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  rw [h5]
  exact ⟨fun hz => h4.le ⟨z, hz, rfl⟩, fun hz => by
    obtain ⟨w, hw, h⟩ := h4.ge hz
    rwa [← (MulAut.conjNormal e : MulAut π.ker).injective h]⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
