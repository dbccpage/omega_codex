import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.PowerValueStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.CentreFreeSymmetry

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
open Pointwise Filter
theorem smallActionsFinitelyGenerated_of_hypothesis (vp : SurfaceGroupAffineActions) : SmallActionsFinitelyGenerated := by
  intro p _ g n X P ⟨_, d2, _, _⟩ h
  classical
  let D := P.comap X.M.π.toMonoidHom
  have := profinite_of_isClosed_subgroup D d2
  have := profinite_of_isClosed_subgroup P (by convert (d2.isCompact.image X.M.π.continuous).isClosed using 1; exact (Set.image_preimage_eq _ X.M.surj).symm)
  let r : D →ₜ* P := ⟨X.M.π.toMonoidHom.subgroupComap P, (X.M.π.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have rs : Function.Surjective r := X.M.π.toMonoidHom.subgroupComap_surjective_of_surjective P X.M.surj
  let κ := (KernelConj X.M).comp D.subtype
  let _ : MulAction D X.F := MulAction.compHom _ κ
  have ct : ∀ q, Continuous fun x => κ x q := fun q => continuous_kernelConj_apply _ continuous_subtype_val continuous_const
  obtain ⟨G, g0, va⟩ := vp p g n X.F X.M.S D 1 fun x => ⟨1, _, continuous_kernelConj_apply _ continuous_const continuous_id, fun q => (one_mul _).symm⟩
  have : G.FiniteIndex := ⟨g0⟩
  have : G.topologicalClosure.FiniteIndex := Subgroup.finiteIndex_of_le G.le_topologicalClosure
  have : (G.topologicalClosure.map r.toMonoidHom).FiniteIndex := ⟨fun c => this.1 (Nat.eq_zero_of_zero_dvd (c ▸ Subgroup.index_map_dvd _ rs))⟩
  obtain ⟨U, u1, u2⟩ := h ⟨_, Subgroup.isOpen_of_isClosed_of_finiteIndex (G.topologicalClosure.map r.toMonoidHom) (G.isClosed_topologicalClosure.isCompact.image r.continuous).isClosed⟩
  have := profinite_of_isClosed_subgroup U.toSubgroup U.isClosed
  have kc : IsClosed (κ.ker : Set D) := by
    rw [show (κ.ker : Set D) = ⋂ q, {e | κ e q = q} by ext e; simp [MulEquiv.ext_iff]]
    exact isClosed_iInter fun q => isClosed_eq (ct q) continuous_const
  have := (inferInstance : κ.ker.Normal).map r.toMonoidHom rs
  obtain ⟨Q, _, _, _, u, us, uk⟩ := exists_profinite_quotient_ker_eq ((κ.ker.map r.toMonoidHom).subgroupOf U.toSubgroup) inferInstance ((kc.isCompact.image r.continuous).isClosed.preimage continuous_subtype_val)
  have pp : IsProPGroup₃ p Q := Pp_of_pow_prime_pow_mem_nhds (us.forall.2 fun x O hO => by
    obtain ⟨e, a, b⟩ := u1 x.2
    obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map (fun k => (e ^ p ^ k, x ^ p ^ k)) atTop)
    have cl : ∀ S, IsClosed S → (∀ᶠ k in atTop, (e ^ p ^ k, x ^ p ^ k) ∈ S) → y ∈ S := fun S c m => c.mem_of_mapClusterPt hy m
    have : u y.2 = 1 := uk.ge ⟨y.1, MulEquiv.ext fun q => by_contra fun c => by
      obtain ⟨C, c1, c2, c3⟩ := exists_isClopen_of_totally_separated (Ne.symm c)
      obtain ⟨m, hm⟩ := (va ((· 0) ⁻¹' C) (c1.preimage (continuous_apply 0))).2
      refine c3 (cl {z | κ z.1 q ∈ C} (c1.1.preimage ((ct q).comp continuous_fst)) (eventually_atTop.2 ⟨m, fun k hk => ?_⟩))
      refine closure_minimal (t := {z | κ (z ^ p ^ k) q ∈ C}) (fun z m => ?_) (c1.1.preimage ((ct q).comp (continuous_pow _))) a
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have := (hm _ (G.pow_mem m (p ^ k))).le (Set.smul_mem_smul_set (b := fun _ => q) c2)
      rwa [← pow_mul, ← pow_add] at this,
      cl {z | r z.1 = z.2} (isClosed_eq (by fun_prop) (by fun_prop)) (.of_forall fun k => (map_pow r _ _).trans (congrArg (· ^ p ^ k) b))⟩
    exact ((mapClusterPt_iff_frequently.1 hy _ ((u.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds (show O ∈ nhds (u y.2) from this ▸ hO))).exists).imp fun k c => map_pow u x _ ▸ c)
  choose! w hw using fun (l : U →* Multiplicative (ZMod p)) (c : l ≠ 1) => DFunLike.ne_iff.1 c
  choose s hs using rs
  obtain ⟨Z, hZ⟩ := Tg_ker_projection X
  have f : ((Z : Set X.E) ∪ (fun x => (s x).1) '' ((fun l => (w l).1) '' _ ∪ Set.range fun c : P ⧸ U.toSubgroup => c.out)).Finite :=
    Z.finite_toSet.union (((u2.image _).union (Set.finite_range _)).image _)
  refine ⟨f.toFinset, ?_, ?_⟩ <;> rw [f.coe_toFinset]
  · rintro _ (a | ⟨x, -, rfl⟩)
    · exact show X.M.π _ ∈ P from (hZ.ge (subset_closure (Subgroup.subset_closure a)) : X.M.π _ = 1).symm ▸ P.one_mem
    · exact (s x).2
  generalize hT : (Subgroup.closure _ ⊔ _ : Subgroup X.E) = T
  let T' := (T.topologicalClosure.subgroupOf D).map r.toMonoidHom
  have y1 : ∀ x, _ → x ∈ T' := fun x a => ⟨s x, subset_closure (hT.le (Subgroup.mem_sup_left (Subgroup.subset_closure (.inr ⟨x, a, rfl⟩)))), hs x⟩
  have tc : IsClosed (T' : Set P) := ((T.isClosed_topologicalClosure.preimage continuous_subtype_val).isCompact.image r.continuous).isClosed
  have tu : ∀ x : U.toSubgroup, x.1 ∈ T' := fun x => by
    obtain ⟨y, a, b⟩ := ((tc.preimage continuous_subtype_val).isCompact.image u.continuous).isClosed.closure_subset
      ((surfaceGroupBasicProperties_holds.2.2.2.1 p Q pp ((T'.subgroupOf U.toSubgroup).map u.toMonoidHom)).1 (fun l l1 l2 => (MonoidHom.cancel_right (f := u.toMonoidHom) us).1 (by_contra fun c =>
        hw _ c (l2 _ ⟨_, y1 _ (.inl ⟨_, ⟨l1.comp_continuous u.continuous, fun x e a b => (congrArg l (uk.ge ⟨⟨e, show X.M.π e ∈ P from a ▸ x.1.2⟩, b, Subtype.ext a⟩)).trans (map_one l)⟩, rfl⟩), rfl⟩))) (u x))
    obtain ⟨e, c, d⟩ := uk.le (show u (y⁻¹ * x) = 1 by rw [map_mul, map_inv, show u y = u x from b, inv_mul_cancel])
    simpa using mul_mem a (show (y⁻¹ * x).1 ∈ T' from ⟨e, subset_closure (hT.le (Subgroup.mem_sup_right ⟨e.2, by
      rintro _ ⟨q, rfl⟩; rw [← eq_mul_inv_iff_mul_eq, ← j_kernelConj, show KernelConj X.M (D.subtype e) = 1 from c]; rfl⟩)), d⟩)
  intro x hx
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup (r ⟨x, hx⟩)
  obtain ⟨d, a, b⟩ := (T'.mul_mem_cancel_right (tu z)).1 (y1 _ (.inr ⟨_, hz⟩))
  have : d.1⁻¹ * x ∈ T.topologicalClosure := closure_mono (SetLike.coe_subset_coe.2 ((Subgroup.closure_mono Set.subset_union_left).trans (le_sup_left.trans hT.le)))
    (hZ.le (show X.M.π (d.1⁻¹ * x) = 1 by rw [map_mul, map_inv, show X.M.π d = X.M.π x from congrArg Subtype.val b, inv_mul_cancel]))
  exact mul_inv_cancel_left d.1 x ▸ mul_mem a this
end ProPGrothendieck.MarkedExtensions₂
