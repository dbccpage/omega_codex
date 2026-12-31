import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.LiftedRadicals
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.UnipotentModulus
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {M : Mp n v ψ} {𝔣 : Fam n v} {l l' : 𝔣.Ch} {lam : Fin n → ℤ}
variable [TopologicalSpace M.G] [IsTopologicalGroup M.G] [T2Space M.G]
variable (M) in
def Tp : Prop := IsOpenEmbedding M.s ∧ Continuous M.pr
theorem Tp.nhds (T : Tp M) : 𝓝 (1 : M.G) = map M.s (𝓝 1) := by rw [T.1.map_nhds_eq, map_one]
theorem Tp.smooth (T : Tp M) {X : Type} {f : M.G → X} :
    FSmooth f ↔ IsOpen {k : M.K' | ∀ x, f (x * M.s k) = f x} := by
  constructor
  · intro h
    convert h.preimage T.1.continuous using 1
    ext k; exact funext_iff.symm
  · intro h
    refine smooth_of_eventually_rightTranslate_eq ?_
    rw [T.nhds, eventually_map]
    filter_upwards [LA.ev_f M h] with k hk using funext hk
theorem Tp.basis (T : Tp M) {U : Set M.G} (hU : U ∈ 𝓝 1) : ∃ J : Subgroup M.G, IsOpen (J : Set M.G) ∧
    IsCompact (J : Set M.G) ∧ (J : Set M.G) ⊆ U := by
  rw [T.nhds, mem_map, mem_nhds_iff] at hU
  obtain ⟨W, h1, h2, h3⟩ := hU
  obtain ⟨m, hm⟩ := LA.exists_lev M h2 h3
  refine ⟨((Kvc n v m).subgroupOf M.K').map M.s, T.1.isOpenMap _ ((Kvc_open m).preimage continuous_subtype_val),
    IsCompact.image ?_ T.1.continuous, ?_⟩
  · exact IsInducing.subtypeVal.isCompact_preimage_iff (fun k hk => ⟨⟨k, (hm k hk).1⟩, rfl⟩) |>.2 (Kvc_compact m)
  · rintro _ ⟨k, hk, rfl⟩
    exact h1 (hm k.1 hk).2
theorem Tp.lc (T : Tp M) : LocallyCompactSpace M.G :=
  let ⟨J, a, b, _⟩ := T.basis univ_mem
  b.locallyCompactSpace_of_mem_nhds_of_group (a.mem_nhds J.one_mem)
theorem Tp.cpt (T : Tp M) {C : Set (Sp n (Fv F v))} (hC : IsCompact C) : IsCompact (M.pr ⁻¹' C) := by
  obtain ⟨J, a, b, -⟩ := T.basis univ_mem
  obtain ⟨m, hm⟩ := exists_Kvc (U := M.pr '' J) (by
    have : (M.s ⁻¹' J) ∈ 𝓝 (1 : M.K') := T.1.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_one]; exact a.mem_nhds J.one_mem)
    refine mem_of_superset (M.K'_open.isOpenMap_subtype_val.image_mem_nhds this) ?_
    rintro _ ⟨k, hk, rfl⟩; exact ⟨_, hk, M.projSection k⟩)
  obtain ⟨t, -, h⟩ := cover_cosets (Kvc_open m) hC
  refine (t.isCompact_biUnion fun g _ => (b.image (continuous_const_mul (M.lift g))).union
    (b.image (continuous_const_mul (M.zz * M.lift g)))).of_isClosed_subset (hC.isClosed.preimage T.2) fun x hx => ?_
  obtain ⟨g, hg, e⟩ := h _ hx
  obtain ⟨j, hj, e'⟩ := hm _ e
  refine Set.mem_biUnion hg ?_
  rcases M.eq_or_eq_central_mul_of_proj_eq (x := x) (y := M.lift g * j) (by simp [M.proj_lift₂, e']) with c | c
  · exact .inl ⟨j, hj, c.symm⟩
  · exact .inr ⟨j, hj, by rw [c]; exact mul_assoc _ _ _⟩
theorem Tp.can_cont (T : Tp M) (lam) : Continuous fun u : localUnipotentRadicalSp v lam => can M u.1 := by
  let φ : localUnipotentRadicalSp v lam →* M.G := MonoidHom.mk' (fun u => can M u.1) fun a b => can_mul M a.2 b.2
  refine continuous_of_continuousAt_one φ ?_
  rw [ContinuousAt, map_one, T.nhds]
  intro U hU
  rw [mem_map]
  have := M.K'_open.isOpenMap_subtype_val.image_mem_nhds (inter_mem hU (can_ev M lam))
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (f := fun u : localUnipotentRadicalSp v lam => u.1) this]
  rintro u ⟨k, ⟨h1, h2⟩, e⟩
  show can M u.1 ∈ U
  have e : k.1 = u.1 := e
  rw [← e, h2 (e ▸ u.2)]; exact h1
theorem Tp.can_on (T : Tp M) (lam : Fin n → ℤ) : ContinuousOn (can M) (localUnipotentRadicalSp v lam) :=
  continuousOn_iff_continuous_domRestrict.2 (T.can_cont lam)
theorem Tp.isClosed_liftedParabolic (T : Tp M) (lam) : IsClosed (PP M lam : Set M.G) := (parabolicSp_closed lam).preimage T.2
theorem Tp.isClosed_liftedRadical (T : Tp M) (lam) : IsClosed (LiftedRadical M lam : Set M.G) := by
  convert ((uSp_closed lam).preimage T.2).isClosed_eq ((T.can_on lam).comp T.2.continuousOn fun _ h => h)
    continuousOn_id using 1
  ext x
  exact ⟨fun h => ⟨h.1, can_eq M h.2⟩, fun h => by have := canonicalLift_mem_liftedRadical (M := M) h.1; rwa [show can M (M.pr x) = x from h.2] at this⟩
theorem Tp.exists_compact_subgroup_le_VV_superset (T : Tp M) (lam) (C : Set M.G) (hC : IsCompact C) (h : C ⊆ LiftedRadical M lam) :
    ∃ J : Subgroup M.G, J ≤ LiftedRadical M lam ∧ IsCompact (J : Set M.G) ∧ C ⊆ J := by
  obtain ⟨k, hk⟩ := cpt_conj (lam := lam) (hC.image T.2) (by rintro _ ⟨x, hx, rfl⟩; exact (h hx).1)
  refine ⟨LiftedRadical M lam ⊓ ((Kv n v).map (MulAut.conj (tt v (k • lam))⁻¹).toMonoidHom).comap M.pr, inf_le_left,
    IsCompact.inter_left (T.cpt (isCompact_integralSp.image ?_)) (T.isClosed_liftedRadical lam),
    fun x hx => ⟨h hx, _, hk _ ⟨x, hx, rfl⟩, by simp [mul_assoc]⟩⟩
  exact (continuous_const.mul continuous_id).mul continuous_const
theorem Tp.E_smooth (T : Tp M) (hl : 𝔣.Reg l) (z) : Smooth (CoverInducingRepresentation M hl z) := fun y => by
  let H : Subgroup (PP M (𝔣.up l)) :=
    { carrier := {h | CoverInducingRepresentation M hl z h y = y}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply] at *; rw [hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul]; simp }
  refine H.isOpen_of_mem_nhds (g := 1) ?_
  have pt : Tendsto (pj (𝔣.up l)) (𝓝[parabolicSp v (𝔣.up l)] (1 : Sp n (Fv F v))) (𝓝 1) := by
    simpa [leviProjection_one] using (continuousOn_leviProjection (v := v) (lam := 𝔣.up l) 1 (one_mem _)).tendsto
  have h0 := M.K'_open.isOpenMap_subtype_val.image_mem_nhds (gam_ev M)
  have h1 := M.K'_open.isOpenMap_subtype_val.image_mem_nhds (can_ev M (𝔣.up l))
  have pu : Tendsto (fun g => (pj (𝔣.up l) g)⁻¹ * g) (𝓝[parabolicSp v (𝔣.up l)] (1 : Sp n (Fv F v))) (𝓝 1) := by
    simpa using pt.inv.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have h2 := ((pt.eventually h0).and (pu.eventually h1)).and (((tendsto_bl_nhdsWithin_one hl).eventually (tensorRep_eventually_fixes 𝔣 y)).and
    (mem_nhdsWithin_of_mem_nhds (isOpen_Kv.mem_nhds (one_mem _))))
  have pr : Tendsto (fun x : PP M (𝔣.up l) => M.pr x.1) (𝓝 1) (𝓝[parabolicSp v (𝔣.up l)] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [Function.comp_def] using (T.2.comp continuous_subtype_val).tendsto (1 : PP M (𝔣.up l)),
      .of_forall fun x => x.2⟩
  filter_upwards [pr.eventually h2, continuous_subtype_val.continuousAt.preimage_mem_nhds
    (T.1.isOpen_range.mem_nhds ⟨1, map_one _⟩)]
  rintro ⟨x, hx⟩ ⟨⟨⟨m, hm, em⟩, u, hu, eu⟩, b, c⟩ ⟨k, rfl⟩
  have : gam M (𝔣.up l) (M.s k) = 1 := gam_eq (by
    have e : k = m * u := Subtype.ext (by simp [em, eu, M.projSection])
    have uu : u.1 ∈ localUnipotentRadicalSp v (𝔣.up l) := eu ▸ pj_inv_mul_mem_uSp hx
    rw [e, map_mul, ← hu uu, mp_eq (by rw [M.projSection, em]; exact leviProjection_mem_leviSp hx) (canonicalLift_mem_liftedRadical uu)]
    exact hm _ (em.trans (lev_eq hl (leviProjection_mem_leviSp hx))))
  show E M 𝔣 l z (M.s k) y = y
  simp only [E, this, (isCh_ch_of_reg hl _).2 _ hx c, b, mul_one, one_smul]
end SymplecticTransfer.G4
