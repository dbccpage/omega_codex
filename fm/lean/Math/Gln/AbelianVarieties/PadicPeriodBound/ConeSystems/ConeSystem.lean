import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.LatticesExist
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeLaws

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open Classical PeriodBoundGradedLattices.Gd
namespace StableSubobjectLattices
variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {rp : ∀ j, FieldMatrixRepresentation (F j) (k j)} {b : Base}
  (L : StableSubobjectLattices W rp b) {ι κ ν : ExponentialSizeIndexSets b} {j : ℕ}
theorem quasiIso_smul {c : ∀ j, k j} {θ : Mat k κ ι} (h : IsQuasiIsomorphism₂ θ) (n : ∀ᶠ j in (b.U : Filter ℕ), c j ≠ 0) : IsQuasiIsomorphism₂ fun j => c j • θ j :=
  h.of_rank (n.mono fun j a => by simpa [smul_smul, a] using MumfordTateTateForms.N.rk_smul (c j)⁻¹ (c j • θ j))
theorem direct_sum_step_image_le {θ : Mat k κ ι} (h : IsQuasiIsomorphism₂ θ) {z : ∀ j, ι.ι j → (W j).M.F} {z' : ∀ j, κ.ι j → (W j).M.F} (c : ℝ)
    (s : ∀ᶠ j in (b.U : Filter ℕ), ∀ a' a, θ j a' a ≠ 0 → z' j a' = z j a) :
    (L.opV θ h).f ((L.U ι).cls fun j => (L.dsV ι j).f fun a => (z j a).step c) ≤ (L.U κ).cls fun j => (L.dsV κ j).f fun a => (z' j a).step c := by
  rw [L.op_cls]
  refine L.cls_le (s.mono fun j s => ?_)
  rw [L.e_mp, L.lattice_directSum_eq, L.lattice_directSum_eq]
  exact directSum_map_le fun _ _ n => by rw [s _ _ ((rp j).m_ne n)]
theorem productSub_graded_le_graded_productSub {F ι ν B : Type} [Field F] [Fintype ι] [Fintype ν] [Fintype B] {W : LeveledPartitionPartyModel F} {d : ι → ℕ} {d' : ι × ν → ℕ}
    {ρ : ι → GG Name} {ρ' : ι × ν → GG Name} {s s' : ν → GG Name} (f' : ∀ a a', d' a = d' a' → ρ' a = ρ' a')
    (o : ∀ q a a', d' (a, q) ≤ d' (a', q) ↔ d a ≤ d a') (r : ∀ a q, ρ' (a, q) * s q = s' q * ρ a) (S : W.M.Sub (ι × B)) :
    (piS fun q => rn (s' q) (grS (fun p => d p.1) (fun p => ρ p.1) S)) ≤ grS (fun p => d' p.1) (fun p => ρ' p.1) (piS fun q => rn (s q) S) := by
  refine (Sub.map_one _).ge.trans (productSub_map_le fun q => ?_)
  have e : rn (s' q) (grS (fun p => d p.1) (fun p => ρ p.1) S) = grS (fun p => d' (p.1, q)) (fun p => ρ' (p.1, q)) (rn (s q) S) := by
    have a := rn_grS (d := fun p => d p.1) (ρ := fun p => ρ p.1) (S := S) (s' q) 1
    have c := rn_grS (d := fun p => d p.1) (ρ := fun p => ρ' (p.1, q)) (S := S) 1 (s q)
    simp only [one_mul, mul_one, r, W.act.one] at a c
    exact (a.trans c.symm).trans (grS_congr fun a a' => o q a.1 a'.1).symm
  rw [e]
  refine (graded_map_le (t := submatrix 1 id fun p => ((p.1, q), p.2)) (fun _ _ => f' _ _) (fun a c => ?_) fun a c n => ?_).trans (graded_mono₂ (map_le_productSub fun q' => ?_))
  · by_cases e : a = ((c.1, q), c.2) <;> simp [e, one_apply]
  · rw [(by_contra fun e => n (one_apply_ne e) : a = ((c.1, q), c.2))]
  · by_cases e : q' = q
    · subst e
      exact (Eq.trans (congrArg (Sub.map · _) (by ext a c; simp [one_apply, Prod.ext_iff])) (Sub.map_one _)).le
    · exact (Eq.trans (congrArg (Sub.map · _) (by ext a c; simp [one_apply, e])) (Sub.map_zero_matrix _)).le.trans bot_le
theorem laws : L.Laws where
  partition_uniformIntegrable _ := L.ui
  op_iso θ h := L.op_eq h ▸ LengthPreservingMonotoneMap.iso (L.op_inf θ h)
  op_one x := L.op_eq IsQuasiIsomorphism₂.one ▸ fil_eq (L.U _) _ (identityValuationMap _) (fun x => (L.op_cls _ _ _).trans_le (L.cls_le (.of_forall fun j => by
    rw [L.e_mp, FieldMatrixRepresentation.map_one]))) x
  op_mul θ' θ h' h x := by
    rw [L.op_eq h, L.op_eq h', L.op_eq (h'.mul h)]
    refine fil_eq (L.U _) _ ((L.opV _ h').comp (L.opV _ h)) (fun x => ?_) x
    change _ ≤ (L.opV _ h').f ((L.opV _ h).f _)
    simp only [L.op_cls]
    exact L.cls_le (.of_forall fun j => by simp only [L.e_mp, FieldMatrixRepresentation.map_map, le_refl])
  op_nr θ θ' h n := by
    rw [L.op_eq h, L.op_eq (h.nr n)]
    exact funext fun x => (fil_eq (L.U _) _ _ (fun x => by rw [L.op_cls, L.op_cls]; exact L.mp_nr h.sim n x) x).symm
  op_smul c θ h n := by
    rw [L.op_eq h, L.op_eq (quasiIso_smul h n)]
    exact funext (fil_eq (L.U _) _ _ fun x => by
      rw [L.op_cls, L.op_cls]; exact L.cls_le (.of_forall fun j => by rw [L.e_mp, L.e_mp]; exact (L.lattice_member_stable _).smul _ _))
  rename_iso g := LengthPreservingMonotoneMap.iso (ultraproductMap_inf _ _ _ fun j => L.rn_inf _)
  rename_one₂ g h := fil_eq (L.U _) _ (identityValuationMap _) fun x => (ultraproductMap_class _ _ _ _).trans_le (L.cls_le (h.mono fun j a => by
    rw [L.e_rn, a]; exact ((W j).act.one _ _).le))
  ren_mul g g' := fil_eq (L.U _) _ (LengthPreservingMonotoneMap.comp _ _) fun x => by
    change _ ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class]
    exact L.cls_le (.of_forall fun j => by simp only [L.e_rn]; exact ((W j).act.mul _ _ _ _).le)
  rename_operator_comm g θ h := by
    rw [L.op_eq h]
    refine fil_eq (L.U _) (LengthPreservingMonotoneMap.comp _ _) (LengthPreservingMonotoneMap.comp _ _) fun x => ?_
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _) ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class, L.op_cls]
    exact L.cls_le (.of_forall fun j => by simp only [L.e_rn, L.e_mp]; exact (Hom.app_map _ _ _).le)
  cp_iso ρ := LengthPreservingMonotoneMap.iso (ultraproductMap_inf _ _ _ fun j => L.copy_inf₂ _)
  rename_copies_rename₂ ρ g g' := fil_eq (L.U _) (LengthPreservingMonotoneMap.comp _ (LengthPreservingMonotoneMap.comp _ _)) _ fun x => by
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)) ≤ _
    simp only [ultraproductMap_class]
    exact L.cls_le (.of_forall fun j => by simp only [L.e_rn, L.copies_apply_eq_pi, rename_productSub, (W j).act.mul, le_refl])
  copies_operator_compat ρ ρ' θ c h h' s := by
    rw [L.op_eq h, L.op_eq (h.kron h')]
    refine fil_eq (L.U _) (LengthPreservingMonotoneMap.comp _ _) (LengthPreservingMonotoneMap.comp _ _) fun x => ?_
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _) ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class, L.op_cls]
    refine L.cls_le (s.mono fun j s => ?_)
    simp only [L.copies_apply_eq_pi, L.e_mp]
    exact (rp j).productSub_map_kronecker_le _ _ (fun q => (L.lattice_member_stable _).rn _) fun q' q n => by rw [s _ _ n]; exact (Hom.app_map _ _ _).ge
  cp_cp {ι ν ν'} ρ ρ' := by
    have h : IsQuasiIsomorphism₂ (k := k) (ι := (ι.mul ν).mul ν') (κ := ι.mul (ν.mul ν')) fun _ => mx _ fun a => (a.1.1, a.1.2, a.2) :=
      IsQuasiIsomorphism₂.equiv (ι := (ι.mul ν).mul ν') (κ := ι.mul (ν.mul ν')) fun _ => Equiv.prodAssoc _ _ _
    rw [L.op_eq h]
    refine fil_eq (L.U _) (LengthPreservingMonotoneMap.comp _ (LengthPreservingMonotoneMap.comp _ _)) _ fun x => ?_
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)) ≤ _
    simp only [ultraproductMap_class, L.op_cls]
    refine L.cls_le (.of_forall fun j => ?_)
    simp only [L.copies_apply_eq_pi, L.e_mp, rename_productSub, (W j).act.mul, FieldMatrixRepresentation.representation_indexMatrix]
    rintro _ ⟨y, hy, rfl⟩
    refine mem_piS.2 fun q => ?_
    convert mem_piS.1 (mem_piS.1 hy q.2) q.1 using 2 with p
    rw [act_apply, Finset.sum_eq_single (((p.1, q.1), q.2), p.2) (fun c _ n => ?_) (by simp)]
    · simp [mx]
    · rw [mx, if_neg fun e => n (by obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := c; obtain ⟨_, _⟩ := p; obtain ⟨_, _⟩ := q; cases e; rfl), zero_smul]
  cp_le {ι ν} ρ ρ' x x' c h := by
    obtain ⟨x, u, rfl⟩ := lim_surj (L.U ι) b.le x
    obtain ⟨x', u', rfl⟩ := lim_surj (L.U ι) b.le x'
    have a := ultraproductMap_lim (L.U ι) (L.U _) (fun j => L.cpV ι ν j (ρ j)) u
    have a' := ultraproductMap_lim (L.U ι) (L.U _) (fun j => L.cpV ι ν j (ρ' j)) u'
    rw [cp, cp, a.2, a'.2]
    refine le_of_forall_gt_imp_ge_of_dense fun c' l => le_of_tendsto ((L.U _).tendsto_dist a.1 a'.1)
      ((worst (Q := fun j q => dist ((L.rnV ι j (ρ j q)).fil (x j)) ((L.rnV ι j (ρ' j q)).fil (x' j)) < c') fun q => ?_).mono fun j w => ?_)
    · have e := ultraproductMap_lim (L.U ι) (L.U ι) (fun j => L.rnV ι j (ρ j (q j))) u
      have e' := ultraproductMap_lim (L.U ι) (L.U ι) (fun j => L.rnV ι j (ρ' j (q j))) u'
      exact ((L.U ι).tendsto_dist e.1 e'.1).eventually_lt_const (e.2 ▸ e'.2 ▸ (h q).trans_lt l)
    · have e : ∀ s y, (L.cpV ι ν j s).fil y = (L.piV ι ν j).fil (FamT.toFil _ fun q => (L.rnV ι j (s q)).fil y) := fun s y =>
        Fil.ext (funext fun _ => L.cp_eq _ _)
      rw [e, e, (LengthPreservingMonotoneMap.iso L.pi_inf).1.dist_eq]
      exact dist_toFil_le fun q => (w q).le
  par_dist z z' h h' := (((L.U _).tendsto_dist (L.ui h) (L.ui h')).pow 2).congr fun j => by
    rw [(LengthPreservingMonotoneMap.iso L.directSum_preserves_inf).1.dist_eq, FamT.dist_toFil, div_eq_inv_mul]; rfl
  par_box {ι} z z' h h' := Eq.trans (congrArg (L.U ι).lim (funext fun j => (congrArg _ (FamT.box_toFil (z j) (z' j))).trans ((LengthPreservingMonotoneMap.iso L.directSum_preserves_inf).2.2 _ _)))
    ((L.U _).lim_box (L.ui h) (L.ui h')).2
  par_smul {ι} c z h := Eq.trans (congrArg (L.U ι).lim (funext fun j => (congrArg (L.dsV ι j).fil (toFil_smul c (z j))).trans (LengthPreservingMonotoneMap.smul _ _ _)))
    ((L.U _).lim_smul (L.ui h) (t := fun _ => c) tendsto_const_nhds).2
  partition_rename g z h := L.coneMap_partition_of_tight h _ fun j c => by rw [L.e_rn, L.lattice_directSum_eq, rename_directSum]; rfl
  partition_copy ρ z h := L.coneMap_partition_of_tight h _ fun j c => by
    simp only [L.copies_apply_eq_pi, L.lattice_directSum_eq, rename_directSum]
    exact Sub.ext fun v => by
      simp only [mem_piS, mem_subobjectDirectSum_iff]
      exact ⟨fun a p => a p.1.2 (p.1.1, p.2), fun a q p => a ((p.1, q), p.2)⟩
  par_op θ z z' h t t' s := by
    have h' : IsQuasiIsomorphism₂ fun j => (θ j)ᵀ := h.sim.symm.isNegligibleSize (ExponentialSizeIndexSets.Lil.congr h fun j => by rw [rank_transpose, add_comm])
    rw [L.op_eq h]
    exact fil_lim _ _ _ (L.ui t) (L.ui t') fun c => ValLat.eq_of_le_of_val_le (L.direct_sum_step_image_le h c s) ((LengthPreservingMonotoneMap.hv _ _).ge.trans
      ((ValLat.val_mono (L.direct_sum_step_image_le h' c (s.mono fun j s a a' n => (s _ _ n).symm))).trans (LengthPreservingMonotoneMap.hv _ _).ge))
  par_near t t' z z' x := L.near t t' z z' x
  gr_lip d ρ _ := ⟨LengthPreservingMonotoneMap.lip _, fun x => (Fil.inner_le_mapVal _ (LengthPreservingMonotoneMap.hv _) (LengthPreservingMonotoneMap.ht _) x x).2⟩
  grading_rename_compat d ρ g g' x f := fil_eq (L.U _) (LengthPreservingMonotoneMap.comp _ (LengthPreservingMonotoneMap.comp _ _)) _ (fun x => by
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)) ≤ _
    simp only [ultraproductMap_class]
    exact L.cls_le (.of_forall fun j => by
      rw [L.e_rn, L.e_gr _ _ _ (f j), L.e_rn, L.e_gr _ _ _ fun a a' e => by rw [f j a a' e], rn_grS])) x
  gr_congr d d' ρ ρ' h _ _ := funext (fil_eq (L.U _) _ _ fun x => by
    rw [ultraproductMap_class, ultraproductMap_class]; exact cls_mono _ (h.mono fun j a => by rw [a.1, a.2]))
  gr_op d d' ρ ρ' θ θ₀ f f' h h₀ s x := by
    rw [L.op_eq h, L.op_eq h₀]
    refine (fil_eq (L.U _) (LengthPreservingMonotoneMap.comp _ _) (LengthPreservingMonotoneMap.comp _ _) (fun x => ?_) x).symm
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _) ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class, L.op_cls]
    refine L.cls_le (s.mono fun j s => ?_)
    rw [L.e_mp, L.e_gr _ _ _ (f j), L.e_gr _ _ _ (f' j), L.e_mp]
    exact graded_map_le (fun _ _ => f j _ _) ((rp j).tri s.1) fun _ _ n => s.2 _ _ ((rp j).m_ne n)
  gr_gr d d' ρ ρ' f f' h x := (fil_eq (L.U _) _ (LengthPreservingMonotoneMap.comp _ _) (fun x => by
    change _ ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class]
    refine L.cls_le (.of_forall fun j => ?_)
    rw [L.e_gr _ _ _ (f' j), L.e_gr _ _ _ (f j), L.e_gr _ ((ρ' * ρ) j) _ fun a a' e => congrArg₂ (· * ·) (f' j a a' (h j a a' e)) (f j a a' e)]
    exact graded_mul_le_graded_graded fun _ _ => h j _ _) x).symm
  grading_copies_compat d d' ρ ρ' s s' f f' o r x := (fil_eq (L.U _) (LengthPreservingMonotoneMap.comp _ _) (LengthPreservingMonotoneMap.comp _ _) (fun x => by
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _) ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class]
    refine L.cls_le (.of_forall fun j => ?_)
    rw [L.e_gr _ _ _ (f' j), L.copies_apply_eq_pi, L.copies_apply_eq_pi, L.e_gr _ _ _ (f j)]
    exact productSub_graded_le_graded_productSub (f' j) (o j) (r j) _) x).symm
  gr_zero {ι} x := (fil_eq (L.U _) (identityValuationMap _) _ (fun x => (L.cls_le (.of_forall fun j => by
    rw [L.e_gr ((0 : ∀ j, ι.ι j → ℕ) j) ((1 : RenamingFamily ι) j) _ fun _ _ _ => rfl]
    exact le_trans ((le_gradedPiece₂ le_rfl fun _ _ => mem_vanishingSub.2 fun _ n => (n rfl).elim).trans ((W j).act.one _ _).ge)
      (le_grS (d := fun _ => 0) (ρ := fun _ => 1) (Classical.arbitrary _)))).trans_eq (ultraproductMap_class _ _ _ _).symm) x).symm
  gr_par d ρ z f h := L.coneMap_partition_of_tight h _ fun j c => by
    rw [L.e_gr _ _ _ (f j), L.lattice_directSum_eq]
    refine ValLat.eq_of_le_of_val_le (graded_directSum_le (fun _ _ => f j _ _) _) (le_of_eq ?_)
    rw [val_eq_length, val_eq_length, length_gradedSubobject fun _ _ => f j _ _, Gr.length_subobjectDirectSum, Gr.length_subobjectDirectSum]
    exact Finset.sum_congr rfl fun p _ => (W j).act_length _ _ _
  Graded_rename₃ c ι g h x y := by
    let r := um (L.U ι) (L.U ι) fun j => L.rnV ι j (g j)
    have e : ∀ x y, val ((L.g c ι).f (r.f x) ⊔ (L.g c ι).f (r.f y)) = val ((L.g c ι).f x ⊔ (L.g c ι).f y) :=
      (L.U ι).surj.forall₂.2 fun x y => by
        rw [ultraproductMap_class, ultraproductMap_class]
        refine tendsto_nhds_unique (L.tendsto_pair_law c ι _ _) ((L.tendsto_pair_law c ι x y).congr' (h.mono fun j a => ?_))
        refine (graded_join_term_map (L.rn_inf (g j)) _ _ _ _).symm.trans (congrArg (PeriodBoundGradedLattices.jt · _ _ _) (funext fun i => L.ext' ?_))
        rw [L.e_rn, L.lattice_directSum_eq, rename_directSum]
        refine congrArg _ (funext fun _ => ?_)
        unfold PeriodBoundGradedLattices.chn; split_ifs
        exacts [Hom.app_top _, congrArg (Fil.step · _) a, Hom.app_bot _]
    exact le_antisymm (dist_le_of_join ((L.g c ι).comp r) _ fun _ _ => (e _ _).le) (dist_le_of_join _ ((L.g c ι).comp r) fun _ _ => (e _ _).ge)
  Gr_par c ι z z' h h' := (L.tendsto_gradedDistance c ι _ _ (L.ui h) (L.ui h')).congr fun j =>
    gradedDist_map (e := (L.dsV ι j).comp (diag ι.ι (fun j => (W j).M.Sub Unit) j)) (fun x y => L.directSum_preserves_inf (fun _ => x) fun _ => y)
      (isChain_filtrationChain _ _ (c.pos j)) (z j) (z' j)
end StableSubobjectLattices
theorem sysGoal : SysGoal := fun W rp b => let ⟨L⟩ := nonempty_latticeSystem W rp b; ⟨L, L.laws⟩

end PeriodBoundConeSystems
