import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ProfiniteCovers.CochainComparison
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ProfiniteCovers.ProperQuotient
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ProfiniteCovers.EquivariantPartition
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces.Tr
open SoftComplexes (meq)
variable {p : ℕ} [hp : Fact p.Prime] {R S Γ : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {ρ : Γ →* S →ₐ[ℂ_[p]] S} {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {r : ℝ}
  (h : IsCover ρ f Z' Z)

def down : C(Z', Z) := ⟨h.maps.restrict, (Pt.continuous_comap f).restrict _⟩

include h
theorem tendsto_diff (s : S) (γ : Γ) (x : Z') : Tendsto (fun q : Γ × Z' => q.2.1 (ρ q.1 s - ρ γ s)) (𝓝 (γ, x)) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (Pt.nonneg _ _), fun ε hε => ?_⟩
  obtain ⟨K, le, c, n⟩ := h.top x x.2
  filter_upwards [(((continuous_mul_const γ⁻¹).tendsto' γ 1 (by simp)).eventually (h.cont K le c (ρ γ s) ε hε)).prod_nhds
    (preimage_coe_mem_nhds_subtype.2 n)] with q k
  rw [← AlgHom.mul_apply, ← map_mul, inv_mul_cancel_right] at k
  exact k.1 _ k.2

theorem cont_act (s : S) : Continuous fun q : Γ × Z' => q.2.1 (ρ q.1 s) := continuous_iff_continuousAt.2 fun (γ, x) =>
  (((Pt.continuous_val (ρ γ s)).comp continuous_subtype_val.snd').tendsto (γ, x)).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun q => (abs_sub_comm ..).trans_le (abs_sub_map_le_sub q.2.1 _ _)) (tendsto_diff h s γ x))

theorem exists_actions : ∃ (_ : MulAction Γ Z') (_ : DistribMulAction Γ (CylinderFunction ℂ_[p] S)),
    (∀ (γ : Γ) (x : Z'), (γ • x).1 = x.1.comap (ρ γ⁻¹)) ∧ ∀ (γ : Γ) (F : CylinderFunction ℂ_[p] S), γ • F = CylinderFunction.rename (ρ γ) F :=
  ⟨{ smul γ := (h.stable γ⁻¹).restrict
     one_smul x := Subtype.ext (show x.1.comap (ρ 1⁻¹) = _ by rw [inv_one, Desc.act_one])
     mul_smul a b x := Subtype.ext (show x.1.comap (ρ (a * b)⁻¹) = _ by rw [mul_inv_rev, ← Desc.act_act]; rfl) },
   { smul γ := CylinderFunction.rename (ρ γ)
     one_smul F := show CylinderFunction.rename (ρ 1) F = F by rw [map_one]; rfl
     mul_smul a b F := show CylinderFunction.rename (ρ (a * b)) F = _ by rw [map_mul]; rfl
     smul_zero _ := rfl
     smul_add _ _ _ := rfl }, fun _ _ => rfl, fun _ _ => rfl⟩

variable [MulAction Γ Z'] [DistribMulAction Γ (CylinderFunction ℂ_[p] S)] (hX : ∀ (γ : Γ) (x : Z'), (γ • x).1 = x.1.comap (ρ γ⁻¹))
include hX

omit h in
theorem smul_eq {γ : Γ} {x y : Z'} : γ • x = y ↔ y.1.comap (ρ γ) = x := by rw [eq_comm, ← inv_smul_eq_iff, Subtype.ext_iff, hX, inv_inv]

theorem proper : ProperSMul Γ Z' := by
  have := locCpt h.top
  have : ContinuousSMul Γ Z' := ⟨continuous_induced_rng.2 (Pt.isEmbedding.continuous_iff.2 (continuous_pi fun s =>
    ((cont_act h s).comp (continuous_inv.prodMap continuous_id)).congr fun q => (DFunLike.congr_fun (hX q.1 q.2) s).symm))⟩
  refine ⟨isProperMap_iff_isCompact_preimage.2 ⟨by fun_prop, fun K c => ?_⟩⟩
  have c2 := c.image continuous_snd
  exact ((h.proper _ (Subtype.coe_image_subset _ _) (((c.image continuous_fst).union c2).image continuous_subtype_val)).prod c2).of_isClosed_subset
    (c.isClosed.preimage (by fun_prop)) fun q m => ⟨⟨_, ⟨_, .inl ⟨_, m, rfl⟩, rfl⟩, _, .inr ⟨_, m, rfl⟩, ((smul_eq hX).1 rfl).symm⟩, _, m, rfl⟩

variable (hW : ∀ (γ : Γ) (F : CylinderFunction ℂ_[p] S), γ • F = CylinderFunction.rename (ρ γ) F) (r0 : 0 < r)
include hW r0

theorem acts : Acts Γ (sf Z' r) (down h) := by
  have nl (γ : Γ) (x F) (n : F ∈ (sf Z' r).null x) : γ • F ∈ (sf Z' r).null (γ • x) := by
    obtain ⟨v, k, l⟩ := mem_null r0 n
    rwa [hW, val_null r0 (k.rename ((smul_eq hX).1 rfl)), PerfectoidKunneth.norm_residueFieldMap]
  refine ⟨fun γ x => Subtype.ext ((congrArg (Pt.comap f) (hX γ x)).trans (Desc.act_base h _ _)), fun γ x F k => ?_, nl, fun x F k => ?_⟩ <;>
    obtain ⟨v, k⟩ := mem_reg.1 k
  · rw [hW]; exact mem_reg.2 ⟨_, k.rename ((smul_eq hX).1 rfl)⟩
  have := proper h hX
  obtain ⟨a, b, b0, l⟩ := x.1.exists_frac_near v r0
  obtain ⟨G, hG⟩ := PerfectoidKunneth.Val.frac (isCompact_singleton (x := x.1)) a (forall_eq.2 b0)
  have ev := ((sf Z' r).open_null x _ ((val_null r0 (k.sub (hG _ rfl).self_of_nhds)).2 l)).and
    ((continuous_subtype_val.tendsto x).eventually ((hG _ rfl).and (((Pt.continuous_val b).tendsto x.1).eventually_ne b0)))
  have t (s : S) : Tendsto (fun q : Γ × Z' => q.2.1 s) (𝓝 (1, x)) (𝓝 (x.1 s)) := ((Pt.continuous_val s).comp continuous_subtype_val.snd').tendsto _
  filter_upwards [ev.prod_inr_nhds 1, (Continuous.tendsto' (f := fun q : Γ × Z' => q.1⁻¹ • q.2) (by fun_prop) (1, x) x (by simp)).eventually ev,
    (((tendsto_diff h a 1 x).add (((t a).div (t b) b0).mul (tendsto_diff h b 1 x))).div ((cont_act h b).tendsto (1, x)) (by simpa)).eventually_lt_const
      (u := r) (by simpa)] with ⟨γ, y⟩ ⟨n, v, z⟩ ⟨n', v', z'⟩ l
  have e := (smul_eq hX).1 (smul_inv_smul γ y)
  replace n' := nl γ _ _ n'
  rw [smul_inv_smul] at n'
  refine meq (add_mem (sub_mem n' n) ((val_null r0 ((v'.rename e).sub v)).2 (lt_of_le_of_lt ?_ l))) (by rw [← hW, smul_sub]; abel)
  replace z : y.1.ev b ≠ 0 := mt y.1.ev_eq_zero.1 z
  replace z' : y.1.ev (ρ γ b) ≠ 0 := mt y.1.ev_eq_zero.1 ((DFunLike.congr_fun e b).trans_ne z')
  simp only [Pi.div_apply, ← y.1.norm_ev, ← norm_div, ← norm_mul]
  grw [← norm_sub_le]
  simp only [← norm_div, map_div₀, PerfectoidKunneth.residueFieldMap_eval, map_sub, map_one, AlgHom.one_apply]
  exact (congrArg _ (by field_simp; ring)).le

theorem base : Base Γ (sf Z' r) (sf Z' (p ^ 3 * r)) (sf Z (p ^ 3 * r)) (down h) (CylinderFunction.rename f).toAddMonoidHom :=
  have le : r ≤ p ^ 3 * r := le_mul_of_one_le_left r0.le (one_le_pow₀ (mod_cast hp.out.pos))
  have r1 := r0.trans_le le
  { isOpen := by
      rintro _ ⟨V, o, rfl⟩
      obtain ⟨O, o, e⟩ := h.openIn ⟨V, o, rfl⟩
      refine ⟨O, o, Subtype.val_injective.image_injective ?_⟩
      rw [Subtype.image_preimage_coe, ← e, ← Subtype.image_preimage_coe, image_image, image_image]; rfl
    onto y := let ⟨_, s, _, k⟩ := h.compact {y.1} (by simp) isCompact_singleton; let ⟨x, m, e⟩ := k rfl; ⟨⟨x, s m⟩, Subtype.ext e⟩
    fib x y := ⟨fun e => (h.fibre y.2 x.2 (congrArg Subtype.val e.symm)).imp fun _ => (smul_eq hX).2, fun ⟨γ, e⟩ => by rw [← e, (acts h hX hW r0).inv]⟩
    acts := acts h hX hW r0
    acts' := acts h hX hW r1
    fix γ F := (hW ..).trans (congrArg (fun g : R →ₐ[ℂ_[p]] S => CylinderFunction.rename g F) (h.fix γ))
    reg x _ k := let ⟨_, k⟩ := mem_reg.1 k; mem_reg.2 ⟨_, k.rename (f := f) (y := x.1) rfl⟩
    le _ _ k := let ⟨_, k, l⟩ := mem_null r0 k; (val_null r1 k).2 (l.trans_le le)
    null x _ k := let ⟨_, k⟩ := mem_reg.1 k; (val_null r1 (k.rename (f := f) (y := x.1) rfl)).trans (by rw [PerfectoidKunneth.norm_residueFieldMap, val_null r1 k]; rfl)
    ax x F k inv := by
      obtain ⟨v, k⟩ := mem_reg.1 k
      obtain ⟨w, l⟩ := cover_ax h x.2 (z := v) r0 fun σ => ((val_null r0 ((k.rename σ.2).sub k)).1 (hW σ F ▸ inv σ ((smul_eq hX).2 σ.2))).le
      obtain ⟨G, u, g, l'⟩ := PerfectoidKunneth.Val.dense w r1
      rw [← PerfectoidKunneth.norm_residueFieldMap (f := f) (y := x.1) rfl, map_sub] at l'
      exact ⟨G, mem_reg.2 ⟨u, g⟩, (val_null r1 (k.sub (g.rename rfl))).2
        (by simpa only [sub_add_sub_cancel] using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt l l'))⟩ }

theorem parts (P : ∀ x ∈ Z, IsPerf x) (G : Subgroup Γ) : Parts G (sf Z' r) p := by
  intro x V hV t fin
  obtain ⟨U, hU, le⟩ := (mem_nhds_subtype _ _ _).1 hV
  obtain ⟨I, _, g, e, lt, sum, eq⟩ := partition h x.2 (P _ (h.maps x.2)) G hU
  choose! v hv using fun F (k : F ∈ (sf Z' r).reg x) => mem_reg.1 k
  obtain ⟨ε, ε0, ε1, sm⟩ := ((eventually_lt_nhds one_pos).and (fin.eventually_all.2 fun F _ =>
    ((continuous_mul_const ‖v F‖).tendsto' 0 0 (zero_mul _)).eventually_lt_const r0)).exists_gt
  choose E w k l using fun i => PerfectoidKunneth.Val.dense (e i) ε0
  replace l i := (norm_sub_rev _ _).trans_le (l i).le
  refine ⟨I, inferInstance, g, fun i => .mulLeft (E i), fun i F m => mem_reg.2 ⟨_, (k i).mul (hv F m)⟩, fun i F m => ?_, fun F m a => ?_, fun σ s => ?_⟩
  · obtain ⟨v, a, b⟩ := mem_null r0 m
    exact (val_null r0 ((k i).mul a)).2 ((norm_mul_le_of_le (norm_le_of_eq_add ((l i).trans ε1.le) (lt i).le) le_rfl).trans_lt (by rwa [one_mul]))
  · refine meq ((val_null r0 (((PerfectoidKunneth.Val.sum (s := .univ) fun i _ => k i).sub (.const p)).mul (hv F a))).2
      ((norm_mul_le_of_le ?_ le_rfl).trans_lt (sm F m))) (by simp [sub_mul, Finset.sum_mul])
    rw [map_natCast, ← sum, ← Finset.sum_sub_distrib]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ε0.le fun i _ => l i
  let τ : stab ρ x.1 := ⟨σ, (smul_eq hX).1 s⟩
  refine (eq τ σ.2).imp fun π H i => ⟨le (H i).2, fun F m a => ?_⟩
  refine meq ((val_null r0 ((((k i).rename τ.2).sub (k (π i))).mul ((hv F a).rename τ.2))).2
    ((norm_mul_le_of_le ?_ (PerfectoidKunneth.norm_residueFieldMap _ _).le).trans_lt (sm F m))) (by simp [τ, Subgroup.smul_def, hW, sub_mul])
  exact usub ((norm_act τ _).trans_le (l i)) (l (π i)) (by rw [smul_sub, (H i).1, sub_sub_sub_cancel_right]; rfl)

end ArtinSoluble.L.BerkovichSpaces.Tr
