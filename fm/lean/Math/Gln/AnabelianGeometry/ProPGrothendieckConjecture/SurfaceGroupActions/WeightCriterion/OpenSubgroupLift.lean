import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Localisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ShapiroIsomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Matrix
section
open Polynomial
variable {G R : Type} [Group G] [CommRing R] [MulSemiringAction G R] {H : Subgroup G} {e : G}
theorem smul_polynomial_eq_of_fixed (hf : ∀ z : R, (∀ h ∈ H, h • z = z) → e • z = z) (z : R[X]) (hz : ∀ h ∈ H, h • z = z) : e • z = z := by
  ext n
  rw [coeff_smul]
  exact hf _ fun h hh => by rw [← coeff_smul, hz h hh]
theorem exists_smul_eq_of_finite_orbit [IsDomain R] (hf : ∀ z : R, (∀ h ∈ H, h • z = z) → e • z = z) (w : R) (fin : {y | ∃ h ∈ H, h • w = y}.Finite) : ∃ h ∈ H, h • w = e • w := by
  have k := smul_polynomial_eq_of_fixed hf (∏ y ∈ fin.toFinset, (X - C y)) fun h hh => by
    rw [Finset.smul_prod']
    refine Finset.prod_equiv (MulAction.toPerm h) (fun y => ?_) fun y _ => by simp [smul_sub, smul_C]
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, MulAction.toPerm_apply]
    exact ⟨fun ⟨a, ha, hy⟩ => ⟨h * a, H.mul_mem hh ha, by rw [mul_smul, hy]⟩,
      fun ⟨a, ha, hy⟩ => ⟨h⁻¹ * a, H.mul_mem (H.inv_mem hh) ha, by rw [mul_smul, hy, inv_smul_smul]⟩⟩
  have k2 := smul_eval_smul R e (∏ y ∈ fin.toFinset, (X - C y)) w
  rw [k, eval_prod, eval_prod, Finset.prod_eq_zero (i := w) (f := fun y => eval w (X - C y)) (by simpa using ⟨1, H.one_mem, one_smul _ _⟩) (by simp), smul_zero, Finset.prod_eq_zero_iff] at k2
  obtain ⟨y, hy, h2⟩ := k2
  obtain ⟨h, hh, rfl⟩ := fin.mem_toFinset.1 hy
  exact ⟨h, hh, by simpa [sub_eq_zero, eq_comm] using h2⟩
theorem artin_exists_smul_eq_of_finite_orbit [IsDomain R] (hf : ∀ z : R, (∀ h ∈ H, h • z = z) → e • z = z) {n : ℕ} (w : Fin n → R) (fin : {y | ∃ h ∈ H, (fun i => h • w i) = y}.Finite) :
    ∃ h ∈ H, ∀ i, h • w i = e • w i := by
  obtain ⟨h, hh, k⟩ := exists_smul_eq_of_finite_orbit (smul_polynomial_eq_of_fixed hf) (∑ i, monomial i.1 (w i)) ((fin.image fun y => ∑ i : Fin n, monomial i.1 (y i)).subset (by
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨_, ⟨h, hh, rfl⟩, by simp [Finset.smul_sum, smul_monomial]⟩))
  refine ⟨h, hh, fun i => ?_⟩
  simpa [coeff_monomial, Fin.val_inj] using congrArg (coeff · i.1) k
end
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (W : UnramifiedBaseExtension Z)
theorem exists_finite_subset_notMem_fx {C : Set Z.E} (hC : IsClosed C) (F : Set W.X.Ω) (h : ∀ e ∈ C, W.π e ∉ W.X.PointwiseFixingSubgroup F) : ∃ T ⊆ F, T.Finite ∧ ∀ e ∈ C, W.π e ∉ W.X.PointwiseFixingSubgroup T := by
  obtain ⟨T, h1, h2, h3⟩ := hC.isCompact.elim_finite_subcover_image (b := F) (c := fun z => (fun e => W.π e z) ⁻¹' {z}ᶜ) (fun z _ => isLocallyConstant_pi_apply W z _) (fun e he => by
    simpa [mem_pointwiseFixer_iff] using h e he)
  exact ⟨T, h1, h2, fun e he => by simpa [mem_pointwiseFixer_iff] using h3 he⟩
theorem exists_finite_notMem_fx_of_j_notMem {C : Set Z.E} (hC : IsClosed C) (h : ∀ q, Z.j q ∉ C) : ∃ T : Set W.X.Ω, T.Finite ∧ ∀ e ∈ C, W.π e ∉ W.X.PointwiseFixingSubgroup T := by
  obtain ⟨T, -, h2⟩ := exists_finite_subset_notMem_fx W hC Set.univ fun e he h1 => by
    have : e ∈ W.π.ker := AlgEquiv.ext fun z => mem_pointwiseFixer_iff.1 h1 z trivial
    rw [W.rng.2.1] at this
    obtain ⟨q, rfl⟩ := this
    exact h q he
  exact ⟨T, h2⟩
theorem exists_finite_map_eq_fixing (U : OpenSubgroup Z.E) : ∃ T : Set W.X.Ω, T.Finite ∧ W.S ⊆ T ∧ U.toSubgroup.map W.π = W.X.PointwiseFixingSubgroup T := by
  set H := U.toSubgroup.map W.π
  have hC : IsClosed (H.comap W.π : Set Z.E)ᶜ := (Subgroup.isOpen_mono (Subgroup.le_comap_map _ _) U.isOpen).isClosed_compl
  obtain ⟨T0, f0, h0⟩ := exists_finite_notMem_fx_of_j_notMem W hC fun q hq => hq (by
    have : Z.j q ∈ W.π.ker := W.rng.2.1 ▸ ⟨q, rfl⟩
    change W.π _ ∈ H
    rw [this]; exact H.one_mem)
  obtain ⟨n, w, hw⟩ := f0.fin_param
  have fin : (Set.range fun e i => W.π e (w i)).Finite := IsLocallyConstant.range_finite ((IsLocallyConstant.iff_eventually_eq _).2 fun e =>
    (Filter.eventually_all.2 fun i => (isLocallyConstant_pi_apply W (w i)).eventually_eq e).mono fun a ha => funext ha)
  obtain ⟨T, h1, f1, h2⟩ := exists_finite_subset_notMem_fx W hC {z | ∀ h ∈ H, h • z = z} fun e he hx => by
    obtain ⟨_, ⟨a, ha, rfl⟩, k⟩ := artin_exists_smul_eq_of_finite_orbit (H := H) (e := W.π e) (mem_pointwiseFixer_iff.1 hx) w (fin.subset (by rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩; exact ⟨a, rfl⟩))
    refine h0 (a⁻¹ * e) (fun h => he ?_) (mem_pointwiseFixer_iff.2 ?_)
    · simpa using (H.comap W.π).mul_mem (Subgroup.le_comap_map W.π _ ha) h
    · rw [← hw.2]
      rintro _ ⟨i, rfl⟩
      change W.π (a⁻¹ * e) • w i = _
      rw [map_mul, mul_smul, ← k, map_inv, inv_smul_smul]
  refine ⟨W.S ∪ T, W.fin.1.union f1, Set.subset_union_left, ?_⟩
  rw [Fx_union_eq_inf, ← W.rng.1]
  refine le_antisymm (le_inf (Subgroup.map_le_range _ _) fun h hh => mem_pointwiseFixer_iff.2 fun z hz => h1 hz h hh) ?_
  rintro _ ⟨⟨e, rfl⟩, he⟩
  by_contra h
  exact h2 e h he
variable (Z)
theorem continuous_kappa_uncurry : Continuous fun a : Z.E × Y.Q => Z.κ a.1 a.2 := by
  have := Z.con.1
  rw [(this.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff]
  have e : (Z.j ∘ fun a : Z.E × Y.Q => Z.κ a.1 a.2) = fun a => a.1 * Z.j a.2 * a.1⁻¹ := funext fun a => (Z.inn _ _).1
  rw [e]; fun_prop
theorem exists_openSubgroup_comap_eq (O : Subgroup Y.Q) (hO : IsOpen (O : Set Y.Q)) : ∃ U : OpenSubgroup Z.E, U.toSubgroup.comap Z.j = O ∧ Z.κ.ker ≤ U.toSubgroup := by
  have hK : IsClosed (Z.κ.ker : Set Z.E) := by
    have : (Z.κ.ker : Set Z.E) = ⋂ q, {e | Z.κ e q = q} := by ext e; simp [MulEquiv.ext_iff]
    rw [this]
    exact isClosed_iInter fun q => isClosed_eq ((continuous_kappa_uncurry Z).comp (Continuous.prodMk_left q)) continuous_const
  have hc := (hK.isCompact.mul (hO.isClosed_compl.isCompact.image Z.con.1)).isClosed
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hc.isOpen_compl (by
    rintro ⟨k, hk, _, ⟨q, hq, rfl⟩, h⟩
    have h1 := congrArg Z.κ h
    rw [map_mul, MonoidHom.mem_ker.1 hk, kappa_j_eq_mulAut_conj, one_mul, map_one] at h1
    have := NodalSurfaceGroup.as_center (proP_su_group Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf) (c := q) fun s => by
      have := DFunLike.congr_fun h1 s
      rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
      exact this.symm
    exact hq (this ▸ O.one_mem))
  refine ⟨⟨O.map Z.j ⊔ (Z.κ.ker ⊔ N.toSubgroup), Subgroup.isOpen_mono (le_sup_of_le_right le_sup_right) N.isOpen'⟩, le_antisymm (fun q hq => ?_)
    ((Subgroup.le_comap_map _ _).trans (Subgroup.comap_mono le_sup_left)), le_sup_of_le_right le_sup_left⟩
  obtain ⟨_, ⟨o, ho, rfl⟩, _, h1, h2⟩ := Subgroup.mem_sup_of_normal_right.1 hq
  obtain ⟨k, hk, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 h1
  by_contra h
  refine hN hn ⟨k⁻¹, Z.κ.ker.inv_mem hk, _, ⟨o⁻¹ * q, fun h3 => h (by simpa using O.mul_mem ho h3), rfl⟩, ?_⟩
  simp [← h2]
end ProPGrothendieck.SurfaceActionWeightCriterion
