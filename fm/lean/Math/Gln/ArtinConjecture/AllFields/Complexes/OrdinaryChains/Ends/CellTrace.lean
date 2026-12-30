import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AffineTrace.WildTrace
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Blocks
noncomputable section
open scoped Classical Pointwise
open Matrix Function Topology
namespace ArtinAllFields.Cx
open Ch Lc Blk
open Kron (IsTest kuhn)
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)} {b : Bool}

namespace End

scoped instance {T : Set (Pl K)} : DistribMulAction (GA K n) (supportedOnPlaces (Fin n) T) where
  smul g w := ⟨g.val *ᵥ w.1, mem_supportedOnPlaces.2 (by rw [← mulVec_smul, mem_supportedOnPlaces.1 w.2])⟩
  one_smul w := Subtype.ext (one_mulVec w.1)
  mul_smul g h w := Subtype.ext (mulVec_mulVec w.1 g.val h.val).symm
  smul_zero g := Subtype.ext (mulVec_zero g.val)
  smul_add g x y := Subtype.ext (mulVec_add g.val x.1 y.1)

scoped instance {T : Set (Pl K)} : ContinuousSMul (GA K n) (supportedOnPlaces (Fin n) T) :=
  ⟨((Units.continuous_val.comp continuous_fst).matrix_mulVec (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

theorem toSupportedOnPlaces_mulVec {T : Set (Pl K)} (g : GA K n) (w) : toSupportedOnPlaces T (g.val *ᵥ w) = g • toSupportedOnPlaces T w := Subtype.ext (mulVec_smul g.val (idem T) w).symm

variable (n X b) in
theorem exists_adic_cell (lev : IsLev p S) : ∃ e : supportedOnPlaces (Fin n) (X.cellPlaces S b) →+ Fin (deg K * n) → ℚ_[p], IsAdic p e ∧
    (∀ x, e x = 0 ↔ idem (wild p K) • x = 0) ∧ ∀ g : GA K n, ActsOnOrientationBy e (DistribSMul.toAddMonoidHom _ g) (eps p (X.cellPlaces S b) ℤ_[p] g.det⁻¹) := by
  have d : ∑ᶠ v ∈ X.cellPlaces S b, locDeg p v = deg K := by
    cases b
    · exact X.sum_locDeg.2
    refine .trans (finsum_mem_inter_support_eq' _ _ _ fun v hv => or_iff_left fun m => hv ?_) X.sum_locDeg.1
    simp [locDeg, valuation_tame fun k => m (lev.wild k)]
  generalize X.cellPlaces S b = T at d
  obtain ⟨e, h, k, o⟩ := exists_adic (p := p) (g := deg K * n) (fun _ : Fin n => T) (supportedOnPlaces _ T) (fun x => mem_supportedOnPlaces.trans funext_iff) (by simp [d, mul_comm])
  refine ⟨e, h, k, fun g => ?_⟩
  convert o (part T g) (DistribSMul.toAddMonoidHom _ g) (fun x => ⟨(g.val - 1) *ᵥ x, by simp [val_part', add_mulVec, smul_mulVec]⟩) (fun x => ?_) using 2
  · simp only [det_part, map_inv, eps, MonoidHom.comp_apply, part_univ]
  · rw [val_part', add_mulVec, smul_mulVec, ← mulVec_smul, mem_supportedOnPlaces.1 x.2, sub_mulVec, add_sub_cancel]; rfl

theorem cellWt_emb (m : LeviBlockGroup n K) : X.cellWt R S b (m.map X.emb X.emb) = eps p (X.cellPlaces S b) R (rat (ad b m)).det⁻¹ := by
  have d (g : GeneralLinearOver K n) : (rat g).det = princ g.det := GeneralLinearGroup.map_det _ _
  rw [Side.cellWt, Prod.map_fst, Prod.map_snd, X.cls_emb, X.cls_emb, ← map_pow, ← map_div, d, det_ad]
  congr 1
  cases b
  · rw [map_inv]; exact eq_inv_of_mul_eq_one_left (eps_princ _ _)
  · simp only [if_true, map_inv, inv_inv]; rfl

theorem cocycle_map {tr} {g : ℕ} (h : (X.cellSite n ℤ_[p] S b).IsCocycle g tr) (f : ℤ_[p] →ₗ[ℤ_[p]] R) :
    (X.cellSite n R S b).IsCocycle g fun s U => f (tr s U) where
  nil := by ext; simp [h.nil]
  dist s a U U' t t' d := by simp only [h.dist s a U U' t t' d, map_add]
  supp s U a t d := by rw [h.supp s U a t d, map_zero]
  sym := by
    rintro _ ⟨γ, rfl⟩ s U a t
    rw [← h.sym _ ⟨γ, rfl⟩ s U a t]
    exact ((f.map_smul _ _).trans (Algebra.smul_def _ _)).symm
  deg s l := by ext; simp [h.deg s l]
  closed s U a t := (ArtinSoluble.Z.K.map_cob f.toAddMonoidHom _ _).symm.trans (by rw [h.closed s U a t, map_zero])

private theorem cont_ad {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] : Continuous (ad b : LeviBlockGroup n B → _) := by
  have c : Continuous fun m : LeviBlockGroup n B => (ad b m).val := .if_const _
    (((Units.continuous_coe_inv.comp continuous_snd).matrix_elem 0 0).smul (Units.continuous_val.comp continuous_fst))
    (((Units.continuous_val.comp continuous_snd).matrix_elem 0 0).smul (Units.continuous_coe_inv.comp continuous_fst).matrix_transpose)
  exact Units.continuous_iff.2 ⟨c, by simpa only [map_inv] using c.comp' continuous_inv⟩

theorem isParTrace {tr : List (supportedOnPlaces (Fin n) (X.cellPlaces S b) × GA K n) → _}
    (h : IsAffTrace (deg K * n) ((Units.coeHom _).comp ((eps p (X.cellPlaces S b) ℤ_[p]).comp GeneralLinearGroup.det⁻¹)) tr)
    (wi : ∀ s : List _, tr (s.map (Prod.map (DistribSMul.toAddMonoidHom _ (idem (wild p K))) (part (wild p K)))) = tr s) (u : ℤ_[p]) :
    X.IsParTrace S b fun s U => u * tr (s.map fun a => (split b (X.nat a)).map (toSupportedOnPlaces _) (ad b)) U where
  dist s := (h.cocycle.dist _ trivial).const_mul u
  len s U l := by rw [h.cocycle.deg _ (by simpa using l), Pi.zero_apply, mul_zero]
  closed s U t := by
    have := congrArg (AddMonoidHom.mulLeft u) (h.cocycle.closed (s.map fun a => (split b (X.nat a)).map (toSupportedOnPlaces _) (ad b)) U trivial t)
    rwa [ArtinSoluble.Z.K.cob_map, ArtinSoluble.Z.K.map_cob, map_zero] at this
  cont U t := by
    simp only [List.map_ofFn, comp_def, X.nat_nat, split_eq]
    exact ((h.cont U t).comp' (continuous_pi fun i => (continuous_toPl_supportedOnPlaces.prodMap cont_ad).comp' (continuous_apply i))).const_mul u
  atWild s hs := by
    rw [← wi, List.map_map, List.map_map]
    refine congrArg (fun s U => u * tr s U) (List.map_congr_left fun a m => ?_)
    obtain ⟨w, m, rfl⟩ := hs a m
    simp only [Function.comp_apply, X.nat_part, X.nat_nat]
    simp only [map_mul, part_rad, part_levi_eq_levi_partPair, split_eq, Prod.map_apply, map_smul, DistribSMul.toAddMonoidHom_apply]
    refine congrArg _ (ga_ext fun v => ?_)
    have e (m : LeviBlockGroup n (Af K)) : evG v (ad b m) = ad b (evG v m.1, evG v m.2) := map_ad (ev v) m
    by_cases k : v ∈ wild p K <;> simp [e, partPair_apply, k, Prod.mk_one_one]
  sym s hs w m U t := by
    rw [← h.cocycle.sym _ ⟨(toSupportedOnPlaces _ w, ad b m), rfl⟩ _ U trivial t, mul_left_comm, ← det_ad]
    refine congrArg₂ (fun s U => (eps p (X.cellPlaces S b) ℤ_[p] (ad b m).det⁻¹).val * (u * tr s U)) ?_ (Set.image_congr fun z _ => ?_)
    · rw [List.map_map, List.map_map]
      refine List.map_congr_left fun a m => ?_
      obtain ⟨w, m, rfl⟩ := hs a m
      simp only [Function.comp_apply, ← map_mul X.nat, X.nat_nat, par_mul, split_eq, Prod.map_apply, map_add, toSupportedOnPlaces_mulVec, map_mul (ad b)]
    · rw [← mul_one (rad b z.1), ← map_one levi, par_mul]
      simp only [split_eq, map_add, toSupportedOnPlaces_mulVec, toPl_val_eq_self]

variable (n X b) in
theorem exists_wild (lev : IsLev p S) : ∃ tr : List (supportedOnPlaces (Fin n) (X.cellPlaces S b) × GA K n) → _,
    IsAffTrace (deg K * n) ((Units.coeHom _).comp ((eps p (X.cellPlaces S b) ℤ_[p]).comp GeneralLinearGroup.det⁻¹)) tr ∧
    (∀ s U x, IsTest .univ U → idem (wild p K) • x = 0 → tr s ((x + ·) '' U) = tr s U) ∧
    ∀ u, X.IsParTrace S b fun s U => u * tr (s.map fun a => (split b (X.nat a)).map (toSupportedOnPlaces _) (ad b)) U := by
  obtain ⟨e, adic, ker, ori⟩ := exists_adic_cell n X b lev
  obtain ⟨tr, h, tame, wi⟩ := Adic.exists_wildTrace adic (H := GA K n) (w := DistribSMul.toAddMonoidHom _ (idem (wild p K)))
    (continuous_const_smul (idem (wild p K))) ker (fun x => by simp [smul_smul, idem_sq])
    ((Units.coeHom _).comp ((eps p (X.cellPlaces S b) ℤ_[p]).comp GeneralLinearGroup.det⁻¹)) ori (part (wild p K)) (continuous_part _) (by simp [part_part])
    (fun g x => Subtype.ext (show (part (wild p K) g).val *ᵥ idem (wild p K) • x.1 = g.val *ᵥ idem (wild p K) • x.1 by
      simp only [mulVec_smul, ← smul_mulVec]; rw [(part_eq_iff (T := wild p K) (x := part (wild p K) g) (y := g)).1 (by rw [part_part, Set.inter_self])]))
    fun g x => Subtype.ext (mulVec_smul g.val (idem (wild p K)) x.1).symm
  exact ⟨tr, h, fun s U x t z => tame s U x t ((ker x).2 z), isParTrace h wi⟩

theorem split_cellFr (g : GeneralLinearOver K (n + 1)) : (split b (X.nat (X.cellFr b g))).map (toSupportedOnPlaces (X.cellPlaces S b)) (ad b) =
    (split b (toPar (endSub n K b) g * (toPar (endSub n K b) 1)⁻¹)).map (fun w => toSupportedOnPlaces _ (algebraMap K _ ∘ w)) (rat ∘ ad b) := by
  obtain ⟨w, m, e⟩ := (mem_par_end b).1 (mul_mem (toPar_mem (endSub n K b) g) (inv_mem (toPar_mem _ 1)))
  have := split_rat (b := b) w m 0
  rw [rad_zero, mul_one, mulVec_zero, add_zero] at this
  rw [Side.cellFr, e, Side.emb, MonoidHom.comp_apply, X.nat_nat, this, split_eq]
  simp only [Prod.map_apply, Function.comp_apply, rat, map_ad]

theorem exists_cellTrace (lev : IsLev p S) : ∃ tr, X.IsCellTrace (n := n) (R := ℤ_[p]) S b tr := by
  obtain ⟨tr, ⟨co, cont, t, U, hU, st, one⟩, tame, sm⟩ := exists_wild n X b lev
  let τ : (Fin n → K) →+ supportedOnPlaces (Fin n) (X.cellPlaces S b) := (toSupportedOnPlaces _).toAddMonoidHom.comp ArtinSoluble.Z.K.Ad.diag
  obtain ⟨fr, fre, fr₁, frm⟩ : ∃ fr : GeneralLinearOver K (n + 1) → supportedOnPlaces (Fin n) (X.cellPlaces S b) × GA K n,
      (∀ g, (split b (X.nat (X.cellFr b g))).map (toSupportedOnPlaces _) (ad b) = fr g) ∧ fr 1 = (0, 1) ∧
      ∀ w m g, fr (rad b w * levi m * g) = (τ w + rat (ad b m) • (fr g).1, rat (ad b m) * (fr g).2) := by
    refine ⟨fun g => (split b (toPar (endSub n K b) g * (toPar (endSub n K b) 1)⁻¹)).map τ (rat ∘ ad b), split_cellFr, ?_, fun w m g => ?_⟩
    · simp only [mul_inv_cancel]
      rw [← rad_zero b, split_rad]; simp
    · obtain ⟨w', m', e⟩ := (mem_par_end b).1 (mul_mem (toPar_mem (endSub n K b) g) (inv_mem (toPar_mem _ 1)))
      simp only [toPar_mul ((mem_par_end b).2 ⟨w, m, rfl⟩), mul_assoc (rad b w * levi m), e, par_mul, split_eq]
      simp only [Prod.map, Function.comp_apply, map_mul, map_add]
      congr 2
      exact .trans (congrArg (toSupportedOnPlaces _) (funext (RingHom.map_mulVec (algebraMap K (Af K)) _ _))) (toSupportedOnPlaces_mulVec (rat (ad b m)) _)
  have c : (X.cellSite n ℤ_[p] S b).IsCocycle (deg K * n) fun s => tr (s.map fr) := by
    refine ⟨⟨co.nil, fun s => co.dist _, fun s => co.supp _, ?_⟩, fun s l => co.deg _ (by simpa using l), fun s U a t => ?_⟩
    · rintro _ ⟨⟨γ, hγ⟩, rfl⟩ s U a t
      obtain ⟨w, m, rfl⟩ := (mem_par_end b).1 hγ
      rw [← co.sym _ ⟨(τ w, rat (ad b m)), rfl⟩ (s.map fr) U a t]
      simp only [split_eq, cellWt_emb, split_rat, map_add, toSupportedOnPlaces_mulVec, toPl_val_eq_self, List.map_map, comp_def, frm]; rfl
    · rw [← co.closed (s.map fr) U a t, ArtinSoluble.Z.K.cob_map]
  have o : IsOpen (AddAction.stabilizer (supportedOnPlaces (Fin n) (X.cellPlaces S b)) U : Set (supportedOnPlaces (Fin n) (X.cellPlaces S b))) := by
    obtain ⟨V, nh, le⟩ := compact_open_separated_add_left hU.compact hU.isOpen subset_rfl
    refine AddSubgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (Filter.inter_mem nh (neg_mem_nhds_zero _ nh)) fun x hx => ?_)
    exact Set.Subset.antisymm ((Set.vadd_set_subset_add hx.1).trans le) fun y hy => ⟨_, le (Set.add_mem_add (Set.mem_neg.1 hx.2) hy), add_neg_cancel_left x y⟩
  have k : Continuous fun t : Fin (deg K * n) → supportedOnPlaces (Fin n) (X.cellPlaces S b) => kuhn (tr · U) fun T => (∑ i ∈ T, t i, 1) :=
    continuous_finset_sum _ fun σ _ => ((cont U hU).comp (by fun_prop)).zsmul _
  obtain ⟨t', st', u⟩ := (DenseRange.piMap fun _ : Fin (deg K * n) => (denseRange_toPl_algebraMap : DenseRange τ)).exists_mem_open
    ((isOpen_set_pi Set.finite_univ fun _ _ => o).inter (Units.isOpen.preimage k)) ⟨t, fun i _ => st i, by simp [one]⟩
  obtain ⟨u, hu⟩ := IsUnit.exists_left_inv u
  refine ⟨fun s U => u * tr (s.map fr) U, cocycle_map c (LinearMap.mulLeft _ u), fun s U w t z => by rw [tame _ U w t z], ⟨t', U, hU,
    fun i => st' i trivial, .trans ?_ hu⟩, _, sm u, fun s U => by simp only [List.map_map, comp_def, fre]; rfl⟩
  have r (w) : fr (rad b w) = (τ w, 1) := by simpa [fr₁] using frm w 1 1
  simp only [kuhn, Finset.mul_sum, mul_smul_comm, List.map_ofFn, comp_def, r, map_sum]; rfl
end End

theorem Side.isCellTrace (lev : IsLev p S) : X.IsCellTrace S b (X.cellTr n R S b) := by
  obtain ⟨c, tame, ⟨t, U, hU, st, e⟩, T, hT, eT⟩ := Classical.epsilon_spec (End.exists_cellTrace (n := n) (X := X) (b := b) lev)
  refine ⟨End.cocycle_map c (Algebra.linearMap _ R), fun s U w t z => congrArg (algebraMap _ R) (tame s U w t z), ⟨t, U, hU, st, ?_⟩,
    T, hT, fun s U => congrArg (algebraMap _ R) (eT s U)⟩
  simpa only [kuhn, map_sum, map_zsmul, map_one, cellTr] using congrArg (algebraMap _ R) e

end ArtinAllFields.Cx
