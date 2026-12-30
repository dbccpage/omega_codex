import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.BigCell
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.AffineGroup
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology Filter
namespace ArtinAllFields.EF.Sh.Face
open Ch _root_.ArtinAllFields.Cx Lc
variable {p n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)} {b : Bool} {E E' : Set Bool} {π : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)}
open Kron (IsTest kuhn)
open EndMap (latOf)

scoped instance {T : Set (Pl K)} : DistribMulAction (GL (Fin n × Fin n') (Af K)) (supportedOnPlaces (Fin n × Fin n') T) where
  smul g w := ⟨g.val *ᵥ w.1, mem_supportedOnPlaces.2 (by rw [← mulVec_smul, mem_supportedOnPlaces.1 w.2])⟩
  one_smul w := Subtype.ext (one_mulVec w.1)
  mul_smul g h w := Subtype.ext (mulVec_mulVec w.1 g.val h.val).symm
  smul_zero g := Subtype.ext (mulVec_zero g.val)
  smul_add g x y := Subtype.ext (mulVec_add g.val x.1 y.1)

scoped instance {T : Set (Pl K)} : ContinuousSMul (GL (Fin n × Fin n') (Af K)) (supportedOnPlaces (Fin n × Fin n') T) :=
  ⟨((Units.continuous_val.comp continuous_fst).matrix_mulVec (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

theorem toPlaces_mulVec {T : Set (Pl K)} (g : GL (Fin n × Fin n') (Af K)) (w) : toSupportedOnPlaces T (g.val *ᵥ w) = g • toSupportedOnPlaces T w := Subtype.ext (mulVec_smul g.val (idem T) w).symm

variable (n n' X b) in
theorem exists_adic_cell (lev : IsLev p S) : ∃ e : supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b) →+ Fin (deg K * (n * n')) → ℚ_[p], IsAdic p e ∧
    (∀ x, e x = 0 ↔ idem (wild p K) • x = 0) ∧ ∀ g : GL (Fin n × Fin n') (Af K), ActsOnOrientationBy e (DistribSMul.toAddMonoidHom _ g) (eps p (X.cellPlaces S b) ℤ_[p] g.det⁻¹) := by
  have d : ∑ᶠ v ∈ X.cellPlaces S b, locDeg p v = deg K := by
    cases b
    · exact X.sum_locDeg.2
    refine .trans (finsum_mem_inter_support_eq' _ _ _ fun v hv => or_iff_left fun m => hv ?_) X.sum_locDeg.1
    simp [locDeg, valuation_tame fun k => m (lev.wild k)]
  generalize X.cellPlaces S b = T at d
  obtain ⟨e, h, k, o⟩ := exists_adic (p := p) (g := deg K * (n * n')) (fun _ : Fin n × Fin n' => T) (supportedOnPlaces _ T) (fun x => mem_supportedOnPlaces.trans funext_iff) (by simp [d, mul_comm])
  refine ⟨e, h, k, fun g => ?_⟩
  convert o (part T g) (DistribSMul.toAddMonoidHom _ g) (fun x => ⟨(g.val - 1) *ᵥ x, by simp [val_part', add_mulVec, smul_mulVec]⟩) (fun x => ?_) using 2
  · have : GeneralLinearGroup.det (part T g) = part T g.det := Units.ext <| ArtinSoluble.Z.K.Ad.ev_ext fun v => by
      simp only [ev_part, GeneralLinearGroup.val_det_apply, RingHom.map_det]
      rw [val_part, map_add]
      by_cases h : v ∈ T <;> simp [map_idem_smul, h]
    simp only [this, map_inv, eps, MonoidHom.comp_apply, part_univ]
  · rw [val_part', add_mulVec, smul_mulVec, ← mulVec_smul, mem_supportedOnPlaces.1 x.2, sub_mulVec, add_sub_cancel]; rfl

theorem cellWt_emb (m : LeviGroup n n' K) : cellWt R X S b (m.map X.emb X.emb) = eps p (X.cellPlaces S b) R (rationalToAdelicGLProd (ad b m)).det⁻¹ := by
  have d (g : GL (Fin n × Fin n') K) : (rationalToAdelicGLProd g).det = princ g.det := GeneralLinearGroup.map_det _ _
  rw [cellWt_apply, Prod.map_fst, Prod.map_snd, X.cls_emb, X.cls_emb, ← map_pow princ, ← map_pow princ, ← map_div, d, det_ad]
  congr 1
  cases b
  · rw [map_inv]; exact eq_inv_of_mul_eq_one_left (eps_princ _ _)
  · simp only [if_true, map_inv, inv_inv]; rfl

theorem cocycle_map {tr} {g : ℕ} (h : (cellSite n n' ℤ_[p] X S b).IsCocycle g tr) (f : ℤ_[p] →ₗ[ℤ_[p]] R) :
    (cellSite n n' R X S b).IsCocycle g fun s U => f (tr s U) where
  nil := by ext; simp [h.nil]
  dist s a U U' t t' d := by simp only [h.dist s a U U' t t' d, map_add]
  supp s U a t d := by rw [h.supp s U a t d, map_zero]
  sym := by
    rintro _ ⟨γ, rfl⟩ s U a t
    rw [← h.sym _ ⟨γ, rfl⟩ s U a t]
    exact ((f.map_smul _ _).trans (Algebra.smul_def _ _)).symm
  deg s l := by ext; simp [h.deg s l]
  closed s U a t := (ArtinSoluble.Z.K.map_cob f.toAddMonoidHom _ _).symm.trans (by rw [h.closed s U a t, map_zero])

private theorem cont_ad {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] : Continuous (ad b : LeviGroup n n' B → _) := by
  have c : Continuous fun m : LeviGroup n n' B => (ad b m).val := .if_const _
    (continuous_matrix fun i j => (Units.continuous_val.fst'.matrix_elem i.1 j.1).mul (Units.continuous_coe_inv.snd'.matrix_elem j.2 i.2))
    (continuous_matrix fun i j => (Units.continuous_coe_inv.fst'.matrix_elem j.1 i.1).mul (Units.continuous_val.snd'.matrix_elem i.2 j.2))
  exact Units.continuous_iff.2 ⟨c, by simpa only [map_inv] using c.comp' continuous_inv⟩

theorem part_ad (T : Set (Pl K)) (m : LeviGroup n n' (Af K)) : part T (ad b m) = ad b (pm T m) := by
  have e {J : Type} [Fintype J] [DecidableEq J] (v) (g : GL J (Af K)) : GeneralLinearGroup.map (ev v) (part T g) = if v ∈ T then g.map (ev v) else 1 :=
    Units.ext <| show (ev v).mapMatrix (part T g).val = _ by rw [val_part, map_add]; by_cases h : v ∈ T <;> simp [map_idem_smul, h]
  have k (v) : GeneralLinearGroup.map (ev v) (part T (ad b m)) = (ad b (pm T m)).map (ev v) := by
    simp only [e, map_ad, leviPart_apply, Prod.map_apply]; split_ifs
    exacts [rfl, (ad b).map_one.symm]
  exact Units.ext (Matrix.ext fun i j => ArtinSoluble.Z.K.Ad.ev_ext fun v => congr($(k v).val i j))

theorem isParTrace {tr : List (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b) × GL (Fin n × Fin n') (Af K)) → _}
    (h : IsAffTrace (deg K * (n * n')) ((Units.coeHom _).comp ((eps p (X.cellPlaces S b) ℤ_[p]).comp GeneralLinearGroup.det⁻¹)) tr)
    (wi : ∀ s : List _, tr (s.map (Prod.map (DistribSMul.toAddMonoidHom _ (idem (wild p K))) (part (wild p K)))) = tr s) (u : ℤ_[p]) :
    IsParTrace X S b fun s U => u * tr (s.map fun a => (split b (X.nat a)).map (toSupportedOnPlaces _) (ad b)) U where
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
    simp only [map_mul, part_rad, part_levi_eq_levi_leviPart, split_eq, Prod.map_apply, map_smul, DistribSMul.toAddMonoidHom_apply]
    rw [part_ad]
  sym s hs w m U t := by
    rw [← h.cocycle.sym _ ⟨(toSupportedOnPlaces _ w, ad b m), rfl⟩ _ U trivial t, mul_left_comm, ← det_ad]
    refine congrArg₂ (fun s U => (eps p (X.cellPlaces S b) ℤ_[p] (ad b m).det⁻¹).val * (u * tr s U)) ?_ (Set.image_congr fun z _ => ?_)
    · rw [List.map_map, List.map_map]
      refine List.map_congr_left fun a m => ?_
      obtain ⟨w, m, rfl⟩ := hs a m
      simp only [Function.comp_apply, ← map_mul X.nat, X.nat_nat, par_mul, split_eq, Prod.map_apply, map_add, toPlaces_mulVec, map_mul (ad b)]
    · rw [← mul_one (rad b z.1), ← map_one levi, par_mul]
      simp only [split_eq, map_add, toPlaces_mulVec, toPl_val_eq_self]

variable (n n' X b) in
theorem exists_wild (lev : IsLev p S) : ∃ tr : List (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b) × GL (Fin n × Fin n') (Af K)) → _,
    IsAffTrace (deg K * (n * n')) ((Units.coeHom _).comp ((eps p (X.cellPlaces S b) ℤ_[p]).comp GeneralLinearGroup.det⁻¹)) tr ∧
    (∀ s U x, IsTest .univ U → idem (wild p K) • x = 0 → tr s ((x + ·) '' U) = tr s U) ∧
    ∀ u, IsParTrace X S b fun s U => u * tr (s.map fun a => (split b (X.nat a)).map (toSupportedOnPlaces _) (ad b)) U := by
  obtain ⟨e, adic, ker, ori⟩ := exists_adic_cell n n' X b lev
  obtain ⟨tr, h, tame, wi⟩ := Adic.exists_wildTrace adic (H := GL (Fin n × Fin n') (Af K)) (w := DistribSMul.toAddMonoidHom _ (idem (wild p K)))
    (continuous_const_smul (idem (wild p K))) ker (fun x => by simp [smul_smul, idem_sq])
    ((Units.coeHom _).comp ((eps p (X.cellPlaces S b) ℤ_[p]).comp GeneralLinearGroup.det⁻¹)) ori (part (wild p K)) (continuous_part _) (by simp [part_part])
    (fun g x => Subtype.ext (show (part (wild p K) g).val *ᵥ idem (wild p K) • x.1 = g.val *ᵥ idem (wild p K) • x.1 by
      simp only [mulVec_smul, ← smul_mulVec]; rw [(part_eq_iff (T := wild p K) (x := part (wild p K) g) (y := g)).1 (by rw [part_part, Set.inter_self])]))
    fun g x => Subtype.ext (mulVec_smul g.val (idem (wild p K)) x.1).symm
  exact ⟨tr, h, fun s U x t z => tame s U x t ((ker x).2 z), isParTrace h wi⟩

theorem split_cellFr (g : GeneralLinearOver K (n + n')) : (split b (X.nat (cellFr X b g))).map (toSupportedOnPlaces (X.cellPlaces S b)) (ad b) =
    (split b (toPar (endSub n n' K b) g * (toPar (endSub n n' K b) 1)⁻¹)).map (fun w => toSupportedOnPlaces _ (algebraMap K _ ∘ w)) (rationalToAdelicGLProd ∘ ad b) := by
  obtain ⟨w, m, e⟩ := (mem_par_end b).1 (mul_mem (toPar_mem (endSub n n' K b) g) (inv_mem (toPar_mem _ 1)))
  have := split_rat (b := b) w m 0
  rw [rad_zero, mul_one, mulVec_zero, add_zero] at this
  rw [cellFr, e, Side.emb, MonoidHom.comp_apply, X.nat_nat, this, split_eq]
  simp only [Prod.map_apply, Function.comp_apply, rat, rationalToAdelicGLProd, map_ad]

theorem exists_cellTrace (lev : IsLev p S) : ∃ tr, IsCellTrace (n := n) (n' := n') (R := ℤ_[p]) X S b tr := by
  obtain ⟨tr, ⟨co, cont, t, U, hU, st, one⟩, tame, sm⟩ := exists_wild n n' X b lev
  let τ : (Fin n × Fin n' → K) →+ supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b) := (toSupportedOnPlaces _).toAddMonoidHom.comp ArtinSoluble.Z.K.Ad.diag
  obtain ⟨fr, fre, fr₁, frm⟩ : ∃ fr : GeneralLinearOver K (n + n') → supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b) × GL (Fin n × Fin n') (Af K),
      (∀ g, (split b (X.nat (cellFr X b g))).map (toSupportedOnPlaces _) (ad b) = fr g) ∧ fr 1 = (0, 1) ∧
      ∀ w m g, fr (rad b w * levi m * g) = (τ w + rationalToAdelicGLProd (ad b m) • (fr g).1, rationalToAdelicGLProd (ad b m) * (fr g).2) := by
    refine ⟨fun g => (split b (toPar (endSub n n' K b) g * (toPar (endSub n n' K b) 1)⁻¹)).map τ (rationalToAdelicGLProd ∘ ad b), split_cellFr, ?_, fun w m g => ?_⟩
    · simp only [mul_inv_cancel]
      rw [← rad_zero b, split_rad]; simp
    · obtain ⟨w', m', e⟩ := (mem_par_end b).1 (mul_mem (toPar_mem (endSub n n' K b) g) (inv_mem (toPar_mem _ 1)))
      simp only [toPar_mul ((mem_par_end b).2 ⟨w, m, rfl⟩), mul_assoc (rad b w * levi m), e, par_mul, split_eq]
      simp only [Prod.map, Function.comp_apply, map_mul, map_add]
      congr 2
      exact .trans (congrArg (toSupportedOnPlaces _) (funext (RingHom.map_mulVec (algebraMap K (Af K)) _ _))) (toPlaces_mulVec (rationalToAdelicGLProd (ad b m)) _)
  have c : (cellSite n n' ℤ_[p] X S b).IsCocycle (deg K * (n * n')) fun s => tr (s.map fr) := by
    refine ⟨⟨co.nil, fun s => co.dist _, fun s => co.supp _, ?_⟩, fun s l => co.deg _ (by simpa using l), fun s U a t => ?_⟩
    · rintro _ ⟨⟨γ, hγ⟩, rfl⟩ s U a t
      obtain ⟨w, m, rfl⟩ := (mem_par_end b).1 hγ
      rw [← co.sym _ ⟨(τ w, rationalToAdelicGLProd (ad b m)), rfl⟩ (s.map fr) U a t]
      simp only [split_eq, cellWt_emb, split_rat, map_add, toPlaces_mulVec, toPl_val_eq_self, List.map_map, comp_def, frm]; rfl
    · rw [← co.closed (s.map fr) U a t, ArtinSoluble.Z.K.cob_map]
  have o : IsOpen (AddAction.stabilizer (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)) U : Set (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b))) := by
    obtain ⟨V, nh, le⟩ := compact_open_separated_add_left hU.compact hU.isOpen subset_rfl
    refine AddSubgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (Filter.inter_mem nh (neg_mem_nhds_zero _ nh)) fun x hx => ?_)
    exact Set.Subset.antisymm ((Set.vadd_set_subset_add hx.1).trans le) fun y hy => ⟨_, le (Set.add_mem_add (Set.mem_neg.1 hx.2) hy), add_neg_cancel_left x y⟩
  have k : Continuous fun t : Fin (deg K * (n * n')) → supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b) => kuhn (tr · U) fun T => (∑ i ∈ T, t i, 1) :=
    continuous_finset_sum _ fun σ _ => ((cont U hU).comp (by fun_prop)).zsmul _
  obtain ⟨t', st', u⟩ := (DenseRange.piMap fun _ : Fin (deg K * (n * n')) => (denseRange_toPl_algebraMap : DenseRange τ)).exists_mem_open
    ((isOpen_set_pi Set.finite_univ fun _ _ => o).inter (Units.isOpen.preimage k)) ⟨t, fun i _ => st i, by simp [one]⟩
  obtain ⟨u, hu⟩ := IsUnit.exists_left_inv u
  refine ⟨fun s U => u * tr (s.map fr) U, cocycle_map c (LinearMap.mulLeft _ u), fun s U w t z => by rw [tame _ U w t z], ⟨t', U, hU,
    fun i => st' i trivial, .trans ?_ hu⟩, _, sm u, fun s U => by simp only [List.map_map, comp_def, fre]; rfl⟩
  have r (w) : fr (rad b w) = (τ w, 1) := by simpa [fr₁] using frm w 1 1
  simp only [kuhn, Finset.mul_sum, mul_smul_comm, List.map_ofFn, comp_def, r, map_sum]; rfl

theorem isCellTrace (lev : IsLev p S) : IsCellTrace X S b (cellTr n n' R X S b) := by
  obtain ⟨c, tame, ⟨t, U, hU, st, e⟩, T, hT, eT⟩ := Classical.epsilon_spec (exists_cellTrace (n := n) (n' := n') (X := X) (b := b) lev)
  refine ⟨cocycle_map c (Algebra.linearMap _ R), fun s U w t z => congrArg (algebraMap _ R) (tame s U w t z), ⟨t, U, hU, st, ?_⟩,
    T, hT, fun s U => congrArg (algebraMap _ R) (eT s U)⟩
  simpa only [kuhn, map_sum, map_zsmul, map_one, cellTr] using congrArg (algebraMap _ R) e

section
variable (X : Side p K) (S T : Set (Pl K)) (b : Bool)

variable (n n' K) in
def lq : par (endSub n n' K b) →* LeviGroup n n' K := .mk' (fun γ => (split b γ.1).2) fun γ δ => split_mul_snd γ.2 δ.2

theorem lq_apply (γ) : lq n n' K b γ = (split b γ.1).2 := rfl

theorem lq_surjective : Surjective (lq n n' K b) := fun m => ⟨⟨_, levi_mem_par b m⟩, by simp [lq_apply]⟩

def em : LeviGroup n n' K →* LeviGroup n n' (Af K) := X.emb.prodMap X.emb

def rationalToPlaces : (Fin n × Fin n' → K) →+ supportedOnPlaces (Fin n × Fin n') T := (toSupportedOnPlaces _).toAddMonoidHom.comp ArtinSoluble.Z.K.Ad.diag

def aff (γ : par (endSub n n' K b)) (w : supportedOnPlaces (Fin n × Fin n') T) : supportedOnPlaces (Fin n × Fin n') T := toSupportedOnPlaces _ (split b (rat γ.1 * rad b w.1)).1

theorem aff_eq (γ : par (endSub n n' K b)) (w) : aff T b γ w = rationalToPlaces T (split b γ.1).1 + rationalToAdelicGLProd (ad b (lq n n' K b γ)) • w := by
  conv_lhs => rw [aff, ← split_spec γ.2, split_rat, map_add, toPlaces_mulVec, toPl_val_eq_self]
  rfl

theorem aff_one (w : supportedOnPlaces (Fin n × Fin n') T) : aff T b 1 w = w := by simp [aff]

theorem aff_mul (γ δ : par (endSub n n' K b)) (w) : aff T b (γ * δ) w = aff T b γ (aff T b δ w) := by
  simp only [aff_eq, map_mul, mul_smul, smul_add, ← add_assoc]
  conv_lhs => rw [Subgroup.coe_mul, ← split_spec γ.2, ← split_spec δ.2, par_mul, split_eq, map_add]
  rw [add_left_inj, add_right_inj]
  exact .trans (congrArg (toSupportedOnPlaces _) (funext (RingHom.map_mulVec (algebraMap K (Af K)) _ _))) (toPlaces_mulVec (rationalToAdelicGLProd (ad b (lq n n' K b γ))) _)

theorem continuous_aff (γ : par (endSub n n' K b)) : Continuous (aff T b γ) := by
  rw [funext (aff_eq T b γ)]; exact continuous_const.add (continuous_const_smul _)

theorem emb_cell (γ : par (endSub n n' K b)) (w m) :
    X.emb γ.1 * cell X b w m = cell X b (split b (rat γ.1 * rad b w)).1 (em X (lq n n' K b γ) * m) := by
  rw [← split_spec γ.2, emb_mul_cell, split_rat]; rfl

def radKer : Multiplicative (Fin n × Fin n' → K) ≃* (lq n n' K b).ker where
  toFun w := ⟨⟨rad b w.toAdd, rad_mem_par b _⟩, by simp [lq_apply]⟩
  invFun γ := .ofAdd (split b γ.1.1).1
  left_inv w := by simp
  right_inv γ := Subtype.ext <| Subtype.ext <| by
    have := split_spec γ.1.2
    rwa [← lq_apply, γ.2, map_one, mul_one] at this
  map_mul' _ _ := Subtype.ext (Subtype.ext (rad_add b _ _))

instance : IsMulCommutative (lq n n' K b).ker := ⟨⟨(radKer b).surjective.forall₂.2 fun x y => by rw [← map_mul, ← map_mul, mul_comm]⟩⟩

theorem isDense : IsDense p fun γ : (lq n n' K b).ker => rationalToPlaces T ((radKer b).symm γ).toAdd := by
  refine ⟨?_, fun _ _ => by rw [map_mul, toAdd_mul, map_add], Dense.mono ?_ denseRange_toPl_algebraMap⟩
  · have : Bijective fun w : Fin n × Fin n' → K => p • w := by
      simpa only [Nat.cast_smul_eq_nsmul] using (NeZero.ne (p : K)).isUnit.smul_bijective (β := Fin n × Fin n' → K)
    have : Bijective fun w : Multiplicative (Fin n × Fin n' → K) => w ^ p := this
    simpa only [comp_def, map_pow, MulEquiv.apply_symm_apply] using ((radKer b).bijective.comp this).comp (radKer b).symm.bijective
  · rintro _ ⟨w, rfl⟩
    exact ⟨radKer b (.ofAdd w), by simp only [MulEquiv.symm_apply_apply]; rfl⟩

def lat (m : LeviGroup n n' (Af K)) : AddSubgroup (Fin n × Fin n' → Af K) := Subgroup.toAddSubgroup' <|
  ((cong p K _).map (part Sᶜ)).comap (((MulAut.conj (levi m)).symm.toMonoidHom.comp X.nat).comp (.mk' (fun w => rad b w.toAdd) fun _ _ => rad_add b _ _))

variable {X S b} {m m' : LeviGroup n n' (Af K)} {w w' : Fin n × Fin n' → Af K}

theorem mem_lat : w ∈ lat X S b m ↔ ∃ u ∈ cong p K _, part Sᶜ u = (levi m)⁻¹ * X.nat (rad b w) * levi m := Iff.rfl

theorem mem_lat_cell (w') : w ∈ lat X S b m ↔ ∃ u ∈ cong p K _, cell X b (w' + w) m = cell X b w' m * part Sᶜ u := by
  simp only [mem_lat, cell, rad_add, map_mul, mul_assoc, mul_right_inj, eq_inv_mul_iff_mul_eq, eq_comm (a := levi m * _)]

theorem lat_tame (h : w ∈ lat X S b m) {T} (le : T ⊆ S) : idem T • w = 0 := by
  obtain ⟨u, -, e⟩ := mem_lat.1 h
  have := congrArg (part T) e
  rw [part_part, ← Set.diff_eq, Set.diff_eq_empty.2 le, part_empty, map_mul, map_mul, map_inv, mul_assoc, eq_inv_mul_iff_mul_eq, mul_one,
    right_eq_mul, ← X.nat_part, part_rad] at this
  refine rad_injective b ?_
  rw [← X.nat_nat (rad b _), this, map_one, rad_zero]

theorem lat_bdd : ∃ C, IsCompact C ∧ (lat X S b m : Set (Fin n × Fin n' → Af K)) ⊆ C := by
  obtain ⟨C, _, hC, -, h⟩ := par_proper b ((isCompact_cong (p := p) (K := K) (N := n + n')).image
    ((continuous_nat X).comp' (((continuous_part Sᶜ).const_mul (levi m)).mul_const (levi m)⁻¹)))
  refine ⟨C, hC, fun w hw => (h w 1 ?_).1⟩
  obtain ⟨u, hu, e⟩ := mem_lat.1 hw
  exact ⟨u, hu, by simp only [e, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, map_one, mul_one, X.nat_nat]⟩

theorem lat_mul (γ : LeviGroup n n' K) (h : w ∈ lat X S b m) : (rationalToAdelicGLProd (ad b γ)).val *ᵥ w ∈ lat X S b (em X γ * m) := by
  obtain ⟨u, hu, e⟩ := (mem_lat_cell 0).1 h
  have := congrArg (X.emb (rad b 0 * levi γ) * ·) e
  simp only [← mul_assoc, emb_mul_cell, mulVec_add, ← add_assoc] at this
  exact (mem_lat_cell _).2 ⟨u, hu, this⟩

theorem lat_le (h : latOf p S m.1 = latOf p S m'.1) (h' : latOf p S m.2 = latOf p S m'.2) : lat X S b m ≤ lat X S b m' := fun w hw => by
  obtain ⟨u, hu, e⟩ := mem_lat.1 hw
  obtain ⟨x, rfl⟩ := mul_left_surjective m m'
  simp only [latOf, QuotientGroup.eq, Prod.fst_mul, Prod.snd_mul, map_mul, inv_mul_cancel_left] at h h'
  have k : part Sᶜ (levi x) ∈ cong p K _ := by rw [part_levi]; exact levi_mem_cong ⟨h, h'⟩
  refine mem_lat.2 ⟨_, mul_mem (mul_mem (inv_mem k) hu) k, .trans (b := (levi x)⁻¹ * part Sᶜ u * levi x) ?_ ?_⟩
  · exact ga_ext fun v => by by_cases hv : v ∈ S <;> simp [hv]
  · simp only [e, map_mul, _root_.mul_inv_rev, mul_assoc]
end

theorem lcoef_split : lcoef p S σ ≤ .span R {f | f ∈ lcoef p S σ ∧ ∀ y y', f y ≠ 0 → f y' ≠ 0 → lat X S b y ≤ lat X S b y'} := by
  rintro f ⟨mem, inv, sm, C, hC, z⟩
  let U := (cong p K n).prod (cong p K n')
  have : DiscreteTopology (LeviGroup n n' (Af K) ⧸ U) := QuotientGroup.discreteTopology (isOpen_cong.prod isOpen_cong)
  let l (m : LeviGroup n n' (Af K)) : LeviGroup n n' (Af K) ⧸ U := pm Sᶜ m
  have fin := (hC.image (QuotientGroup.continuous_mk (N := U))).finite_of_discrete
  rw [show f = ∑ c ∈ fin.toFinset, fun m => if l m = c then f m else 0 from funext fun m => by
    rw [Finset.sum_apply, Finset.sum_ite_eq, left_eq_ite_iff]
    exact fun no => z m fun k => no (fin.mem_toFinset.2 ⟨_, k, rfl⟩)]
  refine sum_mem fun c _ => Submodule.subset_span ⟨⟨fun x => ?_, fun u hu a => ?_, ?_, C, hC, fun a k => by simp [z a k]⟩, fun y y' k k' => ?_⟩
  · have e (a) : l (x * pm S a) = l x := by simp [l, leviPart_apply, part_part]
    simp only [e]
    split_ifs
    exacts [mem x, σ.zero_mem]
  · have e : l (a * pm Sᶜ u) = l a := by
      simp only [l, map_mul]
      exact QuotientGroup.mk_mul_of_mem _ ⟨part_mem_cong Sᶜ (part_mem_cong Sᶜ hu.1), part_mem_cong Sᶜ (part_mem_cong Sᶜ hu.2)⟩
    simp only [e, inv u hu]
  · filter_upwards [sm, ((stabilizer_isOpen (LeviGroup n n' (Af K)) c).preimage (continuous_leviPart₄ Sᶜ)).mem_nhds (x := 1) (by simp)] with x k (hx : pm Sᶜ x • c = c) a
    have e : l (x * a) = c ↔ l a = c := by rw [← smul_left_cancel_iff (pm Sᶜ x) (x := l a), hx]; simp only [l, map_mul]; rfl
    simp only [e, k]
  · have e := QuotientGroup.eq.1 ((ite_ne_right_iff.1 k).1.trans (ite_ne_right_iff.1 k').1.symm)
    exact lat_le (QuotientGroup.eq.2 e.1) (QuotientGroup.eq.2 e.2)

end ArtinAllFields.EF.Sh.Face
