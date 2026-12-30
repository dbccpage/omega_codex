import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.Chains
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Main
noncomputable section
open scoped Classical TensorProduct
open Matrix Function Topology
namespace ArtinAllFields.EF.Op.DualOperator
open Ch _root_.ArtinAllFields.Cx Lc
attribute [-simp] coe_units_inv
open Sh.Face
open Kron (IsTest kuhn)
variable {p n n' : ℕ} {K B : Type} [CommRing B] (h : n + n' = n' + n) {b : Bool}

def dv : LeviGroup n n' B →* LeviGroup n' n B := ((dl rfl).comp (.snd _ _)).prod ((dl rfl).comp (.fst _ _))
theorem leviDual_apply (m : LeviGroup n n' B) : dv m = (dl rfl m.2, dl rfl m.1) := rfl
@[simp] theorem leviDual_leviDual (m : LeviGroup n n' B) : dv (dv m) = m := by simp [leviDual_apply]
def dw : (Fin n × Fin n' → B) →ₗ[B] Fin n' × Fin n → B := -LinearMap.funLeft B B fun i => (i.2.rev, i.1.rev)
theorem radicalDual_apply (w : Fin n × Fin n' → B) (i) : dw w i = -w (i.2.rev, i.1.rev) := rfl
@[simp] theorem dw_dw_eq_self (w : Fin n × Fin n' → B) : dw (dw w) = w := by ext; simp [radicalDual_apply]

theorem rv_castAdd_eq_rev_natAdd (i : Fin n') : rv h (i.castAdd n) = i.rev.natAdd n := by ext; simp [val_reverseIndex]; omega
theorem rv_natAdd_eq_rev_castAdd (i : Fin n) : rv h (i.natAdd n') = i.rev.castAdd n' := by ext; simp [val_reverseIndex]; omega
theorem bl_dl_eq_bl_inv (g : GL (Fin (n + n')) B) (i j) : bl (dl h g) i j = bl g⁻¹ (j.map Fin.rev Fin.rev).swap (i.map Fin.rev Fin.rev).swap := by
  cases i <;> cases j <;> simp [toBlockMatrix_apply, val_groupDual, rv_castAdd_eq_rev_natAdd, rv_natAdd_eq_rev_castAdd]
theorem dl_levi_eq_levi_dv (m : LeviGroup n n' B) : dl h (Op.levi m) = Op.levi (dv m) := toBlockMatrix_injective <| by
  ext i j; rw [bl_dl_eq_bl_inv, ← map_inv, toBlockMatrix_levi, toBlockMatrix_levi]; cases i <;> cases j <;> rfl
theorem dl_rad_eq_rad_dw (w : Fin n × Fin n' → B) : dl h (Sh.Face.rad b w) = Sh.Face.rad b (dw w) := toBlockMatrix_injective <| by
  ext i j; rw [bl_dl_eq_bl_inv, ← Sh.Face.rad_neg, toBlockMatrix_unipotentRadical, toBlockMatrix_unipotentRadical]; cases b <;> cases i <;> cases j <;> simp [radicalDual_apply, Matrix.one_apply, eq_comm]

variable [Field K] [NumberField K]

theorem perp_dsum_eq_dsum_swap (G : CoordSubspace K n × CoordSubspace K n') : perp h (coordDirectSum G) = coordDirectSum (perp rfl G.2, perp rfl G.1) := by
  have e (x) (y : _ → K) : x ⬝ᵥ y ∘ rv h = (sp x).1 ⬝ᵥ (sp y).2 ∘ rv rfl + (sp x).2 ⬝ᵥ (sp y).1 ∘ rv rfl := by
    simp only [dotProduct, Fin.sum_univ_add, Function.comp_apply, rv_castAdd_eq_rev_natAdd, rv_natAdd_eq_rev_castAdd]; rfl
  ext x
  rw [mem_perp, sp.symm.surjective.forall]
  simp only [mem_coordDirectSum, mem_perp, e, LinearEquiv.apply_symm_apply]
  exact ⟨fun k => ⟨fun y m => by simpa using k (0, y) ⟨zero_mem _, m⟩, fun y m => by simpa using k (y, 0) ⟨m, zero_mem _⟩⟩, fun k y m => by rw [k.1 _ m.2, k.2 _ m.1, add_zero]⟩

theorem perp_end : perp h (Sh.Face.endSub n n' K b) = Sh.Face.endSub n' n K b := by
  rw [← dsum_mid_eq_endSub, ← dsum_mid_eq_endSub, perp_dsum_eq_dsum_swap]; congr 1; cases b <;> simp [mid]

def vv (v : SubspaceFlagVertex K n × SubspaceFlagVertex K n') : SubspaceFlagVertex K n' × SubspaceFlagVertex K n := (vx rfl v.2, vx rfl v.1)

theorem fl_vv_leviVx_vx_eq (v : SubspaceFlagVertex K (n + n')) : (vv (Sh.Face.leviVertex b (vx h v))).1.fl = (Sh.Face.leviVertex b v).1.fl ∧ (vv (Sh.Face.leviVertex b (vx h v))).2.fl = (Sh.Face.leviVertex b v).2.fl := by
  have e : (faceVertexRetraction b (vx h v)).fl = perp h '' (faceVertexRetraction b v).fl := by
    simp only [faceVertexRetraction, vx_fl, ← perp_end h, (perp_inj h).mem_set_image]; split_ifs <;> simp
  simp only [vv, vx_fl, Sh.Face.leviVertex, Vx.map_fl, e, Set.image_image]
  constructor <;> refine Set.image_congr fun F m => ?_ <;> obtain ⟨G, rfl, -⟩ := exists_dsum_eq_of_comparable_endSub ((faceVertexRetraction b v).chain.total m (mem_faceVertexRetraction v)) <;> simp [perp_dsum_eq_dsum_swap]

theorem inner_of_inner_map_dualVertexPair {r : List (SubspaceFlagVertex K n × SubspaceFlagVertex K n')} (k : Inner₂ (r.map vv)) : Inner₂ r := by
  have i {N} {s : List (SubspaceFlagVertex K N)} (k : Sh.Face.Inner (s.map (vx rfl))) : Sh.Face.Inner s := fun F m => by simpa [or_comm] using k _ ((shares_map_dualVertex_iff rfl).2 m)
  exact ⟨i (by simpa [comp_def, vv] using k.2), i (by simpa [comp_def, vv] using k.1)⟩

variable [Fact p.Prime] {R W W₁ W₂ : Type} [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂]
  {X : Side p K} {S : Set (Pl K)} {π : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)}

theorem supp_types (lev : IsLev p S) (E) : Supp h X (X.allow S (types n n' E)) (X.allow S (types n' n E)) := by
  have e (n n' b) : Sh.Face.endType n' n b = co (n + n') (Sh.Face.endType n n' b) := by ext; cases b <;> simp [mem_co, Sh.Face.endType] <;> omega
  have k {n n'} (h : n + n' = n' + n) (F a) := allows_perp_groupDual (X := X) (F := F) (𝓘 := types n n' E) (𝓙 := types n' n E) h a lev
    (Set.forall_mem_range.2 fun b => ⟨b, e ..⟩) (Set.forall_mem_image.2 fun b m => ⟨b, m, e ..⟩)
  exact fun F a => ⟨fun m => by simpa using k h.symm _ _ m, k h F a⟩

theorem sys_ends (lev : IsLev p S) (E) : sys h (ends X S π E) = ends X S (fn h π) E := sys_rel (supp_types h lev _) (supp_types h lev _)
theorem sys_low (π : Submodule R (GA K n → W)) : sys rfl (low X S π) = low X S (fn rfl π) := sys_sys (supp_empty _ _)

def dualLeviFunctions (σ : Submodule R (LeviGroup n n' (Af K) → W)) : Submodule R (LeviGroup n' n (Af K) → W) := σ.comap (.funLeft R W dv)
@[simp] theorem mem_lfn_iff_comp_leviDual {f} : f ∈ dualLeviFunctions σ ↔ (fun a => f (dv a)) ∈ σ := .rfl
@[simp] theorem leviDualFns_leviDualFns : dualLeviFunctions (dualLeviFunctions σ) = σ := by ext; simp

theorem cellWt_leviDual (m : LeviGroup n n' (Af K)) : cellWt R X S b (dv m) = cellWt R X S b m :=
  congrArg (fun x => (eps p _ R x : R)) (show X.cls (dl rfl m.1) ^ n' / X.cls (dl rfl m.2) ^ n = X.cls m.2 ^ n / X.cls m.1 ^ n' by
    simp only [cls_groupDual, inv_pow, inv_div_inv])

theorem comp_dv_mem_lcoef {f} : f ∈ lcoef p S σ → (fun a => f (dv a)) ∈ lcoef p S (dualLeviFunctions σ) := by
  have pt {n n'} (S) (m : LeviGroup n n' (Af K)) : dv (pm S m) = pm S (dv m) := by simp [leviDual_apply, leviPart_apply, dl_part_comm]
  have ct {n n'} : Continuous (dv : LeviGroup n n' (Af K) → _) := ((continuous_groupDual rfl).prodMap (continuous_groupDual rfl)).comp continuous_swap
  exact fun ⟨a, b, c, C, k, e⟩ => ⟨fun x => by simpa [pt] using a (dv x), fun u m x => by simpa [pt] using b (dv u) ⟨dl_mem_cong rfl m.2, dl_mem_cong rfl m.1⟩ (dv x),
    ((ct.tendsto' 1 1 (map_one _)).eventually c).mono fun _ k _ => by simp [k], _, k.image ct, fun a n => e _ fun m => n ⟨_, m, by simp [pt]⟩⟩

theorem lcoef_dv' {f} (m : f ∈ lcoef p S (dualLeviFunctions σ)) : (fun a => f (dv a)) ∈ lcoef p S σ := by simpa using comp_dv_mem_lcoef m

theorem fn_ind_le : fn h (Sh.Face.ind X S σ) ≤ Sh.Face.ind X S (dualLeviFunctions σ) := fun f m a =>
  ⟨fun w => by simpa [dl_part_comm, dl_rad_eq_rad_dw] using ((mem_fn h).1 m (dl h.symm a)).1 (dw w), by simpa [dl_part_comm, dl_levi_eq_levi_dv, cellWt_leviDual] using ((mem_fn h).1 m (dl h.symm a)).2⟩

theorem isStep (k : IsStep X S π σ) : IsStep X S (fn h π) (dualLeviFunctions σ) := ⟨k.lev, k.nil, k.pos', k.pos, by
  rw [← fn_coef, k.eq, fn_coef, fn_eq h (fn_ind_le h) (by simpa using fn_ind_le (X := X) (S := S) (σ := dualLeviFunctions σ) h.symm)]⟩

def along {Y Z : Type} {A : Submodule R (Y → W)} {C : Submodule R (Z → W)} (u : Z → Y) (v : Y → Z) (a : ∀ y, u (v y) = y) (b : ∀ z, v (u z) = z)
    (c : ∀ f ∈ A, (fun z => f (u z)) ∈ C) (e : ∀ f ∈ C, (fun y => f (v y)) ∈ A) : A ≃ₗ[R] C :=
  ⟨(LinearMap.funLeft R W u).restrict c, fun f => ⟨_, e f f.2⟩, fun f => Subtype.ext (funext fun _ => congrArg f.1 (a _)), fun f => Subtype.ext (funext fun _ => congrArg f.1 (b _))⟩

theorem isProd {μ : W₁ →ₗ[R] W₂ →ₗ[R] W} {π₁ π₂} : IsProd p S σ μ π₁ π₂ → IsProd p S (dualLeviFunctions σ) μ.flip (fn rfl π₂) (fn rfl π₁) := by
  rintro ⟨e, k⟩
  have i {N} {W : Type} [AddCommGroup W] [Module R W] (π : Submodule R (GA K N → W)) :
      ∃ i : coef S (cong p K N) (fn rfl π) ≃ₗ[R] coef S (cong p K N) π, ∀ f a, (i f).1 a = f.1 (dl rfl a) :=
    ⟨along (dl rfl) (dl rfl) (groupDual_groupDual _ _) (groupDual_groupDual _ _) (fun _ m => by simpa using comp_groupDual_mem_coef rfl m) fun _ => comp_groupDual_mem_coef rfl, fun _ _ => rfl⟩
  obtain ⟨u, hu⟩ := i π₁
  obtain ⟨v, hv⟩ := i π₂
  obtain ⟨w, hw⟩ : ∃ i : lcoef p S σ ≃ₗ[R] lcoef p S (dualLeviFunctions σ), ∀ f a, (i f).1 a = f.1 (dv a) :=
    ⟨along dv dv leviDual_leviDual leviDual_leviDual (fun _ => comp_dv_mem_lcoef) fun _ => lcoef_dv', fun _ _ => rfl⟩
  exact ⟨TensorProduct.comm R _ _ ≪≫ₗ TensorProduct.congr u v ≪≫ₗ e ≪≫ₗ w, fun f g => funext fun a => by simp [hw, k, hu, hv, leviDual_apply]⟩

theorem isMap_levi : (leviSys X S (dualLeviFunctions σ)).IsMap (leviSys X S σ) dv vv fun f a => f (dv a) := by
  have nu (s f) (m : f ∈ (leviSys X S (dualLeviFunctions σ)).null s) : (fun a => f (dv a)) ∈ (leviSys X S σ).null (s.map vv) := fun _ k => m _ (inner_of_inner_map_dualVertexPair k)
  refine ⟨fun _ _ => Prod.ext (dualVertex_smul ..) (dualVertex_smul ..), fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun γ _ _ f _ => funext fun a => congrArg f (by simp [leviDual_apply, dl_emb_comm]), fun s _ f m => ?_, fun s _ f _ => nu s f⟩
  obtain ⟨x, a, y, b, rfl⟩ := Submodule.mem_sup.1 m
  exact Submodule.add_mem_sup (lcoef_dv' a) (nu s y b)

variable {T : Set (Pl K)} {g : ℕ}

def dq₀ (w : supportedOnPlaces (Fin n × Fin n') T) : supportedOnPlaces (Fin n' × Fin n) T := ⟨dw w.1, mem_supportedOnPlaces.2 (by rw [← map_smul, mem_supportedOnPlaces.1 w.2])⟩
theorem continuous_supportedRadicalDual : Continuous (dq₀ : supportedOnPlaces (Fin n × Fin n') T → _) :=
  .subtype_mk (continuous_pi fun _ => ((continuous_apply _).comp continuous_subtype_val).neg) _
def dq : supportedOnPlaces (Fin n × Fin n') T ≃ₜ supportedOnPlaces (Fin n' × Fin n) T :=
  ⟨⟨dq₀, dq₀, fun _ => Subtype.ext (dw_dw_eq_self _), fun _ => Subtype.ext (dw_dw_eq_self _)⟩, continuous_supportedRadicalDual, continuous_supportedRadicalDual⟩
@[simp] theorem val_supportedRadicalDual (w : supportedOnPlaces (Fin n × Fin n') T) : (dq w).1 = dw w.1 := rfl
@[simp] theorem dq_dq_eq_self (w : supportedOnPlaces (Fin n × Fin n') T) : dq (dq w) = w := Subtype.ext (dw_dw_eq_self _)
theorem dq_toPl_eq_toPl_dw (w : Fin n × Fin n' → Af K) : dq (toSupportedOnPlaces T w) = toSupportedOnPlaces T (dw w) := Subtype.ext (dw.map_smul (idem T) w)

variable {tr : List (GeneralLinearOver K (n' + n)) → Set (supportedOnPlaces (Fin n' × Fin n) (X.cellPlaces S b)) → R}

variable (tr) in
def trD (s : List (GeneralLinearOver K (n + n'))) (U : Set (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b))) : R := tr (s.map (dl h)) (dq '' U)

theorem isCocycle_dualTrace (k : (cellSite n' n R X S b).IsCocycle g tr) : (cellSite n n' R X S b).IsCocycle g (trD h tr) := by
  have t {U : Set (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b))} (t : IsTest .univ U) : IsTest .univ (dq '' U) := t.image dq (Set.mapsTo_univ _ _)
  refine ⟨⟨funext fun _ => congrFun k.nil _, fun s a U V u v j => ?_, fun s U a u j => k.supp _ _ a (t u) (by simp [Set.disjoint_univ.1 j]), ?_⟩,
    fun s l => funext fun _ => congrFun (k.deg _ (by simpa)) _, fun s U a u => (ArtinSoluble.Z.K.cob_map _ (tr · _) s).symm.trans (k.closed _ _ a (t u))⟩
  · rw [trD, Set.image_union]; exact k.dist _ a _ _ (t u) (t v) (Set.disjoint_image_of_injective dq.injective j)
  rintro _ ⟨⟨γ, hγ⟩, rfl⟩ s U a u
  obtain ⟨w, m, rfl⟩ := (Sh.Face.mem_par_end b).1 hγ
  refine .trans ?_ (k.sym _ ⟨⟨_, (Sh.Face.mem_par_end b).2 ⟨dw w, dv m, rfl⟩⟩, rfl⟩ (s.map (dl h)) _ a (t u))
  simp only [trD, Sh.Face.split_eq]
  refine congrArg₂ _ (by rw [← cellWt_leviDual]; simp [leviDual_apply, dl_emb_comm]) (congrArg₂ tr (by simp [dl_rad_eq_rad_dw, dl_levi_eq_levi_dv]) (Set.image_comm fun z => ?_))
  obtain ⟨x, y, e⟩ : ∃ x y, rat (Sh.Face.rad b w * Op.levi m) * Sh.Face.rad b z.1 = Sh.Face.rad b x * Op.levi y :=
    ⟨_, _, by rw [map_mul, Sh.Face.rat_rad, Sh.Face.rat_levi, mul_assoc, Sh.Face.levi_rad, ← mul_assoc, ← Sh.Face.rad_add]⟩
  rw [dq_toPl_eq_toPl_dw, val_supportedRadicalDual, ← dl_rad_eq_rad_dw h, ← dl_rad_eq_rad_dw h, ← dl_levi_eq_levi_dv h, ← map_mul, ← groupDual_rat, ← map_mul, e]
  simp [dl_rad_eq_rad_dw, dl_levi_eq_levi_dv]

variable (g tr) in
def HasUnit : Prop := ∃ (t : Fin g → Fin n' × Fin n → K) (U : _), IsTest .univ U ∧ (∀ i, (toSupportedOnPlaces _ (algebraMap K _ ∘ t i) + ·) '' U = U) ∧
  kuhn (tr · U) (fun T => Sh.Face.rad b (∑ i ∈ T, t i)) = 1

theorem hasUnit_dualTrace : HasUnit g tr → HasUnit g (trD h tr) := by
  rintro ⟨t, U, u, st, e⟩
  refine ⟨fun i => dw (t i), dq '' U, u.image dq (Set.mapsTo_univ _ _), fun i => .trans (Set.image_comm fun z => ?_) (congrArg (dq '' ·) (st i)), ?_⟩
  · exact Subtype.ext (funext fun j => by simp [val_toPl_eq_idem_smul, radicalDual_apply, add_comm])
  · rw [← e]; simp only [kuhn, trD, List.map_ofFn, comp_def, dl_rad_eq_rad_dw, map_sum, dw_dw_eq_self, Set.image_image, dq_dq_eq_self, Set.image_id']

theorem endCap_dualTrace (s) (f : GA K (n + n') → W) :
    endCap X S b (trD h tr) s f = fun a => endCap X S b tr (s.map (vx h)) (fun a => f (dl h.symm a)) (dv a) := funext fun a => by
  rw [endCap, endCap, cellWt_leviDual, ← integ_image dq.surjective (tr _)]
  unfold trD
  simp [comp_def, cell, groupDual_nat, dl_rad_eq_rad_dw, dl_levi_eq_levi_dv]

end ArtinAllFields.EF.Op.DualOperator
