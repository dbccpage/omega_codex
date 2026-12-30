import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFields.Kron
open Matrix
open ArtinSoluble.Z.K (Af Pl idem)
variable {K J : Type} [Field K] [NumberField K] (P : Set (Pl K))

instance totallyDisconnected_finiteAdeles : TotallyDisconnectedSpace (Af K) :=
  ⟨isTotallyDisconnected_of_image (continuous_pi ArtinSoluble.Z.K.Ad.continuous_ev).continuousOn
    (fun _ _ h => ArtinSoluble.Z.K.Ad.ev_ext (congrFun h)) (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
instance locallyCompact_finiteAdeles : LocallyCompactSpace (Af K) :=
  ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.locallyCompactSpace_of_mem_nhds_of_addGroup (ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.mem_nhds (zero_mem _))

@[simp] theorem idem_mul_self : idem P * idem P = idem P :=
  ArtinSoluble.Z.K.Ad.ev_ext fun w => by by_cases h : w ∈ P <;> simp [ArtinSoluble.Z.K.Ad.ev_idem, h]
@[simp] theorem idem_mul_compl : idem P * idem Pᶜ = 0 :=
  ArtinSoluble.Z.K.Ad.ev_ext fun w => by by_cases h : w ∈ P <;> simp [ArtinSoluble.Z.K.Ad.ev_idem, h]
@[simp] theorem idem_compl_mul : idem Pᶜ * idem P = 0 := by rw [mul_comm, idem_mul_compl]
@[simp] theorem idem_add_compl : idem P + idem Pᶜ = 1 :=
  ArtinSoluble.Z.K.Ad.ev_ext fun w => by by_cases h : w ∈ P <;> simp [ArtinSoluble.Z.K.Ad.ev_idem, h]

theorem ext_idem {a b : Af K} (h : idem P * a = idem P * b) (h' : idem Pᶜ * a = idem Pᶜ * b) : a = b := by
  linear_combination h + h' - (a - b) * idem_add_compl P

theorem isOpen_punct {M : Type} [Zero M] [SMul (Af K) M] [TopologicalSpace M] [T2Space M] [ContinuousConstSMul (Af K) M] :
    IsOpen (punct P : Set M) :=
  (isOpen_ne_fun (continuous_const_smul _) continuous_const).inter (isOpen_ne_fun (continuous_const_smul _) continuous_const)

theorem pt_x (t : Rat K J) (i : J) : idem P * pt P t i = idem P * algebraMap K _ (t.1 i) := by
  simp [pt, mul_add, ← mul_assoc]
theorem pt_l (t : Rat K J) (i : J) : idem Pᶜ * pt P t i = idem Pᶜ * algebraMap K _ (t.2 i) := by
  simp [pt, mul_add, ← mul_assoc]
theorem pt_add (t t' : Rat K J) : pt P (t + t') = pt P t + pt P t' := by
  funext i; simp only [pt, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; ring
def ptHom : Rat K J →+ J → Af K := .mk' (pt P) (pt_add P)
@[simp] theorem pt_zero : pt P (0 : Rat K J) = 0 := (ptHom P).map_zero
theorem pt_neg (t : Rat K J) : pt P (-t) = -pt P t := (ptHom P).map_neg t
theorem pt_sub (t t' : Rat K J) : pt P (t - t') = pt P t - pt P t' := (ptHom P).map_sub t t'

variable [Fintype J] [DecidableEq J] (γ δ : GL J K) (f f' : J → K) (y y' : J → Af K)

theorem pair_add_left : pair (f + f') y = pair f y + pair f' y := by simp [pair, add_mul, Finset.sum_add_distrib]
theorem pair_smul_left (a : K) : pair (a • f) y = algebraMap K _ a * pair f y := by simp [pair, Finset.mul_sum, mul_assoc]
@[simp] theorem pair_zero_left : pair (0 : J → K) y = 0 := by simp [pair]
@[simp] theorem pair_zero : pair f 0 = 0 := by simp [pair]
theorem pair_add : pair f (y + y') = pair f y + pair f y' := by simp [pair, mul_add, Finset.sum_add_distrib]
theorem pair_neg : pair f (-y) = -pair f y := by simp [pair]
theorem pair_sub : pair f (y - y') = pair f y - pair f y' := by simp [pair, mul_sub]
theorem pair_smul (a : Af K) : pair f (a • y) = a * pair f y := by simp [pair, Finset.mul_sum, mul_left_comm]
@[simp] theorem pair_single (i : J) : pair (Pi.single i 1) y = y i := by simp [pair, Pi.single_apply]
@[fun_prop] theorem continuous_pair : Continuous (pair f) := by unfold pair; fun_prop

theorem pair_pt_x (t : Rat K J) : idem P * pair f (pt P t) = idem P * algebraMap K _ (t.1 ⬝ᵥ f) := by
  simp only [pair, dotProduct, map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm, pt_x]; ring
theorem pair_pt_l (t : Rat K J) : idem Pᶜ * pair f (pt P t) = idem Pᶜ * algebraMap K _ (f ⬝ᵥ t.2) := by
  simp only [pair, dotProduct, map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm, pt_l]; ring

def killed : Submodule K (J → K) where
  carrier := {f | idem P * pair f y = 0}
  zero_mem' := by simp
  add_mem' {a b} (ha : _ = _) (hb : _ = _) := by simp [pair_add_left, mul_add, ha, hb]
  smul_mem' c a (ha : _ = _) := by simp [pair_smul_left, mul_left_comm (idem P), ha]

theorem mem_killed : f ∈ killed P y ↔ idem P * pair f y = 0 := Iff.rfl
theorem isClosed_killed : IsClosed {y | f ∈ killed P y} := isClosed_eq (continuous_const.mul (continuous_pair f)) continuous_const

theorem act_x (i : J) : idem P * act P γ y i = idem P * pair (γ⁻¹.val · i) y := by
  simp only [act, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, ← mul_assoc, idem_mul_self, idem_mul_compl, zero_mul, add_zero]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
theorem act_l (i : J) : idem Pᶜ * act P γ y i = idem Pᶜ * pair (γ.val i) y := by
  simp only [act, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, ← mul_assoc, idem_mul_self, idem_compl_mul, zero_mul, zero_add]
  rfl

theorem pair_act_x : idem P * pair f (act P γ y) = idem P * pair (γ⁻¹.val *ᵥ f) y := by
  rw [pair, Finset.mul_sum]
  simp only [mul_left_comm (idem P) (algebraMap _ _ _), act_x]
  simp only [pair, mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem pair_act_l : idem Pᶜ * pair f (act P γ y) = idem Pᶜ * pair (f ᵥ* γ.val) y := by
  rw [pair, Finset.mul_sum]
  simp only [mul_left_comm (idem Pᶜ) (algebraMap _ _ _), act_l]
  simp only [pair, vecMul, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem ext_pair {y y' : J → Af K} (h : ∀ f, idem P * pair f y = idem P * pair f y')
    (h' : ∀ f, idem Pᶜ * pair f y = idem Pᶜ * pair f y') : y = y' :=
  funext fun i => by simpa only [pair_single] using ext_idem P (h (Pi.single i 1)) (h' _)

@[simp] theorem act_one : act P 1 y = y := ext_pair P (by simp [pair_act_x]) (by simp [pair_act_l])
theorem act_mul : act P (γ * δ) y = act P γ (act P δ y) :=
  ext_pair P (by simp [pair_act_x, -coe_units_inv]) (by simp [pair_act_l])
@[simp] theorem act_inv_act : act P γ⁻¹ (act P γ y) = y := by simp [← act_mul]
@[simp] theorem act_act_inv : act P γ (act P γ⁻¹ y) = y := by simp [← act_mul]
theorem act_add : act P γ (y + y') = act P γ y + act P γ y' :=
  ext_pair P (by simp [pair_act_x, pair_add, mul_add]) (by simp [pair_act_l, pair_add, mul_add])
theorem act_smul (a : Af K) : act P γ (a • y) = a • act P γ y :=
  ext_pair P (by simp [pair_act_x, pair_smul, mul_left_comm _ a]) (by simp [pair_act_l, pair_smul, mul_left_comm _ a])
@[fun_prop] theorem continuous_act : Continuous (act P γ) := by unfold act; fun_prop

def actHomeo : (J → Af K) ≃ₜ (J → Af K) := ⟨⟨act P γ, act P γ⁻¹, act_inv_act P γ, act_act_inv P γ⟩, continuous_act P γ, continuous_act P γ⁻¹⟩
@[simp] theorem coe_actHomeo : ⇑(actHomeo P γ) = act P γ := rfl
theorem act_injective : Function.Injective (act P γ) := (actHomeo P γ).injective
theorem image_act (U : Set (J → Af K)) : act P γ '' U = act P γ⁻¹ ⁻¹' U := (actHomeo P γ).image_eq_preimage_symm U
@[simp] theorem act_zero : act P γ 0 = 0 := (AddMonoidHom.mk' _ (act_add P γ)).map_zero
theorem act_sub : act P γ (y - y') = act P γ y - act P γ y' := (AddMonoidHom.mk' _ (act_add P γ)).map_sub y y'

theorem act_pt (t : Rat K J) : act P γ (pt P t) = pt P (actRat γ t) :=
  ext_pair P (by simp [pair_act_x, pair_pt_x, actRat, dotProduct_mulVec]) (by simp [pair_act_l, pair_pt_l, actRat, dotProduct_mulVec])

@[simp] theorem actRat_one (t : Rat K J) : actRat 1 t = t := by simp [actRat]
theorem actRat_mul (t : Rat K J) : actRat (γ * δ) t = actRat γ (actRat δ t) := by simp [actRat, -coe_units_inv]
@[simp] theorem actRat_zero : actRat γ 0 = 0 := by simp [actRat]
theorem actRat_add (t t' : Rat K J) : actRat γ (t + t') = actRat γ t + actRat γ t' := by simp [actRat, add_vecMul, mulVec_add]
theorem actRat_sub (t t' : Rat K J) : actRat γ (t - t') = actRat γ t - actRat γ t' := by simp [actRat, sub_vecMul, mulVec_sub]

@[simp] theorem actVx_one (v : LVx K J) : actVx 1 v = v := by simp [actVx]
theorem actVx_mul (v : LVx K J) : actVx (γ * δ) v = actVx γ (actVx δ v) := by simp [actVx, mul_assoc, Submodule.map_comp]
theorem actVx_free (v : LVx K J) (h : actVx γ v = v) : γ = 1 := mul_eq_right.1 (congrArg Prod.fst h)

theorem mulVec_surj : Function.Surjective fun f : J → K => γ.val *ᵥ f := fun f => ⟨γ⁻¹.val *ᵥ f, by simp [-coe_units_inv]⟩
theorem vecMul_surj : Function.Surjective fun f : J → K => f ᵥ* γ.val := fun f => ⟨f ᵥ* γ⁻¹.val, by simp [-coe_units_inv]⟩

theorem idem_smul_eq_zero : idem P • y = 0 ↔ ∀ f, idem P * pair f y = 0 :=
  ⟨fun h f => by rw [← pair_smul, h, pair_zero], fun h => funext fun i => by simpa using h (Pi.single i 1)⟩

theorem mem_punct_iff : y ∈ punct P ↔ killed P y ≠ ⊤ ∧ killed Pᶜ y ≠ ⊤ := by
  simp only [Ne, Submodule.eq_top_iff', mem_killed, ← idem_smul_eq_zero]; rfl

@[simp] theorem act_mem_punct : act P γ y ∈ punct P ↔ y ∈ punct P := by
  simp only [mem_punct_iff, Ne, Submodule.eq_top_iff', mem_killed, pair_act_x, pair_act_l]
  exact .symm (and_congr (not_congr (mulVec_surj γ⁻¹).forall) (not_congr (vecMul_surj γ).forall))

variable (𝓕 : List (Submodule K (J → K))) (F : Submodule K (J → K))

theorem isClosed_stable : IsClosed (stable P 𝓕) := by
  simp only [stable, Set.setOf_and, Set.setOf_forall]
  exact (isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_killed P f).inter
    (isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_killed Pᶜ f)

theorem stable_mono {𝓕 𝓖 : List (Submodule K (J → K))} (h : 𝓕 ⊆ 𝓖) : stable P 𝓕 ⊆ stable P 𝓖 :=
  fun _ hy => ⟨fun f hf => hy.1 f fun F m => hf F (h m), fun f hf => hy.2 f fun F m => hf F (h m)⟩

def stableGrp : AddSubgroup (J → Af K) where
  carrier := stable P 𝓕
  zero_mem' := by simp [stable]
  add_mem' a b := ⟨fun f h => by simp [pair_add, mul_add, a.1 f h, b.1 f h], fun f h => by simp [pair_add, mul_add, a.2 f h, b.2 f h]⟩
  neg_mem' a := ⟨fun f h => by simp [pair_neg, a.1 f h], fun f h => by simp [pair_neg, a.2 f h]⟩

def alongSub : Submodule K (Rat K J) where
  carrier := along F
  zero_mem' := by simp [along]
  add_mem' a b := ⟨fun f h => by simp [a.1 f h, b.1 f h], F.add_mem a.2 b.2⟩
  smul_mem' c _ a := ⟨fun f h => by simp [a.1 f h], F.smul_mem c a.2⟩

theorem mem_map_gl : f ∈ F.map γ.val.mulVecLin ↔ γ⁻¹.val *ᵥ f ∈ F :=
  ⟨by rintro ⟨g, h, rfl⟩; simpa [-coe_units_inv] using h, fun h => ⟨_, h, by simp [-coe_units_inv]⟩⟩

theorem act_mem_stable : act P γ y ∈ stable P (𝓕.map (Submodule.map γ.val.mulVecLin)) ↔ y ∈ stable P 𝓕 := by
  refine and_congr (.trans ?_ (mulVec_surj γ⁻¹).forall.symm) (.trans ?_ (vecMul_surj γ).forall.symm)
  · simp only [List.forall_mem_map, mem_map_gl, pair_act_x]
  · simp [pair_act_l, dotProduct_mulVec]

theorem act_mem_stable_vertex (s : List (LVx K J)) :
    act P γ y ∈ stable P ((s.map (actVx γ)).map Prod.snd) ↔ y ∈ stable P (s.map Prod.snd) := by
  rw [← act_mem_stable P γ y, List.map_map, List.map_map]; rfl

theorem actRat_mem_along (t : Rat K J) : actRat γ t ∈ along (F.map γ.val.mulVecLin) ↔ t ∈ along F := by
  refine and_congr (by simp [actRat, dotProduct_mulVec, -coe_units_inv]) ?_
  rw [mem_map_gl]; simp [actRat, -coe_units_inv]

theorem pt_mem_stable {𝓕 : List (Submodule K (J → K))} {F} (hF : F ∈ 𝓕) {t : Rat K J} (h : t ∈ along F) : pt P t ∈ stable P 𝓕 :=
  ⟨fun f hf => by simp [pair_pt_x, h.1 f (hf F hF)], fun f hf => by simp [pair_pt_l, hf F hF _ h.2]⟩

end ArtinAllFields.Kron
