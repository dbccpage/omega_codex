import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.RestrictionOfScalars.FiniteAdeles
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Kron.RestrictionOfScalars
open NumberField Matrix
open ArtinSoluble.Z.K (Af Pl idem)
variable {E K J : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] [Fintype J] [DecidableEq J] {d : ℕ}

section
variable (P : Set (Pl K))
theorem dense_mix {α R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {g : α → R} (d : DenseRange g) {u v : R} (h : v = 1 - u) :
    DenseRange fun (t : (J → α) × (J → α)) i => u * g (t.1 i) + v * g (t.2 i) := by
  let f : (J → R) × (J → R) → J → R := fun y i => u * y.1 i + v * y.2 i
  have s : Function.Surjective f := fun y => ⟨(y, y), funext fun i => by simp only [f, h]; ring⟩
  have D := DenseRange.piMap fun _ : J => d
  exact s.denseRange.comp (D.prodMap D) (by fun_prop)

theorem dense_pt : DenseRange (pt (J := J) P) := dense_mix (J := J) (ArtinSoluble.Z.K.Ad.denseRange_algebraMap (k := K)) (idem_compl P)

theorem eq_of_pt {Y : Type} [TopologicalSpace Y] [T2Space Y] {f g : (J → Af K) → Y} (h : ∀ t, f (pt P t) = g (pt P t))
    (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop) : ∀ y, f y = g y :=
  congrFun ((dense_pt P).equalizer hf hg (funext h))

theorem act_pt (γ : GL J K) (t) : act P γ (pt P t) = pt P (actRat γ t) := by
  funext i
  simp only [act, pt, actRat, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecMul, mulVec, dotProduct, map_apply, map_sum, map_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, idem_compl]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination (algebraMap K (Af K) (t.1 j) - algebraMap K _ (t.2 j)) *
    (algebraMap K (Af K) (γ⁻¹.val j i) - algebraMap K _ (γ.val i j)) * idem_sq P

@[fun_prop] theorem continuous_act (γ : GL J K) : Continuous (act P γ) := 
  ((continuous_id.matrix_vecMul continuous_const).const_smul (idem P)).add ((continuous_const.matrix_mulVec continuous_id).const_smul (idem Pᶜ))
@[fun_prop] theorem continuous_pair (f : J → K) : Continuous (pair f) := continuous_finset_sum _ fun i _ => (continuous_apply i).const_mul _

theorem pair_pt (f : J → K) (t) : pair f (pt P t) = idem P * algebraMap K _ (t.1 ⬝ᵥ f) + idem Pᶜ * algebraMap K _ (f ⬝ᵥ t.2) := by
  simp only [pair, pt, dotProduct, map_sum, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem idem_mul_idem_add_compl (x y : Af K) : idem P * (idem P * x + idem Pᶜ * y) = idem P * x := by
  rw [idem_compl]; linear_combination (x - y) * idem_sq P
theorem idem_compl_mul_idem_add_compl (x y : Af K) : idem Pᶜ * (idem P * x + idem Pᶜ * y) = idem Pᶜ * y := by
  rw [idem_compl]; linear_combination (y - x) * idem_sq P
end

variable (b : Module.Basis (Fin d) E K) (P : Set (Pl E))

def co : (J → K) ≃ₗ[E] (J × Fin d → E) :=
  (LinearEquiv.piCongrRight fun _ => b.equivFun).trans (LinearEquiv.curry E E J (Fin d)).symm
theorem co_apply (l : J → K) (a) : co b l a = b.repr (l a.1) a.2 := rfl

theorem resRat_eq (t : Rat K J) : resRat b t = (co b.traceDual t.1, co b t.2) := by
  ext a <;> simp [resRat, co_apply]
theorem resRat_coe : resRat (J := J) b = (co b.traceDual).prodCongr (co b) := funext (resRat_eq b)
theorem resRat_surj : Function.Surjective (resRat (J := J) b) := by rw [resRat_coe]; exact LinearEquiv.surjective _

theorem co_dot (x l : J → K) : co b.traceDual x ⬝ᵥ co b l = Algebra.trace E K (x ⬝ᵥ l) := by
  simp only [dotProduct, Fintype.sum_prod_type, map_sum, co_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← b.sum_repr (l j), Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]; simp

theorem restrictScalarsGL_apply (γ : GL J K) (a c) : (restrictScalarsGL₂ b γ).val a c = Algebra.leftMulMatrix b (γ.val a.1 c.1) a.2 c.2 := rfl

theorem restrictScalarsGL_mulVec_coord (γ : GL J K) (l) : (restrictScalarsGL₂ b γ).val *ᵥ co b l = co b (γ.val *ᵥ l) := by
  ext a
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, co_apply, restrictScalarsGL_apply, map_sum, Finsupp.finset_sum_apply]
  exact Finset.sum_congr rfl fun j _ => congrFun (Algebra.leftMulMatrix_mulVec_repr b (γ.val a.1 j) (l j)) a.2

theorem resRat_act (γ : GL J K) (t) : resRat b (actRat γ t) = actRat (restrictScalarsGL₂ b γ) (resRat b t) := by
  simp only [resRat_eq, actRat, restrictScalarsGL_mulVec_coord, ← map_inv, Prod.mk.injEq, and_true]
  refine dotProduct_eq _ _ ((co b).surjective.forall.2 fun l => ?_)
  rw [← dotProduct_mulVec, restrictScalarsGL_mulVec_coord, co_dot, co_dot, dotProduct_mulVec]

theorem det_restrictScalarsGL (γ : GL J K) : (restrictScalarsGL₂ b γ).det = Units.map (Algebra.norm E) γ.det :=
  Units.ext ((Algebra.norm_eq_matrix_det b γ.val.det).trans (det_det γ.val (Algebra.leftMulMatrix b).toRingHom)).symm

def resSub (F : Submodule K (J → K)) : Submodule E (J × Fin d → E) := (F.restrictScalars E).map (co b).toLinearMap
theorem mem_resSub {F : Submodule K (J → K)} {l} : co b l ∈ resSub b F ↔ l ∈ F := (co b).injective.mem_set_image

theorem restrictScalarsVertex_eq (v : Vx K J) : restrictScalarsVertex b v = ((restrictScalarsGL₂ b v.1.1, resSub b v.1.2), resRat b v.2) :=
  Prod.ext (Prod.ext rfl (Submodule.span_eq (resSub b v.1.2))) rfl

def fw (y : J → Af K) (a : J × Fin d) : Af E :=
  idem P * adelicExtension (b.traceDual.coord a.2) (y a.1) + idem Pᶜ * adelicExtension (b.coord a.2) (y a.1)
def bw (z : J × Fin d → Af E) (j : J) : Af K :=
  ∑ i, (up K (idem P * z (j, i)) * algebraMap K _ (b.traceDual i) + up K (idem Pᶜ * z (j, i)) * algebraMap K _ (b i))
@[fun_prop] theorem continuous_toCoordinates : Continuous (fw (J := J) b P) := continuous_pi fun a =>
  (((continuous_adelicExtension _).comp' (continuous_apply a.1)).const_mul _).add (((continuous_adelicExtension _).comp' (continuous_apply a.1)).const_mul _)
@[fun_prop] theorem continuous_ofCoordinates : Continuous (bw (J := J) b P) := continuous_pi fun j => continuous_finset_sum _ fun i _ =>
  ((continuous_up.comp' ((continuous_apply (j, i)).const_mul _)).mul_const _).add ((continuous_up.comp' ((continuous_apply (j, i)).const_mul _)).mul_const _)

theorem fw_pt_above_eq_pt_resRat (t : Rat K J) : fw b P (pt (above K P) t) = pt P (resRat b t) := by
  funext a
  simp only [fw, pt, ← up_idem, ← up_idem_compl, map_add, adelicExtension_mul, adelicExtension_algebraMap, idem_mul_idem_add_compl, idem_compl_mul_idem_add_compl, resRat_eq, co_apply, Module.Basis.coord_apply]

theorem ofCoordinates_pt (t : Rat K J) : bw b P (pt P (resRat b t)) = pt (above K P) t := by
  funext j
  simp only [bw, pt, idem_mul_idem_add_compl, idem_compl_mul_idem_add_compl, resRat_eq, co_apply, ← up_idem, ← up_idem_compl]
  conv_rhs => rw [← b.sum_repr (t.2 j), ← b.traceDual.sum_repr (t.1 j)]
  simp only [map_mul, map_sum, up_alg, Algebra.smul_def, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]

def hom : (J → Af K) ≃ₜ+ (J × Fin d → Af E) where
  toFun := fw b P
  invFun := bw b P
  left_inv := eq_of_pt (above K P) fun t => by rw [fw_pt_above_eq_pt_resRat, ofCoordinates_pt]
  right_inv := eq_of_pt P fun t => by obtain ⟨t, rfl⟩ := resRat_surj b t; rw [ofCoordinates_pt, fw_pt_above_eq_pt_resRat]
  map_add' x y := by funext a; simp only [fw, Pi.add_apply, map_add]; ring
  continuous_toFun := continuous_toCoordinates b P
  continuous_invFun := continuous_ofCoordinates b P

@[fun_prop] theorem continuous_hom : Continuous (hom (J := J) b P) := continuous_toCoordinates b P
theorem hom_pt (t : Rat K J) : hom b P (pt (above K P) t) = pt P (resRat b t) := fw_pt_above_eq_pt_resRat b P t

theorem hom_smul (x : Af E) (y : J → Af K) : hom b P (up K x • y) = x • hom b P y := by
  show fw b P _ = x • fw b P y
  funext a; simp only [fw, Pi.smul_apply, smul_eq_mul, adelicExtension_mul]; ring

theorem hom_act (γ : GL J K) : ∀ y, hom b P (act (above K P) γ y) = act P (restrictScalarsGL₂ b γ) (hom b P y) :=
  eq_of_pt (above K P) fun t => by simp only [act_pt, hom_pt, resRat_act]

theorem resSet_eq {O U : Set (J → Af K)} (h : IsTest O U) : resSet b P U = hom b P '' U := by
  have : pt P ∘ resRat b = hom (J := J) b P ∘ pt (above K P) := funext fun t => (hom_pt b P t).symm
  rw [resSet, this, Set.image_comp]
  refine ((hom b P).toHomeomorph.image_closure _).symm.trans (congrArg (hom b P '' ·) ?_)
  exact (closure_minimal (Set.image_preimage_subset _ _) h.compact.isClosed).antisymm
    ((dense_pt _).subset_closure_image_preimage_of_isOpen h.isOpen)

theorem stable_of_hom {𝓕 : List (Submodule K (J → K))} {y} (h : hom b P y ∈ stable P (𝓕.map (resSub b))) : y ∈ stable (above K P) 𝓕 := by
  have sm : ∀ (a : K) (f : J → K), algebraMap K _ a * pair f y = pair (a • f) y := fun a f => by
    simp [pair, Finset.mul_sum, mul_assoc]
  have h1 : ∀ (f : J → K) y, adelicExtension (Algebra.trace E K) (idem (above K P) * pair f y) = idem P * pair (co b f) (hom b P y) := fun f =>
    eq_of_pt (above K P) (hf := (continuous_adelicExtension _).comp' ((continuous_pair f).const_mul _))
        (hg := ((continuous_pair _).comp' (continuous_hom b P)).const_mul _) fun t => by
      rw [hom_pt, pair_pt, pair_pt, idem_mul_idem_add_compl, idem_mul_idem_add_compl, ← up_idem, adelicExtension_mul, adelicExtension_algebraMap, resRat_eq, co_dot]
  have h2 : ∀ (f : J → K) y, adelicExtension (Algebra.trace E K) (idem (above K P)ᶜ * pair f y) = idem Pᶜ * pair (co b.traceDual f) (hom b P y) := fun f =>
    eq_of_pt (above K P) (hf := (continuous_adelicExtension _).comp' ((continuous_pair f).const_mul _))
        (hg := ((continuous_pair _).comp' (continuous_hom b P)).const_mul _) fun t => by
      rw [hom_pt, pair_pt, pair_pt, idem_compl_mul_idem_add_compl, idem_compl_mul_idem_add_compl, ← up_idem_compl, adelicExtension_mul, adelicExtension_algebraMap, resRat_eq, co_dot]
  refine ⟨fun f hf => eq_zero_of_trace (E := E) fun a => ?_, fun f hf => eq_zero_of_trace (E := E) fun a => ?_⟩
  · rw [mul_left_comm, sm, h1]
    exact h.1 _ (List.forall_mem_map.2 fun F hF => (mem_resSub b).2 (F.smul_mem a (hf F hF)))
  · rw [mul_left_comm, sm, h2]
    refine h.2 _ (List.forall_mem_map.2 fun F hF => (co b).surjective.forall.2 fun l hl => ?_)
    rw [co_dot, smul_dotProduct, hf F hF l ((mem_resSub b).1 hl)]; simp

end ArtinAllFields.Kron.RestrictionOfScalars
