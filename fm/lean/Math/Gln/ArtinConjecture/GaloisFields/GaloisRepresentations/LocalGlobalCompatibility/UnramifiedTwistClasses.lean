import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.BoundedMonodromy
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneLocalComparison
open LocalCorrespondence (WD)
open Matrix

section ops
variable {x : LocalCorrespondence.LF}

theorem cls_sums' (ha : ArtinGalois.EL.WDa) {ι κ : Type} [Fintype ι] [Fintype κ] {d : ι → ℕ} {d' : κ → ℕ}
    (V : ∀ i, WD x (d i)) (V' : ∀ j, WD x (d' j)) (h : ∑ i, (V i).tr = ∑ j, (V' j).tr) :
    ∑ i, cls ha (V i) = ∑ j, cls ha (V' j) := by
  let e := Fintype.equivFin ι
  let e' := Fintype.equivFin κ
  have h1 : ∑ i, cls ha (V i) = ∑ i : Fin (Fintype.card ι), cls ha (V (e.symm i)) :=
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm
  have h2 : ∑ j, cls ha (V' j) = ∑ j : Fin (Fintype.card κ), cls ha (V' (e'.symm j)) :=
    (Fintype.sum_equiv e'.symm _ _ fun _ => rfl).symm
  rw [h1, h2]
  refine cls_sums ha (fun i => V (e.symm i)) (fun j => V' (e'.symm j)) ?_
  rw [Fintype.sum_equiv e.symm (fun i => (V (e.symm i)).tr) (fun i => (V i).tr) (fun _ => rfl),
    Fintype.sum_equiv e'.symm (fun j => (V' (e'.symm j)).tr) (fun j => (V' j).tr) (fun _ => rfl), h]

theorem cls_irr_self (ha : ArtinGalois.EL.WDa) {n : ℕ} (u : WD x n) (hu : u.Irr) (hN : u.N = 0) :
    cls ha u = Finsupp.single u.tr 1 := by
  have := cls_eq_sum ha (k := 1) u (fun _ => u) (fun _ => ⟨hu, hN⟩) (by simp)
  simpa using this

theorem cls_rep (ha : ArtinGalois.EL.WDa) {c : x.W → ℂ} (h : c ∈ IrreducibleTraces x) : cls ha (rep h) = Finsupp.single c 1 := by
  obtain ⟨hi, hN, ht⟩ := rep_spec h
  rw [cls_irr_self ha _ hi hN, ht]

def UnramifiedTwistClass₂ (ha : ArtinGalois.EL.WDa) (z : ℂ) (c : x.W → ℂ) : VirtualWeilClass x := if h : c ∈ IrreducibleTraces x then cls ha (weilDeligneNormTwist (rep h) z) else 0

def twC (ha : ArtinGalois.EL.WDa) (z : ℂ) (f : VirtualWeilClass x) : VirtualWeilClass x := f.sum fun c a => a • UnramifiedTwistClass₂ ha z c

theorem classTwist_add (ha : ArtinGalois.EL.WDa) (z : ℂ) (f g : VirtualWeilClass x) : twC ha z (f + g) = twC ha z f + twC ha z g := by
  unfold twC; rw [Finsupp.sum_add_index'] <;> intros <;> simp [add_smul]

theorem classTwist_single (ha : ArtinGalois.EL.WDa) (z : ℂ) (c : x.W → ℂ) (a : ℤ) : twC ha z (Finsupp.single c a) = a • UnramifiedTwistClass₂ ha z c := by
  unfold twC; rw [Finsupp.sum_single_index]; simp

theorem classTwist_neg (ha : ArtinGalois.EL.WDa) (z : ℂ) (f : VirtualWeilClass x) : twC ha z (-f) = - twC ha z f := by
  have := classTwist_add ha z f (-f)
  rw [add_neg_cancel] at this
  have h0 : twC ha z (0 : VirtualWeilClass x) = 0 := by simp [twC]
  rw [h0] at this; exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem classTwist_sum (ha : ArtinGalois.EL.WDa) (z : ℂ) {k : ℕ} (f : Fin k → VirtualWeilClass x) : twC ha z (∑ i, f i) = ∑ i, twC ha z (f i) := by
  induction k with
  | zero => simp [twC]
  | succ k ih => rw [Fin.sum_univ_succ, Fin.sum_univ_succ, classTwist_add, ih]

theorem cls_tw (ha : ArtinGalois.EL.WDa) (z : ℂ) {n m : ℕ} (V : WD x n) (U : WD x m)
    (h : U.tr = fun w => LocalCorrespondence.LF.nrm z w * V.tr w) : cls ha U = twC ha z (cls ha V) := by
  obtain ⟨k, d, W, hW, hV⟩ := (ha x).2.1 n V
  rw [cls_eq_sum ha V W hW hV, classTwist_sum]
  simp only [classTwist_single, one_smul]
  have hmem : ∀ i, (W i).tr ∈ IrreducibleTraces x := fun i => ⟨_, W i, (hW i).1, (hW i).2, rfl⟩
  have e : ∀ i, UnramifiedTwistClass₂ ha z (W i).tr = cls ha (weilDeligneNormTwist (rep (hmem i)) z) := fun i => by rw [UnramifiedTwistClass₂, dif_pos (hmem i)]
  simp only [e]
  have := cls_sums' ha (ι := Unit) (fun _ => U) (fun i => weilDeligneNormTwist (rep (hmem i)) z) (by
    simp only [Finset.univ_unique, Finset.sum_singleton, norm_twist_trace, (rep_spec (hmem _)).2.2]
    rw [h, hV]; funext w; simp [Finset.mul_sum, Finset.sum_apply])
  simpa using this

def TwistedTensorClass (ha : ArtinGalois.EL.WDa) (z : ℂ) (c c' : x.W → ℂ) : VirtualWeilClass x :=
  if h : c ∈ IrreducibleTraces x ∧ c' ∈ IrreducibleTraces x then cls ha (weilDeligneNormTwist (Classical.choose (exists_isTensor₂ (rep h.1) (rep h.2))) z) else 0

def VirtualTwistedTensor (ha : ArtinGalois.EL.WDa) (z : ℂ) (f g : VirtualWeilClass x) : VirtualWeilClass x := f.sum fun c a => g.sum fun c' b => (a * b) • TwistedTensorClass ha z c c'

theorem class_Pz_add_left (ha : ArtinGalois.EL.WDa) (z : ℂ) (f f' g : VirtualWeilClass x) : VirtualTwistedTensor ha z (f + f') g = VirtualTwistedTensor ha z f g + VirtualTwistedTensor ha z f' g := by
  unfold VirtualTwistedTensor; rw [Finsupp.sum_add_index'] <;> intros
  · simp
  · rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun _ _ => by rw [add_mul, add_smul]

theorem class_Pz_add_right (ha : ArtinGalois.EL.WDa) (z : ℂ) (f g g' : VirtualWeilClass x) : VirtualTwistedTensor ha z f (g + g') = VirtualTwistedTensor ha z f g + VirtualTwistedTensor ha z f g' := by
  unfold VirtualTwistedTensor; rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun c _ => ?_
  rw [Finsupp.sum_add_index'] <;> intros
  · simp
  · rw [mul_add, add_smul]

theorem class_Pz_single_single (ha : ArtinGalois.EL.WDa) (z : ℂ) (c c' : x.W → ℂ) (a b : ℤ) :
    VirtualTwistedTensor ha z (Finsupp.single c a) (Finsupp.single c' b) = (a * b) • TwistedTensorClass ha z c c' := by
  unfold VirtualTwistedTensor; rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp

theorem class_Pz_zero_left (ha : ArtinGalois.EL.WDa) (z : ℂ) (g : VirtualWeilClass x) : VirtualTwistedTensor ha z 0 g = 0 := by simp [VirtualTwistedTensor]
theorem class_Pz_zero_right (ha : ArtinGalois.EL.WDa) (z : ℂ) (f : VirtualWeilClass x) : VirtualTwistedTensor ha z f 0 = 0 := by simp [VirtualTwistedTensor]

theorem class_Pz_sum_left (ha : ArtinGalois.EL.WDa) (z : ℂ) {k : ℕ} (f : Fin k → VirtualWeilClass x) (g : VirtualWeilClass x) :
    VirtualTwistedTensor ha z (∑ i, f i) g = ∑ i, VirtualTwistedTensor ha z (f i) g := by
  induction k with
  | zero => simp [class_Pz_zero_left]
  | succ k ih => rw [Fin.sum_univ_succ, Fin.sum_univ_succ, class_Pz_add_left, ih]

theorem class_Pz_sum_right (ha : ArtinGalois.EL.WDa) (z : ℂ) {k : ℕ} (f : VirtualWeilClass x) (g : Fin k → VirtualWeilClass x) :
    VirtualTwistedTensor ha z f (∑ i, g i) = ∑ i, VirtualTwistedTensor ha z f (g i) := by
  induction k with
  | zero => simp [class_Pz_zero_right]
  | succ k ih => rw [Fin.sum_univ_succ, Fin.sum_univ_succ, class_Pz_add_right, ih]

theorem class_Pz_neg_left (ha : ArtinGalois.EL.WDa) (z : ℂ) (f g : VirtualWeilClass x) : VirtualTwistedTensor ha z (-f) g = - VirtualTwistedTensor ha z f g := by
  have := class_Pz_add_left ha z f (-f) g
  rw [add_neg_cancel, class_Pz_zero_left] at this; exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem class_Pz_neg_right (ha : ArtinGalois.EL.WDa) (z : ℂ) (f g : VirtualWeilClass x) : VirtualTwistedTensor ha z f (-g) = - VirtualTwistedTensor ha z f g := by
  have := class_Pz_add_right ha z f g (-g)
  rw [add_neg_cancel, class_Pz_zero_right] at this; exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem class_twisted_tensor (ha : ArtinGalois.EL.WDa) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (z : ℂ) {n m l : ℕ} (V : WD x n) (V' : WD x m) (T : WD x l)
    (h : T.tr = fun w => LocalCorrespondence.LF.nrm z w * (V.tr w * V'.tr w)) : cls ha T = VirtualTwistedTensor ha z (cls ha V) (cls ha V') := by
  obtain ⟨k, d, W, hW, hV⟩ := (ha x).2.1 n V
  obtain ⟨k', d', W', hW', hV'⟩ := (ha x).2.1 m V'
  rw [cls_eq_sum ha V W hW hV, cls_eq_sum ha V' W' hW' hV', class_Pz_sum_left]
  simp only [class_Pz_sum_right, class_Pz_single_single, one_mul, one_smul]
  have hmem : ∀ i, (W i).tr ∈ IrreducibleTraces x := fun i => ⟨_, W i, (hW i).1, (hW i).2, rfl⟩
  have hmem' : ∀ j, (W' j).tr ∈ IrreducibleTraces x := fun j => ⟨_, W' j, (hW' j).1, (hW' j).2, rfl⟩
  let R : Fin k × Fin k' → Σ p, WD x p := fun ij =>
    ⟨_, weilDeligneNormTwist (Classical.choose (exists_isTensor₂ (rep (hmem ij.1)) (rep (hmem' ij.2)))) z⟩
  have e : ∀ i j, TwistedTensorClass ha z (W i).tr (W' j).tr = cls ha (R (i, j)).2 := fun i j => by
    rw [TwistedTensorClass, dif_pos ⟨hmem i, hmem' j⟩]
  simp only [e]
  rw [← Finset.sum_product' (f := fun i j => cls ha (R (i, j)).2)]
  have hRtr : ∀ ij, (R ij).2.tr = fun w => LocalCorrespondence.LF.nrm z w * ((W ij.1).tr w * (W' ij.2).tr w) := by
    intro ij
    simp only [R, norm_twist_trace]
    have ht := hR.2.2.2.1 x _ _ _ _ _ _ (Classical.choose_spec (exists_isTensor₂ (rep (hmem ij.1)) (rep (hmem' ij.2))))
    rw [ht, (rep_spec (hmem ij.1)).2.2, (rep_spec (hmem' ij.2)).2.2]; rfl
  have := cls_sums' ha (ι := Unit) (fun _ => T) (fun ij => (R ij).2) (by
    simp only [Finset.univ_unique, Finset.sum_singleton, hRtr]
    rw [h, hV, hV']; funext w
    simp only [Finset.sum_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm)
  simpa using this

theorem rho_det_ne {n : ℕ} (V : WD x n) (w : x.W) : (V.ρ w).det ≠ 0 := by
  have : (V.ρ w).det * (V.ρ w⁻¹).det = 1 := by rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, det_one]
  exact left_ne_zero_of_mul_eq_one this

theorem det_of_tr (ha : ArtinGalois.EL.WDa) {n m : ℕ} (V : WD x n) (U : WD x m) (h : V.tr = U.tr) (w : x.W) :
    (V.ρ w).det = (U.ρ w).det := by
  obtain ⟨e, hj⟩ := exists_isTwist_one_of_trace_eq ha V U h
  subst e
  rw [det_of_isTwist hj w]; simp

def determinantCharacterOfTrace (c : x.W → ℂ) (w : x.W) : ℂ := if h : c ∈ IrreducibleTraces x then ((rep h).ρ w).det else 1

theorem detCharacter_ne_zero₂ (c : x.W → ℂ) (w : x.W) : determinantCharacterOfTrace c w ≠ 0 := by
  unfold determinantCharacterOfTrace; split_ifs; · exact rho_det_ne _ w
  · exact one_ne_zero

def ClassDet (f : VirtualWeilClass x) (w : x.W) : ℂ := f.prod fun c a => determinantCharacterOfTrace c w ^ a

theorem classDet_add (f g : VirtualWeilClass x) (w : x.W) : ClassDet (f + g) w = ClassDet f w * ClassDet g w := by
  unfold ClassDet; rw [Finsupp.prod_add_index'] <;> intros
  · simp
  · exact zpow_add₀ (detCharacter_ne_zero₂ _ w) _ _

theorem classDet_zero (w : x.W) : ClassDet (0 : VirtualWeilClass x) w = 1 := by simp [ClassDet]

theorem classDet_neg (f : VirtualWeilClass x) (w : x.W) : ClassDet (-f) w = (ClassDet f w)⁻¹ := by
  have := classDet_add f (-f) w
  rw [add_neg_cancel, classDet_zero] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

theorem classDet_single (c : x.W → ℂ) (a : ℤ) (w : x.W) : ClassDet (Finsupp.single c a) w = determinantCharacterOfTrace c w ^ a := by
  unfold ClassDet; rw [Finsupp.prod_single_index]; simp

theorem classDet_sum {k : ℕ} (f : Fin k → VirtualWeilClass x) (w : x.W) : ClassDet (∑ i, f i) w = ∏ i, ClassDet (f i) w := by
  induction k with
  | zero => simp [classDet_zero]
  | succ k ih => rw [Fin.sum_univ_succ, Fin.prod_univ_succ, classDet_add, ih]

theorem cls_det (ha : ArtinGalois.EL.WDa) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hL : ArtinGalois.WeilDeligneLocalFacts.DirectSumDetLFactor) {n : ℕ} (V : WD x n) (w : x.W) :
    (V.ρ w).det = ClassDet (cls ha V) w := by
  obtain ⟨k, d, W, hW, hV⟩ := (ha x).2.1 n V
  obtain ⟨S, hS⟩ := WeilDeligneDictionary.exSum x (Fin k) d W 0
  have htS := (hR.2.2.1 x k _ d W 0 S hS).2
  simp only [Pi.zero_apply] at htS
  rw [cls_eq_sum ha V W hW hV, classDet_sum, det_of_tr ha V S (by rw [hV, htS]; funext w; simp [Finset.sum_apply, nrm_zero]),
    (hL x k _ d W S hS).1 w]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmem : (W i).tr ∈ IrreducibleTraces x := ⟨_, W i, (hW i).1, (hW i).2, rfl⟩
  rw [classDet_single, zpow_one, determinantCharacterOfTrace, dif_pos hmem, det_of_tr ha (W i) (rep hmem) (rep_spec hmem).2.2.symm]

theorem classTrace_class_one (ha : ArtinGalois.EL.WDa) {n : ℕ} (V : WD x n) : trC (cls ha V) 1 = n := by
  rw [classTrace_class]; simp [WD.tr]

end ops
end ArtinGaloisProofs.WeilDeligneLocalComparison
