import Gln.ArtinConjecture.AllFields.GaloisPoints.TangentDimension
import Gln.ArtinConjecture.AllFields.GaloisPoints.NonSpanningLocus
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YDeep2
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}

section
variable {R k : Type} [CommRing R] [CommRing k] {f : R →+* k} {d : R → k}

theorem der_zero (ha : ∀ x y, d (x + y) = d x + d y) : d 0 = 0 := by simpa using ha 0 0
theorem der_one (hm : ∀ x y, d (x * y) = f x * d y + f y * d x) : d 1 = 0 := by simpa using hm 1 1
theorem der_neg (ha : ∀ x y, d (x + y) = d x + d y) (x : R) : d (-x) = - d x :=
  eq_neg_of_add_eq_zero_left (by rw [← ha, neg_add_cancel, der_zero ha])
theorem der_sub (ha : ∀ x y, d (x + y) = d x + d y) (x y : R) : d (x - y) = d x - d y := by
  rw [sub_eq_add_neg, ha, der_neg ha, ← sub_eq_add_neg]
theorem der_sum (ha : ∀ x y, d (x + y) = d x + d y) {ι : Type} (s : Finset ι) (F : ι → R) :
    d (∑ i ∈ s, F i) = ∑ i ∈ s, d (F i) := map_sum (AddMonoidHom.mk' d ha) F s
theorem der_prod (hm : ∀ x y, d (x * y) = f x * d y + f y * d x) {ι : Type} (s : Finset ι) (F : ι → R)
    (h : ∀ i ∈ s, d (F i) = 0) : d (∏ i ∈ s, F i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using der_one hm
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hm, h a (by simp), ih fun i hi => h i (by simp [hi]), mul_zero, mul_zero, add_zero]

variable (hd : d ∈ Der f (∅ : Set R)) {T : Fin n → R} (hT : ∀ j, d (T j) = 0)
include hd hT
theorem der_cst (i a l : Fin (n + 1)) : d (cst T i a l) = 0 :=
  der_prod hd.2.1 _ _ fun j _ => by split_ifs <;> first | exact hT j | exact der_one hd.2.1

theorem derivation_map_twistedMul (A B : Mat n R) :
    (triangularAlgebraMul T A B).map d = triangularAlgebraMul (f ∘ T) (A.map d) (B.map f) + triangularAlgebraMul (f ∘ T) (A.map f) (B.map d) := by
  ext i l
  simp only [Matrix.map_apply, orderMul_apply, Matrix.add_apply, der_sum hd.1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hd.2.1, hd.2.1, der_cst hd hT, map_mul, map_cst]
  ring

omit hT

def Inv (f : R →+* k) (d : R → k) (T : Fin n → R) (m : Mat n k) (y : Mat n R) : Prop :=
  y.map d = algebraCommutator (f ∘ T) m (y.map f)

variable {m : Mat n k} {A B : Mat n R}

omit hd in
theorem algebraCommutator_twistedMul (t : Fin n → k) (m A B : Mat n k) :
    algebraCommutator t m (triangularAlgebraMul t A B) = triangularAlgebraMul t (algebraCommutator t m A) B + triangularAlgebraMul t A (algebraCommutator t m B) := by
  have hs (a b c : Mat n k) : triangularAlgebraMul t (a - b) c = triangularAlgebraMul t a c - triangularAlgebraMul t b c := by
    rw [eq_sub_iff_add_eq, ← add_orderMul, sub_add_cancel]
  have ht (a b c : Mat n k) : triangularAlgebraMul t a (b - c) = triangularAlgebraMul t a b - triangularAlgebraMul t a c := by
    rw [eq_sub_iff_add_eq, ← orderMul_add, sub_add_cancel]
  simp only [algebraCommutator, hs, ht, orderMul_assoc]
  abel

include hT in
theorem Inv.mul (a : Inv f d T m A) (c : Inv f d T m B) : Inv f d T m (triangularAlgebraMul T A B) := by
  unfold Inv at *
  rw [derivation_map_twistedMul hd hT, a, c, map_orderMul, algebraCommutator_twistedMul]

theorem inv_one : Inv f d T m 1 := by
  unfold Inv
  ext i l
  rcases eq_or_ne i l with rfl | e <;> simp [algebraCommutator, der_zero hd.1, der_one hd.2.1, *]

theorem Inv.add (a : Inv f d T m A) (c : Inv f d T m B) : Inv f d T m (A + B) := by
  unfold Inv at *
  rw [Matrix.map_add _ (map_add f), Matrix.map_add _ hd.1, a, c]
  simp only [algebraCommutator, orderMul_add, add_orderMul]; abel

theorem Inv.sub (a : Inv f d T m A) (c : Inv f d T m B) : Inv f d T m (A - B) := by
  unfold Inv at *
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_sub _ (der_sub hd.1), a, c]
  have hs (x y z : Mat n k) : triangularAlgebraMul (f ∘ T) (x - y) z = triangularAlgebraMul (f ∘ T) x z - triangularAlgebraMul (f ∘ T) y z := by
    rw [eq_sub_iff_add_eq, ← add_orderMul, sub_add_cancel]
  have ht (x y z : Mat n k) : triangularAlgebraMul (f ∘ T) x (y - z) = triangularAlgebraMul (f ∘ T) x y - triangularAlgebraMul (f ∘ T) x z := by
    rw [eq_sub_iff_add_eq, ← orderMul_add, sub_add_cancel]
  simp only [algebraCommutator, hs, ht]; abel

theorem Inv.smul {r : R} (hr : d r = 0) (a : Inv f d T m A) : Inv f d T m (r • A) := by
  unfold Inv at *
  have e1 : (r • A).map d = f r • A.map d := by ext i l; simp [hd.2.1, hr]
  have e2 : (r • A).map f = f r • A.map f := by ext i l; simp
  rw [e1, e2, a]
  simp only [algebraCommutator, orderMul_smul, smul_orderMul, smul_sub]

include hT in
theorem inv_orderPolyShift {η : Fin (n + 1) → R} (hη : ∀ i, d (η i) = 0) (a : Inv f d T m A) : Inv f d T m (orderPolyShift T η A) := by
  have a1 := a.sub hd (inv_one (T := T) (m := m) hd)
  have pw (i : ℕ) : Inv f d T m (opow T (A - 1) i) := by
    induction i with
    | zero => rw [opow_zero]; exact inv_one hd
    | succ i ih => rw [opow_succ]; exact ih.mul hd hT a1
  classical
  rw [orderPolyShift]
  induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction_on with
  | empty =>
    unfold Inv; ext i l; simp [algebraCommutator, der_zero hd.1]
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact ((pw _).smul hd (hη i)).add hd ih

end

variable (z : Point (Y n b S))

theorem isFlagged_universalPoint : IsFlagged S (Y n b S) (upt n b S) := (isLocPt_universalPoint n b S).toIsPt.toIsFlagged

theorem isCont_twistedMul₂ {A R T : Type} [CommRing A] [TopologicalSpace T] [CommRing R] [Algebra A R] (t : Fin n → R)
    {X X' : T → Mat n R} (h : ∀ i l, IsCont A fun g => X g i l) (h' : ∀ i l, IsCont A fun g => X' g i l) (i l : Fin (n + 1)) :
    IsCont A fun g => triangularAlgebraMul t (X g) (X' g) i l := by
  simp only [orderMul_apply]
  exact IsCont.sum Finset.univ fun a _ => ((IsCont.const _).mul (h i a)).mul (h' a l)

theorem cont_loc (v : F.Prime) (i l : Fin (n + 1)) : IsCont (Y n b S) fun g => ((upt n b S).loc v g).y i l := by
  simp only [GPt.loc, unipotentConj, groupMul_y_eq_algebraMul]
  exact isCont_twistedMul₂ (upt n b S).t (X := fun g => triangularAlgebraMul (upt n b S).t (ArtinAllFields.Gal.uinv (upt n b S).t ((upt n b S).k v)) ((upt n b S).x g).y)
    (X' := fun _ => (upt n b S).k v)
    (isCont_twistedMul₂ (upt n b S).t (X := fun _ => ArtinAllFields.Gal.uinv (upt n b S).t ((upt n b S).k v)) (X' := fun g => ((upt n b S).x g).y)
      (fun _ _ => IsCont.const _) isFlagged_universalPoint.cont_y) (fun _ _ => IsCont.const _) i l

theorem loc_mul (v : F.Prime) (g g' : F.G) :
    (upt n b S).loc v (g * g') = groupLaw₂ (upt n b S).t ((upt n b S).loc v g) ((upt n b S).loc v g') := by
  simp only [GPt.loc, isFlagged_universalPoint.mul, (isFlagged_universalPoint.uni v).uconj_gmul_distrib]

theorem loc_one (v : F.Prime) : (upt n b S).loc v 1 = 1 := by
  simp only [GPt.loc, isFlagged_universalPoint.one, (isFlagged_universalPoint.uni v).uconj_one]

theorem pt_loc (v : F.Prime) (g : F.G) : z.pt.loc v g = ((upt n b S).loc v g).map z.f := GPt.loc_map ..
theorem pt_loc_y (v : F.Prime) (g : F.G) : (z.pt.loc v g).y = ((upt n b S).loc v g).y.map z.f := by rw [pt_loc]; rfl
theorem pt_t : z.pt.t = z.f ∘ (upt n b S).t := rfl
theorem pt_δ (v : F.Prime) (i : Fin (n + 1)) (g : F.G) : z.pt.δ v i g = z.f ((upt n b S).δ v i g) := GPt.δ_map ..

def tan (v : F.Prime) : ((Y n b S → z.k) × (F.Prime → Mat n z.k)) →ₗ[z.k] F.G → Mat n z.k where
  toFun x g := ((upt n b S).loc v g).y.map x.1 - algebraCommutator z.pt.t (x.2 v) (z.pt.loc v g).y
  map_add' x y := by
    funext g; ext i l
    simp only [algebraCommutator, Prod.fst_add, Prod.snd_add, Pi.add_apply, orderMul_add, add_orderMul, Matrix.sub_apply, Matrix.add_apply,
      Matrix.map_apply]
    ring
  map_smul' r x := by
    funext g; ext i l
    simp only [algebraCommutator, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, orderMul_smul, smul_orderMul, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, RingHom.id_apply]
    ring

variable {z}
set_option maxHeartbeats 400000

theorem tan_apply (v : F.Prime) (x : (Y n b S → z.k) × (F.Prime → Mat n z.k)) (g : F.G) :
    tan z v x g = ((upt n b S).loc v g).y.map x.1 - algebraCommutator z.pt.t (x.2 v) (z.pt.loc v g).y := rfl

theorem p_eq_zero (hp : (p : Y n b S) ∈ z.ker) : (p : z.k) = 0 := by simpa using hp

theorem tan_cont (hp : (p : Y n b S) ∈ z.ker) {x : (Y n b S → z.k) × (F.Prime → Mat n z.k)}
    {s : Set (Y n b S)} (hd : x.1 ∈ Der z.f s) (v : F.Prime) (i l : Fin (n + 1)) :
    IsCont (Y n b S) fun g => tan z v x g i l := by
  have c1 : IsCont (Y n b S) fun g => x.1 (((upt n b S).loc v g).y i l) :=
    isCont_der (p := p) (R := z.k) ((p_eq_zero hp).symm ▸ .zero) hd (cont_loc v i l)
  have c2 (i l : Fin (n + 1)) : IsCont (Y n b S) fun g => (z.pt.loc v g).y i l := by
    simp only [pt_loc_y, Matrix.map_apply]
    exact (cont_loc v i l).algebraMap z.k
  simp only [tan_apply, algebraCommutator, Matrix.sub_apply, Matrix.map_apply]
  exact c1.sub ((isCont_twistedMul₂ z.pt.t (X := fun _ => x.2 v) (X' := fun g => (z.pt.loc v g).y) (fun _ _ => IsCont.const _) c2 i l).sub
    (isCont_twistedMul₂ z.pt.t (X := fun g => (z.pt.loc v g).y) (X' := fun _ => x.2 v) c2 (fun _ _ => IsCont.const _) i l))

theorem tan_mul {x : (Y n b S → z.k) × (F.Prime → Mat n z.k)} (hd : x.1 ∈ Der z.f (∅ : Set (Y n b S)))
    (hT : ∀ j, x.1 ((upt n b S).t j) = 0) (v : F.Prime) (g g' : F.G) :
    tan z v x (g * g') = triangularAlgebraMul z.pt.t (tan z v x g) (z.pt.loc v g').y + triangularAlgebraMul z.pt.t (z.pt.loc v g).y (tan z v x g') := by
  have hs (a b c : Mat n z.k) : triangularAlgebraMul z.pt.t (a - b) c = triangularAlgebraMul z.pt.t a c - triangularAlgebraMul z.pt.t b c := by
    rw [eq_sub_iff_add_eq, ← add_orderMul, sub_add_cancel]
  have ht (a b c : Mat n z.k) : triangularAlgebraMul z.pt.t a (b - c) = triangularAlgebraMul z.pt.t a b - triangularAlgebraMul z.pt.t a c := by
    rw [eq_sub_iff_add_eq, ← orderMul_add, sub_add_cancel]
  simp only [tan_apply, pt_loc_y, loc_mul, groupMul_y_eq_algebraMul, map_orderMul, derivation_map_twistedMul hd hT, ← pt_t, algebraCommutator_twistedMul, hs, ht]
  abel

theorem tan_one {x : (Y n b S → z.k) × (F.Prime → Mat n z.k)} (hd : x.1 ∈ Der z.f (∅ : Set (Y n b S))) (v : F.Prime) :
    tan z v x 1 = 0 := by
  rw [tan_apply, pt_loc_y, loc_one]
  ext i l
  rcases eq_or_ne i l with rfl | e <;> simp [algebraCommutator, der_zero hd.1, der_one hd.2.1, *]

theorem tan_eq_zero_of_gen (hp : (p : Y n b S) ∈ z.ker) {x : (Y n b S → z.k) × (F.Prime → Mat n z.k)}
    (hd : x.1 ∈ Der z.f (∅ : Set (Y n b S))) (hT : ∀ j, x.1 ((upt n b S).t j) = 0) (v : F.Prime) (hv : Deep v)
    (hφ : tan z v x (frob v) = 0) (hτ : tan z v x (tau v) = 0) : ∀ g ∈ Dec v, tan z v x g = 0 := by
  have inv {g : F.G} (h : tan z v x g = 0) : tan z v x g⁻¹ = 0 := by
    have e := tan_mul hd hT v g g⁻¹
    rw [mul_inv_cancel, tan_one hd, h, zero_orderMul, zero_add] at e
    have one : triangularAlgebraMul z.pt.t (z.pt.loc v g⁻¹).y (z.pt.loc v g).y = 1 := by
      rw [pt_loc_y, pt_loc_y, pt_t, ← map_orderMul, ← groupMul_y_eq_algebraMul, ← loc_mul, inv_mul_cancel, loc_one]
      simp
    have := congrArg (triangularAlgebraMul z.pt.t (z.pt.loc v g⁻¹).y) e
    rw [orderMul_zero, ← orderMul_assoc, one, one_orderMul] at this
    exact this.symm
  let H : Subgroup F.G :=
    { carrier := {g | tan z v x g = 0}
      mul_mem' := fun {g g'} a c => by
        show tan z v x (g * g') = 0
        rw [tan_mul hd hT, a, c, zero_orderMul, orderMul_zero, add_zero]
      one_mem' := tan_one hd v
      inv_mem' := inv }
  have hc : IsClosed (H : Set F.G) := by
    have : (H : Set F.G) = ⋂ i, ⋂ l, {g | tan z v x g i l = 0} := by
      ext g; simp [H, ← Matrix.ext_iff]
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun l => (tan_cont hp hd v i l).isClosed_zero
  intro g hg
  have key : v.place.D ⊓ F.G ≤ H.map F.G.subtype :=
    (Deep.marked hv).toIsOver.D_le (H := H.map F.G.subtype) (F.K.isClosed.isClosedMap_subtype_val (H : Set F.G) hc)
      ⟨tau v, hτ, rfl⟩ ⟨frob v, hφ, rfl⟩
  obtain ⟨g', hg', e⟩ := key ⟨Subgroup.mem_subgroupOf.1 hg, g.2⟩
  obtain rfl : g' = g := Subtype.ext e
  exact hg'

end ArtinAllFieldsProofs.YDeep2
