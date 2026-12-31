import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.BlockSpace
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Blocks
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.AdjoinEquations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmoothAdjoinEquations
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {k b : ℕ}

abbrev U' (O : Type) [CommRing O] (D : Setting p) (k : ℕ) := 𝒰 O D.K (k + k + 1)

variable (O D k) in
def cc (e : ℕ) : U' O D k := (p : U' O D k) ^ (e + 1) * ∏ j, (uS O D.K (k + k + 1)).t j
variable (O D k) in
def ep (e : ℕ) (v : WildPrime D.K) : U' O D k := if up v.1 then cc O D k e else -cc O D k e
variable (O D k) in
def MM (v : WildPrime D.K) (g : Dec v.1) : Mat (k + k + 1) (U' O D k) :=
  toMat (uS O D.K (k + k + 1)).t (fl (up v.1) ((uS O D.K (k + k + 1)).c v g).y)
variable (O D k) in
def eqs (e : ℕ) : Set (U' O D k) :=
  {r | ∃ v ∈ DistinguishedWildPrimes D, ∃ g i j, r = qm (ep O D k e v) (MM O D k v g) i j}

variable {J 𝔶 : Ideal (U' O D k)}

theorem fn_sum {R : Type} [CommRing R] {B : Type} [CommRing B] {φ : R →+* B} {K : Ideal R} {l : R → B}
    (F : ArtinAllFields.EF.Smo.Fn φ K l) {ι : Type} (s : Finset ι) (x : ι → R) (m : ∀ i, x i ∈ K) :
    l (∑ i ∈ s, x i) = ∑ i ∈ s, l (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.mul 0 0 K.zero_mem
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, F.add _ (m a) _ (sum_mem fun i _ => m i), ih]

theorem isCNL_quotient_of_nice₂ (U : IsUnobstructed₃ 𝔶 S) (h : (RankInduction₂.blk D b).At 𝔶) (N : Nice ((RankInduction₂.blk D b).locus 𝔶 S) J 𝔶) : IsCNL (U' O D k ⧸ J) :=
  have := U.isCompleteNoetherianLocal_locus h
  ArtinAllFields.EF.Smo.isCompleteNoetherianLocal_quotient_of_le N.ge le_rfl N.prime

theorem loc_le_comap (U : IsUnobstructed₃ 𝔶 S) (h : (RankInduction₂.blk D b).At 𝔶) (N : Nice ((RankInduction₂.blk D b).locus 𝔶 S) J 𝔶) :
    (RankInduction₂.blk D b).loc O (k + k + 1) ≤ RingHom.ker ((Ideal.Quotient.mkₐ O J).comp (toLoc O D.K (k + k + 1))) := fun r m =>
  Ideal.Quotient.eq_zero_iff_mem.2 ((U.nice_all h N).ge ((U.smooth_loc N.prime (U.nice_all h N).ge N.le).le m))

theorem y_out (U : IsUnobstructed₃ 𝔶 S) (h : (RankInduction₂.blk D b).At 𝔶) (N : Nice ((RankInduction₂.blk D b).locus 𝔶 S) J 𝔶) {v : WildPrime D.K} {g i l}
    (o : Out (up v.1) i l) : ((uS O D.K (k + k + 1)).c v g).y i l ∈ J :=
  (U.nice_all h N).ge (Ideal.mem_sup_right (Cond.Eqn.tri v g i l o).mem)

theorem fl_entry_mem_of_lt (U : IsUnobstructed₃ 𝔶 S) (h : (RankInduction₂.blk D b).At 𝔶) (N : Nice ((RankInduction₂.blk D b).locus 𝔶 S) J 𝔶) {v : WildPrime D.K} {g}
    {i l : Fin (k + k + 1 + 1)} (o : l.1 < i.1) : fl (up v.1) ((uS O D.K (k + k + 1)).c v g).y i l ∈ J := by
  cases u : up v.1
  · simpa [fl] using y_out U h N (show Out (up v.1) l i by simp [u, Out]; omega)
  · simpa [fl] using y_out U h N (show Out (up v.1) i l by simp [u, Out]; omega)

theorem cc_notMem {e : ℕ} (q : J.IsPrime) (h0 : (p : U' O D k) ∉ J) (ht : ∀ j, (uS O D.K (k + k + 1)).t j ∉ J) :
    cc O D k e ∉ J := fun m => (q.mem_or_mem m).elim (fun m => h0 (q.mem_of_pow_mem _ m))
      fun m => (Ideal.IsPrime.prod_mem_iff.1 m).elim fun j a => ht j a.2

theorem ep_mul_self (e : ℕ) (v : WildPrime D.K) : ep O D k e v * ep O D k e v = cc O D k e * cc O D k e := by
  unfold ep; split_ifs <;> simp

section Tangent
set_option maxHeartbeats 800000
variable {e : ℕ} (U : IsUnobstructed₃ 𝔶 S) (h : (RankInduction₂.blk D b).At 𝔶) (N : Nice ((RankInduction₂.blk D b).locus 𝔶 S) J 𝔶) (hb : b + 2 * D.b ≤ k)
  (h0 : (p : U' O D k) ∉ J) (ht : ∀ j, (uS O D.K (k + k + 1)).t j ∉ J) (hq : eqs O D k e ⊆ J)
include U h N hq h0 ht

theorem eps_ne (v : WildPrime D.K) : Ideal.Quotient.mk J (ep O D k e v) ≠ 0 := fun z =>
  cc_notMem N.prime h0 ht (Ideal.Quotient.eq_zero_iff_mem.1 (by
    unfold ep at z; split_ifs at z
    · exact z
    · rwa [map_neg, neg_eq_zero] at z))

theorem halves {v : WildPrime D.K} (hv : v ∈ DistinguishedWildPrimes D) (g : Dec v.1) :
    bl ((MM O D k v g).map (Ideal.Quotient.mk J)) hi lo = 0 ∧
    bl ((MM O D k v g).map (Ideal.Quotient.mk J)) lo lo + Ideal.Quotient.mk J (ep O D k e v) • bl ((MM O D k v g).map (Ideal.Quotient.mk J)) lo hi
      = bl ((MM O D k v g).map (Ideal.Quotient.mk J)) hi hi := by
  have := Ideal.Quotient.noZeroDivisors J (hI := N.prime)
  have z : bl ((MM O D k v g).map (Ideal.Quotient.mk J)) hi lo = 0 := by
    ext i j
    have o : (lo j).1 < (hi i).1 := by rw [lo_val, hi_val]; omega
    simp only [submatrix_apply, Matrix.map_apply, Matrix.zero_apply, MM, toMat_apply, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 (fl_entry_mem_of_lt U h N o), mul_zero]
  refine ⟨z, Matrix.ext fun i j => ?_⟩
  have q : Ideal.Quotient.mk J (qm (ep O D k e v) (MM O D k v g) i j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (hq ⟨v, hv, g, i, j, rfl⟩)
  have z' := congrFun₂ z i j
  simp only [submatrix_apply, Matrix.map_apply, Matrix.zero_apply] at z'
  simp only [qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, submatrix_apply, smul_eq_mul, map_sub, map_add, map_mul, z'] at q
  simp only [Matrix.add_apply, Matrix.smul_apply, submatrix_apply, Matrix.map_apply, smul_eq_mul]
  refine (mul_left_cancel₀ (eps_ne U h N h0 ht hq v) ?_).symm
  linear_combination q

include hb in
theorem exists_move {I : Ideal (U' O D k)} [IsCNL (U' O D k ⧸ I)] (l : I ≤ (RankInduction₂.blk D b).locus 𝔶 S)
    (sl : sols O (k + k + 1) S ≤ I) (m : I ⊔ .span (eqs O D k e) ≤ J) {lf : U' O D k → U' O D k ⧸ J}
    (F : ArtinAllFields.EF.Smo.Fn (Ideal.Quotient.mk J) (I ⊔ .span (eqs O D k e)) lf) (z : ∀ x ∈ I, lf x = 0) :
    ∃ u ≠ 0, ∃ d, ArtinAllFields.EF.Smo.Der (Ideal.Quotient.mk J) d ∧ (∀ a, d (blockMap O D (k + k + 1) b a) = 0) ∧ (∀ x ∈ I, d x = 0) ∧
      ∀ x ∈ I ⊔ Ideal.span (eqs O D k e), d x = u * lf x := by
  have q := N.prime
  have := isCNL_quotient_of_nice₂ U h N
  have := Ideal.Quotient.noZeroDivisors J (hI := q)
  have := Ideal.Quotient.nontrivial_iff.2 q.ne_top
  have : IsLocalHom (Ideal.Quotient.mkₐ O J) := FlaggedLoci.local_mk J
  set φ := Ideal.Quotient.mk J
  set P := uS O D.K (k + k + 1)
  let L (v : WildPrime D.K) (g : Dec v.1) : Mat k (U' O D k ⧸ J) :=
    if v ∈ DistinguishedWildPrimes D then .of fun i j => lf (qm (ep O D k e v) (MM O D k v g) i j) else 0
  let Zb (v : WildPrime D.K) (g : Dec v.1) : Mat (k + k + 1) (U' O D k ⧸ J) := .of fun a c =>
    if w : a.1 ≤ k ∧ k + 1 ≤ c.1 then -L v g ⟨a, by omega⟩ ⟨c - (k + 1), by omega⟩ else 0
  have Zll (v g) : bl (Zb v g) lo lo = 0 := Matrix.ext fun i j => dif_neg fun w => by have := lo_val j; omega
  have Zhl (v g) : bl (Zb v g) hi lo = 0 := Matrix.ext fun i j => dif_neg fun w => by have := lo_val j; omega
  have Zhh (v g) : bl (Zb v g) hi hi = 0 := Matrix.ext fun i j => dif_neg fun w => by have := hi_val i; omega
  have Zlh (v g) : bl (Zb v g) lo hi = -L v g := Matrix.ext fun i j => by
    change Zb v g (lo i) (hi j) = -L v g i j
    refine (dif_pos ⟨by rw [lo_val]; omega, by rw [hi_val]; omega⟩).trans ?_
    congr 2 <;> ext <;> simp [lo_val, hi_val]
  have Zlow (v g) {a c : Fin (k + k + 1 + 1)} (o : c.1 ≤ a.1) : Zb v g a c = 0 := dif_neg fun w => by omega
  let Z (v : WildPrime D.K) (g : Dec v.1) : Mat (k + k + 1) (U' O D k ⧸ J) := fl (up v.1) (Zb v g)
  let f := (Ideal.Quotient.mkₐ O J).comp (toLoc O D.K (k + k + 1))
  have lk := loc_le_comap U h N
  have : IsLocalHom f := Rep.local_comp _ _
  have ey (v g) : ((uL O D.K (k + k + 1)).c v g).y.map f = (P.c v g).y.map φ :=
    Matrix.ext fun i j => congrArg φ (FlaggedLoci.toLoc_y ..)
  have hM (v g) : (MM O D k v g).map φ = fl (up v.1) ((P.c v g).y.map φ) := by
    ext a c
    rw [← map_fl, Matrix.map_apply, Matrix.map_apply, MM, toMat_apply]
    rcases le_or_gt a.1 c.1 with o | o
    · rw [wt_of_le _ o, one_mul]
    · rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (fl_entry_mem_of_lt U h N o), mul_zero]
  have memI {v} (hv : v ∈ DistinguishedWildPrimes D) (g i j) : qm (ep O D k e v) (MM O D k v g) i j ∈ I ⊔ Ideal.span (eqs O D k e) :=
    Ideal.mem_sup_right (Ideal.subset_span ⟨v, hv, g, i, j, rfl⟩)
  have : IsLocalHom (Ideal.Quotient.mkₐ O I) := FlaggedLoci.local_mk I
  have hs := (sols_le_ker (Ideal.Quotient.mkₐ O I)).1 fun x a => Ideal.Quotient.eq_zero_iff_mem.2 (sl a)
  have Lmul {v} (hv : v ∈ DistinguishedWildPrimes D) (g g' : Dec v.1) : L v (g * g') = if up v.1 then
      L v g * bl ((MM O D k v g').map φ) hi hi + bl ((MM O D k v g).map φ) lo lo * L v g' else
      L v g' * bl ((MM O D k v g).map φ) hi hi + bl ((MM O D k v g').map φ) lo lo * L v g := by
    have eM : (MM O D k v (g * g')).map (Ideal.Quotient.mk I) = if up v.1 then
        (MM O D k v g * MM O D k v g').map (Ideal.Quotient.mk I) else (MM O D k v g' * MM O D k v g).map (Ideal.Quotient.mk I) := by
      have c : (P.c v (g * g')).y.map (Ideal.Quotient.mk I) = triangularAlgebraMul (Ideal.Quotient.mk I ∘ P.t)
          ((P.c v g).y.map (Ideal.Quotient.mk I)) ((P.c v g').y.map (Ideal.Quotient.mk I)) := congrArg El.y ((hs.comp v).mul g g')
      simp only [MM, map_toMat, map_fl, Matrix.map_mul]
      rw [c, toMat_fl_omul_eq_ite]
    have key (x y : Mat (k + k + 1) (U' O D k)) (ex : ∀ i j, qm (ep O D k e v) x i j ∈ I ⊔ Ideal.span (eqs O D k e))
        (ey : ∀ i j, qm (ep O D k e v) y i j ∈ I ⊔ Ideal.span (eqs O D k e))
        (hx : bl (x.map φ) hi hi - φ (ep O D k e v) • bl (x.map φ) lo hi = bl (x.map φ) lo lo)
        (hy : bl (y.map φ) lo lo + φ (ep O D k e v) • bl (y.map φ) lo hi = bl (y.map φ) hi hi)
        (w : Mat (k + k + 1) (U' O D k)) (ew : w.map (Ideal.Quotient.mk I) = (x * y).map (Ideal.Quotient.mk I)) :
        (qm (ep O D k e v) w).map lf = (qm (ep O D k e v) x).map lf * bl (y.map φ) hi hi
          + bl (x.map φ) lo lo * (qm (ep O D k e v) y).map lf := by
      ext i j
      have d : qm (ep O D k e v) w i j - qm (ep O D k e v) (x * y) i j ∈ I := Ideal.Quotient.eq.1 <| by
        simpa only [Matrix.map_apply] using congrFun₂ ((map_turnedBlockEquation _ _ w).trans ((congrArg (qm _) ew).trans (map_turnedBlockEquation _ _ (x * y)).symm)) i j
      have mxy : qm (ep O D k e v) (x * y) i j ∈ I ⊔ Ideal.span (eqs O D k e) := by
        rw [turnedBlockEquation_mul]; simp only [Matrix.add_apply, Matrix.mul_apply]
        exact add_mem (sum_mem fun a _ => Ideal.mul_mem_right _ _ (ex i a)) (sum_mem fun a _ => Ideal.mul_mem_left _ _ (ey a j))
      have e1 := F.add _ (Ideal.mem_sup_left d) _ mxy
      rw [sub_add_cancel, z _ d, zero_add] at e1
      rw [Matrix.map_apply, e1, turnedBlockEquation_mul, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
        F.add _ (sum_mem fun a _ => Ideal.mul_mem_right _ _ (ex i a)) _ (sum_mem fun a _ => Ideal.mul_mem_left _ _ (ey a j)),
        fn_sum F _ _ (fun a => Ideal.mul_mem_right _ _ (ex i a)), fn_sum F _ _ (fun a => Ideal.mul_mem_left _ _ (ey a j))]
      refine congrArg₂ _ (Finset.sum_congr rfl fun a _ => ?_) (Finset.sum_congr rfl fun a _ => ?_)
      · rw [mul_comm, F.mul _ _ (ex i a), mul_comm, ← hy]
        simp [Matrix.map_apply]
      · rw [F.mul _ _ (ey a j), ← hx]
        simp [Matrix.map_apply]
    have hx (g : Dec v.1) := sub_eq_iff_eq_add.2 (halves U h N h0 ht hq hv g).2.symm
    cases u : up v.1
    all_goals
      simp only [u, L, if_pos hv, Bool.false_eq_true, if_false, if_true] at eM ⊢
      exact key _ _ (memI hv _) (memI hv _) (hx _) (halves U h N h0 ht hq hv _).2 _ eM
  have mulb (v : WildPrime D.K) (g g' : Dec v.1) : Zb v (g * g') = if up v.1 then
      fl (up v.1) ((P.c v g).y.map φ) * Zb v g' + Zb v g * fl (up v.1) ((P.c v g').y.map φ) else
      fl (up v.1) ((P.c v g').y.map φ) * Zb v g + Zb v g' * fl (up v.1) ((P.c v g).y.map φ) := by
    by_cases hv : v ∈ DistinguishedWildPrimes D
    swap
    · have o (g) : Zb v g = 0 := Matrix.ext fun a c => by simp [Zb, L, hv]
      simp [o]
    rw [← hM, ← hM]
    have ext4 {X Y : Mat (k + k + 1) (U' O D k ⧸ J)} (a : bl X lo lo = bl Y lo lo) (b : bl X lo hi = bl Y lo hi)
        (c : bl X hi lo = bl Y hi lo) (d : bl X hi hi = bl Y hi hi) : X = Y := Matrix.ext fun x y => by
      rcases lo_or_hi x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases lo_or_hi y with ⟨j, rfl⟩ | ⟨j, rfl⟩
      exacts [congrFun₂ a i j, congrFun₂ b i j, congrFun₂ c i j, congrFun₂ d i j]
    have H : ∀ g, bl ((MM O D k v g).map φ) hi lo = 0 := fun g => (halves U h N h0 ht hq hv g).1
    have Ba (X Y : Mat (k + k + 1) (U' O D k ⧸ J)) (a c) : bl (X + Y) a c = bl X a c + bl Y a c := rfl
    have Lm := Lmul hv g g'
    cases u : up v.1
    all_goals
      simp only [u, Bool.false_eq_true, if_false, if_true] at Lm ⊢
      refine ext4 ?_ ?_ ?_ ?_
      all_goals simp only [Ba, block_mul_eq_add, Zll, Zlh, Zhl, Zhh, H, Lm, mul_zero, zero_mul, add_zero, zero_add, neg_add, neg_zero, mul_neg, neg_mul]
      abel
  have mul (v : WildPrime D.K) (g g' : Dec v.1) :
      Z v (g * g') = ((uL O D.K (k + k + 1)).c v g).y.map f * Z v g' + Z v g * ((uL O D.K (k + k + 1)).c v g').y.map f := by
    rw [ey, ey]
    change fl _ (Zb v (g * g')) = _
    rw [mulb]
    cases u : up v.1 <;> simp [Z, fl, u, Matrix.transpose_add, Matrix.transpose_mul]
    exact add_comm _ _
  have cy (v : WildPrime D.K) (i c) : IsCont (U' O D k ⧸ I) fun g => Ideal.Quotient.mk I ((P.c v g).y i c) :=
    (((hs.comp v).cont (.y i c)).add (.const ((1 : Mat (k + k + 1) (U' O D k ⧸ I)) i c))).congr fun _ => by simp [ElementCoordinate.val, P]
  have cont0 (v : WildPrime D.K) (i j) : IsCont (U' O D k ⧸ J) fun g => L v g i j := by
    by_cases hv : v ∈ DistinguishedWildPrimes D
    · simp only [L, if_pos hv, Matrix.of_apply]
      refine fn_cont le_sup_left m q F z _ (fun g => memI hv g i j) ?_
      have cm (a c) : IsCont (U' O D k ⧸ I) fun g => Ideal.Quotient.mk I (MM O D k v g a c) := by
        simp only [MM, toMat_apply, map_mul]
        refine (IsCont.const _).mul ?_
        unfold fl; split_ifs
        · exact cy v a c
        · exact cy v c a
      simp only [qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, submatrix_apply, smul_eq_mul, map_sub, map_add, map_mul]
      exact ((cm _ _).add ((IsCont.const _).mul ((cm _ _).sub (cm _ _)))).sub ((IsCont.const _).mul (cm _ _))
    · simpa [L, hv] using IsCont.const 0
  have cont (v : WildPrime D.K) (a c) : IsCont (U' O D k ⧸ J) fun g => Z v g a c := by
    have cb (a c) : IsCont (U' O D k ⧸ J) fun g => Zb v g a c := by
      simp only [Zb, Matrix.of_apply]; split_ifs
      exacts [(cont0 ..).neg, .const 0]
    simp only [Z, fl]; split_ifs
    exacts [cb a c, cb c a]
  have sup (v : WildPrime D.K) (g a c) (ne : Z v g a c ≠ 0) :
      a ≠ c ∧ ¬ Out (up v.1) a c ∧ (RankInduction₂.blk D b).cut v = ∅ ∧ v ∉ (RankInduction₂.blk D b).tie := by
    refine ⟨?_, ?_, rfl, fun a => a⟩ <;> intro w <;> refine ne ?_ <;> cases u : up v.1 <;>
      simp only [Z, fl, u, Bool.false_eq_true, if_false, if_true, transpose_apply] <;> refine Zlow _ _ ?_
    all_goals first | (subst w; exact le_rfl) | (simp [u, Out] at w; omega)
  obtain ⟨d₁, hd₁, dt, dy⟩ := FlaggedLoci.exists_tan_y (f := f) lk (zero_mem _) (fun _ _ _ => rfl) Z mul cont sup
  obtain ⟨u₀, hu₀, lift⟩ := U.lift_tan h N
  obtain ⟨d, hd, de⟩ := lift (Ideal.Quotient.mkₐ O J) (fun x a => Ideal.Quotient.eq_zero_iff_mem.2 (N.ge a)) d₁ hd₁
  have D0 : ArtinAllFields.EF.Smo.Der φ d := ⟨d.map_add, hd.1⟩
  have dT (j) : d (P.t j) = 0 := by
    rw [← FlaggedLoci.toLoc_t (O := O) (F := D.K), de, dt, LinearMap.zero_apply, mul_zero]
  have dY (v g a c) : d ((P.c v g).y a c) = φ u₀ * Z v g a c := by rw [← FlaggedLoci.toLoc_y (O := O), de, dy]; rfl
  have eqn {r} (a : (RankInduction₂.blk D b).Eqn O (uL O D.K (k + k + 1)) r) : d (toLoc O D.K (k + k + 1) r) = 0 := by
    rw [de, hd₁.2 r (Ideal.mem_sup_right a.mem), mul_zero]
  have dδ (v g i) : d (P.δ v g i) = 0 := by
    have := eqn (Cond.Eqn.chr v g i)
    rw [map_sub, map_sub, FlaggedLoci.toLoc_y, FlaggedLoci.toLoc_δ, dY] at this
    rwa [show Z v g i i = 0 by cases u : up v.1 <;> simp [Z, fl, u, Zlow v g le_rfl], mul_zero, zero_sub, neg_eq_zero] at this
  have d1 : d 1 = 0 := FlaggedLoci.tan_one hd
  have dmul {x y} (a : d x = 0) (c : d y = 0) : d (x * y) = 0 := by rw [D0.mul, a, c]; simp
  have dprod {ι : Type} (s : Finset ι) (x : ι → U' O D k) (a : ∀ i ∈ s, d (x i) = 0) : d (∏ i ∈ s, x i) = 0 :=
    Finset.prod_induction _ (fun y => d y = 0) (fun _ _ => dmul) d1 a
  have dwt (a c) : d (wt P.t a c) = 0 := dprod _ _ fun i _ => by first | exact dT i | (split_ifs <;> first | exact dT i | exact d1)
  have dcc : d (cc O D k e) = 0 := by
    refine dmul ?_ (dprod _ _ fun i _ => dT i)
    rw [← map_natCast (algebraMap O (U' O D k)), ← map_pow]; exact FlaggedLoci.tan_const hd _
  have dep (v) : d (ep O D k e v) = 0 := by
    unfold ep; split_ifs
    exacts [dcc, by rw [map_neg, dcc, neg_zero]]
  have dMM (v g a c) : d (MM O D k v g a c) = φ u₀ * Zb v g a c := by
    have df : d (fl (up v.1) (P.c v g).y a c) = φ u₀ * Zb v g a c := by
      cases u : up v.1 <;> simp [fl, dY, Z, u]
    rw [MM, toMat_apply, D0.mul, dwt, df, mul_zero, add_zero]
    rcases le_or_gt a.1 c.1 with o | o
    · rw [wt_of_le _ o, map_one, one_mul]
    · rw [Zlow v g o.le, mul_zero, mul_zero]
  have dq {v} (hv : v ∈ DistinguishedWildPrimes D) (g i j) : d (qm (ep O D k e v) (MM O D k v g) i j)
      = φ u₀ * φ (cc O D k e * cc O D k e) * lf (qm (ep O D k e v) (MM O D k v g) i j) := by
    have a := congrFun₂ (Zll v g) i j; have b := congrFun₂ (Zhl v g) i j
    have c := congrFun₂ (Zhh v g) i j; have e' := congrFun₂ (Zlh v g) i j
    simp only [submatrix_apply, Matrix.zero_apply] at a b c e'
    simp only [qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, submatrix_apply, smul_eq_mul, map_sub, map_add, D0.mul, dep,
      dmul (dep v) (dep v), dcc, dMM, a, b, c, e', mul_zero, add_zero, sub_zero, zero_sub, ep_mul_self]
    simp only [Matrix.neg_apply, L, if_pos hv, Matrix.of_apply, qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, submatrix_apply, smul_eq_mul, ep_mul_self]
    ring
  refine ⟨φ u₀ * φ (cc O D k e * cc O D k e), ?_, d, D0, ?_, fun x a => hd.2 x (l a), ?_⟩
  · refine mul_ne_zero ?_ ?_ <;> rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
    exacts [hu₀, q.mul_notMem (cc_notMem q h0 ht) (cc_notMem q h0 ht)]
  · intro a
    obtain ⟨ψ, _, ψ1, ψ2⟩ := FlaggedLoci.exists_dual hd
    have := FlaggedLoci.isCNL_dualNumber (B := U' O D k ⧸ J)
    have := FlaggedLoci.analyticLocalRing_of_isLocalHom ψ
    have hw : (RankInduction₂.blk D b).Eqn O (uL O D.K (k + k + 1)) (uL O D.K (k + k + 1)).w := .w
    have : IsLocalHom (ψ.comp (blockMap O D (k + k + 1) b)) := Rep.local_comp _ _
    have e := Ser.hom_ext (ψ.comp (blockMap O D (k + k + 1) b))
      ((TrivSqZeroExt.inlAlgHom O (U' O D k ⧸ J) (U' O D k ⧸ J)).comp ((Ideal.Quotient.mkₐ O J).comp (blockMap O D (k + k + 1) b))) fun i => by
      refine TrivSqZeroExt.ext (by simp [ψ1]) ?_
      simp only [AlgHom.comp_apply, ψ2, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_inl]
      rw [blockMap_X (by omega)]
      cases i with
      | w => exact (congrArg d (congrArg (·.w) (map_toLoc (O := O) (F := D.K) (n := k + k + 1))).symm).trans (eqn hw)
      | δ v g i => simp [Blk.co, Loc.block, d1]; exact dδ ..
      | c v g i j =>
        have vi (i : Fin D.N) : (sh b i : Fin (k + k + 1 + 1)).1 ≤ k := by rw [Summands₂.sh_val (by omega)]; omega
        have z0 (a c) : d (wt (blockParameter₂ b (2 * D.b) P.t) a c) = 0 := dprod _ _ fun i _ => by
          split_ifs <;> first | exact d1 | (rw [Summands₂.blockParameter_eq (by omega)]; exact dT _)
        have zy (a c : Fin (2 * D.b + 1)) : d ((P.c v g).y (sh b a) (sh b c)) = 0 := by
          rw [dY]; cases u : up v.1.1 <;> simp [Z, Zb, fl, u] <;> (intro _ w; have := vi a; have := vi c; omega)
        have d1' : d ((1 : Mat (2 * D.b) (U' O D k)) i j) = 0 := by rw [Matrix.one_apply]; split_ifs <;> simp [d1]
        simp only [Blk.co, Loc.block, Matrix.sub_apply, map_sub, d1', sub_zero]
        split_ifs <;> exact dmul (z0 _ _) (zy _ _)
    exact (ψ2 _).symm.trans ((congrArg TrivSqZeroExt.snd (AlgHom.congr_fun e a)).trans (TrivSqZeroExt.snd_inl _ _))
  · have G := (F.smul (φ u₀ * φ (cc O D k e * cc O D k e))).sub D0
    intro x a
    refine (sub_eq_zero.1 ((?_ : I ⊔ Ideal.span (eqs O D k e) ≤ G.ker) a).2).symm
    refine sup_le (fun y b => ⟨Ideal.mem_sup_left b, by show _ * lf y - d y = 0; rw [z y b, mul_zero, zero_sub, hd.2 y (l b), neg_zero]⟩) (Ideal.span_le.2 ?_)
    rintro _ ⟨v, hv, g, i, j, rfl⟩
    exact ⟨memI hv g i j, sub_eq_zero.2 (dq hv g i j).symm⟩

end Tangent
end ArtinAllFieldsProofs.SmoothAdjoinEquations
