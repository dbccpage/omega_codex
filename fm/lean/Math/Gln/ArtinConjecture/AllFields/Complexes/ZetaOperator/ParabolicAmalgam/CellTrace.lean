import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.UnitPeriods
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamEnds.AdelicLatticeIndex
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.ParabolicAmalgam
open Matrix Ch ArtinAllFields.Cx Lc AmalgamFibre Topology
open Blk (ad LeviBlockGroup val_ad)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_ext ev_idem)
open Kron (IsTest IsDist)
attribute [-simp] coe_units_inv
open Kron (kuhn)
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)} {m : LeviBlockGroup n (Af K)} {b : Bool} {s : List (AmalgamVertex n K)} {U : Set (Fin n → Af K)} {w y : Fin n → Af K} {A B : GA K n}
  {tr : List (GeneralLinearOver K (n + 1)) → Set (supportedOnPlaces (Fin n) (X.cellPlaces S b)) → R}

variable (S) in
theorem exists_forall_mem_latt {ι : Type} [Finite ι] (f : ι → Fin n → Af K) : ∃ A, ∀ i, f i ∈ latticeOffS S A := by
  obtain ⟨r, r0, h⟩ := ArtinSoluble.Z.K.Ad.absorb (Set.finite_range f).isCompact (isClopen_coe_latt.2.mem_nhds (latticeOffS S 1).zero_mem)
  exact ⟨(GeneralLinearGroup.scalar _ (princ (.mk0 (r : K) (by simpa))))⁻¹, fun i j => by simpa [princ] using h _ ⟨i, rfl⟩ j⟩

namespace Cell
variable (S b) in
def EndPlaces : Set (Pl K) := if b then S else .univ

theorem wild_subset_endPlaces (lev : IsLev p S) : wild p K ⊆ EndPlaces S b := by cases b; exacts [Set.subset_univ _, lev.wild]

variable (X S b A y U) in
def Z : Set (supportedOnPlaces (Fin n) (X.cellPlaces S b)) := {q | q.1 ∈ latticeOffS (EndPlaces S b) A ∧ y + pe X b q ∈ U}

theorem pe_val_eq_sg_idem_smul (lev : IsLev p S) (q : supportedOnPlaces (Fin n) (X.cellPlaces S b)) : pe X b q.1 = sg b (idem (EndPlaces S b) • q.1) := by
  have l := side_le X lev.wild
  rw [smul_val, show EndPlaces S b ∩ X.cellPlaces S b = sd X b ∩ X.cellPlaces S b by cases b <;> simp [EndPlaces, sd, Side.cellPlaces]; tauto_set, ← smul_val]
  cases b <;> simp [pe]

theorem pe_toPl_eq : pe X b (toSupportedOnPlaces (X.cellPlaces S b) w).1 = pe X b w := by
  rw [Blk.val_toPl_eq_idem_smul]; cases b <;> simp [pe, sd, Side.cellPlaces, smul_smul, idem_mul, Set.inter_eq_left.2 Set.subset_union_left]

theorem toPl_mem_latt_iff : (toSupportedOnPlaces (X.cellPlaces S b) w).1 ∈ latticeOffS (EndPlaces S b) A ↔ w ∈ latticeOffS (EndPlaces S b) A := mem_latt_congr_of_idem_smul_eq (by
  rw [Blk.val_toPl_eq_idem_smul]; cases b <;> simp [EndPlaces, Side.cellPlaces, smul_smul, idem_mul, Set.inter_eq_left.2 Set.subset_union_right])

theorem test_Z (lev : IsLev p S) (u : IsTest .univ U) : IsTest .univ (Z X S b U y A) := by
  have : IsTest .univ {w | y + sg b w ∈ U} := by
    cases b
    exacts [Kron.EulerLocalisation.test_preimage u (.addLeft y), Kron.EulerLocalisation.test_preimage u ((Homeomorph.neg _).trans (.addLeft y))]
  simp only [Z, pe_val_eq_sg_idem_smul lev]
  exact test_val (isTest_latt_inter_preimage this)

variable (p R S b) in
def vol : GA K n →* Rˣ := (eps p (EndPlaces S b)ᶜ R).comp GeneralLinearGroup.det

theorem haar_le (lev : IsLev p S) (h : X.IsCellTrace S b tr) (u : IsTest .univ U) (le : latticeOffS (EndPlaces S b) A ≤ latticeOffS (EndPlaces S b) B) (s) :
    tr s (Z X S b U y B) = vol p R S b (B / A) * tr s (Z X S b U y A) := by
  cases b
  · simp [Z, EndPlaces, vol, eps]
  have e (A : GA K n) : Edge.latOf S A = latticeOffS S A := by ext; simp only [Edge.mem_latOf, mem_latt_iff_inv_mulVec_mem, idem_mem]
  have le' : Edge.latOf S A ≤ Edge.latOf S B := by rwa [e, e]
  have ix := Edge.index_latOf R lev le'
  have fin := Edge.finite_latOf lev le'
  rw [e, e] at ix fin
  let G := latticeOffS S B ⧸ (latticeOffS S A).addSubgroupOf (latticeOffS S B)
  have := Fintype.ofFinite G
  let f (x : G) := toSupportedOnPlaces (X.cellPlaces S true) (idem Sᶜ • x.out.1)
  have z {T} (l : T ⊆ S) : idem T * idem Sᶜ = 0 := by rw [idem_mul, ← Set.diff_eq, Set.diff_eq_empty.2 l, idem_empty]
  have mem (x : G) (q) : q ∈ (f x + ·) '' Z X S true U y A ↔ ∃ k : q ∈ Z X S true U y B, x = QuotientAddGroup.mk ⟨q.1, k.1⟩ := by
    have i : -(f x).1 + q.1 ∈ latticeOffS S A ↔ -x.out.1 + q.1 ∈ latticeOffS S A := mem_latt_congr_of_idem_smul_eq (by
      simp only [f, Blk.val_toPl_eq_idem_smul, smul_add, smul_neg, smul_smul, idem_mul]
      rw [Set.inter_eq_right.2 (show Sᶜ ⊆ X.cellPlaces S true from Set.subset_union_right), Set.inter_self])
    have j : pe X true (-f x + q).1 = pe X true q := by
      rw [Submodule.coe_add, Submodule.coe_neg, map_add, map_neg, pe_toPl_eq]; simp [pe, sd, smul_smul, z (side_le X lev.wild)]
    rw [Set.image_add_left]
    constructor
    · exact fun k => ⟨⟨(add_mem_cancel_left (neg_mem x.out.2)).1 (le (i.1 k.1)), j ▸ k.2⟩, x.out_eq.symm.trans (QuotientAddGroup.eq.2 (i.1 k.1))⟩
    · exact fun ⟨k, e⟩ => ⟨i.2 (QuotientAddGroup.eq.1 (x.out_eq.trans e) :), j.symm ▸ k.2⟩
  have := (h.cocycle.dist s trivial).biUnion (s := .univ) (U := fun x => (f x + ·) '' Z X S true U y A)
    (fun x _ => (test_Z lev u).image (.addLeft (f x)) (Set.mapsTo_univ ..))
    fun x _ x' _ ne => Set.disjoint_left.2 fun q i j => ne (((mem _ _).1 i).2.trans ((mem _ _).1 j).2.symm)
  have t (x) := h.tame s (Z X S true U y A) (f x) (test_Z lev u) (by rw [← map_smul, smul_smul, z lev.wild, zero_smul, map_zero])
  simp only [t, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at this
  refine .trans (congrArg _ (Set.ext fun q => ?_)) (this.trans (congrArg (· * _) (ix.trans (by simp [vol, eps, EndPlaces]))))
  simp only [Set.mem_iUnion, mem]
  exact ⟨fun k => ⟨_, Finset.mem_univ _, k, rfl⟩, fun ⟨_, _, k, _⟩ => k⟩

theorem haar (lev : IsLev p S) (h : X.IsCellTrace S b tr) (u : IsTest .univ U) (A s) : tr s (Z X S b U y A) = vol p R S b A * tr s (Z X S b U y 1) := by
  obtain ⟨B, k⟩ := exists_forall_mem_latt (EndPlaces S b) (Sum.elim (fun j i => A.val i j) fun j i => (1 : GA K n).val i j)
  rw [← (vol p R S b (B / A)).mul_right_inj, ← haar_le lev h u (latt_le_of_inv_mul_integral fun i j => k (.inl j) i), haar_le (A := 1) lev h u (latt_le_of_inv_mul_integral fun i j => k (.inr j) i),
    ← mul_assoc, ← Units.val_mul, ← map_mul, div_mul_cancel, div_one]

theorem wt_vol (lev : IsLev p S) : X.cellWt R S b m * vol p R S b (ad b m) = eps p X.P R (X.cls m.2 ^ n / X.cls m.1) := by
  rw [Side.cellWt, ← Units.val_mul]
  simp only [vol, eps, MonoidHom.comp_apply, ← map_mul, Blk.det_ad]
  congr 3
  refine idele_ext fun v => ?_
  by_cases i : v ∈ S
  · cases b <;> simp [EndPlaces, i]
  · cases b <;> simp [EndPlaces, i, mt (side_le X lev.wild ·) i]

variable (b) in
def fr (x : AmalgamVertex n K) : GeneralLinearOver K (n + 1) := rad b (sg b (cmp b x.t)) * levi (x.v.g, x.u)

variable (tr) in
def ctr (s : List (AmalgamVertex n K)) (U : Set (Fin n → Af K)) : R := tr (s.map (fr b)) (Z X S b U (Kron.pt X.P (base b s)) 1)

theorem fr_move (g : Aff n K) (x) : rad b (sg b (cmp b g.t)) * levi g.m * fr b x = fr b (x.move g) := by
  rw [fr, fr, Blk.par_mul, AmalgamVertex.move_t, map_add, map_add, cmp_onRat]
  congr 3
  cases b <;> simp [mulVec_neg]

theorem pe_ad_mulVec_eq_act (m : LeviBlockGroup n K) : pe X b ((rat (ad b m)).val *ᵥ w) = Kron.act X.P (onW m) (pe X b w) := by
  have e (γ : GeneralLinearOver K n) : (rat γ).val = γ.val.map (algebraMap K (Af K)) := rfl
  rw [e]
  cases b
  · simp [pe, sd, Kron.act, smul_vecMul, mulVec_smul, smul_smul, onW_eq_ad_false]
  · rw [show ad true m = _ from (invT_ad (b := false) m).symm]
    simp [pe, sd, Kron.act, ← mulVec_transpose, mulVec_smul, smul_smul, onW_eq_ad_false, mulVec_neg, val_inverseTranspose, transpose_map]

theorem wt_rat (lev : IsLev p S) (m : LeviBlockGroup n K) : X.cellWt R S b (m.map X.emb X.emb) * vol p R S b (rat (ad b m)) = eps p X.P R (princ (onW m).det) := by
  rw [show vol p R S b (rat (ad b m)) = vol p R S b (X.emb (ad b m)) by simp only [vol, eps, MonoidHom.comp_apply, ← det_part, part_emb (wild_subset_endPlaces lev)], emb_ad]
  exact (wt_vol (m := embL X m) lev).trans (by simp [X.cls_emb, onW_eq_ad_false, Blk.det_ad])

theorem image_Z {y' U' t} (i : t ∈ latticeOffS (EndPlaces S b) (B * A)) (e : ∀ w, y' + pe X b (t + B.val *ᵥ w) ∈ U' ↔ y + pe X b w ∈ U) :
    (fun q => toSupportedOnPlaces (X.cellPlaces S b) (t + B.val *ᵥ q.1)) '' Z X S b U y A = Z X S b U' y' (B * A) := by
  have su : Function.Surjective fun q : supportedOnPlaces (Fin n) (X.cellPlaces S b) => toSupportedOnPlaces (X.cellPlaces S b) (t + B.val *ᵥ q.1) := fun q =>
    ⟨toSupportedOnPlaces _ (B⁻¹.val *ᵥ (q.1 - t)), Subtype.ext (by
      simp only [Blk.val_toPl_eq_idem_smul, mulVec_smul, mulVec_mulVec, Units.mul_inv, one_mulVec, smul_add, smul_sub, smul_smul, idem_sq, add_sub_cancel, Blk.mem_supportedOnPlaces.1 q.2])⟩
  rw [← su.image_preimage (Z X S b U' y' (B * A))]
  refine congrArg _ (Set.ext fun q => ?_)
  simp only [Z, Set.mem_preimage, Set.mem_setOf, toPl_mem_latt_iff, pe_toPl_eq, e, add_mem_cancel_left i, mulVec_mem_latt_mul_iff]

theorem eps_mul_cell_trace_move (lev : IsLev p S) (h : X.IsCellTrace S b tr) (u : IsTest .univ U) (g : Aff n K) :
    eps p X.P R (princ (onW g.m).det) * ctr tr (s.map (.move g)) (g.mv X '' U) = ctr tr s U := by
  rcases eq_or_ne s [] with rfl | ne
  · simp [ctr, h.cocycle.nil]
  have e0 : base b (s.map (.move g)) = oth b g.t + onRat g.m (base b s) := by cases s <;> simp [base, oth_onRat_comm] at ne ⊢
  have e1 : (s.map (fr b)).map (rad b (sg b (cmp b g.t)) * levi g.m * ·) = (s.map (.move g)).map (fr b) := by simp [fr_move]
  have e2 (w) : Kron.pt X.P (base b (s.map (.move g))) + pe X b (dg (sg b (cmp b g.t)) + (rat (ad b g.m)).val *ᵥ w) = g.mv X (Kron.pt X.P (base b s) + pe X b w) := by
    rw [map_add, pe_ad_mulVec_eq_act, pe_dg_sg_eq_pt_inj, e0, Aff.mv, ← congrArg (Kron.pt X.P) (oth_add_inj_cmp (b := b) (t := g.t)), Kron.act_add, Kron.act_pt, Kron.pt_add, Kron.pt_add, onRat_apply,
      add_add_add_comm]
  obtain ⟨A, i⟩ := exists_forall_mem_latt (EndPlaces S b) fun _ : Unit => dg (sg b (cmp b g.t))
  obtain ⟨A, rfl⟩ := mul_left_surjective (rat (ad b g.m)) A
  have sy := h.cocycle.sym _ ⟨⟨_, (mem_par_end b).2 ⟨sg b (cmp b g.t), g.m, rfl⟩⟩, rfl⟩ (s.map (fr b)) (Z X S b U (Kron.pt X.P (base b s)) A) trivial (test_Z lev u)
  simp only [Blk.split_rat, split_eq, e1, algebraMap_comp_eq_dg] at sy
  rw [image_Z (U' := g.mv X '' U) (y' := Kron.pt X.P (base b (s.map (.move g)))) (i ()) (fun w => by rw [e2, image_mv, Set.mem_preimage, inv_mv]),
    haar lev h u, haar (U := g.mv X '' U) lev h (u.image (mvHomeo X g) (Set.mapsTo_univ _ _))] at sy
  rw [← (vol p R S b A).mul_right_inj, ctr, ctr, ← sy, ← wt_rat (b := b) lev, map_mul, Units.val_mul]; ring

theorem isDistributionCocycle_cell_trace (lev : IsLev p S) (h : X.IsCellTrace S b tr) : IsDistributionCocycle X {endPos n b} (ctr tr) where
  nil := funext fun _ => congrFun h.cocycle.nil _
  dist s _ U V u v z := .trans (congrArg (tr _) (Set.ext fun _ => and_or_left))
    (h.cocycle.dist _ trivial _ _ (test_Z lev u) (test_Z lev v) (Set.disjoint_left.2 fun _ i j => Set.disjoint_left.1 z i.2 j.2))
  supp s U o u z := by
    obtain _ | ⟨x, s⟩ := s
    · exact congrFun h.cocycle.nil _
    exact h.cocycle.supp _ _ trivial (test_Z lev u) (Set.disjoint_left.2 fun q i _ => Set.disjoint_left.1 z i.2
      ((supp_end o List.mem_cons_self (Set.subset_univ _)).2 (by simp [base, pe, smul_smul, idem_mul])))
  sym g _ _ _ u := eps_mul_cell_trace_move lev h u g
  deg s l := funext fun _ => congrFun (h.cocycle.deg _ (by simpa)) _
  closed s U o u := by
    rw [← h.cocycle.closed (s.map (fr b)) (Z X S b U (Kron.pt X.P (base b s)) 1) trivial (test_Z lev u), ArtinSoluble.Z.K.cob_map]
    refine ArtinSoluble.Z.K.cob_congr fun t l _ => ?_
    rcases eq_or_ne t [] with rfl | ne
    · simp [ctr, h.cocycle.nil]
    · rw [ctr, base_sub o l ne]

theorem monic (lev : IsLev p S) (nil : IsNilpotent (p : R)) (h : X.IsCellTrace S b tr) : Monic X .univ 1 b (ctr tr) := by
  obtain ⟨t, U, u, fix, one⟩ := h.unit
  let π : (Fin n → K) →+ supportedOnPlaces (Fin n) (X.cellPlaces S b) := (toSupportedOnPlaces _).toAddMonoidHom.comp dg
  have it : Tori.IsTr π fun U (s : List (Fin n → K)) => tr (s.map (rad b)) U :=
    ⟨Blk.denseRange_toPl_algebraMap, fun U V u v z => funext fun s => h.cocycle.dist _ trivial U V u v z,
      fun U u => funext fun s => (ArtinSoluble.Z.K.cob_map ..).symm.trans (h.cocycle.closed _ U trivial u), fun t U u => funext fun s => by
        rw [← h.cocycle.sym _ ⟨⟨_, rad_mem_par b t⟩, rfl⟩ (s.map (rad b)) ((π t + ·) ⁻¹' U) trivial (Kron.EulerLocalisation.test_preimage u (.addLeft (π t)))]
        change tr ((s.map (t + ·)).map (rad b)) U = _
        simp [rat_rad, ← rad_add, Side.cellWt, algebraMap_comp_eq_dg, π, Set.preimage_preimage]
        simp only [Function.comp_def, rad_add]⟩
  have ku (U) : Kron.EulerLocalisation.ω 0 (.ofFn t) (fun s : List (Fin n → K) => tr (s.map (rad b)) U) = kuhn (tr · U) fun T => rad b (∑ i ∈ T, t i) := by
    rw [← Kron.EulerLocalisation.kuhn_eq, Kron.kuhn_map _ (rad b) (tr · U)]; simp
  obtain ⟨A, i⟩ := exists_forall_mem_latt (EndPlaces S b) fun j => (π (t j)).1
  obtain ⟨L, l, m, un⟩ := unit_period_latt_test_set (X := X) (b := b) (wild_subset_endPlaces lev) (fun v k => by cases b <;> simp [Side.cellPlaces, sd, lev.wild k]) nil it u fix
    (((ku U).trans one).symm ▸ isUnit_one) i
  have e (q : supportedOnPlaces (Fin n) (X.cellPlaces S b)) : idem (EndPlaces S b) • q.1 ∈ L ↔ pe X b q.1 ∈ L := by rw [pe_val_eq_sg_idem_smul lev]; cases b <;> simp
  refine ⟨.plain 1, 1, fun j => sg b (t j), L, l, by simp, fun j w => L.add_mem_cancel_left ?_, isUnit_of_mul_isUnit_right (x := (vol p R S b A : R)) ?_⟩
  · rw [← pe_dg_sg_eq_pt_inj, sign_sign_eq_self, ← pe_toPl_eq (S := S), ← e]; exact m j
  rw [ku, show {q : supportedOnPlaces (Fin n) (X.cellPlaces S b) | q.1 ∈ latticeOffS (EndPlaces S b) A ∧ idem (EndPlaces S b) • q.1 ∈ L} = Z X S b L 0 A by simp [Z, e]] at un
  convert un
  rw [period, ← Kron.kuhn_const_mul]
  refine (Kron.kuhn_congr fun s _ k => ?_).trans ((Kron.kuhn_map _ (fr b) _).trans (congrArg _ (by simp [fr, Prod.mk_one_one])))
  have : base b s = 0 := by
    obtain _ | ⟨x, s⟩ := s
    · rfl
    obtain ⟨T, rfl⟩ := k x List.mem_cons_self
    exact oth_inj_eq_zero
  rw [haar lev h l, ctr, this, Kron.pt_zero]

theorem integ_eq (lev : IsLev p S) (h : X.IsCellTrace S b tr) (z : base b s = 0) {φ : (Fin n → Af K) → W} (i : IsSchwartzOnS S φ) :
    (integ (tr (s.map (fr b))) fun q => if q.1 ∈ latticeOffS S (ad b m) then φ (pe X b q) else 0) = (vol p R S b (ad b m) : R) • latticeIntegral S (ad false m) (ctr tr) s φ := by
  have e (w) : w ∈ latticeOffS S (ad b m) ↔ w ∈ latticeOffS (EndPlaces S b) (ad b m) ∧ pe X b w ∈ latticeOffS S (ad false m) := by
    have := side_le X lev.wild
    rw [← idem_compl_smul_mem_latt_iff (w := pe X b w)]
    cases b <;> simp [EndPlaces, pe, sd, smul_smul, idem_mul, show Sᶜ ∩ X.P = ∅ by tauto_set, show Sᶜ ∩ X.Pᶜ = Sᶜ by tauto_set, idem_compl_smul_mem_latt_iff]
  rw [latticeIntegral, ← integ_mul_left (by simpa [ctr, Z] using (h.cocycle.dist _ trivial).empty) (i.isSchwartz_onLat _)]
  refine .trans (finsum_congr fun x => ?_) (integ_congr (i.isSchwartz_onLat _) fun U u _ => haar lev h u _ _)
  rcases eq_or_ne 0 x with rfl | ne
  · simp
  refine congrArg (tr _ · • x) (Set.ext fun q => ?_)
  simp [Z, z, onLat, ite_eq_iff, ne, e, and_assoc]

end ArtinAllFields.Zeta.ParabolicAmalgam.Cell
