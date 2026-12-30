import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata.AdaptedBasis
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata.Cell
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix Function
namespace ArtinAllFields.Cx.FlagStrata
open Ch Lc
open BorelIwasawa (standardFlagStabilizer)
open ArtinSoluble.Z.K.Ad (ev_ext ev_idem integralFiniteAdeles₈)
variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (S : Set (Pl K))
  (T : Fin N → Set (Pl K)) {v : Pl K} {i j : Fin N} (δ : Fin N → (Af K)ˣ →* Rˣ)

section
variable {M : Type} [Ring M] [TopologicalSpace M] [IsTopologicalRing M] {D : M} (hD : D * D = D)

theorem continuous_lev : Continuous (lev hD) := continuous_induced_rng.2 <| continuous_of_val (f := (parab hD).subtype.comp (lev hD)) <|
  have c : Continuous fun x : parab hD => x.1.1 := Units.continuous_val.comp continuous_subtype_val
  (c.sub (c.const_mul D)).add (c.mul_const D)

theorem continuous_unipotent₃ : Continuous (un hD) := continuous_induced_rng.2 <| Units.continuous_iff.2
  ⟨show Continuous fun m => 1 + (D * m - D * (m * D)) by fun_prop, show Continuous fun m => 1 - (D * m - D * (m * D)) by fun_prop⟩

theorem isClosed_parab [T2Space M] : IsClosed (parab hD : Set Mˣ) :=
  have : IsClosed {x : M | D * (x * D) = x * D} := isClosed_eq (by fun_prop) (by fun_prop)
  (this.preimage Units.continuous_val).inter (this.preimage Units.continuous_coe_inv)
end

def Low (v : Pl K) (i j : Fin N) : Prop := if v ∈ X.P then i < j else j < i

def Ok (v : Pl K) (i j : Fin N) (x : v.adicCompletion K) : Prop := if v ∈ S then Low X v i j → x = 0 else Valued.v x ≤ 1

def cellCoordinatePlaces (z : Fin N × Fin N) : Set (Pl K) := {v | (v ∈ T z.1 ∧ v ∉ T z.2) ∧ (v ∈ S → Low X v z.1 z.2)}

def cell : Submodule (Af K) (Fin N × Fin N → Af K) where
  carrier := {x | ∀ z, idem (cellCoordinatePlaces X S T z) * x z = x z}
  zero_mem' := by simp
  add_mem' a b z := by simp [mul_add, a z, b z]
  smul_mem' r _ a z := by simp [mul_left_comm _ r, a z]

def toCell (x : parab (prj_sq T)) : cell X S T := ⟨fun z => idem (cellCoordinatePlaces X S T z) * x.1.1 z.1 z.2, fun z => by rw [← mul_assoc, idem_sq]⟩

def ofCell : AddChar (cell X S T) (parab (prj_sq T)) := (un _).compAddMonoidHom (.mk' (fun q => .of fun i j => q.1 (i, j)) fun _ _ => rfl)

def cellLat : AddSubgroup (cell X S T) := (Adic.lat K _ ⊓ (DistribSMul.toAddMonoidHom _ (idem S)).ker).comap (cell X S T).subtype.toAddMonoidHom

theorem mem_cellLat (q) : q ∈ cellLat X S T ↔ (∀ z, q.1 z ∈ integralFiniteAdeles₈ K) ∧ ∀ z, idem S * q.1 z = 0 := by simp [cellLat, Adic.mem_lat, funext_iff]

theorem chi_one {b} (m : b ∈ standardFlagStabilizer p N S) (h : ∀ i v, ev v (b.1 i i) = 1) : BorelIwasawa.chi X S δ ⟨b, m⟩ = 1 := by
  have : X.IsTri (part S b) 1 := (BorelIwasawa.isTri_iff X).2 ⟨(BorelIwasawa.mem_stb_iff_part_mem.1 m).1, fun i => by
    simp [val_part', show b.1 i i = 1 from ev_ext fun v => by rw [h, map_one], Prod.mk_one_one]⟩
  rw [BorelIwasawa.chi_eq X (h := ⟨b, m⟩) this, map_one]

theorem ev_nat (g : GA K N) : ev v ((X.nat g).1 i j) = if v ∈ X.P then ev v (g⁻¹.1 j i) else ev v (g.1 i j) :=
  (congrFun₂ (map_nat X v g) i j).trans (by split_ifs <;> rfl)

theorem ev_part' (g : GA K N) : ev v ((part S g).1 i j) = if v ∈ S then ev v (g.1 i j) else if i = j then 1 else 0 :=
  (Matrix.ext_iff.2 (map_part S v g) i j).trans (by by_cases h : v ∈ S <;> simp only [h, if_true, if_false] <;> rfl)

theorem ev_unipotent_entry (m) : ev v ((un (prj_sq T) m).1.1 i j) = if v ∈ T i ∧ v ∉ T j then ev v (m i j) else if i = j then 1 else 0 := by
  rw [val_unipotent₂]
  by_cases a : v ∈ T i <;> by_cases b : v ∈ T j <;> by_cases c : i = j <;> simp [prj, ev_idem, a, b, c]

theorem toCell_unipotent₂ (m z) : (toCell X S T (un _ m)).1 z = idem (cellCoordinatePlaces X S T z) * m z.1 z.2 := ev_ext fun v => by
  by_cases h : v ∈ cellCoordinatePlaces X S T z
  · simp only [toCell, map_mul, ev_unipotent_entry, if_pos h.1]
  · simp [toCell, ev_idem, h]

theorem toCell_smul (u : (Af K)ˣ) (m) : toCell X S T (un _ (u.1 • m)) = u • toCell X S T (un _ m) := Subtype.ext <| funext fun z => by
  show _ = u.1 * (toCell X S T (un _ m)).1 z
  rw [toCell_unipotent₂, toCell_unipotent₂, mul_left_comm]; rfl

theorem count (s : Finset (Fin N)) : (∑ z : Fin N × Fin N, if (z.1 ∈ s ∧ z.2 ∉ s) ∧ Low X v z.1 z.2 then 1 else 0) +
    (∑ i, if i ∈ s then if v ∈ X.P then i.1 else i.rev.1 else 0) = s.card * (N - s.card) + s.card.choose 2 := by
  have a (i) : (if i ∈ s then if v ∈ X.P then i.1 else i.rev.1 else 0) = ∑ j, if i ∈ s ∧ Low X v j i then 1 else 0 := by
    split_ifs <;> simp [Low, *, Finset.filter_gt_eq_Iio, Finset.filter_lt_eq_Ioi]; omega
  have b : s.card.choose 2 = {z ∈ s ×ˢ s | Low X v z.2 z.1}.card := by
    rw [← Finset.card_product_filter_lt]
    by_cases h : v ∈ X.P
    · exact Finset.card_equiv (.prodComm _ _) fun z => by simp [Low, h]; tauto
    · simp [Low, h]
  have c (t : Finset (Fin N × Fin N)) : t.card = ∑ z, if z ∈ t then 1 else 0 := by simp
  rw [b, show s.card * (N - s.card) = (s ×ˢ sᶜ).card by simp [Finset.card_compl]]
  simp only [a, c, Fintype.sum_prod_type, ← Finset.sum_add_distrib, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
  refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
  have : i = j ∨ (Low X v i j ↔ ¬ Low X v j i) := by unfold Low; split_ifs <;> omega
  clear a b c; grind

def cellDet : (Af K)ˣ →* (Af K)ˣ := ∏ z, part (cellCoordinatePlaces X S T z)

variable {S} (lv : IsLev p S)
include lv

theorem nat_mem (g : GA K N) : X.nat g ∈ standardFlagStabilizer p N S ↔ (∀ v i j, Ok X S v i j (ev v (g.1 i j))) ∧ ∀ v i j, Ok X S v i j (ev v (g⁻¹.1 i j)) := by
  have one {g : GA K N} (m : X.nat g ∈ standardFlagStabilizer p N S) (v i j) : Ok X S v i j (ev v (g.1 i j)) := by
    have tri {g} (m : X.nat g ∈ standardFlagStabilizer p N S) {i j} (l : j < i) := congrArg (ev v) ((BorelIwasawa.mem_stb_iff_part_mem.1 m).1 (i := i) (j := j) l)
    unfold Ok Low
    split_ifs with a b
    · exact fun l => by simpa only [ev_part', ev_nat, a, b, if_true, inv_inv, map_zero] using tri (g := g⁻¹) (by simpa) l
    · exact fun l => by simpa only [ev_part', ev_nat, a, b, if_true, if_false, map_zero] using tri m l
    · have := entry_mem_integers_of_mem_cong (BorelIwasawa.mem_stb_iff_part_mem.1 m).2 i j v
      rwa [ArtinSoluble.Z.K.Ad.val_eq, ev_part', if_pos (Set.mem_compl a), ev_nat, if_neg (HeckeOperators.notMem_P X lv a)] at this
  have int {g : GA K N} (h : ∀ v i j, Ok X S v i j (ev v (g.1 i j))) (i j) : (part Sᶜ (X.nat g)).1 i j ∈ integralFiniteAdeles₈ K := fun v => by
    rw [ArtinSoluble.Z.K.Ad.val_eq, ev_part']
    split_ifs with a
    · rw [ev_nat, if_neg (HeckeOperators.notMem_P X lv a)]; exact (if_neg a).mp (h v i j)
    all_goals simp
  refine ⟨fun m => ⟨one m, one (by simpa)⟩, fun ⟨h, k⟩ => BorelIwasawa.mem_stb_iff_part_mem.2 ⟨fun i j (l : j < i) => ev_ext fun v => ?_, ?_⟩⟩
  · rw [ev_part', ev_nat, if_neg l.ne', map_zero]
    split_ifs with a b
    exacts [(if_pos a).mp (k v j i) ((if_pos b).mpr l), (if_pos a).mp (h v i j) ((if_neg b).mpr l), rfl]
  · simpa only [part_part, Set.inter_self] using part_mem_cong_of_tame (T := Sᶜ) (fun v h k => h (lv.wild k))
      (mem_cong_one.2 ⟨int h, by simpa only [map_inv] using int k⟩)

theorem diag_mem {u} (hu : IsSUnit S u) :
    ∃ m : X.nat (Cx.diag fun i => part (T i) u) ∈ standardFlagStabilizer p N S, BorelIwasawa.chi X S δ ⟨_, m⟩ = X.wt S δ fun i => part (T i) u := by
  have ok {u} (hu : IsSUnit S u) (v i j) : Ok X S v i j (ev v ((Cx.diag fun i => part (T i) u).1 i j)) := by
    by_cases e : i = j <;> by_cases t : v ∈ T j <;> simp [val_diag, e, Ok, Low, ev_part, t]
    by_cases h : v ∈ S <;> simp [h]; exact (hu v h).le
  have w (t m) : BorelIwasawa.chi X S δ ⟨X.nat (Cx.diag t), m⟩ = X.wt S δ t := by
    have : X.IsTri (X.nat (Cx.diag t)) t := fun _ _ _ => rfl
    generalize X.nat (Cx.diag t) = b at m this
    rw [BorelIwasawa.chi_eq X (h := ⟨b, m⟩) (BorelIwasawa.isTri_part X this S), BorelIwasawa.wt_part]
  refine ⟨(nat_mem X lv _).2 ⟨ok hu, ?_⟩, w _ _⟩
  rw [← map_inv, Pi.inv_def]
  simp only [← map_inv]
  exact ok fun v h => by rw [map_units_inv, hu v h, inv_one]

set_option maxHeartbeats 400000 in
theorem isPar : IsPar (BorelIwasawa.chi X S δ) (X.nat.comp (parab (prj_sq T)).subtype) (lev _) (ofCell X S T) (toCell X S T) (cellLat X S T) where
  cν := (continuous_nat X).comp continuous_subtype_val
  continuousLevi := continuous_lev _
  cn := (continuous_unipotent₃ _).comp (continuous_matrix fun i j => (continuous_apply (i, j)).comp continuous_subtype_val)
  cpr := (continuous_pi fun z => ((Units.continuous_val.comp continuous_subtype_val).matrix_elem _ _).const_mul _).subtype_mk _
  lev_lev := lev_lev _
  lev_mem x m := by
    have ok (x : parab (prj_sq T)) (h : ∀ v i j, Ok X S v i j (ev v (x.1.1 i j))) (v i j) : Ok X S v i j (ev v ((lev _ x).1.1 i j)) := by
      rw [val_lev']
      generalize x.1.1 = y at h
      by_cases a : v ∈ T i <;> by_cases b : v ∈ T j <;> simp [prj, ev_idem, a, b, h]; simp [Ok]
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, nat_mem X lv, ← Subgroup.coe_inv] at m ⊢
    rw [← map_inv]
    exact m.imp (ok x) (ok x⁻¹)
  lev_n _ := levi_unipotent _ _
  proj_section_eq q := Subtype.ext (funext fun z => (toCell_unipotent₂ X S T _ z).trans (q.2 z))
  projMul x y a b := by
    obtain ⟨x, rfl⟩ := exists_unipotent_of_levi_eq_one _ a
    obtain ⟨y, rfl⟩ := exists_unipotent_of_levi_eq_one _ b
    exact Subtype.ext (funext fun z => by simp only [← AddChar.map_add_eq_mul, Submodule.coe_add, Pi.add_apply, toCell_unipotent₂, Matrix.add_apply, mul_add])
  mem x a := by
    obtain ⟨m, rfl⟩ := exists_unipotent_of_levi_eq_one _ a
    have ok (m v i j) : Ok X S v i j (ev v ((un (prj_sq T) m).1.1 i j)) ↔
        Valued.v (ev v (idem (cellCoordinatePlaces X S T (i, j)) * m i j)) ≤ 1 ∧ ev v (idem S * (idem (cellCoordinatePlaces X S T (i, j)) * m i j)) = 0 := by
      rw [ev_unipotent_entry]
      split_ifs with a b
      · by_cases b : v ∈ S <;> by_cases c : Low X v i j <;> simp +contextual [Ok, ev_idem, cellCoordinatePlaces, a, b, c]
      · simp [Ok, ev_idem, cellCoordinatePlaces, b, Low]
      · simp [Ok, ev_idem, show v ∉ cellCoordinatePlaces X S T (i, j) from fun h => a h.1]
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, nat_mem X lv, mem_cellLat]
    rw [← Subgroup.coe_inv, ← AddChar.map_neg_eq_inv]
    simp only [ok, Matrix.neg_apply, mul_neg, map_neg, Valuation.map_neg, neg_eq_zero, and_self, toCell_unipotent₂]
    exact ⟨fun h => ⟨fun z v => (h v z.1 z.2).1, fun z => ev_ext fun v => (h v z.1 z.2).2⟩, fun h v i j => ⟨h.1 (i, j) v, congrArg (ev v) (h.2 (i, j))⟩⟩
  triv x a h := by
    obtain ⟨m, rfl⟩ := exists_unipotent_of_levi_eq_one _ a
    refine chi_one X S δ h fun i v => ?_
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, ev_nat, ← Subgroup.coe_inv, ← AddChar.map_neg_eq_inv]
    simp [ev_unipotent_entry, Prod.mk_one_one]
  compact := by
    have : IsClosed {x : _ → Af K | ∀ z, idem (cellCoordinatePlaces X S T z) * x z = x z} := by
      rw [Set.setOf_forall]; exact isClosed_iInter fun z => isClosed_eq ((continuous_apply z).const_mul _) (continuous_apply z)
    exact this.isClosedEmbedding_subtypeVal.isCompact_preimage (Adic.co_lat.1.inter_right (isClosed_eq (continuous_const_smul (idem S)) continuous_const))

theorem exists_orientation_character : ∃ (g : ℕ) (e : cell X S T →+ Fin g → ℚ_[p]), IsAdic p e ∧ cellLat X S T ≤ e.ker ∧
    ∀ u : (Af K)ˣ, ActsOnOrientationBy e (DistribSMul.toAddMonoidHom _ u) (eps p .univ ℤ_[p] (cellDet X S T u)⁻¹) := by
  obtain ⟨e, ad, k, o⟩ := exists_adic (p := p) (cellCoordinatePlaces X S T) (cell X S T) (fun _ => .rfl) rfl X.totallyComplex
  refine ⟨_, e, ad, fun q m => (k q).2 ?_, fun u => ?_⟩
  · rw [← Set.inter_eq_left.2 lv.wild, ← idem_mul, mul_smul, show idem S • q = 0 from Subtype.ext m.2, smul_zero]
  obtain ⟨A, h⟩ : IsUnit (diagonal fun z => (part (cellCoordinatePlaces X S T z) u).1) := isUnit_diagonal.2 (Pi.isUnit_iff.2 fun _ => Units.isUnit _)
  rw [show cellDet X S T u = GeneralLinearGroup.det A from Units.ext (by simp [h, cellDet])]
  refine o A _ (fun x z => ?_) fun x => funext fun z => show u.1 * x.1 z = _ from ?_ <;> simp only [h, Pi.sub_apply, mulVec_diagonal, val_part', smul_eq_mul]
  · linear_combination (u.1 - 1) * x z * idem_sq (cellCoordinatePlaces X S T z)
  · linear_combination (1 - u.1) * x.2 z

theorem wt_cell {k : ℕ} (card : ∀ v, ∃ s : Finset (Fin N), s.card = k ∧ ∀ i, v ∈ T i ↔ i ∈ s) {u : Kˣ} (hu : IsSUnit S (princ u)) :
    (X.wt S δ fun i => part (T i) (princ u)) * eps p .univ R (cellDet X S T (princ u))⁻¹ * ∏ i, δ i (part (S ∩ T i) (princ u)) = 1 := by
  have a (T : Set (Pl K)) (x) : eps p .univ R (part T x) = eps p T R x := by simp only [eps, MonoidHom.comp_apply, part_univ]
  have b := eps_princ (p := p) (R := R) .univ u X.totallyComplex
  rw [Set.compl_univ, ← a ∅, part_empty, map_one, mul_one] at b
  have c := eps_unit (R := R) .univ S lv.wild hu X.totallyComplex
  generalize princ u = x at b c
  have : cellDet X S T x * (∏ i : Fin N, part X.P (part (S ∩ T i) x) ^ i.1 * part X.Pᶜ (part (S ∩ T i) x) ^ i.rev.1) * part Sᶜ x ^ k.choose 2 =
      x ^ (k * (N - k) + k.choose 2) := idele_ext fun v => by
    obtain ⟨s, rfl, h⟩ := card v
    simp only [cellDet, MonoidHom.finset_prod_apply, map_mul, map_prod, map_pow, evalUnits_part]
    by_cases m : v ∈ S
    · rw [← count (v := v) X, if_neg (by simpa), one_pow, mul_one, pow_add, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
      refine congrArg₂ _ (Fintype.prod_congr _ _ fun z => ?_) (Fintype.prod_congr _ _ fun i => ?_)
      · simp [cellCoordinatePlaces, h, m]
      · by_cases P : v ∈ X.P <;> simp [h, m, P]
    · have (z : Fin N × Fin N) : v ∈ cellCoordinatePlaces X S T z ↔ z ∈ s ×ˢ sᶜ := by simp [cellCoordinatePlaces, h, m]
      simp [-Finset.mem_product, this, m, pow_add, Finset.card_compl]
  apply_fun eps p .univ R at this
  simp only [map_mul, map_prod, map_pow, b, c, a X.P, a X.Pᶜ, one_pow, mul_one] at this
  rw [BorelIwasawa.wt_apply, map_inv, inv_eq_of_mul_eq_one_right this, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [part_part, mul_assoc, inv_mul_eq_one, mul_rotate]

end ArtinAllFields.Cx.FlagStrata
