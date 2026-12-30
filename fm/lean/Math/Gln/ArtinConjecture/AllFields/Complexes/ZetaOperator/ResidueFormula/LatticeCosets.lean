import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamEnds.CosetClasses
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.Group
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamFibreDefs
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.Zeta.ResidueFormula
open Matrix Ch ArtinAllFields.Cx Lc AmalgamFibre Edge
open Kron (pt)
open ParabolicAmalgam (adelesIntegralOffS)
attribute [-simp] Subgroup.coe_subtype
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {χ : (Af K)ˣ →* Rˣ} {a a' a'' : GA K n × GA K 1} (κ : X.KroneckerData R) {a₁ : GA K n} {y y' w : Fin n → Af K} {s : List (AmalgamVertex n K)} {φ : (Fin n → Af K) → R}
  {T : Set (Fin (n + 1))}

def toInt : S.unit K →* adelesIntegralOffS S where
  toFun x := ⟨algebraMap K _ x.1.val, ParabolicAmalgam.mem_adelesIntegralOffS.2 fun v hv => ((ArtinSoluble.Z.K.Ad.val_alg _).trans (x.2 v hv)).le⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

theorem smul_mem (x : adelesIntegralOffS S) (h : w ∈ homLat S a) : x.1 • w ∈ homLat S a := by
  simp only [mem_latOf, ParabolicAmalgam.idem_mem, mulVec_smul] at h ⊢
  exact fun j => mul_mem x.2 (h j)

theorem unit_smul_mem (x : S.unit K) : (toInt x).1 • w ∈ homLat S a ↔ w ∈ homLat S a := ⟨fun h => by
  simpa only [smul_smul, ← Subring.coe_mul, ← _root_.map_mul, inv_mul_cancel, _root_.map_one, Subring.coe_one, one_smul] using smul_mem (toInt x⁻¹) h, smul_mem _⟩

variable (lev : IsLev p S) (pos : n ≠ 0)

def unitOf : fibGrp X S a →* S.unit K where
  toFun g := ⟨g.1.1.m.2.det, fun v hv => (ArtinSoluble.Z.K.Ad.val_alg _).symm.trans (((mem_grp a lev _).1 g.1.2).2.2 v hv)⟩
  map_one' := Subtype.ext (_root_.map_one GeneralLinearGroup.det)
  map_mul' _ _ := Subtype.ext (_root_.map_mul GeneralLinearGroup.det _ _)

include lev in
theorem mem_of_side (h : idem X.Pᶜ • w = 0) : w ∈ homLat S a := by
  rw [← idem_mem_latOf, ← idem_side (X := X) lev, mul_smul, h, smul_zero]; exact zero_mem _

theorem mv_mem (g : fibGrp X S a) (w) : g.1.1.mv X w - (toInt (unitOf lev g)).1 • w ∈ homLat S a := by
  rw [Aff.mv, add_sub_assoc]
  refine add_mem (pt_mem_homLat lev ((mem_grp a lev _).1 g.1.2).1) (mem_of_side (X := X) lev (funext fun i => ?_))
  have : (onW g.1.1.m).val i = g.1.1.m.2.det.val • Pi.single i 1 := by
    ext j; simp [onW, show g.1.1.m.1 = 1 from g.2, one_apply, Pi.single_apply, eq_comm]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Kron.act_l, this, Kron.pair_smul_left, Kron.pair_single]
  exact sub_self _

include pos

theorem allowed (o : AmalgamFibre.Ok X S a T s) : Allowed s := by
  simp only [Allowed, List.forall_mem_map]
  intro u hu v hv
  have k := ((o u hu).2.2 v hv).2
  by_cases z : v.k = 0
  · simp [AmalgamVertex.kron, Kron.along, z, k.1.resolve_right fun e => last_ne pos ((e v hv).symm.trans z)]
  · simp [AmalgamVertex.kron, Kron.along, z, k.2.resolve_right fun e => z (e v hv)]

theorem of_stable {b} (e : AtEnd b s) (st : w ∈ Kron.stable X.P ((s.map AmalgamVertex.kron).map (·.1.2))) : idem (if b then X.Pᶜ else X.P) • w = 0 := by
  funext i
  cases b
  · simpa using st.1 (Pi.single i 1) (by simp only [List.forall_mem_map]; intro x m; simp [AmalgamVertex.kron, show x.k = 0 from e x m])
  · simpa using st.2 (Pi.single i 1) (by simp only [List.forall_mem_map]; intro x m; simp [AmalgamVertex.kron, (e x m).trans_ne (last_ne pos)])

theorem valAt_null (o : AmalgamFibre.Ok X S a T s) (m : φ ∈ schwartzOnComponents n R S) (z : φ ∈ vanish R R (supp X S s)) : valAt S a' κ y s φ = 0 := by
  obtain rfl | e := eq_or_ne s []
  · exact valAt_nil κ
  obtain ⟨x, mx⟩ := s.exists_mem_of_ne_nil e
  refine (allowed pos o).null κ m mx fun w st _ => z w fun b e => ⟨x, mx, ?_⟩
  have := of_stable pos e st
  cases b
  · exact this
  · rw [if_pos rfl] at this ⊢; rw [Set.sdiff_eq, ← idem_mul, mul_smul, this, smul_zero]

theorem valAt_move (o : AmalgamFibre.Ok X S a T s) (m : φ ∈ schwartzOnComponents n R S) (g : grp X S a) (h : ∀ w, g.1.mv X w - y' ∈ homLat S a' ↔ w - y ∈ homLat S a') :
    valAt S a' κ y' (s.map (.move g)) ((uni X S χ a T).ρ g φ) = χ (toH S g.1.m.2) * valAt S a' κ y s φ := by
  have al := allowed pos (ParabolicAmalgam.ok_map_move_of_mem_grp g.2 o)
  refine ((al.lin κ).smul (wt X S χ g.1.m) _ (ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.2 ((ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.1 m).mv X g.1⁻¹))).trans ?_
  rw [smul_eq_mul, wt, mul_assoc, valAt, ← integ_image (e := g.1.mv X) (ParabolicAmalgam.mvHomeo X g.1).surjective]
  simp only [h, ParabolicAmalgam.inv_mv]
  refine congrArg _ ?_
  rw [← smul_eq_mul, ← integ_mul_left (by simpa using ((κ.cocycle _).dist _ al).empty) (isSch_at m)]
  refine integ_congr (isSch_at m) fun U u _ => ?_
  have u' : Kron.IsTest .univ (g.1.mv X '' U) := ⟨u.1.image (ParabolicAmalgam.mvHomeo X g.1).continuous, (ParabolicAmalgam.mvHomeo X g.1).isOpenMap _ u.2, Set.subset_univ _⟩
  rw [← (κ.cocycle _).sym _ (.inl ⟨onW g.1.m, rfl⟩) _ U (allowed pos o) u, ← (κ.cocycle _).sym _ (.inr ⟨-g.1.t, rfl⟩) _ _ al u']
  simp only [one_mul, List.map_map, Set.image_image]
  refine congrArg₂ _ rfl (congrArg₂ _ (List.map_congr_left fun x _ => Prod.ext (Prod.ext ?_ ?_) (neg_add_cancel_left _ _)) (by simp [Aff.mv, Kron.pt_neg]))
  · exact _root_.map_mul onW g.1.m (x.v.g, x.u)
  · ext f
    refine Iff.trans ?_ (Kron.mem_map_gl ..).symm
    by_cases z : x.k = 0 <;> simp [AmalgamVertex.kron, z, -coe_units_inv]
    exact ((mulVec_injective_of_isUnit (onW g.1.m)⁻¹.isUnit).eq_iff' (mulVec_zero _)).symm

include lev

theorem comb (le : SubLat S a₁ a.1) {γ r ψ θ} (c : (cover X S χ a T).Comb s γ r φ ψ θ) (h : y' - (toInt (unitOf lev γ)).1 • y ∈ homLat S (a₁, a.2)) :
    valAt S (a₁, a.2) κ y' (s.map (.move γ.1.1)) θ = χ (toH S γ.1.1.m.2) * (r * valAt S (a₁, a.2) κ y s φ + valAt S (a₁, a.2) κ y s ψ) := by
  obtain ⟨m₁, m₂, z, m₃, nu, rfl⟩ := c
  by_cases o : AmalgamFibre.Ok X S a T s <;> simp only [Sys.res_sub, uni_sub, o, if_true, if_false, Submodule.mem_bot] at m₁ m₂ m₃
  swap
  · simp only [m₁, m₂, m₃, smul_zero, add_zero, mul_zero, (ParabolicAmalgam.cover_valid.lin γ).map_zero, valAt_zero κ lev]
  have m₄ := add_mem (Submodule.smul_mem _ r m₁) m₂
  refine (valAt_move κ pos o (add_mem m₄ m₃) γ.1 (y := y) fun w => ?_).trans ?_
  · rw [← unit_smul_mem (w := w - y) (unitOf lev γ), ← add_mem_cancel_right (sub_mem h (homLat_le le (mv_mem lev γ w))), smul_sub]
    exact iff_of_eq (congrArg _ (by abel))
  · rw [((allowed pos o).lin κ).add _ m₄ _ m₃, valAt_null κ pos o m₃ nu, add_zero, ((allowed pos o).lin κ).comb r m₁ m₂, smul_eq_mul]

theorem closed (m : φ ∈ (uni X S χ a T).sub s) : cob (valAt S a' κ y · φ) s = 0 := by
  obtain rfl | ⟨o, k⟩ := sub_cases m
  exacts [by simp [valAt_zero κ lev], (allowed pos o).closed κ k]

theorem at_true (le : SubLat S a₁ a.1) (m : φ ∈ (uni X S χ a {endPos n true}).sub s) (ne : y ∉ homLat S (a₁, a.2)) : valAt S (a₁, a.2) κ y s φ = 0 := by
  obtain rfl | ⟨o, m⟩ := sub_cases m
  · exact valAt_zero κ lev
  obtain rfl | e := eq_or_ne s []
  · exact valAt_nil κ
  obtain ⟨x, mx⟩ := s.exists_mem_of_ne_nil e
  refine (allowed pos o).null κ m mx fun w st k => (ne ?_).elim
  simpa using sub_mem (homLat_le le (add_mem (mem_of_side (X := X) lev (of_stable pos (b := true) (fun x m => (o x m).1) st)) (pt_mem_homLat lev (o x mx).2.1))) k

theorem partition {ι : Type} [Fintype ι] (ys : ι → Fin n → Af K) (h : ∀ w, w - y ∈ homLat S a' ↔ ∃ i, w - ys i ∈ homLat S a'')
    (inj : ∀ i j, ys i - ys j ∈ homLat S a'' → i = j) (m : φ ∈ (uni X S χ a T).sub s) : valAt S a' κ y s φ = ∑ i, valAt S a'' κ (ys i) s φ := by
  obtain rfl | ⟨o, m⟩ := sub_cases m
  · simp [valAt_zero κ lev]
  unfold valAt
  refine .trans (congrArg _ (funext fun w => ?_)) (integ_sum ((κ.cocycle _).dist _ (allowed pos o)) fun _ _ => isSch_at m)
  split_ifs with k
  · obtain ⟨i, hi⟩ := (h w).1 k
    rw [Fintype.sum_eq_single i fun j ne => if_neg fun hj => ne (inj _ _ (by simpa using sub_mem hi hj)), if_pos hi]
  · exact (Finset.sum_eq_zero fun i _ => if_neg fun e => k ((h w).2 ⟨i, e⟩)).symm

theorem isCo_tcov_valAt_of_subLat (le : SubLat S a₁ a.1) (y) : (translationCovering X S χ a false).IsCo (valAt S (a₁, a.2) κ y) :=
  .of_comb (tcov_valid lev) (fun _ => valAt_nil κ) fun s _ γ r φ ψ θ c => by
    have e : γ.1.1.m = 1 := γ.2
    refine (comb (χ := χ) (T := {endPos n false}) κ lev pos le (γ := ⟨γ.1, congrArg Prod.fst e⟩) (y := y) ⟨c.1, c.2, c.3⟩ ?_).trans (by simp [e])
    simp [toInt, unitOf, e]

theorem at_false (le : SubLat S a₁ a.1) (one : ∀ x : (Af K)ˣ, eps p .univ R x = 1) (y) {z : (translationCovering X S χ a false).Ch} (cl : d z = 0) :
    Sys.desc _ (valAt S (a₁, a.2) κ y) z = Sys.desc _ (val S a κ) z := by
  have := @Fintype.ofFinite _ (finite_latOf lev (homLat_le le))
  have : (translationCovering X S χ a false).desc (valAt S (a₁, a.2) κ y) =
      ∑ o : homLat S (a₁, a.2) ⧸ (homLat S a).addSubgroupOf (homLat S (a₁, a.2)), Sys.desc _ (valAt S a κ (y + o.out)) := Sys.hom_ext fun s _ φ m => by
    simp only [(isCo_tcov_valAt_of_subLat κ lev pos le y).desc_of m, LinearMap.sum_apply, (isCo_false κ lev pos _).desc_of m]
    refine partition (χ := χ) κ lev pos _ (fun w => ⟨fun h => ⟨QuotientAddGroup.mk ⟨_, h⟩, ?_⟩, fun ⟨o, h⟩ => ?_⟩) (fun i j h => ?_) m
    · rw [← sub_sub]
      have := QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' (s := (homLat S a).addSubgroupOf (homLat S (a₁, a.2))) (QuotientAddGroup.mk ⟨_, h⟩)).symm
      exact this
    · simpa [← sub_sub] using add_mem (homLat_le le h) o.out.2
    · rw [add_sub_add_left_eq_sub] at h
      rw [← QuotientAddGroup.out_eq' i, ← QuotientAddGroup.out_eq' j, QuotientAddGroup.eq_iff_sub_mem]; exact h
  simp only [this, LinearMap.sum_apply, valAt_false κ lev pos _ cl, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  exact (congrArg (· * _) (index_homLat R X lev le)).trans (by simp [one])

end ArtinAllFields.Zeta.ResidueFormula
