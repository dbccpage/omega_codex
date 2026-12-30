import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.CellTrace
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.ChainMap
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.ParabolicAmalgam
open Matrix Ch ArtinAllFields.Cx Lc AmalgamFibre Topology
open Blk (ad LeviBlockGroup val_ad)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_ext ev_idem)
open Kron (IsTest IsDist)
attribute [-simp] coe_units_inv
open Cell
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)} {χ : (Af K)ˣ →* Rˣ}
  {a : LeviBlockGroup n (Af K)} {b : Bool} {s : List (AmalgamVertex n K)} {H : Hyp n R X S} {F : GA K n × (Fin n → Af K) → H.W}

theorem endCap_chart {tr : _ → _ → R} (lev : IsLev p S) (h : X.IsCellTrace S b tr) (z : ∀ x ∈ s, oth b x.t = 0) (i : F ∈ tens a H) :
    X.endCap S b tr (s.map (AmalgamVertex.high 0)) (chart X S χ a F) = capOf X S χ a (ctr tr) s F := by
  have e : (s.map (AmalgamVertex.high 0)).map Vx.g = s.map (fr b) := by
    rw [List.map_map]
    refine List.map_congr_left fun x m => congrArg (· * _) (.trans (congrArg mat ?_) mat_inj)
    rw [sub_eq_iff_eq_add', ← z x m, oth_add_inj_cmp]
  have bs : base b s = 0 := by cases s; exacts [rfl, z _ List.mem_cons_self]
  have t0 := (h.cocycle.dist (s.map (fr b)) trivial).empty
  have ds : IsDist .univ (ctr tr s) := fun U V u v z => .trans (congrArg (tr _) (Set.ext fun _ => and_or_left))
    (h.cocycle.dist _ trivial _ _ (test_Z lev u) (test_Z lev v) (Set.disjoint_left.2 fun _ i j => Set.disjoint_left.1 z i.2 j.2))
  funext m
  simp only [Side.endCap, e, chart_cell lev.wild i, capOf, point]
  by_cases k : a.2⁻¹ * m.2 ∈ lat p 1 S
  swap; simp [k, integ_zero t0]
  by_cases l : a.1⁻¹ * m.1 ∈ lat p n S
  swap
  · have this (w) : F (m.1, w) = 0 := ((mem_tens.1 i).2 w).2 _ l
    simp only [this, smul_zero, ite_self, integ_zero t0]
    exact (smul_eq_zero_of_right _ (latticeIntegral_zero₂ X)).symm
  simp only [k, and_true, if_true]
  refine (congrArg (X.cellWt R S b m • ·) (integ_eq (m := a) lev h bs ((isSchwartzOnS_slice_of_mem_tens i m.1).smul (fac X S χ m : R)))).trans ?_
  have v : vol p R S b (ad b a) = vol p R S b (ad b m) := by
    cases b
    · simp [vol, EndPlaces, eps]
    rw [← inv_mul_eq_one, ← map_inv, ← map_inv, ← map_mul, ← map_mul]
    have := eps_unit (R := R) Sᶜ S lev.wild (isSUnit_det S (Lat.mem.1 (ad_mem_lat (b := true) (m := a⁻¹ * m) lev.wild l k)))
    rwa [det_part, eps_part le_rfl, eps_part le_rfl] at this
  have sm (r : R) : latticeIntegral S (ad false a) (ctr tr) s (r • fun w => F (m.1, w)) = r • latticeIntegral S (ad false a) (ctr tr) s fun w => F (m.1, w) :=
    .trans (congrArg (integ _) (funext fun _ => by simp [onLat])) (integ_smul ds ((isSchwartzOnS_slice_of_mem_tens i m.1).isSchwartz_onLat _) r)
  simp only [sm, smul_smul, v, ← mul_assoc, wt_vol lev]
  rw [← Units.val_mul]
  congr 2
  apply Additive.ofMul.injective
  simp [fac_apply, eps_part (side_le X lev.wild)]

variable (b) in
def back (j : SubspaceFlagVertex K n × SubspaceFlagVertex K 1) : SubspaceFlagVertex K n × SubspaceFlagVertex K 1 := leviVertex₂ b (AmalgamVertex.high 0 ⟨j.1, j.2.g, endPos n b, 0⟩)

variable (h : H.Ok χ)
include h

theorem leviVx_smul {γ} (m : γ ∈ par (endSub n K b)) (v) : leviVertex₂ b (γ • v) = (X.leviSys S H.π χ H.𝓘).act (split b γ).2 (leviVertex₂ b v) :=
  (h.isCocycle (X.isCellTrace h.lev).cocycle).act ⟨γ, m⟩ v

theorem htpy_back (b) : (X.leviSys S H.π χ H.𝓘).IsMap (X.leviSys S H.π χ H.𝓘) id (back b) id ∧ Htpy R 0 ((X.leviSys S H.π χ H.𝓘).map _ (back b) id) id := by
  have fl (j : SubspaceFlagVertex K n × SubspaceFlagVertex K 1) (F) (m : F ∈ j.1.fl) : F ∈ (back b j).1.fl :=
    ⟨_, ⟨b, F, .inr (.inr m), rfl, by have := F.finrank_le; cases b <;> simp_all [endPos]⟩, by
      rw [if_pos (end_mem_high rfl)]
      change Submodule.map _ _ = _
      exact le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_left) fun z i => ⟨Fin.snoc z 0, by simpa [mem_lift], by funext; simp⟩⟩
  have v := h.kunneth.1
  have nu (s) : (X.leviSys S H.π χ H.𝓘).null s ≤ (X.leviSys S H.π χ H.𝓘).null (s.map (back b) ++ s) := fun f z m al => z m fun F sh => al F (by
    simp only [Shares, List.forall_mem_map, List.forall_mem_append] at sh ⊢
    exact ⟨fun j i => fl j F (sh j i), sh⟩)
  have su (s) : (X.leviSys S H.π χ H.𝓘).sub s ≤ (X.leviSys S H.π χ H.𝓘).sub (s.map (back b) ++ s) := sup_le_sup_left (nu s) _
  have ac (m j) : back b ((X.leviSys S H.π χ H.𝓘).act m j) = (X.leviSys S H.π χ H.𝓘).act m (back b j) := by
    have := leviVx_smul h (levi_mem_par b m)
    rw [split_levi] at this
    rw [back, back, ← this, ← high_move (y := ⟨j.1, 1, 0, 0⟩) ⟨0, m⟩]
    refine congrArg (leviVertex₂ b) ?_
    simp only [AmalgamVertex.move, map_zero, add_zero]; rfl
  generalize X.leviSys S H.π χ H.𝓘 = Φ at *
  have i : Φ.IsMap Φ id id id := ⟨by simp, fun _ _ => ⟨by simp, by simp⟩, by simp, by simp, by simp⟩
  have k : Φ.IsMap Φ id (back b) id := ⟨ac, i.lin, i.eqv, fun s ne _ m => v.sub_anti (by simpa) (List.subset_append_left ..) (su s m),
    fun s ne _ _ m => v.null_anti (by simpa) (List.subset_append_left ..) (nu s m)⟩
  refine ⟨k, (k.prism i v v fun s _ f m => ?_).trans (.of_eq (LinearMap.congr_fun (Sys.hom_ext (g := .id) fun s _ f m => by simp [i.map_of m])))⟩
  rw [List.map_id]
  exact ⟨su s m, fun z => nu s z⟩

theorem toLevi_cap (a b) : Htpy R (-(deg K * n : ℕ)) (X.toLevi S b H.π χ H.𝓘 {b} ∘ H.mirrorChainMap χ a {endPos n b} (H.edge χ b))
    ((H.mir χ a {endPos n b}).cap (X.leviSys S H.π χ H.𝓘) AmalgamVertex.levi (deg K * n) (capOf X S χ a (ctr (X.cellTr n R S b)))) := by
  have tr : X.IsCellTrace S b (X.cellTr n R S b) := X.isCellTrace h.lev
  have v := h.kunneth.1
  have cy := (isDistributionCocycle_cell_trace h.lev tr).isCocycle (a := a) (e := deg K * n) h
  obtain ⟨k, ht⟩ := htpy_back h b
  refine .trans (.of_eq (mir_chain_linearMap_ext (X.toLevi S b H.π χ H.𝓘 {b} ∘ₗ H.mirrorChainMap χ a {endPos n b} (H.edge χ b)) (Sys.map _ _ (back b) id ∘ₗ Sys.cap _ _ _ _ _) fun s x F o m i => ?_))
    ((ht.right (cy.isHom mir_system_valid v)).cast (add_zero _))
  obtain ⟨t, x, G, o, m, i, z, e⟩ : ∃ t x G, Ok X S a {endPos n b} t ∧ x ∈ t ∧ G ∈ tens a H ∧ x.t = 0 ∧ Sys.of _ t G = (H.mir χ a {endPos n b}).of s F :=
    have g := shift_mem ((intGrp X S a).neg_mem (o x m).2.1)
    ⟨_, _, _, ok_map_move_of_mem_grp g o, List.mem_map_of_mem m, tens_act ⟨_, g⟩ i, by simp, mir_system_valid.of_act ⟨_, g⟩ (mem_sub.2 (.inr ⟨o, i⟩))⟩
  have j : G ∈ (H.mir χ a {endPos n b}).sub t := mem_sub.2 (.inr ⟨o, i⟩)
  have c : chart X S χ a G ∈ (X.parSys S b H.π χ H.𝓘).sub (t.map (AmalgamVertex.high 0)) := mem_ite_bot.2 (.inr ⟨shares_high (atEnd_of o), chart_mem h i,
    fun g al => by_contra fun ne => let ⟨_, _, _, c, _⟩ := chart_ne ne; (c.std h al).1⟩)
  have eq := LinearMap.congr_fun (h.toLevi_comp b) (Sys.of _ (t.map (AmalgamVertex.high 0)) (chart X S χ a G))
  rw [LinearMap.comp_apply, (h.shapiro b).2.1.map_of c, List.map_id, id, (h.isCocycle tr.cocycle).cap_of (h.shapiro b).1 v c, List.length_map, ← List.map_take,
    ← List.map_drop, endCap_chart h.lev tr (fun y l => by rw [oth_eq_of_atEnd o (atEnd_of o) (List.mem_of_mem_drop l) m, z, map_zero]) i] at eq
  rw [← e, LinearMap.comp_apply, LinearMap.comp_apply, (tgt_rel h (Set.notMem_empty b)).mirrorChainMap_of o m i, cy.cap_of mir_system_valid v j]
  simp only [z, Kron.pt_zero, zero_add]
  refine eq.trans ?_
  obtain z | ⟨ne, l⟩ := CapAux.faces (deg K * n) t
  · rw [z]; simp
  rw [k.map_of (cy.mem_take v j ne (List.Subset.refl _) l), List.map_map, List.map_map]
  refine congrArg (Sys.of _ · _) (List.map_congr_left fun y l => ?_)
  have l := List.mem_of_mem_take l
  rw [Function.comp_apply, ← z, ← high_base o (atEnd_of o) m l l, leviVx_smul h (rad_mem_par ..), split_rad, v.act_one]
  exact congrArg (leviVertex₂ b) (by ext1 <;> simp only [AmalgamVertex.high, AmalgamVertex.levi, sub_self, atEnd_of o y l, Vx.plain_g])

end ArtinAllFields.Zeta.ParabolicAmalgam
