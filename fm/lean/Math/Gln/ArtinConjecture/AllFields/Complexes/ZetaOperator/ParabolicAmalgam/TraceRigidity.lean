import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.Trace
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.BaseChange
import Gln.ArtinConjecture.AllFields.Chains.AcyclicCarriers
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.ParabolicAmalgam
open Matrix Ch ArtinAllFields.Cx Lc AmalgamFibre Topology
open Blk (ad LeviBlockGroup val_ad)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_ext ev_idem)
open Kron (IsTest IsDist)
attribute [-simp] coe_units_inv
variable {p n g : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {χ : (Af K)ˣ →* Rˣ} {b : Bool} {c c' : List (AmalgamVertex n K) → Set (Fin n → Af K) → R}

theorem mem_sch_univ_iff_isSch {φ : (Fin n → Af K) → R} : φ ∈ schwartzOnComponents n R .univ ↔ IsSch .univ φ := by simp [mem_sch_iff_isSchwartzOnS, IsSchwartzOnS, idem_univ]

theorem free_schwartz_quotient_vanish {Q : Type} [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [FirstCountableTopology Q] [TotallyDisconnectedSpace Q] [T1Space Q] {L : AddSubgroup Q}
    (l : Tori.Lat L) {M : Submodule R (Q → R)} (h : ∀ φ, φ ∈ M ↔ IsSch .univ φ) (Z) : Module.Free R (M ⧸ (vanish R R Z).comap M.subtype) := by
  have : FirstCountableTopology (Multiplicative Q) := inferInstanceAs (FirstCountableTopology Q)
  have : TotallyDisconnectedSpace (Multiplicative Q) := inferInstanceAs (TotallyDisconnectedSpace Q)
  have : T1Space (Multiplicative Q) := inferInstanceAs (T1Space Q)
  obtain ⟨U, t⟩ := Ind.exists_tower (G := Multiplicative Q) L.toSubgroup l.2 l.1
  obtain ⟨ι, b, ind, -, H⟩ := t.exists_basis (R := R) (H := ⊥) (χ := 1) isClosed_singleton (.const _) ∅ Z
  refine BorelIwasawa.IsBas.free (e := fun k x => b k (.ofAdd x)) ⟨(H R).1, fun f m => ?_⟩ fun k => (h _).2 ?_
  · have s := (h f).1 m
    obtain ⟨w, hw⟩ := (H R).2 (fun a => f a.toAdd) ⟨by simp, s.smooth, Multiplicative.toAdd ⁻¹' tsupport f, s.compact,
      fun a ne => ⟨1, by rw [Subgroup.coe_one, mul_one]; exact subset_tsupport f ne⟩⟩ (by simp)
    exact ⟨w, fun z i => sub_eq_zero.2 (hw z i)⟩
  · obtain ⟨C, hC, d⟩ := (ind k).cpt
    exact ⟨(ind k).lc, .intro (K := Multiplicative.ofAdd ⁻¹' C) hC fun x => not_imp_comm.1 fun ne => by simpa using d _ ne, Set.subset_univ _⟩

theorem projective_stalk {a : LeviBlockGroup n (Af K)} {T} (s) : Module.Projective R ((uni X .univ χ a T).Stalk s) := by
  by_cases o : Ok X .univ a T s
  · have : FirstCountableTopology (Fin n → Af K) := ⟨fun x => (ArtinSoluble.Z.K.Ad.hasBasis_box x).isCountablyGenerated⟩
    have : Module.Free R ((uni X .univ χ a T).Stalk s) := free_schwartz_quotient_vanish (L := ArtinSoluble.Z.K.Ad.boxGrp (Fin n) .univ (1 : K))
      ⟨ArtinSoluble.Z.K.Ad.isCompact_box _ _, (ArtinSoluble.Z.K.Ad.isClopen_box _ _ one_ne_zero).2, Set.subset_univ _⟩ (by simp [o, mem_sch_univ_iff_isSch]) _
    exact .of_free
  · have : Subsingleton ((uni X .univ χ a T).sub s) := Submodule.subsingleton_iff_eq_bot.2 (if_neg o)
    infer_instance

theorem two_traces {Γ I A : Type} [Group Γ] [AddCommGroup A] [Module R A] {Φ : Sys R Γ I A} (v : Φ.Valid) (pr : ∀ s, Module.Projective R (Φ.Stalk s))
    {Δ : Subgroup Γ} [Δ.Normal] {c c' : List I → A → R} (h : Φ.IsCo c) (h' : Φ.IsCo c') (t : (Φ.res Δ.subtype).IsTrace (g + 1) c ⊤)
    (t' : (Φ.res Δ.subtype).IsTrace (g + 1) c' ⊤) : ∃ (r : Rˣ) (β : List I → A → R), Φ.IsCo β ∧ ∀ s, s.length = g + 2 → ∀ a ∈ Φ.sub s, c' s a - r * c s a = cob (β · a) s := by
  obtain ⟨z, cl, one⟩ := t.surj 1 trivial
  have bd (y : (Φ.res Δ.subtype).Ch) : Sys.desc _ c' (d y) = 0 := by
    induction y using Sys.Ch.ind with
    | of s a m => rw [t'.desc_d (v.res _ Subtype.val_injective) m, t'.closed s a m]
    | add x y i j => rw [map_add, map_add, i, j, add_zero]
  have e (x : (Φ.res Δ.subtype).Ch) (k : d x = 0) : Sys.desc _ c' x = Sys.desc _ c' z * Sys.desc _ c x := by
    obtain ⟨y, e⟩ := t.inj (x - Sys.desc _ c x • z) (by rw [map_sub, Sys.d_smul, k, cl, smul_zero, sub_zero]) (by rw [map_sub, map_smul, one, smul_eq_mul, mul_one, sub_self])
    rw [← sub_eq_zero, ← bd y, e, map_sub, map_smul, mul_comm, smul_eq_mul]
  obtain ⟨z', cl', one'⟩ := t'.surj 1 trivial
  obtain ⟨r, hr⟩ : IsUnit (Sys.desc _ c' z) := isUnit_iff_exists_inv.2 ⟨_, (e z' cl').symm.trans one'⟩
  have k := h'.sub (h.smul r.val)
  have cy : Φ.IsCocycle ⟨Φ.act, fun γ => Representation.trivial R Γ R γ, fun _ => ⊤, ⊥⟩ id id (g + 1) fun s a => c' s a - r.val • c s a :=
    ⟨⟨fun _ _ => rfl, fun s _ => k.lin s, fun γ s _ a m => k.inv γ s a m (v.sub_act γ s a m), fun _ _ _ _ _ _ => trivial, fun s u le l a m z =>
      k.null u a (v.sub_anti (List.ne_nil_of_length_eq_add_one l) le m) (v.null_anti (List.ne_nil_of_length_eq_add_one l) le z)⟩, fun s u le l a m => by
      have m := v.sub_anti (List.ne_nil_of_length_eq_add_one l) le m
      rw [ArtinSoluble.Z.K.cob_sub, ArtinSoluble.Z.K.cob_smul, t.closed u a m, t'.closed u a m]; simp⟩
  obtain ⟨β, cap, eq⟩ := cy.rigid (fun _ _ _ => Submodule.mem_top) v (fun s _ => pr s) Δ (fun _ _ _ _ => rfl)
    (fun i l x m cl => t.inj x cl (Sys.mem_of_deg (S := ⊥) _ (fun s a m j => (t.desc_of m).trans (t.deg s (by omega) a m)) m)) fun x cl => by
      rw [Sys.desc]
      split_ifs with ex
      swap; rfl
      rw [Sys.hom_ext (f := ex.choose) (g := Sys.desc _ c' - r.val • Sys.desc _ c) fun s _ a m => ?_]
      · exact sub_eq_zero.2 (hr ▸ e x cl)
      rw [ex.choose_spec s a m, LinearMap.sub_apply, LinearMap.smul_apply, t.desc_of m, t'.desc_of m, ite_eq_left_iff]
      exact fun l => by simp [t.deg s l a m, t'.deg s l a m]
  refine ⟨r, fun s a => if s.length = g + 1 then β s a else 0, ⟨by simp, fun s => ?_, fun s a m z => ite_eq_right_iff.2 fun l => cap.null s s (List.Subset.refl _) l a m z,
    fun γ s a m _ => ite_congr (by simp) (fun l => cap.eqv γ s l a m) fun _ => rfl⟩, fun s l a m => (eq s l a m).trans (ArtinSoluble.Z.K.cob_congr fun u _ j => (if_pos (by omega)).symm)⟩
  split_ifs with l
  exacts [cap.lin s l, ⟨by simp, by simp⟩]

variable (h : IsDistributionCocycle X {endPos n b} c) (k : Monic X .univ 1 b c) (h' : IsDistributionCocycle X {endPos n b} c') (k' : Monic X .univ 1 b c')
include h k h' k'

theorem rigid (nil : IsNilpotent (p : R)) (e : deg K * n = g + 1) : ∃ (r : Rˣ) (β : _ → _ → R), IsCh X {endPos n b} β ∧
    ∀ s U, IsRationalAmalgamSimplex X {endPos n b} s → s.length = g + 2 → IsTest .univ U → c' s U - r * c s U = cob (β · U) s := by
  have hw := Set.subset_univ (wild p K)
  obtain ⟨r, β, co, eq⟩ := two_traces (g := g) uni_valid projective_stalk (h.isCo_uni (a := 1) hw) (h'.isCo_uni hw) (e ▸ h.isTrace k hw nil) (e ▸ h'.isTrace k' hw nil)
  have m {s U} (o : IsRationalAmalgamSimplex X {endPos n b} s) (u : IsTest .univ U) : (fun w => if w ∈ U then 1 else 0) ∈ (uni (R := R) X .univ 1 1 {endPos n b}).sub s :=
    mem_ite_bot.2 (.inr ⟨o, mem_sch_univ_iff_isSch.2 (.ite u 1)⟩)
  refine ⟨r, fun s U => β s fun w => if w ∈ U then 1 else 0, ⟨funext fun _ => co.nil _, fun s o U V u v z => ?_,
    fun s U o u z => co.null s _ (m o u) fun w i => if_neg (Set.disjoint_right.1 z i), fun g s U o u => ?_⟩, fun s U o l u => ?_⟩
  · exact (congrArg (β s) (Set.indicator_union_of_disjoint z 1)).trans ((co.lin s).add _ (m o u) _ (m o v))
  · rw [← co.inv ⟨g, grp_univ⟩ s _ (m o u) (uni_valid.sub_act _ _ _ (m o u))]
    refine ((co.lin _).smul _ _ (m (U := g.mv X '' U) (ok_map_move_of_mem_grp grp_univ o) (u.image (mvHomeo X g) (Set.mapsTo_univ ..)))).symm.trans (congrArg (β _) ?_)
    funext; simp [image_mv, wt]
  · rw [← eq s l _ (m o u)]
    unfold latticeIntegral onLat
    simp [integ_ite (h.dist s o).empty, integ_ite (h'.dist s o).empty]

theorem htpy_cap {H : Hyp n R X S} (ok : H.Ok χ) (v : (X.leviSys S H.π χ H.𝓘).Valid) : ∃ r : Rˣ, ∀ a, Htpy R (-(deg K * n : ℕ))
    ((H.mir χ a {endPos n b}).cap (X.leviSys S H.π χ H.𝓘) AmalgamVertex.levi (deg K * n) (capOf X S χ a c'))
    ⇑(r.val • (H.mir χ a {endPos n b}).cap (X.leviSys S H.π χ H.𝓘) AmalgamVertex.levi (deg K * n) (capOf X S χ a c)) := by
  obtain ⟨g, e⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero Fintype.card_ne_zero ok.pos : deg K * n ≠ 0)
  obtain ⟨r, β, hβ, eq⟩ := rigid h k h' k' ok.nil e
  have hr : IsCh X {endPos n b} fun s U => r * c s U := ⟨by funext; simp [h.nil], fun s o => (h.dist s o).const_mul _,
    fun s U o u z => by simp [h.supp s U o u z], fun g s U o u => by rw [mul_left_comm, h.sym g s U o u]⟩
  rw [e]
  refine ⟨r, fun a => ((hβ.isCap ok).htpy (h'.isCap ok) (hr.isCap ok) mir_system_valid v fun s t le l F i => ?_).trans (.of_eq (LinearMap.congr_fun (Sys.hom_ext fun s _ F i => ?_)))⟩
  · obtain rfl | ⟨o, i⟩ := mem_sub.1 i
    · simp
    refine mem_vanish.2 fun m _ => sub_eq_zero.2 ?_
    have o := al_of_ok (admissible_mono le o)
    have i := isSchwartzOnS_slice_of_mem_tens i m.1
    rw [cob_capOf, hβ.val_cob o i, latticeIntegral, ← integ_congr (i.isSchwartz_onLat _) fun U u _ => eq t U o l u, integ_sub_left (h'.dist t o).empty (hr.dist t o).empty (i.isSchwartz_onLat _), smul_sub]; rfl
  rw [LinearMap.smul_apply, (hr.isCap ok).cap_of mir_system_valid v i, (h.isCap ok).cap_of mir_system_valid v i]
  obtain z | ⟨ne, l⟩ := CapAux.faces (g + 1) s
  · rw [z]; simp
  rw [← ((Sys.isCo_of _).lin _).smul _ _ ((h.isCap ok).mem_take v i ne (List.Subset.refl _) l)]
  obtain rfl | ⟨o, i⟩ := mem_sub.1 i
  · simp
  refine congrArg _ (funext fun m => ?_)
  rw [capOf, latticeIntegral, integ_mul_left (h.dist _ (al_of_ok (admissible_mono (List.drop_subset ..) o))).empty ((isSchwartzOnS_slice_of_mem_tens i _).isSchwartz_onLat _), smul_comm]; rfl

end ArtinAllFields.Zeta.ParabolicAmalgam
