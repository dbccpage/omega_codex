import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.NilpotentPoints
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.Cohomology
noncomputable section
namespace ArtinAllFields.Gal.Pres
open ArtinSoluble
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Frame F} {S : F.Lev} {R R₀ : Type} [CommRing R] [CommRing R₀]
  {P : GPt F n R} {π : R →+* R₀} {𝔪 : Ideal R₀} {u v : F.Prime} {Rs : Finset (Root F n)} {B : Finset F.G}

variable (P π v) in
def LocLift (U : AddSubgroup (El n R)) : Prop := ∃ X : Dec v → El n R, IsLocallyConstant X ∧ (∀ g, (X g).map π = (P.x g).map π) ∧
  ∀ g h, groupLaw₂ P.t (X g) (X h) - X (g * h) ∈ U

variable (S P π B) in
structure GlobLift (U : AddSubgroup (El n R)) (X : F.G → El n R) : Prop where
  lc : IsLocallyConstant X
  map : ∀ g, (X g).map π = (P.x g).map π
  one : X 1 = 1
  unr : ∀ g ∈ inertiaOff F.G S.set, X g = 1
  eq : ∀ g ∈ B, X g = P.x g
  mul : ∀ g h, groupLaw₂ P.t (X g) (X h) - X (g * h) ∈ U

def nilp (s : Bool) (k : Mat n R) (a c : Fin (n + 1)) : AddSubgroup (El n R) where
  carrier := {z | (∀ i l, ¬ Out (!s) i l → z.y i l = 0) ∧ (∀ j, z.e j = twist k z.y j) ∧ z.y a c = 0}
  zero_mem' := by simp [twist]
  add_mem' x y := ⟨fun i l o => by simp [x.1 i l o, y.1 i l o], fun j => by simp [x.2.1, y.2.1, twist]; ring, by simp [x.2.2, y.2.2]⟩
  neg_mem' x := ⟨fun i l o => by simp [x.1 i l o], fun j => by simp [x.2.1, twist]; ring, by simp [x.2.2]⟩

section
variable (sm : Small p π 𝔪) (near : Near b 𝔪 (P.map π)) (pt : IsPt b S ℤ (P.map π))
include sm near pt

theorem exists_lifting_obstruction (hF : F.F1) (hS : S.L1) (hB : IsGens S B) : ∃ o : F.Prime → El n R, (∀ v, o v ∈ el (RingHom.ker π)) ∧
    ∑ v ∈ S.primes, o v = 0 ∧ (∀ v U, LocLift P π v U → o v ∈ U) ∧ ∀ U, (∀ v ∈ S.primes, o v ∈ U) → ∃ X, GlobLift S P π B U X := by
  have H := near.hom pt
  obtain ⟨x, lc, hx, x1, xj⟩ : ∃ x : F.G → El n R, IsLocallyConstant x ∧ (∀ g, (x g).map π = (P.x g).map π) ∧ x 1 = 1 ∧
      ∀ j ∈ inertiaOff F.G S.set, ∀ a c, x (a * j * c) = x (a * c) := by
    obtain ⟨σ, hσ, σ1⟩ := sm.sec n
    exact ⟨fun g => σ ((P.map π).x g), H.lc.comp σ, fun g => hσ _, by simp only [H.one, σ1],
      fun j h a c => by simp only [H.mul, pt.unr j h, groupMul_one]⟩
  have xj' (j) (h : j ∈ inertiaOff F.G S.set) (a) : x (a * j) = x a := by simpa using xj j h a 1
  have res (g) : x g - 1 ∈ el (𝔪.comap π) := (res_comap π).2 (hx g ▸ H.res g)
  let M := el (n := n) (RingHom.ker π)
  have : Module (ZMod p) M := AddCommGroup.zmodModule fun z => Subtype.ext (p_smul sm.mul sm.comap.p_mem z.2)
  obtain ⟨c, hc⟩ : ∃ c : F.G → F.G → M, ∀ g h, ↑(c g h) = groupLaw₂ P.t (x g) (x h) - x (g * h) :=
    ⟨fun g h => ⟨groupLaw₂ P.t (x g) (x h) - x (g * h), (sub_ker π).2 (by simp only [map_groupMul, hx]; exact (H.mul g h).symm)⟩, fun _ _ => rfl⟩
  have key (g h) (z w : M) : groupLaw₂ P.t (x g + z) (x h + w) = x (g * h) + ↑(c g h + z + w) := by
    rw [groupMul_add_add sm.mul (Ideal.ker_le_comap π) (res g) (res h) z.2 w.2]
    simp only [AddSubgroup.coe_add, hc]; abel
  have coc : IsCoc S c := by
    refine ⟨.desc _ Subtype.val ?_ Subtype.val_injective, fun g h l => ?_, fun g => ?_, fun a d j h => ?_⟩
    · simp only [Function.comp_def, Function.uncurry, hc]
      exact ((lc.comp_continuous continuous_fst).comp₂ (lc.comp_continuous continuous_snd) (groupLaw₂ P.t)).sub (lc.comp_continuous continuous_mul)
    · have := groupMul_assoc P.t (x g + (0 : M)) (x h + (0 : M)) (x l + (0 : M))
      simp only [key, add_zero, mul_assoc, add_right_inj, Subtype.val_inj] at this
      rw [add_comm, this, add_comm]
    · constructor <;> apply Subtype.ext <;> rw [hc] <;> simp [x1]
    · constructor <;> apply Subtype.ext <;> simp only [hc, ← mul_assoc, xj j h, xj' j h]
  obtain ⟨o, sum, loc, glob⟩ := coc.local_invariants_only_obstruction hF hS hB
  refine ⟨fun v => o v, fun v => (o v).2, by simpa using congrArg M.subtype sum, fun v U ⟨X, cX, hX, m⟩ => ?_, fun U h => ?_⟩
  · let w (g : Dec v) : M := ⟨X g - x g, (sub_ker π).2 (by rw [hX, hx])⟩
    have e (g) : X g = x g + w g := (add_sub_cancel ..).symm
    refine loc v (U.comap M.subtype) w (.desc _ Subtype.val (cX.sub (lc.comp_continuous continuous_subtype_val)) Subtype.val_injective) fun g h => ?_
    have := m g h
    rwa [e g, e h, e (g * h), key, Subgroup.coe_mul, add_sub_add_left_eq_sub] at this
  obtain ⟨w, cw, w1, wj, wB, m⟩ := glob (U.comap M.subtype) h fun g => ⟨P.x g - x g, (sub_ker π).2 (hx g).symm⟩
  refine ⟨fun g => x g + w g, lc.add (cw.comp Subtype.val), fun g => by rw [matrixVectorPair_map_add, (mem_el_ker_iff_map_eq_zero π).1 (w g).2, add_zero, hx], by simp [x1, w1],
    fun g h => by simpa [wj g h, x1] using xj' g h 1, fun g h => by simp [wB g h], fun g h => ?_⟩
  rw [key, add_sub_add_left_eq_sub]; exact m g h

theorem lift_deep (d : Deep v) : LocLift P π v ⊥ := by
  obtain ⟨B, B1, Bτ, Bφ⟩ := exists_deepBasis d
  have H : IsHom (π ∘ P.t) 𝔪 fun g => (P.x g).map π := near.hom pt
  let φ := P.x (frob v)
  let τ : El n R := ⟨1 + orderPolyShift P.t (P.η v) (opow P.t φ.y (b.deg v)), (P.x (tau v)).e⟩
  have c : groupLaw₂ P.t τ φ = groupLaw₂ P.t φ τ := by
    have m := Algebra.self_mem_adjoin_singleton R (Ot.of P.t φ.y)
    refine groupLaw_comm_of_mem_adjoin P.t φ.y ?_ m
    simp only [τ, orderPolyShift, map_add, map_sum, map_smul, map_sub, Ot.of_opow, Ot.of_one]
    exact add_mem (one_mem _) (sum_mem fun i _ => Subalgebra.smul_mem _ (pow_mem (sub_mem (pow_mem m _) (one_mem _)) _) _)
  have pw (k : ℕ) : opow (π ∘ P.t) (φ.y.map π) k = ((P.x (frob v ^ k)).map π).y := by
    induction k with
    | zero => rw [pow_zero, H.one, opow_zero]; rfl
    | succ k ih => rw [opow_succ, ih, pow_succ, H.mul]; rfl
  have hτ : τ.map π = (P.x (tau v)).map π := by
    refine El.ext (Eq.trans ?_ (pt.chart v d).symm) rfl
    rw [El.map_y, Matrix.map_add _ (map_add π), Matrix.map_one _ (map_zero π) (map_one π), map_orderPolyShift, map_opow, pw]; rfl
  obtain ⟨f, hf, e, -⟩ := B.exists_isHom_lift_of_commute sm (H.sub (Dec v)) (by rw [B1]; exact H.one) ![τ, φ]
    (Fin.forall_fin_two.2 ⟨by rw [Bτ]; exact hτ, by rw [Bφ]; rfl⟩) (by simp [Fin.forall_fin_two, c])
  exact ⟨f, hf.lc, e, by simp [hf.mul]⟩

theorem lift_wild (hF : F.F1) (w : Wild v) (uni : IsUni (!up v) (P.k v)) {a c} (A : Adm (up v) a c)
    (d : ∀ g ∈ Dec v, (P.map π).δ v a g = (P.map π).δ v c g) (z : ∀ g ∈ Tors v, ((P.map π).loc v g).y a c = (1 : Mat n R₀) a c) :
    LocLift P π v (nilp (up v) (P.k v) a c) := by
  obtain ⟨B⟩ := nonempty_locBasis hF w
  have H := near.hom pt
  have L : IsHom (π ∘ P.t) 𝔪 fun g : Dec v => (P.map π).loc v g := (H.isHom_unipotentConj (pt.uni v)).sub _
  have ts := pt.tors v w _ B.s_mem
  obtain ⟨f, lc, hf, m⟩ := (wildBasis B).lift_tri sm L A (fun g => pt.tri v w g g.2) (fun g => d g g.2) (proj_eq_one.2 ⟨ts.1, z _ B.s_mem, ts.2⟩)
  obtain ⟨-, i1, i2⟩ := uni.uinv P.t
  let C (g : El n R) := groupLaw₂ P.t ⟨P.k v, 0⟩ (groupLaw₂ P.t g ⟨uinv P.t (P.k v), 0⟩)
  have Cm (g h) : groupLaw₂ P.t (C g) (C h) = C (groupLaw₂ P.t g h) := by
    simp only [C, groupMul_assoc]; rw [← groupMul_assoc P.t ⟨uinv _ _, 0⟩, i1, one_groupMul]
  have Cf (g) : (C (f g)).map π = (P.x g).map π := by
    trans (C (P.loc v g)).map π
    · simp only [C, map_groupMul, hf, GPt.loc_map]
    · simp only [C, GPt.loc, unipotentConj, groupMul_assoc, i2, groupMul_one]; rw [← groupMul_assoc, i2, one_groupMul]
  refine ⟨fun g => C (f g), lc.comp C, Cf, fun g h => ?_⟩
  obtain ⟨tr, pr⟩ := m g h
  have J : groupLaw₂ P.t (f g) (f h) - f (g * h) ∈ el (RingHom.ker π) := by rw [sub_ker, map_groupMul, hf, hf, hf, L.mul]
  generalize e : groupLaw₂ P.t (f g) (f h) - f (g * h) = y at tr pr J
  obtain ⟨y1, y2, y3⟩ := proj_eq.1 (pr.trans (map_zero _).symm)
  have hy (i l) (o : ¬ Out (!up v) i l) : y.y i l = 0 := by
    obtain o | rfl | o' := out_cases (up v) i l
    exacts [tr i l o, y1 i, absurd o' o]
  have ad {x y : El n R} (hx : x.map π - 1 ∈ el 𝔪) (hy : y ∈ el (RingHom.ker π)) : groupLaw₂ P.t (1 + y) x = x + y := by
    rw [groupMul_add_left sm.mul (by simp) ((res_comap π).2 hx) hy, one_groupMul]
  have Cy : C (1 + y) = 1 + ⟨y.y, twist (P.k v) y.y⟩ := by
    simp only [C]; rw [← groupMul_assoc, groupMul_one_add_comm_twist sm.mul ((near_map π).1 near).t uni J hy y3, groupMul_assoc, i2, groupMul_one]
  rw [Cm, sub_eq_iff_eq_add'.1 e, ← ad (by rw [hf]; exact L.res _) J, ← Cm, Cy, ad (by rw [Cf]; exact H.res _) (twist_mem _ J), add_sub_cancel_left]
  exact ⟨hy, fun _ => rfl, y2⟩
end

theorem exists_primes {A} (h : F.IsBase (n + 1) A) (hu : Wild u) :
    (∀ s, ∃ v, Wild v ∧ v ≠ u ∧ v.place ∈ A ∧ up v = s) ∧ ∃ v, Wild v ∧ v ≠ u ∧ v.place ∉ A ∧ up v = true := by
  classical
  have le := h.deg_le _ hu
  have pos : 0 < u.place.locDeg F.G := lt_of_lt_of_le (by positivity) (h.deg_ge _ hu)
  have ex (Φ : F.Prime → Prop) [i : DecidablePred Φ] (l : F.d < 4 * ∑ v ∈ @Finset.filter _ Φ i (wilds F), v.place.locDeg F.G) : ∃ v, Wild v ∧ v ≠ u ∧ Φ v := by
    by_contra! c
    refine l.not_ge ((Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (t := {u}) fun v m => ?_)).trans (by simpa))
    simp at m ⊢; grind
  have dg (s) : F.degOn (A ∩ E.P) = ∑ v ∈ wilds F with v.place ∈ A ∧ up v = s, v.place.locDeg F.G := by
    have := h.subset
    cases s
    · rw [← h.half_eq]; exact finsum_cond_eq_sum_of_cond_iff _ fun _ => by simp [ImagQuad.ConjugatePlaces, up, Wild]; tauto
    · exact finsum_cond_eq_sum_of_cond_iff _ fun _ => by simp [up, Wild]; tauto
  have h1 := h.half_ge
  have h2 := h.half_le
  refine ⟨fun s => ex _ (by rw [← dg]; omega), ex _ ?_⟩
  have e : ∑ v ∈ wilds F with up v = true, _ = _ := sum_locDeg F true
  rw [← Finset.sum_filter_add_sum_filter_not _ (·.place ∈ A)] at e
  simp only [Finset.filter_filter, and_comm (a := up _ = true), ← dg] at e
  omega

theorem redundant (base : F.IsBase (n + 1) b.A) (hu : Wild u) (hR : ∀ α ∈ Rs, α.v = u) (o : F.Prime → El n R) (sum : ∑ v ∈ wilds F, o v = 0)
    (hy : ∀ v, Wild v → ∀ i l, ¬ Out (!up v) i l → (o v).y i l = 0) (he : ∀ v, Wild v → ∀ j, (o v).e j = twist ((b.o n R).k v) (o v).y j)
    (hr : ∀ α ∈ Rs, (o α.v).y α.i α.k = 0) : ∃ s : Finset R, s.card + Rs.card + n + du n * 2 ≤ (wilds F).card * du n ∧
      (∀ a ∈ s, ∃ v i l, (o v).y i l = a) ∧ ∀ v, Wild v → o v ∈ el (Ideal.span (s : Set R)) := by
  classical
  obtain ⟨ex, c, cw, cu, cA, cup⟩ := exists_primes base hu
  choose a aw au aA aup using ex
  let V := wilds F \ Finset.univ.image a
  have mV (v) : v ∈ V ↔ Wild v ∧ ∀ s, a s ≠ v := by simp [V, -Bool.forall_bool, -Fintype.univ_bool, -Bool.exists_bool]
  let T := V.sigma fun v => pos n (!up v)
  let ρ (α : Root F n) : Σ _ : F.Prime, Fin (n + 1) × Fin (n + 1) := ⟨α.v, α.i, α.k⟩
  let D := (Rs ∪ Finset.univ.image (Root.mk c cw)).image ρ
  refine ⟨(T \ D).image fun q => (o q.1).y q.2.1 q.2.2, ?_, Finset.forall_mem_image.2 fun _ _ => ⟨_, _, _, rfl⟩, ?_⟩
  · have inj : Function.Injective ρ := by
      rintro ⟨v, _, j⟩ ⟨v', _, j'⟩ e
      obtain rfl : v = v' := congrArg (·.1) e
      by_cases h : up v <;> simpa [ρ, Root.i, Root.k, h] using e
    have c1 : (T \ D).card + D.card = T.card := Finset.card_sdiff_add_card_eq_card <| Finset.image_subset_iff.2 fun α h => by
      refine Finset.mem_sigma.2 ⟨(mV α.v).2 ⟨α.wild, fun s e => ?_⟩, mem_pos.2 (root_out α)⟩
      obtain h | h := Finset.mem_union.1 h
      · exact au s (e.trans (hR α h))
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h; exact cA (by rw [← show a s = c from e]; exact aA s)
    have c2 : D.card = Rs.card + n := by
      rw [Finset.card_image_of_injective _ inj, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ fun _ _ e => congrArg Root.j e,
        Finset.card_fin]
      exact Finset.disjoint_right.2 (Finset.forall_mem_image.2 fun j _ h => cu (hR _ h))
    have c3 : T.card = V.card * du n := by simp [T]
    have c4 : V.card + (Finset.univ.image a).card = (wilds F).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.image_subset_iff.2 fun s _ => mem_wilds.2 (aw s))
    rw [Finset.card_image_of_injective _ (Function.LeftInverse.injective aup), Finset.card_univ, Fintype.card_bool] at c4
    have := Finset.card_image_le (s := T \ D) (f := fun q => (o q.1).y q.2.1 q.2.2)
    rw [← c4, add_mul]; omega
  set I : Ideal R := Ideal.span _
  have last (f : El n R →+ R) {v} (w : Wild v) (h : ∀ v', Wild v' → v' ≠ v → f (o v') ∈ I) : f (o v) ∈ I := by
    rw [← Finset.add_sum_erase _ _ (mem_wilds.2 w), add_eq_zero_iff_eq_neg] at sum
    rw [sum, map_neg, map_sum]
    exact neg_mem (sum_mem fun v' m => h v' (mem_wilds.1 (Finset.mem_of_mem_erase m)) (Finset.ne_of_mem_erase m))
  have all {v} (w : Wild v) (h : ∀ i l, Out (!up v) i l → (o v).y i l ∈ I) : o v ∈ el I := by
    have (i) (l) : (o v).y i l ∈ I := by by_cases c : Out (!up v) i l; exacts [h i l c, by simp [hy v w i l c]]
    exact ⟨this, fun j => he v w j ▸ I.sub_mem (I.mul_mem_left _ (this _ _)) (I.mul_mem_left _ (this _ _))⟩
  have s1 {v} (w : Wild v) (ne : ∀ s, a s ≠ v) (h : v = c → ∀ j : Fin n, (o c).y j.castSucc j.succ ∈ I) : o v ∈ el I := all w fun i l out => by
    by_cases m : ⟨v, i, l⟩ ∈ D
    · obtain ⟨α, m', ⟨⟩⟩ := Finset.mem_image.1 m
      obtain m | m := Finset.mem_union.1 m'
      · simp [hr α m]
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 m; simpa [Root.i, Root.k, cup] using h rfl j
    · exact Ideal.subset_span (Finset.mem_image.2 ⟨⟨v, i, l⟩, Finset.mem_sdiff.2 ⟨Finset.mem_sigma.2 ⟨(mV v).2 ⟨w, ne⟩, mem_pos.2 out⟩, m⟩, rfl⟩)
  have s2 (j : Fin n) : (o c).y j.castSucc j.succ ∈ I := by
    have lt : j.castSucc < j.succ := Fin.castSucc_lt_succ
    have : (o c).e j ∈ I := last (.mk' (·.e j) fun _ _ => rfl) cw fun v w ne => show (o v).e j ∈ I by
      by_cases m : v.place ∈ b.A
      · simp [he v w, twist, Frame.o, m, lt.ne, lt.ne']
      · exact (s1 w (fun s e => m (e ▸ aA s)) (absurd · ne)).2 j
    simpa [he c cw, twist, Frame.o, cA, cw, cup, Out, lt.ne, lt.ne', lt.not_gt] using this
  intro v w
  by_cases! h : ∀ s, a s ≠ v
  · exact s1 w h fun _ => s2
  obtain ⟨s, rfl⟩ := h
  refine all w fun i l out => last (.mk' (·.y i l) fun _ _ => rfl) w fun v w ne => show (o v).y i l ∈ I from ?_
  rw [aup] at out
  by_cases e : up v = s
  · exact (s1 w (by rintro s' rfl; rw [aup] at e; exact ne (by rw [e])) fun _ => s2).1 i l
  · rw [hy v w i l (by rw [Bool.not_eq.2 e]; exact out_not out)]; exact zero_mem _

theorem exists_globLift (ok : Ok n b S) (hB : IsGens S B) (hu : Wild u) (hR : ∀ α ∈ Rs, α.v = u) (sm : Small p π 𝔪) (near : Near b 𝔪 (P.map π))
    (pt : IsPt b S ℤ (P.map π)) (sh : Shape S P) (r : ∀ α ∈ Rs, OnRoot (P.map π) α) :
    ∃ s : Finset R, s.card + Rs.card + n + du n * 2 ≤ (wilds F).card * du n ∧ (∀ a ∈ s, π a = 0) ∧
      ∃ X, GlobLift S P π B (el (.span s)) X := by
  have hF := ok.base.f1
  obtain ⟨o, oJ, sum, loc, glob⟩ := exists_lifting_obstruction sm near pt hF ok.l1 hB
  have deep (v) (h : v ∈ S.primes) (w : ¬ Wild v) : o v = 0 := loc v _ (lift_deep sm near pt ((ok.deep _ (S.mem_primes.1 h)).resolve_left w))
  have wild (v) (w : Wild v) := loc v _ (lift_wild sm near pt hF w (sh.uni v) (a := 0) (.inl rfl) (fun _ _ => rfl)
    fun g h => ((pt.tors v w g h).1 0).trans (by simp))
  obtain ⟨s, cs, ms, hs⟩ := redundant ok.base hu hR o
    ((Finset.sum_subset (fun v h => (mem_wilds.1 h).mem S) fun v h w => deep v h (mt mem_wilds.2 w)).trans sum) (fun v w => (wild v w).1)
    (fun v w j => by
      have (i) (l) : (P.k v i l - (b.o n R).k v i l) * (o v).y l i = 0 := sm.mul _ ((near_map π).1 near (.k v i l)) _ ((oJ v).1 _ _)
      rw [(wild v w).2.1, twist, twist]; linear_combination this j.succ j.castSucc - this j.castSucc j.succ)
    fun α h => (loc _ _ (lift_wild sm near pt hF α.wild (sh.uni _) (root_adm α) (r α h).1
      fun g hg => ((r α h).2 g hg).trans (Matrix.one_apply_ne (out_ne (root_out α))).symm)).2.2
  refine ⟨s, cs, fun a h => ?_, glob _ fun v h => ?_⟩
  · obtain ⟨v, i, l, rfl⟩ := ms a h; exact (oJ v).1 i l
  · by_cases w : Wild v; exacts [hs v w, by simp [deep v h w]]

end ArtinAllFields.Gal.Pres
