import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.ArrowCount.SelmerRank
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.ArrowCount.PointAtZero

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.YArrows2
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA ArtinSoluble.Tate Module LinearMap

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}
  {z : Point (Y n b S)} (h0 : I0 n b S ≤ z.ker) {i l : Fin (n + 1)}

include h0

theorem pt_t : z.pt.t = 0 := (I0_le_iff.1 h0).2

theorem cast_p : (p : z.k) = 0 := by
  have := (I0_le_iff.1 h0).1
  rw [← map_natCast z.f]; exact this

theorem slope_eq_zero (i l) (w : F.Prime) (hw : w.place ∉ S) : z.pt.slope b i l w = 0 := by
  simp [GPt.slope, z.isPt.η_zero w fun h => hw h.2]

theorem ratio_swap (i l : Fin (n + 1)) (g : F.G) : z.pt.ratio i l g⁻¹ = z.pt.ratio l i g := by
  simp only [GPt.ratio, inv_inv]; exact mul_comm _ _

theorem slope_symm {w : F.Prime} (hw : Deep w) (h : ∀ g ∈ Dec w, z.pt.χ i g = z.pt.χ l g) :
    z.pt.slope b l i w = z.pt.slope b i l w := by
  have hφ := frob_mem w
  have e : ∀ g ∈ Dec w, z.pt.ratio i l g = 1 ∧ z.pt.ratio l i g = 1 := fun g hg =>
    ⟨(ratio_eq_one_iff z.isPt (pt_t h0) i l g).2 (h g hg), (ratio_eq_one_iff z.isPt (pt_t h0) l i g).2 (h g hg).symm⟩
  simp only [GPt.slope, (e _ hφ).1, (e _ hφ).2, h _ (inv_mem (tau_mem hw.not_wild)), h _ (pow_mem hφ _)]

theorem cobd_mem (i l : Fin (n + 1)) :
    (fun g => z.pt.ratio i l g - 1, fun v => if Wild v ∧ up v = decide (l < i) then 1 else 0) ∈ z.arrows i l := by
  refine ⟨fun g g' => ?_, (cont_ratio z.isPt i l).sub (.const 1), fun g hg => ?_, fun w hw => slope_ratio z.isPt (pt_t h0) i l hw,
    fun v hv g hg => ?_, fun v hv => if_neg hv⟩
  · change z.pt.ratio i l (g * g') - 1 = z.pt.ratio i l g - 1 + z.pt.ratio i l g * (z.pt.ratio i l g' - 1)
    rw [ratio_mul z.isPt (pt_t h0)]; ring
  · exact sub_eq_zero.2 (ratio_unr z.isPt i l hg)
  · dsimp only; rw [if_pos hv, mul_one]

theorem entry_mem (h : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) : (z.pt.entry i l, fun v => -z.pt.k v i l) ∈ z.arrows i l := by
  have hne : i ≠ l := by rintro rfl; omega
  refine ⟨fun g g' => entry_mul z.isPt (pt_t h0) h g g', cont_entry z.isPt i l, fun g hg => ?_,
    fun w hw => entry_tau z.isPt (pt_t h0) h hw, fun v hv g hg => ?_, fun v hv => ?_⟩
  · simp [GPt.entry, z.isPt.unr g hg, Matrix.one_apply_ne hne]
  · have ho : Out (up v) i l := by
      rw [hv.2]; unfold Out
      by_cases hli : l < i
      · simp [hli]
      · simp [hli]; exact lt_of_le_of_ne (not_lt.1 hli) hne
    have e := mem_tri.1 (z.isPt.tri v hv.1 g hg) i l ho
    rw [loc_adj z.isPt (pt_t h0) h] at e
    have e2 := χ_mul_inv z.isPt (pt_t h0) l g
    change z.pt.entry i l g = (z.pt.ratio i l g - 1) * -z.pt.k v i l
    simp only [GPt.entry, GPt.ratio]
    linear_combination z.pt.χ l g⁻¹ * e + z.pt.k v i l * e2
  · change -z.pt.k v i l = 0
    rw [neg_eq_zero]
    by_cases hw : Wild v
    · refine mem_tri.1 (z.isPt.uni v).1 i l ?_
      have : (!up v) = decide (l < i) := by
        have := fun e => hv ⟨hw, e⟩
        revert this; cases up v <;> cases decide (l < i) <;> simp
      rw [this]; unfold Out
      by_cases hli : l < i
      · simp [hli]
      · simp [hli]; exact lt_of_le_of_ne (not_lt.1 hli) hne
    · rw [z.isPt.k_tame v hw, Matrix.one_apply_ne hne]

open Classical in
theorem degOn_eq {X : Set (Place p)} (hX : X ⊆ pPlaces p) :
    F.degOn X = ∑ v ∈ (wildLev F).primes, if v.place ∈ X then v.place.locDeg F.G else 0 := by
  classical
  unfold Fld.degOn
  simp only [finsum_eq_if]
  refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hv
  exact mem_wildLev.2 (hX hv.1)

theorem exists_sides (hb : F.IsBase (n + 1) b.A) (s : Bool) :
    (∃ v : F.Prime, Wild v ∧ up v = s ∧ v.place ∉ b.A) ∧ ∃ w : F.Prime, Wild w ∧ up w = s ∧ w.place ∈ b.A := by
  classical
  have hd : 0 < F.d := by
    have : Finite (𝔾 p ⧸ F.G) := inferInstanceAs (Finite (𝔾 p ⧸ F.K.toSubgroup))
    have := Subgroup.index_ne_zero_of_finite (H := F.G)
    rw [index_eq] at this; omega
  let X : Set (Place p) := if s then b.A ∩ E.P else b.A ∩ E.ConjugatePlaces
  have hX : F.degOn X = F.degOn (b.A ∩ E.P) := by cases s <;> simp [X, hb.half_eq]
  have hXp : X ⊆ pPlaces p := by cases s <;> exact fun w hw => hb.subset hw.1
  have mem : ∀ v ∈ (wildLev F).primes, v.place ∈ X ↔ up v = s ∧ v.place ∈ b.A := fun v hv => by
    have hw : v.place ∈ pPlaces p := mem_wildLev.1 hv
    cases s <;> simp [X, up, ImagQuad.ConjugatePlaces, hw, and_comm]
  rw [degOn_eq h0 hXp] at hX
  have h1 := hb.half_ge
  have h2 := hb.half_le
  have hs := sum_locDeg F s
  constructor
  · by_contra hne
    simp only [not_exists, not_and, not_not] at hne
    have e : ∑ v ∈ (wildLev F).primes, (if v.place ∈ X then v.place.locDeg F.G else 0) = F.d := by
      rw [← hs, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v hv => if_congr ?_ rfl rfl
      rw [mem v hv]
      exact ⟨And.left, fun h => ⟨h, hne v (mem_wildLev.1 hv) h⟩⟩
    omega
  · by_contra hne
    simp only [not_exists, not_and] at hne
    have e : ∑ v ∈ (wildLev F).primes, (if v.place ∈ X then v.place.locDeg F.G else 0) = 0 :=
      Finset.sum_eq_zero fun v hv => if_neg fun h =>
        hne v (mem_wildLev.1 hv) ((mem v hv).1 h).1 ((mem v hv).1 h).2
    omega

variable {ρ : MatRep F.K.toSubgroup Unit z.k} (hρ : ρ.IsRep (Y n b S) S.set) (he : ∀ g, ρ g () () = z.pt.ratio i l g)
include he

theorem arrows_eq (side : Bool) (hside : decide (l < i) = side) :
    z.arrows i l = arr (A := Y n b S) (S := S) ρ side (z.pt.slope b i l) := by
  subst hside
  have : (fun g => ρ g () ()) = z.pt.ratio i l := funext he
  unfold arr
  rw [this]
  simp only [he]

theorem ratio_tau : ∀ w, Deep w → ρ (tau w) () () - 1 = z.pt.slope b i l w * (ρ (frob w) () () - 1) := fun w hw => by
  rw [he, he]; exact slope_ratio z.isPt (pt_t h0) i l hw

theorem tate_entry_eq_ratio (g : F.G) : ρ.tate (Y n b S) g () () = z.pt.ratio l i g := by
  rw [tate_entry (cast_p h0), he, ratio_swap h0]

include hρ

theorem finite_arrows (hS : S.IsDeep) : FiniteDimensional z.k (z.arrows i l) := by
  rw [arrows_eq h0 he _ rfl]
  exact finiteDimensional_arrows hS ρ hρ _ _ (ratio_tau h0 he) fun w _ hw => slope_eq_zero h0 i l w hw

theorem pos (ok : Ok n b S) (h : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) : 1 < finrank z.k (z.arrows i l) := by
  have := finite_arrows h0 hρ he ok.deep
  have hne : i ≠ l := by rintro rfl; omega
  obtain ⟨⟨v, hv, hvs, hvA⟩, w, hw, hws, hwA⟩ := exists_sides h0 ok.base (decide (l < i))
  have hm := (isLocPt_universalPoint n b S).mem
  have ho : Out (up v) i l := by
    rw [hvs]; unfold Out
    by_cases hli : l < i
    · simp [hli]
    · simp [hli]; exact lt_of_le_of_ne (not_lt.1 hli) hne
  have a := hm (.k v i l)
  have c := hm (.k w i l)
  simp only [GPt.coord, Frame.o, Matrix.of_apply] at a c
  rw [if_pos (Or.inr ⟨hv, hvA, ho, h⟩)] at a
  rw [if_neg (by rintro (e | ⟨-, e, -⟩); exacts [hne e, e hwA]), sub_zero] at c
  have hu : IsUnit ((upt n b S).k v i l - (upt n b S).k w i l) := by
    have hm' : (upt n b S).k w i l - ((upt n b S).k v i l - 1) ∈ IsLocalRing.maximalIdeal (Y n b S) :=
      Ideal.sub_mem _ ((IsLocalRing.mem_maximalIdeal _).2 c) ((IsLocalRing.mem_maximalIdeal _).2 a)
    have := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ((IsLocalRing.mem_maximalIdeal _).1 hm')
    convert this using 1; ring
  have hk : z.pt.k v i l - z.pt.k w i l ≠ 0 := by
    have := (hu.map z.f).ne_zero
    rwa [map_sub] at this
  let x : Fin 2 → z.arrows i l := ![⟨_, cobd_mem h0 i l⟩, ⟨_, entry_mem h0 h⟩]
  have li : LinearIndependent z.k x := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    have ev := congrFun (congrArg Prod.snd (congrArg Subtype.val e)) v
    have ew := congrFun (congrArg Prod.snd (congrArg Subtype.val e)) w
    change s * (if Wild v ∧ up v = decide (l < i) then (1 : z.k) else 0) + t * -z.pt.k v i l = 0 at ev
    change s * (if Wild w ∧ up w = decide (l < i) then (1 : z.k) else 0) + t * -z.pt.k w i l = 0 at ew
    rw [if_pos ⟨hv, hvs⟩] at ev
    rw [if_pos ⟨hw, hws⟩] at ew
    have : t * (z.pt.k v i l - z.pt.k w i l) = 0 := by linear_combination ew - ev
    have ht := (mul_eq_zero.1 this).resolve_right hk
    exact ⟨by simpa [ht] using ev, ht⟩
  exact li.fintype_card_le_finrank.trans_lt' (by simp)

theorem symm (hS : S.IsDeep) (hil : i ≠ l) : finrank z.k (z.arrows i l) = finrank z.k (z.arrows l i) := by
  have hside : decide (i < l) = !decide (l < i) := by
    rcases lt_or_gt_of_ne hil with h | h <;> simp [h, h.not_gt]
  rw [arrows_eq h0 he _ rfl, arrows_eq h0 (tate_entry_eq_ratio h0 he) _ hside]
  refine finrank_arrows_symm hS ρ hρ (cast_p h0) _ _ _ (ratio_tau h0 he) (ratio_tau h0 (tate_entry_eq_ratio h0 he))
    (fun w _ hw => slope_eq_zero h0 i l w hw) (fun w _ hw => slope_eq_zero h0 l i w hw) fun w hw ht => ?_
  exact slope_symm h0 hw fun g hg => (ratio_eq_one_iff z.isPt (pt_t h0) i l g).1 ((he g).symm.trans (ht g hg))

theorem eq_selmerCorank (hS : S.IsDeep) (h : i < l)
    (hd : ∀ w ∈ S.primes, Deep w → z.pt.χ i (frob w) ≠ z.pt.χ l (frob w)) :
    finrank z.k (z.arrows i l) = 1 + selmerCorank (Y n b S) S ρ := by
  rw [arrows_eq h0 he false (by simp [h.not_gt])]
  refine finrank_arrows_selmerRank hS ρ hρ _ (ratio_tau h0 he) (fun w _ hw => slope_eq_zero h0 i l w hw) fun w hw hD e => ?_
  exact hd w hw hD ((ratio_eq_one_iff z.isPt (pt_t h0) i l _).1 ((he _).symm.trans e))

omit hρ he

theorem collides {v : F.Prime} (hv : Deep v) (h : z.pt.χ i (frob v) = z.pt.χ l (frob v)) :
    ∀ g ∈ Dec v, z.pt.χ i g = z.pt.χ l g := by
  refine eq_on_dec hv (cont_χ z.isPt i) (cont_χ z.isPt l) (χ_mul z.isPt (pt_t h0) i) (χ_mul z.isPt (pt_t h0) l)
    (χ_one z.isPt i) (χ_one z.isPt l) ?_ h
  have hp : ∀ j, z.pt.χ j (frob v ^ b.deg v) = z.pt.χ j (frob v) ^ b.deg v := fun j => by
    induction b.deg v with
    | zero => simp [χ_one z.isPt]
    | succ a ih => rw [pow_succ, χ_mul z.isPt (pt_t h0), ih, pow_succ]
  rw [χ_tau z.isPt (pt_t h0) i hv, χ_tau z.isPt (pt_t h0) l hv, hp, hp, h]

end ArtinAllFieldsProofs.YArrows2
