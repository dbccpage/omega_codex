import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Zieschang.NielsenReduction
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Zieschang.Polygon

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Zieschang
namespace Polygon
open Function

variable {Λ G α : Type} [Group G] [Sides Λ] [DecidableEq α] [Fintype α] (ι : G →* FreeGroup α)
  (s : Polygon Λ G)

def Weighs (k : Λ → ℕ) : Prop := ∀ y ≠ o, Weight (bar y = y) (ι (s.side y)) (k y)

def Reduced : Prop := ∀ u ≠ o, s.next u ≠ o → ∃ k, Short (ι (s.side u))⁻¹ k ∧ Short (ι (s.side (s.next u))) k ∧
  (ι (s.side u) * ι (s.side (s.next u))).norm + 2 * k = (ι (s.side u)).norm + (ι (s.side (s.next u))).norm

def Geodesic : Prop := ∀ y ≠ o, (ι (s.side y)).norm = 1 ∧ (ι (s.tgt y)).norm = (ι (s.src y)).norm + 1

variable {ι s} {s₀ : Polygon Λ G} {k : Λ → ℕ} {u w x y : Λ} {D : Subgroup (MulAut G)}

theorem Weighs.mirror (h : s.Weighs ι k) : s.mirror.Weighs ι k := fun y hy => by simpa using (h y hy).inv

variable [DecidableEq Λ]

theorem Valid.side_eq_inv [IsMulTorsionFree G] (hs : s.Valid) (hx : x ≠ o) (hy : y ≠ o) :
    s.side y = (s.side x)⁻¹ ↔ y = bar x ∧ y ≠ x := by
  refine ⟨fun e => ?_, fun ⟨e, h⟩ => e ▸ hs.side_bar x (e ▸ h)⟩
  have : y ≠ x := fun h => hs.side_ne_one hx (self_eq_inv.1 (h ▸ e))
  exact ⟨(hs.eq_or_eq_bar hx hy (.inr e)).resolve_left this, this⟩

theorem Valid.side_inj [IsMulTorsionFree G] (hs : s.Valid) (hx : x ≠ o) (hy : y ≠ o)
    (e : s.side y = s.side x) : y = x := by_contra fun h =>
  hs.side_ne_one hx (self_eq_inv.1 (e.symm.trans
    ((hs.side_eq_inv hx hy).2 ⟨(hs.eq_or_eq_bar hx hy (.inl e)).resolve_left h, h⟩)))

variable [Fintype Λ]

theorem Weighs.slide (h : s.Weighs ι k) (hs : s.Valid) (hu : u ≠ o) (e : s.next u = w)
    (hr : Reduces (ι (s.side u)) (ι (s.side w))) : ∃ k', ∑ y, k' y < ∑ y, k y ∧ (s.slide u w).Weighs ι k' := by
  have lower (y) : ∃ j ≤ k y, (y = u → j < k y) ∧ (y ≠ o → Weight (bar y = y) (ι ((s.slide u w).side y)) j) := by
    rw [slide_side (hs.next_ne hu e)]
    obtain rfl | h₁ := eq_or_ne y u
    · obtain ⟨j, hj, h⟩ := hr _ _ (h y hu)
      exact ⟨j, hj.le, fun _ => hj, fun _ => by
        simpa only [map_mul, apply_ite ι, map_inv, map_one, ite_true, eq_comm (a := y)] using h⟩
    obtain rfl | h₂ := eq_or_ne y (bar u)
    · obtain ⟨j, hj, h⟩ := hr False _ (by simpa [h₁.symm, hs.side_bar u h₁] using (h (bar u) (by simpa)).inv)
      exact ⟨j, hj.le, fun _ => hj, fun _ => by simpa [h₁, h₁.symm, hs.side_bar u h₁] using h.inv⟩
    exact ⟨_, le_rfl, by simpa [h₁, h₂] using h y⟩
  choose k' hle hlt hk' using lower
  exact ⟨k', Finset.sum_lt_sum (fun y _ => hle y) ⟨u, by simp, hlt u rfl⟩, hk'⟩

theorem exists_reduced (hι : Injective ι) (hs : s.Valid) (hD : s.HasPushes D) (hk : s.Weighs ι k) :
    ∃ (s' : Polygon Λ G) (k' : Λ → ℕ), s'.Valid ∧ s'.HasPushes D ∧ s'.Weighs ι k' ∧ s'.Reduced ι ∧
      s'.src o = s.src o ∧ s'.tgt o = s.tgt o := by
  induction hN : ∑ y, k y using Nat.strong_induction_on generalizing s k with | _ N ih
  subst hN
  by_contra hn
  refine hn ⟨s, k, hs, hD, hk, fun u hu hw => ?_, rfl, rfl⟩
  have ne {x : G} := (map_ne_one_iff ι hι (x := x)).2
  have huw : s.side u * s.side (s.next u) ≠ 1 := fun e =>
    not_or.2 (hs.next_ne hu rfl) (hs.eq_or_eq_bar hu hw (.inr (eq_inv_of_mul_eq_one_right e)))
  obtain h | h | h := reduces_or_short (ne (hs.side_ne_one hu)) (ne (hs.side_ne_one hw)) (map_mul ι .. ▸ ne huw)
  · obtain ⟨k', hlt, hk'⟩ := hk.slide hs hu rfl h
    have := ih _ hlt (hs.slide hu hw rfl) (hD.slide hs hu hw rfl) hk' rfl
    exact (hn (by simpa only [slide_o hu hw] using this)).elim
  · have e : s.mirror.next (s.next u) = u := by simp
    obtain ⟨k', hlt, hk'⟩ := hk.mirror.slide hs.mirror hw e (by simpa using h)
    have := ih _ hlt (hs.mirror.slide hw hu e).mirror (hD.mirror.slide hs.mirror hw hu e).mirror hk'.mirror rfl
    exact (hn (by simpa only [mirror_src, mirror_tgt, slide_o hw hu] using this)).elim
  · exact h

omit [Fintype Λ] in
theorem Reduced.exists_cancellation (hι : Injective ι) (hr : s.Reduced ι) (hs : s.Valid) (h₁ : s.tgt o = 1) :
    ∃ c : Λ → ℕ, c o = 0 ∧ c (s.next o) = 0 ∧ ∀ y ≠ o, Short (ι (s.side y)) (c y) ∧
      Short (ι (s.side y))⁻¹ (c (s.next y)) ∧
      (ι (s.src y)).norm + (ι (s.side y)).norm ≤ (ι (s.tgt y)).norm + 2 * c y := by
  have ne {y} (hy : y ≠ o) := (map_ne_one_iff ι hι).2 (hs.side_ne_one hy)
  unfold Reduced at hr
  choose! d hd using hr
  obtain ⟨c, hc⟩ : ∃ c : Λ → ℕ, ∀ u, c (s.next u) = if u ≠ o ∧ s.next u ≠ o then d u else 0 :=
    ⟨fun w => if s.next.symm w ≠ o ∧ w ≠ o then d (s.next.symm w) else 0, by simp⟩
  have left : ∀ y ≠ o, Short (ι (s.side y)) (c y) := s.next.surjective.forall.2 fun u hw => by
    rw [hc]; split_ifs with h
    exacts [(hd u h.1 h.2).2.1, short_zero (ne hw)]
  have right (u) (hu : u ≠ o) : Short (ι (s.side u))⁻¹ (c (s.next u)) := by
    rw [hc]; split_ifs with h
    exacts [(hd u h.1 h.2).1, short_zero (inv_ne_one.2 (ne hu))]
  refine ⟨c, by simpa using hc (s.next.symm o), by simp [hc], fun y hy => ⟨left y hy, right y hy, ?_⟩⟩
  refine hs.face (fun y => y ≠ o → (ι (s.src y)).norm + (ι (s.side y)).norm ≤ (ι (s.tgt y)).norm + 2 * c y)
    (fun u ih hw => ?_) o y (absurd rfl) hy
  obtain rfl | hu := eq_or_ne u o
  · simp [side, hs.src_next, h₁]
  have h₂ := (hd u hu hw).2.2
  have h₃ := (left u hu).lt (right u hu)
  have h₄ : c (s.next u) = d u := by simp [hc, hu, hw]
  have := four_point (ι (s.src u)) (ι (s.tgt u)) (ι (s.tgt (s.next u)))
  specialize ih hu
  simp only [side, hs.src_next, map_mul, map_inv, mul_assoc, mul_inv_cancel_left] at h₂ h₃ ih ⊢
  omega

theorem Reduced.geodesic (hι : Injective ι) (hr : s.Reduced ι) (hs : s.Valid) (hk : s.Weighs ι k)
    (hs₀ : s₀.Valid) (h₀ : ∀ y ≠ o, (ι (s₀.side y)).norm = 1) (hsrc : s.src o = s₀.src o)
    (h₁ : s.tgt o = 1) (h₂ : s₀.tgt o = 1) : s.Geodesic ι ∧ s₀.Geodesic ι := by
  obtain ⟨c, hc₀, hc₁, hc⟩ := hr.exists_cancellation hι hs h₁
  have step (y) (hy : y ≠ o) : (ι (s₀.tgt y)).norm ≤ (ι (s₀.src y)).norm + 1 := by
    rw [← h₀ y hy]; simpa [side] using FreeGroup.norm_mul_le (ι (s₀.src y)) (ι (s₀.side y))
  have lt (y) (hy : y ≠ o) := (hc y hy).1.lt (hc y hy).2.1
  have total : ∑ y, ((ι (s₀.tgt y)).norm + (ι (s.src y)).norm + c (s.next y)) =
      ∑ y, ((ι (s₀.src y)).norm + (ι (s.tgt y)).norm + c y) := by
    simp only [Finset.sum_add_distrib, ← hs.src_next, ← hs₀.src_next, Equiv.sum_comp s.next c,
      Equiv.sum_comp s.next fun y => (ι (s.src y)).norm, Equiv.sum_comp s₀.next fun y => (ι (s₀.src y)).norm]
  have each := (Finset.sum_eq_sum_iff_of_le fun y _ => by
    obtain rfl | hy := eq_or_ne y o
    · simp [h₁, h₂, hsrc, hc₀, hc₁]
    linarith [step y hy, lt y hy, (hc y hy).2.2]).1 total
  have tight (y) (hy : y ≠ o) : (ι (s.side y)).norm = c y + c (s.next y) + 1 ∧
      (ι (s₀.tgt y)).norm = (ι (s₀.src y)).norm + 1 := by
    constructor <;> linarith [step y hy, lt y hy, (hc y hy).2.2, each y (by simp)]
  have zero (y) : c y = 0 := by
    refine hs.vertex (c · = 0) (fun y h => show c (s.next (bar y)) = 0 from ?_) o y hc₀
    obtain rfl | hy := eq_or_ne y o
    · simpa
    have := (tight y hy).1
    by_cases hb : bar y = y
    · have hle := (hc y hy).2.1.le
      have := (hk y hy).odd hb
      rw [FreeGroup.norm_inv_eq] at hle
      rw [hb]; omega
    have hlt := (hc y hy).2.1.lt (by simpa [hs.side_bar y hb] using (hc (bar y) (by simpa)).2.1)
    rw [FreeGroup.norm_inv_eq] at hlt
    omega
  refine ⟨fun y hy => ?_, fun y hy => ⟨h₀ y hy, (tight y hy).2⟩⟩
  have := tight y hy; have := each y (by simp); have := zero y; have := zero (s.next y)
  omega

omit [Fintype α] [Fintype Λ] [DecidableEq Λ] in
theorem Geodesic.exists_side (hι : Injective ι) (hg : s.Geodesic ι) (hg₀ : s₀.Geodesic ι) (hs : s.Valid)
    (hs₀ : s₀.Valid) (hsrc : s.src o = s₀.src o) (h₁ : s.tgt o = 1) (h₂ : s₀.tgt o = 1) (y : Λ) :
    ∃ z, (z = o ↔ y = o) ∧ s.src z = s₀.src y ∧ s.tgt z = s₀.tgt y := by
  have base : ∃ z, (z = o ↔ (o : Λ) = o) ∧ s.src z = s₀.src o ∧ s.tgt z = s₀.tgt o := ⟨o, .rfl, hsrc, h₂ ▸ h₁⟩
  refine hs₀.face.inv (fun y => ∃ z, (z = o ↔ y = o) ∧ s.src z = s₀.src y ∧ s.tgt z = s₀.tgt y)
    (s₀.next.surjective.forall.2 fun y ⟨z, _, e, _⟩ => ?_) o y base
  obtain ⟨z, rfl⟩ := s.next.surjective z
  rw [show s₀.next⁻¹ (s₀.next y) = y by simp]
  rw [hs.src_next, hs₀.src_next] at e
  obtain rfl | hy := eq_or_ne y o
  · exact base
  have hy' := hg₀ y hy
  have hz : z ≠ o := fun h => by simp [← e, h, h₁] at hy'
  refine ⟨z, by simp [hy, hz], hι (inv_mul_eq_one.1 (FreeGroup.norm_eq_zero.1 ?_)), e⟩
  have hz' := hg z hz
  have := four_point (ι (s.src z)) (ι (s₀.tgt y)) (ι (s₀.src y))
  rw [← FreeGroup.norm_inv_eq] at hy'
  simp only [side, e, map_mul, map_inv, mul_inv_rev, inv_inv] at hy' hz'
  omega

theorem HasPushes.of_letters (hι : Injective ι) (hD : s.HasPushes D) (hs : s.Valid) (hk : s.Weighs ι k)
    (hs₀ : s₀.Valid) (h₀ : ∀ y ≠ o, (ι (s₀.side y)).norm = 1) (hsrc : s.src o = s₀.src o)
    (h₁ : s.tgt o = 1) (h₂ : s₀.tgt o = 1) : s₀.HasPushes D := by
  have : IsMulTorsionFree G := hι.isMulTorsionFree ι
  obtain ⟨s, k, hs, hD, hk, hr, e, e'⟩ := exists_reduced hι hs hD hk
  rw [← e] at hsrc
  rw [← e'] at h₁
  obtain ⟨hg, hg₀⟩ := hr.geodesic hι hs hk hs₀ h₀ hsrc h₁ h₂
  choose π ho hπ using hg.exists_side hι hg₀ hs hs₀ hsrc h₁ h₂
  have hside (y) : s.side (π y) = s₀.side y := by simp [side, hπ]
  have hloop (P) : s.loop P = s₀.loop P := by simp [loop, hsrc, h₁, h₂]
  have inj : Injective π := fun y x e => by
    have : y = o ↔ x = o := by rw [← ho, e, ho]
    obtain rfl | hx := eq_or_ne x o
    exacts [this.2 rfl, hs₀.side_inj hx (mt this.1 hx) (by rw [← hside, e, hside])]
  intro x hx
  have hbar : bar (π x) = π (bar x) := by
    have key (y) (hy : y ≠ o) : π y = bar (π x) ∧ π y ≠ π x ↔ y = bar x ∧ y ≠ x := by
      rw [← hs₀.side_eq_inv hx hy, ← hs.side_eq_inv (mt (ho x).1 hx) (mt (ho y).1 hy), hside, hside]
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective inj (bar (π x))
    have := key y (by rwa [Ne, ← ho, hy, bar_eq_o, ho])
    have := key (bar x) (by simpa)
    clear key ho hπ hside hloop h₀
    grind
  obtain ⟨p, hp, h⟩ := hD (π x) (mt (ho x).1 hx)
  exact ⟨p, hp, by simpa only [hbar, hπ, hloop] using h.loop, fun y hy => by
    simpa only [hbar, hπ, hloop, hside, inj.eq_iff] using h.side (π y) (mt (ho y).1 hy)⟩

end Polygon

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Zieschang
