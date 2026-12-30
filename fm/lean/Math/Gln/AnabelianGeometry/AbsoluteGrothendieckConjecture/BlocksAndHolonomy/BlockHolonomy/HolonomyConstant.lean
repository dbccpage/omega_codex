import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.BlockHolonomy.EdgeRelation

namespace AbsoluteGrothendieck.HolonomyTower.Holo

theorem ho_core {G X Ω A : Type} [Group G] [MulAction G X] [MulAction G Ω] [AddCommGroup A]
    [DistribMulAction G A] (G0 : Subgroup G) (A0 : AddSubgroup A) (tn : A → Ω → Ω)
    (ed : X → Ω → Prop) (κ : G → A)
    (ht0 : ∀ y, tn 0 y = y) (htadd : ∀ a a' y, tn (a + a') y = tn a (tn a' y))
    (hcomp : ∀ (g : G) a y, g • tn a y = tn (g • a) (g • y))
    (hinv : ∀ (g : G) x y, ed (g • x) (g • y) ↔ ed x y) (hne : ∀ x, ∃ y, ed x y)
    (hκ : ∀ g ∈ G0, ∀ g' ∈ G0, κ (g * g') = κ g + κ g')
    (hconj : ∀ g : G, ∀ g' ∈ G0, ∃ g'' ∈ G0, g • κ g' = κ g'')
    (hact : ∀ g ∈ G0, ∀ x y, ed x y → g • y = tn (κ g) y)
    (hfix : ∀ g ∈ G0, ∀ x y, ed x y → tn (κ g) y = y → κ g ∈ A0)
    (h : G) (hL : ∀ x y y', ed x y → ed x y' → ∃ g1 ∈ G0, h • y = g1 • y ∧ h • y' = g1 • y')
    (x0 : X) (u : G) (hu : u ∈ G0) (hc : Relation.EqvGen (ho_R ed) x0 (u • x0)) :
    h • κ u - κ u ∈ A0 := by
  have hκ1 : κ 1 = 0 := by
    have := hκ 1 G0.one_mem 1 G0.one_mem
    rw [mul_one] at this
    exact (add_left_cancel (a := κ 1) (by rw [add_zero]; exact this.symm))
  have hκinv : ∀ b ∈ G0, κ b⁻¹ = -κ b := by
    intro b hb
    have := hκ b⁻¹ (G0.inv_mem hb) b hb
    rw [inv_mul_cancel, hκ1] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have hWD : ∀ x y (a b : G), ed x y → a ∈ G0 → b ∈ G0 → tn (κ a) y = tn (κ b) y → κ a - κ b ∈ A0 := by
    intro x y a b hxy ha hb he
    have hw : b⁻¹ * a ∈ G0 := G0.mul_mem (G0.inv_mem hb) ha
    have hk : κ (b⁻¹ * a) = κ a - κ b := by rw [hκ _ (G0.inv_mem hb) _ ha, hκinv b hb]; abel
    rw [← hk]
    apply hfix _ hw x y hxy
    rw [hk, sub_eq_neg_add, htadd, he, ← htadd, neg_add_cancel, ht0]
  have hEX : ∀ x y, ed x y → ∃ a ∈ G0, h • y = tn (κ a) y := by
    intro x y hxy
    obtain ⟨g1, hg1, e1, -⟩ := hL x y y hxy hxy
    exact ⟨g1, hg1, e1.trans (hact g1 hg1 x y hxy)⟩
  have hLK : ∀ x y y' (a b : G), ed x y → ed x y' → a ∈ G0 → b ∈ G0 → h • y = tn (κ a) y →
      h • y' = tn (κ b) y' → κ a - κ b ∈ A0 := by
    intro x y y' a b h1 h2 ha hb e1 e2
    obtain ⟨g1, hg1, f1, f2⟩ := hL x y y' h1 h2
    have k1 := hWD x y a g1 h1 ha hg1 (e1.symm.trans (f1.trans (hact g1 hg1 x y h1)))
    have k2 := hWD x y' b g1 h2 hb hg1 (e2.symm.trans (f2.trans (hact g1 hg1 x y' h2)))
    have := A0.sub_mem k1 k2
    rwa [sub_sub_sub_cancel_right] at this
  choose yx hyx using hne
  choose ax hax hax' using fun x => hEX x (yx x) (hyx x)
  have hR : ∀ x x', ho_R ed x x' → κ (ax x) - κ (ax x') ∈ A0 := by
    rintro x x' ⟨y0, h1, h2⟩
    obtain ⟨c, hc, ec⟩ := hEX x y0 h1
    have k1 := hLK x (yx x) y0 (ax x) c (hyx x) h1 (hax x) hc (hax' x) ec
    have k2 := hLK x' (yx x') y0 (ax x') c (hyx x') h2 (hax x') hc (hax' x') ec
    have := A0.sub_mem k1 k2
    rwa [sub_sub_sub_cancel_right] at this
  have hE : ∀ x x', Relation.EqvGen (ho_R ed) x x' → κ (ax x) - κ (ax x') ∈ A0 := by
    intro x x' hxx
    induction hxx with
    | rel a b hr => exact hR a b hr
    | refl a => rw [sub_self]; exact A0.zero_mem
    | symm a b _ ih => rw [← neg_sub]; exact A0.neg_mem ih
    | trans a b c _ _ ih1 ih2 =>
      have := A0.add_mem ih1 ih2
      rwa [sub_add_sub_cancel] at this
  set y := yx x0 with hy
  set a := ax x0 with hadef
  have hy0 : ed x0 y := hyx x0
  have ha : a ∈ G0 := hax x0
  have hay : h • y = tn (κ a) y := hax' x0
  have huy : ed (u • x0) (u • y) := (hinv u x0 y).2 hy0
  obtain ⟨b, hb, hby⟩ := hEX _ _ huy
  have k1 := hLK (u • x0) (yx (u • x0)) (u • y) (ax (u • x0)) b (hyx _) huy (hax _) hb (hax' _) hby
  have k2 := hE x0 (u • x0) hc
  have hab : κ a - κ b ∈ A0 := by
    have := A0.add_mem k2 k1
    rwa [sub_add_sub_cancel] at this
  obtain ⟨u', hu', hu'eq⟩ := hconj h u hu
  have e1 : tn (κ (u' * a)) y = tn (κ (b * u)) y := by
    calc tn (κ (u' * a)) y = tn (κ u') (tn (κ a) y) := by rw [hκ _ hu' _ ha, htadd]
      _ = tn (h • κ u) (h • y) := by rw [hu'eq, hay]
      _ = h • tn (κ u) y := (hcomp h _ _).symm
      _ = h • (u • y) := by rw [hact u hu x0 y hy0]
      _ = tn (κ b) (u • y) := hby
      _ = tn (κ (b * u)) y := by rw [hact u hu x0 y hy0, hκ _ hb _ hu, htadd]
  have hW := hWD x0 y _ _ hy0 (G0.mul_mem hu' ha) (G0.mul_mem hb hu) e1
  have := A0.sub_mem hW hab
  rw [hu'eq]
  convert this using 1
  rw [hκ _ hu' _ ha, hκ _ hb _ hu]
  abel

end AbsoluteGrothendieck.HolonomyTower.Holo
