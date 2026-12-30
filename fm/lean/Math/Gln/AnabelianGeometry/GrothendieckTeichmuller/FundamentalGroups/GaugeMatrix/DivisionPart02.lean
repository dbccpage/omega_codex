import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.DivisionPart03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part07

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem isDivisibleVector_vecMul₂ {L : ℕ} {t : Fin 2 → ProfiniteIntegerRing₂} (g : M2) (h : IsDivisibleVector L t) : IsDivisibleVector L (t ᵥ* g) := fun k =>
  show (L : ProfiniteIntegerRing₂) ∣ ∑ i, t i * g i k from Finset.dvd_sum fun i _ => (h i).mul_right (g i k)

private theorem inv_cont {A : Type} [TopologicalSpace A] [T2Space A] [Nonempty A] {s : Set A}
    (hs : IsCompact s) {τ : A → A} (hc : Continuous τ) (hb : Set.BijOn τ s s) :
    ContinuousOn (Function.invFunOn τ s) s := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨τ '' (s ∩ t), ((hs.inter_right ht).image hc).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, ⟨hb.surjOn.mapsTo_invFunOn h2, h1⟩, hb.invOn_invFunOn.2 h2⟩, h2⟩
  · rintro ⟨⟨z, ⟨h1, h2⟩, rfl⟩, h3⟩
    exact ⟨by rw [Set.mem_preimage, hb.invOn_invFunOn.1 h1]; exact h2, h3⟩

private theorem tr_mul (B : Fam) {J : Type} (c a b : G (M J)) :
    tr B c c (a * b) = tr B c c a * tr B c c b := by simp only [tr, map_mul]; group

private theorem lp_pair (l : BaseFacts) {Q : Type} [Group Q] [TopologicalSpace Q] [IsProfiniteGroup Q]
    (Γ : Subgroup (Q × Q)) (hc : IsClosed (Γ : Set (Q × Q))) (a b : Q) (m : ProfiniteInt₃) (h : (a, b) ∈ Γ) :
    (lp a m, lp b m) ∈ Γ := by
  have z := l.p1.zp (Q × Q) Q (a, b)
  have e : (lp a m, lp b m) = lp (a, b) m :=
    Prod.ext (z.2.2.1 (ContinuousMonoidHom.fst Q Q) m).2.symm
      (z.2.2.1 (ContinuousMonoidHom.snd Q Q) m).2.symm
  have k : zp (a, b) m ∈ Γ :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (Set.singleton_subset_iff.2 h)) hc
      (z.2.2.2.2.2.2.2.1.le ⟨m, rfl⟩)
  rw [e]
  exact mul_mem (mul_mem k k) h

private theorem lab {K : Type} {L : ℕ} (hL : Odd L) {w : Option (Fin 3 ⊕ K)} (hw : Cusp w) :
    ∃ q : Fin 2 → ℤ, IsLatticeClassLabel (rv q) w ∧ IsDivisibleVector L (zv q) := by
  obtain ⟨n, rfl⟩ := hL
  have h : ∀ v : Fin 2 → ℤ, ∃ q : Fin 2 → ℤ, Lat 2 (rv q - rv v) ∧ IsDivisibleVector (2 * n + 1) (zv q) := fun v =>
    ⟨fun k => (2 * n + 1 : ℕ) * v k, fun k => ⟨n * v k, by simp only [rv, Pi.sub_apply]; push_cast; ring⟩,
      fun k => ⟨v k, by simp only [zv]; push_cast; ring⟩⟩
  rcases hw with rfl | ⟨k, rfl⟩
  · obtain ⟨q, h1, h2⟩ := h ![0, 1]
    refine ⟨q, Or.inl ⟨rfl, ?_⟩, h2⟩
    have : rv ![0, 1] = ![0, 1] := by funext i; fin_cases i <;> simp [rv]
    rwa [this] at h1
  · obtain ⟨q, h1, h2⟩ := h (![![0, 0], ![1, 0], ![1, 1]] k)
    refine ⟨q, Or.inr ⟨k, rfl, ?_⟩, h2⟩
    have : rv (![![0, 0], ![1, 0], ![1, 1]] k) = ep k := by
      funext i; fin_cases k <;> fin_cases i <;> simp [rv, ep]
    rwa [this] at h1

private theorem s_comm (L : ℕ) (g : M2) : aff g 0 * aff (L • 1) 0 = aff (L • 1) 0 * aff g 0 := by
  have : (of fun _ : Unit => (0 : Fin 2 → ProfiniteIntegerRing₂)) = 0 := rfl
  simp only [aff, fromBlocks_multiply, this, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    smul_mul_assoc, mul_smul_comm, mul_one, one_mul]

private theorem s_can {L : ℕ} (hL : 0 < L) {A A' : M3}
    (h : A * aff (L • 1) 0 = A' * aff (L • 1) 0) : A = A' := by
  have k : aff (L • 1) 0 * fromBlocks 1 0 0 (L • 1) = L • (1 : M3) := by
    have : (of fun _ : Unit => (0 : Fin 2 → ProfiniteIntegerRing₂)) = 0 := rfl
    rw [← fromBlocks_one, fromBlocks_smul]
    simp only [aff, fromBlocks_multiply, this, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, mul_one, one_mul, smul_zero]
  have h2 := congrArg (· * fromBlocks 1 0 0 (L • 1)) h
  simp only [mul_assoc, k, mul_smul_comm, mul_one] at h2
  funext i j p
  have h3 : L • A i j p = L • A' i j p := congrFun (congrFun (congrFun h2 i) j) p
  rw [nsmul_eq_mul, nsmul_eq_mul] at h3
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hL.ne') h3

private theorem t_one (l : BaseFacts) {J : Type} [Finite J] {u : J} {a : M J} {g : G (M J)}
    (h : IsClusterTwist {u, u} a g) : g = 1 := by
  obtain ⟨o, ho⟩ := ((l.p3.ord J).1 [{u, u}] (by
    intro A hA B hB
    rw [List.mem_singleton] at hA hB
    exact Or.inl (hA.trans hB.symm).le)).1
  obtain ⟨F, hF, rfl⟩ := (l.p3.ro J a o).2 _ g h (ho _ (List.mem_singleton_self _))
  exact ((l.p3.fr J o a).2.2 F hF).2.1 _ (Or.inl (by simp))

private theorem mer (qn3 : TwistNameFact3) (qn2 : TwistNamesExistUnique) (qn6 : TwistNameFact6) (c1 : C1) (c2 : C2) (qn1 : TwistNameFact1) (b0 : B0)
    {m B} (f : FixedUniformizationData m B) {K : Type} [Finite K] {L : ℕ} {x x' : X K} {c} (hs : Sc L x x')
    (h : f.E x c) (u : K) (w : Option (Fin 3 ⊕ K)) (hw : w ≠ some (.inr u)) :
    ∃ a a' b b', (a, a') ∈ f.DivisionRelation L x x' ∧ (b, b') ∈ f.DivisionRelation L x x' ∧ tr B c c a = lp b m ∧
      IsPairTwist (.inr u) w (f.Wm K x') a' ∧ IsPairTwist (.inr u) w (f.Wm K x') b' := by
  have bb := (b0 m B f.sys _ _ c h.2.1).2.2
  have cu : Cusp w → ∃ a a' b b', (a, a') ∈ f.DivisionRelation L x x' ∧ (b, b') ∈ f.DivisionRelation L x x' ∧
      tr B c c a = lp b m ∧ IsPairTwist (.inr u) w (f.Wm K x') a' ∧ IsPairTwist (.inr u) w (f.Wm K x') b' := by
    intro hc
    obtain ⟨q, hq, hd⟩ := lab hs.1 hc
    obtain ⟨-, ⟨a, ha⟩, k, -⟩ := c1 f.toEl K x u q
    have ca := k a w ha hq
    obtain ⟨b, h1, h2⟩ := (bb _ _ ca.2.1).1
    obtain ⟨q', h3, -⟩ := (qn2 f.toEl K x u b).1 w hc h1
    have e := (qn6 m B f K x u c a b h h2).1 w _ q' ca h3
    obtain ⟨a', k1, k2⟩ := (qn3 f.toEl K L x x' u a hs).1 w _ ca hd
    obtain ⟨b', k3, k4⟩ := (qn3 f.toEl K L x x' u b hs).1 w _ h3 (e ▸ isDivisibleVector_vecMul₂ _ hd)
    exact ⟨a, a', b, b', k1, k3, h2, k2, k4⟩
  rcases w with _ | k | j
  · exact cu (Or.inl rfl)
  · exact cu (Or.inr ⟨k, rfl⟩)
  · have hj : j ≠ u := fun e => hw (by rw [e])
    obtain ⟨a, ha⟩ := (c2 f.toEl K x u j 1 0 hj).1
    have ca := qn1 f.toEl K x u j 1 0 a hj ha
    have hd : IsDivisibleVector L (zv 0) := fun k => by simp [zv]
    obtain ⟨b, h1, h2⟩ := (bb _ _ ca.2.1).1
    have h3 := (qn6 m B f K x u c a b h h2).2 j _ _ ca h1
    obtain ⟨a', k1, k2⟩ := (qn3 f.toEl K L x x' u a hs).2.1 j _ _ ca hd
    obtain ⟨b', k3, k4⟩ := (qn3 f.toEl K L x x' u b hs).2.1 j _ _ h3 (isDivisibleVector_vecMul₂ _ hd)
    exact ⟨a, a', b, b', k1, k3, h2, k2, k4⟩

theorem divisionGraphFact_of_twistFacts (l : BaseFacts) (inj : TowerInjectivityStatement) (ql4 : DivisionFact4) (qn3 : TwistNameFact3) (qn2 : TwistNamesExistUnique) (qn6 : TwistNameFact6) (c1 : C1) (c2 : C2)
    (qn1 : TwistNameFact1) (b0 : B0) : DivisionGraphFact := by
  intro m B f K _ L x x' c hL hτ hx h
  have hs : Sc L x x' := ⟨hL, hτ, hx⟩
  have hI : x'.1.1 = I := hτ.symm.trans h.1
  obtain ⟨α, ab, ac, am, aD⟩ := ql4 m B f K L x x' c hs h
  obtain ⟨-, ⟨Γ, hΓ⟩, h0⟩ := ql0_of_lib_k0 l (K0_of_Lib l) f.toEl K L x x' hs
  have on : ∀ g ∈ ProfiniteFundamentalGroup (f.Wm K x'), ∃ a, (a, g) ∈ f.DivisionRelation L x x' := fun g hg => by
    obtain ⟨q, hq, rfl⟩ := (snd_image_divisionPairs_eq f.toEl K L x x' hL hτ hx).ge hg
    exact ⟨q.1, hq⟩
  obtain ⟨d, hd, ov⟩ := (l.pu m B f.sys _ _ .inl (f.Wm K x') (f.Wm K x') (f.Wm K x')
    (f.Wm K x')).2.2 f.c4 (by rw [f.h4 K x' hI]; exact mem_Pi.1 f.hc)
  rw [← mem_Pi] at hd
  obtain ⟨tb, tk, tt⟩ := b0 m B f.sys _ _ d hd
  have low : ∀ g ∈ ProfiniteFundamentalGroup (f.Wm K x'),
      profinitePathMap (fg .inl) (α g) = tr B f.c4 f.c4 (profinitePathMap (fg .inl) g) := fun g hg => by
    obtain ⟨a, ha⟩ := on g hg
    exact (h0 _ (aD _ ha)).2.2.1.symm.trans
      ((h.2.2.1 a (h0 _ ha).1).trans (congrArg _ (h0 _ ha).2.2.1))
  obtain ⟨β, bb, bc, be⟩ : ∃ β : G (MM K) → G (MM K), Set.BijOn β (ProfiniteFundamentalGroup (f.Wm K x')) (ProfiniteFundamentalGroup (f.Wm K x')) ∧
      ContinuousOn β (ProfiniteFundamentalGroup (f.Wm K x')) ∧ ∀ g ∈ ProfiniteFundamentalGroup (f.Wm K x'), tr B d d (β g) = α g :=
    ⟨Function.invFunOn (tr B d d) (ProfiniteFundamentalGroup (f.Wm K x')) ∘ α,
      (Set.BijOn.symm tb.invOn_invFunOn.symm tb).comp ab,
      (inv_cont (Subgroup.isClosed_topologicalClosure _).isCompact
        ((continuous_const.mul (B _).continuous).mul continuous_const) tb).comp ac ab.1,
      fun g hg => tb.invOn_invFunOn.2 (ab.1 hg)⟩
  have bP : ∀ g ∈ ProfiniteFundamentalGroup (f.Wm K x'), β g ∈ ProfiniteFundamentalGroup (f.Wm K x') := fun g hg => bb.1 hg
  have bm : ∀ g ∈ ProfiniteFundamentalGroup (f.Wm K x'), ∀ k ∈ ProfiniteFundamentalGroup (f.Wm K x'), β (g * k) = β g * β k := fun g hg k hk =>
    tb.2.1 (bP _ (mul_mem hg hk)) (mul_mem (bP g hg) (bP k hk))
      (by rw [tr_mul, be _ (mul_mem hg hk), be g hg, be k hk, am g hg k hk])
  obtain ⟨z, hz, bz⟩ := inj K (f.Wm K x') β bb bc bm (fun g hg => by
      have e : tr B d d (β g * g⁻¹) * tr B d d g = α g := by
        rw [← tr_mul, inv_mul_cancel_right, be g hg]
      have e2 := congrArg (profinitePathMap (fg .inl)) e
      rw [map_mul, low g hg, ov g hg, mul_eq_right,
        tk _ _ _ (mul_mem (bP g hg) (inv_mem hg)), map_mul, map_inv, mul_inv_eq_one] at e2
      exact e2) (fun u w g hg => by
      by_cases hw : w = some (.inr u)
      · subst hw
        obtain rfl := t_one l hg
        have := bm 1 (one_mem _) 1 (one_mem _)
        rw [mul_one, left_eq_mul] at this
        exact ⟨1, one_mem _, by rw [this]; simp⟩
      obtain ⟨a, a', b, b', ha, hb, e, xa, xb⟩ := mer qn3 qn2 qn6 c1 c2 qn1 b0 f hs h u w hw
      have k1 : (lp b m, lp b' m) ∈ f.DivisionRelation L x x' := by
        have hc : IsClosed (f.DivisionRelation L x x') := isClosed_closure
        rw [hΓ] at hb hc ⊢
        exact lp_pair l Γ hc _ _ m hb
      have k2 : α a' = lp b' m := divisionPairs_right_unique l f.toEl K L x x' hL hτ hx _ _ _ (e ▸ aD _ ha) k1
      obtain ⟨y, hy, ey⟩ := (tt _ _ xb).2.1
      obtain ⟨g0, hg0, k⟩ := (l.b.on _).1 (w.elim {.inr u}ᶜ fun w => {.inr u, w}) (f.Wm K x')
      have p0 : g0 ∈ ProfiniteFundamentalGroup (f.Wm K x') := mem_Pi.2 (subset_closure hg0)
      obtain ⟨r, hr, er⟩ := (k _).1 hg
      obtain ⟨s, hs', es⟩ := (k _).1 xa
      obtain ⟨t, ht, et⟩ := (k _).1 hy
      have pa : a' ∈ ProfiniteFundamentalGroup (f.Wm K x') := (h0 _ ha).2.1
      have pg : g ∈ ProfiniteFundamentalGroup (f.Wm K x') := er ▸ mul_mem (mul_mem hr p0) (inv_mem hr)
      have py : y ∈ ProfiniteFundamentalGroup (f.Wm K x') := et ▸ mul_mem (mul_mem ht p0) (inv_mem ht)
      have k3 : β a' = y := tb.2.1 (bP _ pa) py (by rw [be _ pa, k2, ey])
      have pv := mul_mem hr (inv_mem hs')
      have k4 : β g * β (r * s⁻¹) = β (r * s⁻¹) * y := by
        rw [← k3, ← bm _ pg _ pv, ← bm _ pv _ pa, er, es]
        congr 1; group
      refine ⟨β (r * s⁻¹) * t * r⁻¹, mul_mem (mul_mem (bP _ pv) ht) (inv_mem hr), ?_⟩
      rw [eq_mul_inv_of_mul_eq k4, et, er]
      generalize β (r * s⁻¹) = v
      group)
  have fin : ∀ g ∈ ProfiniteFundamentalGroup (f.Wm K x'), tr B (tr B d d z * d) (tr B d d z * d) g = α g := fun g hg => by
    rw [← be g hg, bz g hg]
    simp only [tr, map_mul, map_inv]
    group
  refine ⟨tr B d d z * d, ⟨hI, mul_mem (tb.1 hz) hd, fun g hg => by rw [fin g hg, low g hg],
    fun i g hg => ?_⟩, fun q hq => by rw [fin _ (h0 q hq).2.1]; exact aD q hq⟩
  obtain ⟨a, ha⟩ := on g hg
  have e1 := (h0 _ ha).2.2.2 i
  have e2 := (h0 _ (aD _ ha)).2.2.2 i
  have e3 := h.2.2.2 i a (h0 _ ha).1
  dsimp only at e1 e2
  refine s_can hL.pos ?_
  rw [fin g hg, mul_assoc, ← e2, ← mul_assoc, s_comm, mul_assoc, e3, ← mul_assoc, e1, mul_assoc,
    mul_assoc, s_comm]

end PadicSections.GrothendieckTeichmullerTheory.R
