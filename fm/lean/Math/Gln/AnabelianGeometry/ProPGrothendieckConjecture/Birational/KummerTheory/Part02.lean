import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RootFixingStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
theorem ev_main {Ω : Type} [Field Ω] (P : Ω → Prop) (p0 : ¬ P 0) (p1 : P (-1)) (dv : ∀ a b, P a → P b → P (a / b)) (sq : ∀ a, P (a ^ 2) → P a)
    (D : ∀ x, ¬ P x → P (1 + x) ∨ P ((1 + x) / x)) : ∃ W, IsGreatestUnitValuation W P := by
  have ne : ∀ {a}, P a → a ≠ 0 := fun h e => p0 (e ▸ h)
  have q : ∀ {a b} c, P a → P b → c * b = a → P c := fun c u v e => eq_div_of_mul_eq (ne v) e ▸ dv _ _ u v
  have o : P 1 := q 1 p1 p1 (one_mul _)
  have mu : ∀ {a b}, P a → P b → P (a * b) := fun u v => by simpa using dv _ _ u (dv _ _ o v)
  let M := fun x => ¬ P x ∧ P (1 + x)
  have D' : ∀ x, ¬ P x → ¬ P (1 + x) → x ≠ 0 ∧ M x⁻¹ := fun x u v =>
    have x0 : x ≠ 0 := fun e => v (by simpa [e] using o)
    ⟨x0, fun w => u (by simpa using dv _ _ o w), by convert (D x u).resolve_left v using 1; field⟩
  have nb : ∀ x, x ≠ 0 → M x → ¬ P (1 + x⁻¹) := fun x x0 u v => u.1 (q x u.2 v (by field))
  have ng : ∀ x, M x → M (-x) := fun x u => by
    have a : ¬ P (-x) := fun w => u.1 (q x w p1 (by ring))
    refine ⟨a, by_contra fun b => ?_⟩
    obtain ⟨x0, -, c⟩ := D' _ a b
    replace x0 := neg_ne_zero.1 x0
    refine u.1 (q _ (mu c u.2) (D' (-x ^ 2) (fun w => u.1 (sq x (q _ w p1 (by ring)))) fun w => b (q _ w u.2 (by ring))).2.2 ?_)
    field
  have l0 : ∀ x y, M x → M y → ¬ P (x * y) → M (x * (1 + y)) := fun x y u v w => by
    have a : ¬ P (x * (1 + y)) := fun t => u.1 (q _ t v.2 rfl)
    refine ⟨a, by_contra fun b => ?_⟩
    obtain ⟨n1, -, c⟩ := D' _ a b
    have := ne u.2
    have := ne v.2
    obtain ⟨n2, -, d⟩ := D' (x * y / (1 + x)) (fun t => w (by simpa [*] using mu t u.2)) fun t => b (by convert mu t u.2 using 1; field)
    have : x ≠ 0 := left_ne_zero_of_mul n1
    have : y ≠ 0 := fun e => n2 (by simp [e])
    exact v.1 (q y (mu c v.2) d (by field))
  have l1 : ∀ x y, M x → M y → M (x * (1 + y)) := fun x y u v => by
    by_cases w : P (x * y)
    swap
    · exact l0 x y u v w
    have a : ¬ P (x * (1 + y)) := fun t => u.1 (q _ t v.2 rfl)
    refine ⟨a, by_contra fun b => ?_⟩
    obtain ⟨n1, c⟩ := D' _ a b
    have := ne v.2
    have x0 : x ≠ 0 := left_ne_zero_of_mul n1
    refine nb x x0 u ?_
    convert (l0 _ y c v fun t => v.1 (sq y (by convert mu (mu t v.2) w using 1; field))).2 using 1
    field
  have l2 : ∀ x y, M x → M y → M (x / (1 + y)) := fun x y u v => by
    have := ne v.2
    convert l1 x (-y / (1 + y)) u ⟨fun t => (ng y v).1 (by simpa [*] using mu t v.2), by convert dv _ _ o v.2 using 1; field⟩ using 1
    field
  let W := fun z => ∀ x, M x → P (1 + z * x)
  have l3 : ∀ x, M x → W x := fun x u y v => by
    have := ne (ng x u).2
    convert mu (l2 _ _ (l1 x y u v) (ng x u)).2 (ng x u).2 using 1
    rw [add_mul, div_mul_cancel₀ _ this]
    ring
  have N : ∀ x, x ≠ 0 → M x → ¬ W x⁻¹ := fun x x0 u w => p0 (by simpa [x0] using w _ (ng x u))
  have wm : ∀ z, W z → ¬ P z → M z := fun z w a => ⟨a, by_contra fun b => N _ (inv_ne_zero (D' z a b).1) (D' z a b).2 (by rwa [inv_inv])⟩
  have ml : ∀ a b, W a → W b → W (a * b) := fun a b u v x m => by
    by_cases s : P (b * x)
    swap
    · exact mul_assoc a b x ▸ u _ ⟨s, v x m⟩
    by_cases t : P (a * x)
    swap
    · convert v _ ⟨t, u x m⟩ using 1
      ring
    exact l3 _ ⟨fun w => m.1 (sq x (q _ (mu s t) w (by ring))), u b (wm b v fun w => m.1 (q _ s w (mul_comm _ _)))⟩ x m
  have tot : ∀ z, W z ∨ W z⁻¹ := fun z => by
    by_cases h : P z
    swap
    · exact (em (P (1 + z))).imp (fun a => l3 z ⟨h, a⟩) fun a => l3 _ (D' z h a).2
    by_contra n
    simp only [W, not_or, not_forall] at n
    obtain ⟨⟨x, u, a⟩, y, v, b⟩ := n
    obtain ⟨n1, c⟩ := D' _ (fun t => u.1 (q x t h (mul_comm _ _))) a
    obtain ⟨n2, d⟩ := D' _ (fun t => v.1 (by convert mu t h using 1; field [ne h])) b
    have := ne h
    have := right_ne_zero_of_mul n1
    have := right_ne_zero_of_mul n2
    refine N x ‹_› u ?_
    convert ml _ _ (ml _ _ (l3 _ c) (l3 _ d)) (l3 y v) using 1
    field
  have ad : ∀ a b, a ≠ 0 → W a → W (b / a) → W (a + b) := fun a b a0 u v => by
    convert ml a (1 + b / a) u fun x m => ?_ using 1
    · field
    have := ne m.2
    convert mu (v _ (l2 x x m m)) m.2 using 1
    field
  let R : ValuationSubring Ω :=
    { carrier := {z | W z}
      mul_mem' := ml _ _
      one_mem' := fun x m => by simpa using m.2
      zero_mem' := fun x m => by simpa using o
      neg_mem' := fun u x m => by simpa using u _ (ng x m)
      add_mem' := fun {a b} u v => by
        obtain rfl | a0 := eq_or_ne a 0
        · rwa [zero_add]
        obtain rfl | b0 := eq_or_ne b 0
        · rwa [add_zero]
        exact (tot (b / a)).elim (ad a b a0 u) fun t => add_comm b a ▸ ad b a b0 v (inv_div b a ▸ t)
      mem_or_inv_mem' := tot }
  refine ⟨R, fun a e => by_contra fun n => N a (fun z => by simp [z] at e) (wm a (R.mem_of_valuation_le_one a e.le) n) (R.mem_of_valuation_le_one _ (by simp [e])), fun V h z m x u => h _ ?_⟩
  have : V.valuation x < 1 := by
    by_contra! t
    have t' := t.lt_of_ne fun e => u.1 (h x e.symm)
    exact nb x (fun e => by simp [e] at t) u (h _ (V.valuation.map_one_add_of_lt (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ t')))
  exact V.valuation.map_one_add_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff z).2 m)).trans_lt this)
theorem ev_holds : RigidUnitSubgroupStatement := by
  intro Ω _ H h1 h2 h3
  refine ev_main _ (fun ⟨u, _, e⟩ => u.ne_zero e) ⟨_, h1, rfl⟩ ?_ (fun a ⟨u, m, e⟩ => ?_) fun x n => ?_
  · rintro _ _ ⟨u, m, rfl⟩ ⟨v, n, rfl⟩
    exact ⟨_, H.div_mem m n, by simp⟩
  · have a0 : a ≠ 0 := fun z => u.ne_zero (by simp [e, z])
    exact ⟨.mk0 a a0, h2 _ ((Units.ext e : u = .mk0 a a0 ^ 2) ▸ m), rfl⟩
  obtain rfl | x0 := eq_or_ne x 0
  · exact .inl ⟨1, H.one_mem, by simp⟩
  have y0 : 1 + x ≠ 0 := fun e => n ⟨_, h1, neg_eq_of_add_eq_zero_right e⟩
  exact (h3 (-.mk0 x x0) (.mk0 _ y0) (fun m => n ⟨_, H.mul_mem h1 m, by simp⟩) (by simp)).imp (fun m => ⟨_, m, rfl⟩) fun m => ⟨_, H.mul_mem h1 m, by simp [div_neg]⟩
end ProPGrothendieck.Birational₂
