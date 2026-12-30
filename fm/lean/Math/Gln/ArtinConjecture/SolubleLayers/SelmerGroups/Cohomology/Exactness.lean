import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.SelmerComplex
noncomputable section
namespace ArtinSoluble.DiscreteCohomology
open Function
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {K K' H H' N N' : Subgroup G} {R : Type} [Ring R] {M₁ M M' : Type} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {k n : ℕ}
  {ρ₁ : Representation R K M₁} {ρ : Representation R K M} {ρ' : Representation R K M'}
  {σ : Representation R K' M'} {i : M₁ →ₗ[R] M} {q π : M →ₗ[R] M'}
  {P : Type} [MulAction G P] [HasInertia G P] {S S' Z Z' T : Set P} {ι : Type} [Finite ι] {v : ι → P}

theorem mk_eq_mk {U : OpenNormalSubgroup G} {x y : G} : (y : G ⧸ U.toSubgroup) = x ↔ y * x⁻¹ ∈ U.toSubgroup := by
  rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]

theorem Through.finite_range {α : Type} {U : OpenNormalSubgroup G} {f : Fn G α k} (h : Through U.toSubgroup f) :
    (Set.range f).Finite := by
  refine (Set.finite_range fun y : Fin k → G ⧸ U.toSubgroup => f fun i => (y i).out).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨fun i => x i, h _ _ fun i => mk_eq_mk.1 (by simp)⟩

theorem IsCochain.finite_range {f : Fn G M k} (h : IsCochain ρ H N f) : (Set.range f).Finite :=
  h.smooth.choose_spec.finite_range

theorem IsFam.finite_range {a : P → Fn G M k} {f : Fn G M k} (h : IsFam ρ H a) (hf : IsCochain ρ H ⊥ f)
    (al : ∀ᶠ w in almost G P, a w = f) : ∃ s : Set M, s.Finite ∧ ∀ w x, a w x ∈ s := by
  obtain ⟨t, ht, al⟩ := almost_iff.1 al
  obtain ⟨U, hU⟩ := h.smooth
  refine ⟨Set.range f ∪ ⋃ w ∈ t, ⋃ y : G ⧸ U.toSubgroup, Set.range (a (y.out • w)),
    hf.finite_range.union (ht.biUnion fun w _ => Set.finite_iUnion fun y => (hU _).1.finite_range), fun w x => ?_⟩
  by_cases e : a w = f
  · exact .inl ⟨x, by rw [e]⟩
  obtain ⟨g, hg⟩ := al w e
  refine .inr (Set.mem_biUnion hg (Set.mem_iUnion.2 ⟨(g⁻¹ : G), x, ?_⟩))
  rw [smul_smul, (hU w).2 _ ((QuotientGroup.eq_one_iff (N := U.toSubgroup) _).1 (by simp))]

theorem IsSemi.finite_range {a : P → Fn G M k} (h : IsSemi ρ H S T a) : ∃ s : Set M, s.Finite ∧ ∀ w x, a w x ∈ s :=
  h.fam.finite_range .zero h.almost

theorem IsSel.finite_range {f : Fn G M (n + 1)} {a u} (h : IsSel ρ H S Z f a u) :
    ∃ s : Set M, s.Finite ∧ (∀ x, f x ∈ s) ∧ (∀ w x, a w x ∈ s) ∧ ∀ w x, u w x ∈ s := by
  obtain ⟨s, hs, e⟩ := h.fam.finite_range h.glob (h.almost.mono fun _ => And.left)
  obtain ⟨t, ht, e'⟩ := h.hom.finite_range .zero (h.almost.mono fun _ => And.right)
  exact ⟨_, h.glob.finite_range.union (hs.union ht), fun x => .inl ⟨x, rfl⟩, fun w x => .inr (.inl (e w x)),
    fun w x => .inr (.inr (e' w x))⟩

variable (K H) in
theorem exists_section (U : OpenNormalSubgroup G) : ∃ s : G → K, (∀ x, (s x : G) ∈ H) ∧
    (∀ x y, y * x⁻¹ ∈ U.toSubgroup → s y = s x) ∧
    (∀ g : K, (g : G) ∈ H → ∀ x, ((s (g * x) : G) : G ⧸ U.toSubgroup) = ((g * s x : K) : G)) ∧
    ∀ g : K, (g : G) ∈ H → ((s g : G) : G ⧸ U.toSubgroup) = (g : G) := by
  let L := (K ⊓ H).map (QuotientGroup.mk' U.toSubgroup)
  let r : G ⧸ U.toSubgroup → G ⧸ U.toSubgroup := fun x => (Quotient.mk (QuotientGroup.rightRel L) x).out
  have r₁ : ∀ x, x * (r x)⁻¹ ∈ L := fun x => QuotientGroup.rightRel_apply.1 (Quotient.mk_out x)
  have r₂ : ∀ g : K, (g : G) ∈ H → ∀ x, r (((g : G) : G ⧸ U.toSubgroup) * x) = r x := fun g hg x =>
    congrArg Quotient.out (Quotient.sound ((QuotientGroup.rightRel_apply (s := L)).2 ⟨(g : G)⁻¹, (K ⊓ H).inv_mem ⟨g.2, hg⟩, by simp⟩))
  have : ∀ x, ∃ g : K, (g : G) ∈ H ∧ ((g : G) : G ⧸ U.toSubgroup) = x * (r x)⁻¹ * r 1 := fun x => by
    obtain ⟨g, hg, e⟩ := L.mul_mem (r₁ x) (L.inv_mem (r₁ 1))
    exact ⟨⟨g, hg.1⟩, hg.2, by simpa using e⟩
  choose s hs e using this
  refine ⟨fun x => s x, fun x => hs _, fun x y h => congrArg s (mk_eq_mk.2 h),
    fun g hg x => by simp [e, r₂ g hg, mul_assoc], fun g hg => ?_⟩
  rw [e, ← r₂ g hg 1]; simp

theorem IsFam.single {f : Fn G M k} (h : IsFam ρ H fun _ : Unit => f) : IsCochain ρ H ⊥ f :=
  h.eval () (le_inf inf_le_right fun _ _ => rfl) (.of_le_bot _ inf_le_right)

theorem IsCochain.of_through {f : Fn G M k} (h : IsCochain ρ H N' f) (t : Through (K ⊓ H ⊓ N) f) : IsCochain ρ H N f :=
  ⟨h.smooth, h.equiv, t, h.nil⟩

theorem exists_lifter (e : EquivOn ρ ρ' H q) (hρ : Smooth ρ) {t : Set M'} (ht : t.Finite) (sub : t ⊆ Set.range q)
    (k : ℕ) : ∃ Λ : Fn G M' k → Fn G M k, Λ 0 = 0 ∧ ∀ (Y : Type) [MulAction G Y] (u : Y → Fn G M' k), IsFam ρ' H u →
      (∀ w x, u w x ∈ t) → IsFam ρ H (fun w => Λ (u w)) ∧ (∀ w x, q (Λ (u w) x) = u w x) ∧
      ∀ w N, TrivialOn ρ (H ⊓ N) → Through (K ⊓ H ⊓ N) (u w) → Through (K ⊓ H ⊓ N) (Λ (u w)) := by
  rcases k with _ | k
  · exact ⟨0, rfl, fun Y _ u hu _ => ⟨.zero, by simp [hu.nil rfl], fun _ _ _ _ => .zero⟩⟩
  obtain ⟨l, l0, hl⟩ : ∃ l : M' → M, l 0 = 0 ∧ ∀ m ∈ t, q (l m) = m := by
    classical
    refine ⟨fun m => if m = 0 then 0 else invFun q m, if_pos rfl, fun m hm => ?_⟩
    by_cases z : m = 0
    · simp [z]
    · simpa [z] using invFun_eq (sub hm)
  obtain ⟨U, hU⟩ := hρ.finite (ht.image l)
  obtain ⟨s, sH, sU, sE, -⟩ := exists_section K H U
  refine ⟨fun f x => ρ (s (x 0)) (l (ρ' (s (x 0))⁻¹ (f x))), by ext; simp [l0], fun Y _ u hu val => ?_⟩
  have val' : ∀ g : K, (g : G) ∈ H → ∀ w x, ρ' g (u w x) ∈ t := fun g hg w x => hu.equiv g hg w x ▸ val _ _
  have key : ∀ g : K, (g : G) ∈ H → ∀ y w x, ρ (s (g * y)) (l (ρ' (s (g * y))⁻¹ (ρ' g (u w x)))) =
      ρ g (ρ (s y) (l (ρ' (s y)⁻¹ (u w x)))) := by
    intro g hg y w x
    obtain ⟨ν, νH, νU, eν⟩ : ∃ ν : K, (ν : G) ∈ H ∧ (ν : G) ∈ U.toSubgroup ∧ s (g * y) = g * s y * ν :=
      ⟨(g * s y)⁻¹ * s (g * y), H.mul_mem (H.inv_mem (H.mul_mem hg (sH y))) (sH _),
        QuotientGroup.eq.1 (sE g hg y).symm, by group⟩
    have hm := val' (s y)⁻¹ (H.inv_mem (sH y)) w x
    have : ∀ m ∈ t, ρ' ν⁻¹ m = m := fun m hm => by
      rw [← hl m hm, ← e ν⁻¹ (H.inv_mem νH), hU ν⁻¹ (U.toSubgroup.inv_mem νU) _ ⟨m, hm, rfl⟩]
    simp [eν, this _ hm, hU ν νU _ ⟨_, hm, rfl⟩]
  obtain ⟨V, hV⟩ := hu.smooth
  refine ⟨⟨⟨U ⊓ V, fun w => ⟨fun x y h => ?_, fun g hg => by rw [(hV w).2 g hg.2]⟩⟩,
    fun g hg w x => by simp only [hu.equiv g hg, key g hg], by simp⟩, fun w x => ?_, fun w N tr th x y h => ?_⟩
  · simp only [sU _ _ (h 0).1, (hV w).1 x y fun i => (h i).2]
  · simp [e _ (sH _), hl _ (val' (s (x 0))⁻¹ (H.inv_mem (sH _)) w x)]
  · have tr := tr ⟨_, (h 0).1.1⟩ ⟨(h 0).1.2, (h 0).2⟩
    have tr' : ρ' ⟨_, (h 0).1.1⟩ (u w x) = u w x := by rw [← hl _ (val w x), ← e ⟨_, (h 0).1.1⟩ (h 0).1.2, tr]
    simpa only [tr, tr', inv_mul_cancel_right, th x y h] using key ⟨_, (h 0).1.1⟩ (h 0).1.2 (x 0) w x

theorem exists_cochain_lift₂ (e : EquivOn ρ ρ' H q) (hρ : Smooth ρ) (t : TrivialOn ρ (H ⊓ N)) (c : (cx ρ' H N).X n)
    (h : ∀ x, c.1 x ∈ Set.range q) : ∃ b, (cxMap e N).f n b = c := by
  obtain ⟨Λ, -, hΛ⟩ := exists_lifter e hρ (IsCochain.finite_range c.2) (Set.range_subset_iff.2 h) (n + 1)
  obtain ⟨a, b, d⟩ := hΛ Unit _ (.const c.2) fun _ x => ⟨x, rfl⟩
  exact ⟨⟨Λ c.1, a.single.of_through (d () N t c.2.through)⟩, Subtype.ext (funext (b ()))⟩

theorem semi_lift (e : EquivOn ρ ρ' H q) (hρ : Smooth ρ) (t : Unram ρ H S) (c : (semi ρ' H S T).X n)
    (h : ∀ w x, c.1 w x ∈ Set.range q) : ∃ b, (semiMap e S T).f n b = c := by
  obtain ⟨s, hs, val⟩ := IsSemi.finite_range c.2
  obtain ⟨Λ, z, hΛ⟩ := exists_lifter e hρ (hs.inter_of_left _) Set.inter_subset_right (n + 1)
  obtain ⟨a, b, d⟩ := hΛ P _ c.2.fam fun w x => ⟨val w x, h w x⟩
  exact ⟨⟨fun w => Λ (c.1 w), a, c.2.almost.mono fun w e => by simp [e, z], fun w e => by simp [c.2.supp w e, z],
    fun w e => d w _ (t w e) (c.2.unram w e)⟩, Subtype.ext (funext₂ b)⟩

theorem exists_selmerCochain_lift (e : EquivOn ρ ρ' H q) (hρ : Smooth ρ) (t : Unram ρ H (S ∪ Z)) (c : (sel ρ' H S Z).X n)
    (h₁ : ∀ x, c.1.1 x ∈ Set.range q) (h₂ : ∀ w x, c.1.2.1 w x ∈ Set.range q) (h₃ : ∀ w x, c.1.2.2 w x ∈ Set.range q) :
    ∃ b, (selmerMap e S Z).f n b = c := by
  obtain ⟨s, hs, v₁, v₂, v₃⟩ := IsSel.finite_range c.2
  choose Λ z hΛ using exists_lifter e hρ (hs.inter_of_left _) Set.inter_subset_right
  obtain ⟨a₁, b₁, -⟩ := hΛ _ Unit _ (.const c.2.glob) fun _ x => ⟨v₁ x, h₁ x⟩
  obtain ⟨a₂, b₂, d⟩ := hΛ _ P _ c.2.fam fun w x => ⟨v₂ w x, h₂ w x⟩
  obtain ⟨a₃, b₃, -⟩ := hΛ _ P _ c.2.hom fun w x => ⟨v₃ w x, h₃ w x⟩
  refine ⟨⟨(Λ _ c.1.1, fun w => Λ _ (c.1.2.1 w), fun w => Λ _ (c.1.2.2 w)), a₁.single, a₂, a₃,
    c.2.almost.mono fun w e => by simp [e, z], fun w e => by simp [c.2.strict w e, z], fun w e => ?_⟩,
    selmerCochains_ext (funext (b₁ ())) (fun w => funext (b₂ w)) fun w => funext (b₃ w)⟩
  by_cases hz : w ∈ Z
  · simp only [c.2.strict w hz, z]; exact .zero
  · exact d w _ (t w (by simp [e, hz])) (c.2.unram w e)

theorem Unram.mono (t : Unram ρ H S) (lH : H' ≤ H) (lS : S ⊆ S') : Unram ρ H' S' :=
  fun w hw g hg => t w (fun e => hw (lS e)) g ⟨lH hg.1, hg.2⟩

theorem trivialOn_bot : TrivialOn ρ (H ⊓ ⊥) := fun g hg m => by
  rw [show g = 1 from Subtype.ext hg.2]; simp

theorem IsFam.pull {Y : Type} [MulAction G Y] {u : Y → Fn G M k} (h : IsFam ρ H u) (e : EquivOn ρ₁ ρ H i)
    (inj : Injective i) (val : ∀ w x, u w x ∈ Set.range i) : IsFam ρ₁ H fun w x => invFun i (u w x) :=
  ⟨h.smooth.imp fun _ hU w => ⟨(hU w).1.comp _, fun g hg => by rw [(hU w).2 g hg]⟩,
    fun g hg w x => inj (by rw [e g hg, invFun_eq (val _ _), invFun_eq (val _ _), h.equiv g hg]),
    fun z => funext₂ fun w x => inj (by rw [invFun_eq (val _ _), h.nil z]; simp)⟩

theorem ModSES.invFun_zero (s : ModSES ρ₁ ρ ρ' H i q) : invFun i 0 = 0 := by
  simpa using leftInverse_invFun s.inj 0

theorem cochainComplex_shortExact (s : ModSES ρ₁ ρ ρ' H i q) (t : TrivialOn ρ (H ⊓ N)) : Cx.ShortExactComplexes (cxMap s.ei N) (cxMap s.eq N) := by
  refine ⟨fun n a b e => Subtype.ext (funext fun x => s.inj congr(($e).1 x)), fun n c => ⟨fun e => ?_, ?_⟩,
    fun n c => exists_cochain_lift₂ _ s.smooth t c fun _ => s.surj _⟩
  · have val : ∀ x, c.1 x ∈ Set.range i := fun x => (s.exact _).1 congr(($e).1 x)
    exact ⟨⟨fun x => invFun i (c.1 x), ((IsFam.const c.2).pull s.ei s.inj fun _ : Unit => val).single.of_through
      (c.2.through.comp _)⟩, Subtype.ext (funext fun x => invFun_eq (val x))⟩
  · rintro ⟨a, rfl⟩; ext; exact s.exact.apply_apply_eq_zero _

theorem semiMap_shortExact (s : ModSES ρ₁ ρ ρ' H i q) (t : Unram ρ H S) (T : Set P) :
    Cx.ShortExactComplexes (semiMap s.ei S T) (semiMap s.eq S T) := by
  refine ⟨fun n a b e => Subtype.ext (funext₂ fun w x => s.inj congr(($e).1 w x)), fun n c => ⟨fun e => ?_, ?_⟩,
    fun n c => semi_lift _ s.smooth t c fun _ _ => s.surj _⟩
  · have val : ∀ w x, c.1 w x ∈ Set.range i := fun w x => (s.exact _).1 congr(($e).1 w x)
    exact ⟨⟨fun w x => invFun i (c.1 w x), c.2.fam.pull s.ei s.inj val,
      c.2.almost.mono fun w e => by simp [e, s.invFun_zero, Pi.zero_def],
      fun w e => by simp [c.2.supp w e, s.invFun_zero, Pi.zero_def], fun w e => (c.2.unram w e).comp _⟩,
      Subtype.ext (funext₂ fun w x => invFun_eq (val w x))⟩
  · rintro ⟨a, rfl⟩; ext; exact s.exact.apply_apply_eq_zero _

theorem selmerComplex_shortExact (s : ModSES ρ₁ ρ ρ' H i q) (t : Unram ρ H (S ∪ Z)) : Cx.ShortExactComplexes (selmerMap s.ei S Z) (selmerMap s.eq S Z) := by
  refine ⟨fun n a b e => selmerCochains_ext (funext fun x => s.inj congr(($e).1.1 x))
    (fun w => funext fun x => s.inj congr(($e).1.2.1 w x)) fun w => funext fun x => s.inj congr(($e).1.2.2 w x),
    fun n c => ⟨fun e => ?_, ?_⟩,
    fun n c => exists_selmerCochain_lift _ s.smooth t c (fun _ => s.surj _) (fun _ _ => s.surj _) fun _ _ => s.surj _⟩
  · have v₁ : ∀ x, c.1.1 x ∈ Set.range i := fun x => (s.exact _).1 congr(($e).1.1 x)
    have v₂ : ∀ w x, c.1.2.1 w x ∈ Set.range i := fun w x => (s.exact _).1 congr(($e).1.2.1 w x)
    have v₃ : ∀ w x, c.1.2.2 w x ∈ Set.range i := fun w x => (s.exact _).1 congr(($e).1.2.2 w x)
    exact ⟨⟨(fun x => invFun i (c.1.1 x), fun w x => invFun i (c.1.2.1 w x), fun w x => invFun i (c.1.2.2 w x)),
      ((IsFam.const c.2.glob).pull s.ei s.inj fun _ : Unit => v₁).single, c.2.fam.pull s.ei s.inj v₂,
      c.2.hom.pull s.ei s.inj v₃, c.2.almost.mono fun w e => by simp [e, s.invFun_zero, Pi.zero_def],
      fun w e => by simp [c.2.strict w e, s.invFun_zero, Pi.zero_def], fun w e => (c.2.unram w e).comp (invFun i)⟩,
      selmerCochains_ext (funext fun x => invFun_eq (v₁ x)) (fun w => funext fun x => invFun_eq (v₂ w x))
        fun w => funext fun x => invFun_eq (v₃ w x)⟩
  · rintro ⟨a, rfl⟩; ext <;> exact s.exact.apply_apply_eq_zero _

theorem IsCochain.spread {f : Fn G M k} (h : IsCochain ρ H N f) (hρ : Smooth ρ) : ∃ U : OpenNormalSubgroup G,
    IsCochain ρ (K ⊓ H ⊔ U.toSubgroup) (K ⊓ H ⊓ N ⊔ U.toSubgroup) f := by
  obtain ⟨U, hU⟩ := h.smooth
  obtain ⟨V, hV⟩ := hρ.finite h.finite_range
  have dec : ∀ (L : Subgroup G) g, g ∈ L ⊔ (U ⊓ V).toSubgroup → ∃ l ∈ L, g * l⁻¹ ∈ (U ⊓ V).toSubgroup := by
    intro L g hg
    rw [sup_comm] at hg
    obtain ⟨u, hu, l, hl, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hg
    exact ⟨l, hl, by rwa [mul_inv_cancel_right]⟩
  refine ⟨U ⊓ V, h.smooth, fun g hg x => ?_, fun x y e => ?_, h.nil⟩
  · obtain ⟨l, hl, e⟩ := dec _ _ hg
    rw [hU (fun i => l * x i) (fun i => g * x i) fun i => by simpa [mul_assoc] using e.1,
      ← hV (g * (⟨l, hl.1⟩ : K)⁻¹) e.2 _ ⟨fun i => l * x i, rfl⟩, h.equiv ⟨l, hl.1⟩ hl.2]
    simp
  · choose l hl e using fun i => dec _ _ (e i).2
    rw [hU (fun i => l i * x i) y fun i => by simpa [mul_assoc] using (e i).1]
    exact h.through _ _ fun i => by rw [mul_inv_cancel_right]; exact hl i

end ArtinSoluble.DiscreteCohomology
