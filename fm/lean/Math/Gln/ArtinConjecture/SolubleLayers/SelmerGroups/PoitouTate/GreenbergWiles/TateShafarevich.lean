import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GlobalDuality.Main
namespace ArtinSoluble.PoitouTate₃.GreenbergWiles₃.Glob
open Function
variable {p k : ℕ} [Fact p.Prime] {ι M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A] [Fintype ι] {B : M →+ M' →+ A}

theorem sha_smul_eq_d1_of_inv_eq_zero {Γ : Type} [Group Γ] [Finite A] [IsAddCyclic A] [Nonempty ι] {𝓕 : Filter Γ} {D : ι → Subgroup Γ} {α : Γ → A →+ A}
    {d inv ρ ρ'} (C : Ctx p d 𝓕 D α) (R : Arith p 𝓕 D) (I : Recip d 𝓕 D α inv) (d₀ : Dual 𝓕 α ρ ρ' B)
    (cnt : Nat.card (TrivialisedCocycles 𝓕 D ρ') * d ρ = Nat.card (Z 𝓕 ρ)) (h1 : ∀ x ∈ TrivialisedCocycles 𝓕 D ρ', ∃ y, ∀ g, k • x.1 g = ρ' g y - y)
    {c₀} (z₀ : c₀ ∈ LevelTwoCocycles 𝓕 ρ ⊤) (loc : ∀ v, ∀ z ∈ H0 ρ' (D v), inv v (fun a b => B (c₀ a b) z) = 0) :
    ∃ u, IsLevelCochain1 𝓕 u ∧ ∀ a b, k • c₀ a b = d1 ρ u a b := by
  obtain ⟨v₀⟩ := id ‹Nonempty ι›
  obtain ⟨E, _, ε, e, w, m, ee, ie, hw⟩ : ∃ (E : Type) (_ : AddCommGroup E) (ε : Γ → E →+ E) (e : M' →+ E)
      (w : Z 𝓕 ρ' →+ E), Mod 𝓕 (Nat.card A) ε ∧ (∀ g x, e (ρ' g x) = ε g (e x)) ∧ Injective e ∧
      ∀ h g, ε g (w h) = w h - e (h.1 g) := by
    have m := d₀.right; have := m.finite; have := C.fin m
    have t : ∀ q : ℕ, (∀ x : M', q • x = 0) → ∀ x : M' × Z 𝓕 ρ', q • x = 0 := fun q h x => by ext <;> exact h _
    refine ⟨M' × Z 𝓕 ρ', inferInstance, fun g => .mk' (fun x => (ρ' g x.1 - x.2.1 g, x.2)) fun a b => by simp; abel, .inl _ _, .inr _ _,
      ⟨inferInstance, t _ m.tors, fun x => Prod.ext (by simpa [m.one] using x.2.2.1 1 1) rfl,
        fun a b x => by simp [m.mul, x.2.2.1]; abel, ?_⟩, by simp, Prod.mk_left_injective 0, by simp⟩
    filter_upwards [m.triv, Filter.eventually_all.2 fun t : Z 𝓕 ρ' => t.2.2] with j h h' x; simp [h, h']
  obtain ⟨P, _, κ, B₃, d₃⟩ : ∃ (P : Type) (_ : AddCommGroup P) (κ : Γ → P →+ P) (B₃ : P →+ E →+ A), Dual 𝓕 α κ ε B₃ :=
    (m.exists_dual C.twist).elim fun _ h => ⟨_, _, _, _, h.flip⟩
  obtain ⟨q, eq, aq, -⟩ := d₀.flip.exists_adjoint d₃.flip ee
  simp only [AddMonoidHom.flip_apply] at aq
  obtain ⟨μ, hμ⟩ : ∃ μ : CompactSupportH1 𝓕 D ρ' v₀ →+ E, ∀ x g, ε g (μ x) = μ x - e (x.1.1 g) :=
    ⟨w.comp (.mk' (fun x => ⟨x.1.1, x.2.1.1⟩) fun _ _ => rfl), fun _ => hw _⟩
  have hz (x : CompactSupportH1 𝓕 D ρ' v₀) (v) : e (x.1.2 v) + μ x ∈ H0 ε (D v) := fun g hg => by
    simp only [map_add, map_sub, hμ, x.2.1.2 v g hg, ee]; abel
  obtain ⟨β, hβ⟩ : ∃ β : LevelTwoCocycles 𝓕 κ ⊤ →+ CompactSupportH1 𝓕 D ρ' v₀ →+ A, ∀ c x, β c x = ∑ v, inv v fun a b => B₃ (c.1 a b) (e (x.1.2 v) + μ x) := by
    have add (c c' : LevelTwoCocycles 𝓕 κ ⊤) (x y v) := I.add v _ (pairing_mem_levelTwoCocycles d₃ c.2 (hz x v)) _ (pairing_mem_levelTwoCocycles d₃ c'.2 (hz y v))
    refine ⟨.mk' (fun c => .mk' (fun x => ∑ v, inv v fun a b => B₃ (c.1 a b) (e (x.1.2 v) + μ x)) fun x y => ?_)
      fun c c' => AddMonoidHom.ext fun x => ?_, fun _ _ => rfl⟩
    all_goals
      simp only [AddMonoidHom.add_apply, AddMonoidHom.mk'_apply, ← Finset.sum_add_distrib, ← add]
      refine Finset.sum_congr rfl fun v _ => congrArg _ (funext₂ fun a b => ?_)
      simp only [AddSubgroup.coe_add, Prod.snd_add, Pi.add_apply, map_add, AddMonoidHom.add_apply]
      try abel
  have := d₀.left.finite; have := d₀.right.finite; have := C.fin d₀.right
  have (X : Type) [AddCommGroup X] [Finite X] : Finite (X →+ A) := DFunLike.finite _
  obtain ⟨BB, hB⟩ : ∃ BB : AddSubgroup (Γ → Γ → M), ∀ c, c ∈ BB ↔ ∃ u, IsLevelCochain1 𝓕 u ∧ ∀ a b, c a b = d1 ρ u a b :=
    ⟨.ofSub {c | ∃ u, IsLevelCochain1 𝓕 u ∧ ∀ a b, c a b = d1 ρ u a b} ⟨0, 0, by simp [IsLevelCochain1, d1]⟩ fun _ ⟨u, l, h⟩ _ ⟨u', l', h'⟩ =>
      ⟨_, l.comp₂ l' (· - ·), fun a b => by simp [h, h', d1]; abel⟩, fun _ => Iff.rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : LevelTwoCocycles 𝓕 κ ⊤ →+ (Γ → Γ → M) ⧸ BB, ∀ c, F c = QuotientAddGroup.mk fun a b => q (c.1 a b) :=
    ⟨(QuotientAddGroup.mk' BB).comp (((q.compLeft Γ).compLeft Γ).comp (AddSubgroup.subtype _)), fun _ => rfl⟩
  let S := (LevelTwoCocycles 𝓕 ρ ⊤).map (QuotientAddGroup.mk' BB)
  have up : ∀ s : Finset S, s.card ≤ Nat.card (CompactSupportH1 𝓕 D ρ' v₀) := fun s => by
    choose c z h using fun x : s => x.1.2
    have := C.card_le d₀.left (c := c) ⟨fun x a b e => (z x).2 a trivial b trivial e trivial, fun x => (z x).1, fun x y u l e =>
      Subtype.ext (Subtype.ext (by rw [← h, ← h]; exact QuotientAddGroup.eq_iff_sub_mem.2 ((hB _).2 ⟨u, l, e⟩)))⟩
    rw [← cnt, card_Hc d₀.right v₀, Nat.card_eq_finsetCard, mul_right_comm, mul_assoc] at this
    exact Nat.le_of_mul_le_mul_right (this.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Nat.card_le_card_of_injective B.flip fun _ _ e => d₀.ext (DFunLike.congr_fun e)).trans card_hom_le)))) (mul_pos (C.pos ρ) Nat.card_pos)
  have := fintypeOfFinsetCardLe _ up
  have low : Nat.card S ≤ β.ker.index := by
    rw [AddSubgroup.index_ker, Nat.card_eq_fintype_card]
    refine (up .univ).trans ((Nat.card_le_card_of_injective β.range.subtype.flip ((injective_iff_map_eq_zero _).2 fun x hx => ?_)).trans card_hom_le)
    obtain ⟨y, y₁, y₂⟩ := two C R I d₃ _ (hz x) fun c hc => (hβ ⟨c, hc⟩ x).symm.trans (DFunLike.congr_fun hx ⟨_, _, rfl⟩)
    obtain rfl : μ x = y := by simpa [x.2.2] using y₂ v₀
    ext g
    exacts [ie (by simpa [hμ] using y₁ g), ie (by simpa using y₂ g)]
  have rS : F.range ≤ S := by
    rintro _ ⟨c, rfl⟩
    exact ⟨_, ⟨c.2.1.comp q, fun a ha b hb g hg => by simpa [d2, eq] using congrArg q (c.2.2 a ha b hb g hg)⟩, (hF c).symm⟩
  have : Finite F.range := .of_injective _ (AddSubgroup.inclusion_injective rS)
  have kk : F.ker ≤ β.ker := fun c hc => AddMonoidHom.ext fun ξ => by
    obtain ⟨u, lu, h⟩ := (hB _).1 ((QuotientAddGroup.eq_zero_iff _).1 ((hF c).symm.trans hc))
    exact (hβ _ _).trans (pairing_zero C R I d₀ d₃ (j := e) (by simp [ee]) c.2 lu (by simp [← h, ← aq]) ξ.2.1 (hμ ξ))
  obtain ⟨c, hc⟩ := (AddSubgroup.eq_of_le_of_card_ge rS (low.trans ((AddSubgroup.index_antitone kk).trans (AddSubgroup.index_ker F).le))).ge ⟨_, z₀, rfl⟩
  suffices k • c ∈ β.ker by
    rw [← kk.eq_of_not_lt fun h => (AddSubgroup.index_strictAnti h).not_ge ((AddSubgroup.index_ker F).trans_le
      ((AddSubgroup.card_le_of_le rS).trans low)), AddMonoidHom.mem_ker, map_nsmul, hc, ← map_nsmul] at this
    exact (hB _).1 ((QuotientAddGroup.eq_zero_iff _).1 this)
  obtain ⟨u, lu, hu⟩ := (hB _).1 (QuotientAddGroup.eq_iff_sub_mem.1 ((hF c).symm.trans hc))
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨y, hy⟩ : ∃ y, ∀ g, (k • x).1.1 g = ρ' g y - y := h1 _ x.2.1
  rw [map_nsmul, AddMonoidHom.smul_apply, ← map_nsmul, hβ]
  generalize k • x = x at hy
  have gl : ∀ H, μ x + e y ∈ H0 ε H := fun H g _ => by simp only [map_add, map_sub, hμ, hy, ee]; abel
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (I.sum _ (pairing_mem_levelTwoCocycles d₃ c.2 (gl ⊤)))
  have t : x.1.2 v - y ∈ H0 ρ' (D v) := fun g hg => by rw [map_sub, sub_eq_sub_iff_sub_eq_sub, ← hy, x.2.1.2 v g hg]
  have z₁ := pairing_mem_levelTwoCocycles d₃ c.2 (gl (D v)); have z₂ := pairing_mem_levelTwoCocycles d₀ z₀ t
  rw [I.eq v _ (pairing_mem_levelTwoCocycles d₃ c.2 (hz x v)) _ (add_mem z₁ z₂) _ (lu.comp (B · (x.1.2 v - y))), I.add v _ z₁ _ z₂, loc v _ t, add_zero]
  intro a ha b _
  have := congrArg (B · (x.1.2 v - y)) (hu a b)
  rw [d1, ← d₀.equiv, t a ha]
  simp only [d1, Pi.add_apply, Pi.sub_apply, map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, aq] at this ⊢
  linear_combination (norm := abel) this

theorem sha_smul_eq_d1_of_locally_trivial {U : Subgroup GQ} {v : ι → QPlace} {d inv ρ ρ'} (b : IsBrauer p inv) (hv : ALevel p U v) (C : Counted p U v inv d)
    (du : IsDual (ratCyclotomicCharacter p) U ρ ρ' B) (t : Triv ρ (InertiaOutsidePlaces U v))
    (cnt : Nat.card (TrivialisedCocycles (fil U (InertiaOutsidePlaces U v)) (dec U v) (res U ρ')) * d (res U ρ) = Nat.card (Z (fil U (InertiaOutsidePlaces U v)) (res U ρ)))
    (h1 : ∀ h' ∈ SelmerCocycles₃ ρ' U (InertiaOutsidePlaces U v) (fun i => (v i).D ⊓ U) Finset.univ, OneCoboundary ρ' U (k • h'))
    {c : GQ → GQ → M} (hc : Z2 ρ U c) (hl : IsRightInvariantTwoCochainOn U (InertiaOutsidePlaces U v) c) (hloc : ∀ i, IsContinuousCoboundary2 ρ ((v i).D ⊓ U) c) :
    ∃ u, IsContinuousCochain1 u ∧ IsRightInvariantOneCochainOn U (InertiaOutsidePlaces U v) u ∧ ∀ a ∈ U, ∀ b ∈ U, k • c a b = d1 ρ u a b := by
  have := du.finiteA; have := du.cyclic; have := nonempty_level hv
  have d₀ := dual_res du t (out_eps hv)
  have z : (fun a b : U => c a b) ∈ LevelTwoCocycles (fil U (InertiaOutsidePlaces U v)) (res U ρ) ⊤ :=
    ⟨ev_fil.2 ⟨hc.sm.imp fun N h j hj a b => ⟨by exact congrFun (h.1 a.1 j.1 hj) b.1, h.2 a b j hj⟩, fun j hj a b => hl a a.2 b b.2 j hj⟩,
      fun a _ b _ e _ => hc.cyc a a.2 b b.2 e e.2⟩
  obtain ⟨u, lu, hu⟩ := sha_smul_eq_d1_of_inv_eq_zero (k := k) (C.ctx du.tors) (arith hv) (recip b hv C du.tors) d₀ cnt (by
    rintro ⟨h, m⟩ ⟨zh, e⟩
    obtain ⟨F, z, l, rfl⟩ := exists_z1 (h := h) zh
    exact (h1 F ⟨z, fun j hj => l j hj hj.1, fun i _ => ⟨m i, fun g hg => e i ⟨g, hg.2⟩ hg.1⟩⟩).imp fun y h g => h g g.2) z fun i y hy =>
    ((b.loc U hv.isOpen (v i)).eq_zero du.tors (z2_ret hv.isOpen (pairing_mem_levelTwoCocycles d₀ z hy))).2 <|
      ((hloc i).map _ ((du.mono inf_le_right).equiv_inv (h0_dec (ρ := ρ') i ▸ hy))).congr fun a ha b hb => by
        simp [ret, show a ∈ U from ha.2, show b ∈ U from hb.2]
  obtain ⟨u, su, rfl⟩ := exists_ext lu
  exact ⟨u, su, fun a ha j hj => (ev_fil.1 lu).2 ⟨j, hj.1⟩ hj ⟨a, ha⟩, fun a ha b hb => hu ⟨a, ha⟩ ⟨b, hb⟩⟩

end ArtinSoluble.PoitouTate₃.GreenbergWiles₃.Glob
