import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower.Cochain
namespace ArtinSoluble.R.LayerTower

variable {G M X : Type} [Group G] [AddCommGroup M] [DistribSMul G M] {p : ℕ} [Fact p.Prime]

theorem exists_invariant_char {H A : Type} [Group H] [AddCommGroup A] [DistribMulAction H A]
    [Finite A] [Nontrivial A] (hA : ∀ a : A, ∃ k, p ^ k • a = 0)
    (hH : ∀ g : H, ∃ k, ∀ a : A, g ^ p ^ k • a = a) :
    ∃ l : A →+ ZMod p, Function.Surjective l ∧ ∀ (g : H) a, l (g • a) = l a := by
  have hp : p.Prime := Fact.out
  have hP : IsPGroup p (Multiplicative A) := fun a => hA a.toAdd
  obtain ⟨n, hn0, hn⟩ := hP.nontrivial_iff_card.1 inferInstance
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := Multiplicative A) p (n := n)
    (hn ▸ pow_dvd_pow p n.le_succ)
  have hQ : Nat.card (Multiplicative A ⧸ K) = p := by
    have := K.card_eq_card_quotient_mul_card_subgroup
    rw [hn, hK, pow_succ'] at this
    exact (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos n) this).symm
  let e := mulEquivOfPrimeCardEq hQ (show Nat.card (Multiplicative (ZMod p)) = p by simp)
  let l₀ : A →+ ZMod p := AddMonoidHom.toMultiplicative.symm (e.toMonoidHom.comp (QuotientGroup.mk' K))
  have hl₀ : l₀ ≠ 0 := by
    obtain ⟨a, ha⟩ := (e.surjective.comp (QuotientGroup.mk'_surjective K)) (Multiplicative.ofAdd 1)
    have : l₀ a.toAdd = 1 := ha
    intro h
    simp [h] at this
  have : Finite (A →+ ZMod p) := Finite.of_injective _ DFunLike.coe_injective
  have hd : p ∣ Nat.card (A →+ ZMod p) := by
    have : addOrderOf l₀ = p := addOrderOf_eq_prime (by ext; simp) hl₀
    simpa only [this] using addOrderOf_dvd_natCard l₀
  let _ : MulAction H (A →+ ZMod p) :=
    { smul := fun g l => l.comp (DistribSMul.toAddMonoidHom A g⁻¹)
      one_smul := fun l => by ext a; show l ((1 : H)⁻¹ • a) = l a; simp
      mul_smul := fun g h l => by ext a; show l ((g * h)⁻¹ • a) = l (h⁻¹ • g⁻¹ • a); simp [mul_smul] }
  let f := MulAction.toPermHom H (A →+ ZMod p)
  have hf : IsPGroup p f.range := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨k, hk⟩ := hH g⁻¹
    refine ⟨k, Subtype.ext ?_⟩
    show f g ^ p ^ k = 1
    rw [← map_pow]
    ext l a
    show l ((g ^ p ^ k)⁻¹ • a) = l a
    rw [← inv_pow, hk]
  obtain ⟨l, hl, hl0⟩ := hf.exists_fixed_point_of_prime_dvd_card_of_fixed_point (A →+ ZMod p) hd
    (a := 0) (by rintro ⟨_, g, rfl⟩; rfl)
  refine ⟨l, fun z => ?_, fun g a => ?_⟩
  · obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hl0.symm
    have ha : l a ≠ 0 := ha
    exact ⟨(z / l a).val • a, by simp [ha]⟩
  · have : l (g⁻¹⁻¹ • a) = l a := DFunLike.congr_fun (hl ⟨f g⁻¹, g⁻¹, rfl⟩) a
    simpa using this

structure Small (p : ℕ) (J : Set G) (B : Subgroup G) (A : AddSubgroup M) : Prop where
  finite : (A : Set M).Finite
  stable : ∀ g ∈ B, ∀ a ∈ A, g • a ∈ A
  torsion : ∀ a ∈ A, ∃ k, p ^ k • a = 0
  pgroup : ∀ g ∈ B, ∃ k, ∀ a ∈ A, g ^ p ^ k • a = a
  unram : ∀ t ∈ J, t ∈ B → ∀ a ∈ A, t • a = a

theorem Small.exists_step {J : Set G} {B : Subgroup G} {A : AddSubgroup M} (h : Small p J B A)
    (hM : ActsOn B M) (h0 : A ≠ ⊥) :
    ∃ (A' : AddSubgroup M) (l : M → ZMod p) (s : ZMod p → M), A' < A ∧ Small p J B A' ∧
      (∀ a, a ∈ A' ↔ a ∈ A ∧ l a = 0) ∧ (∀ a ∈ A, ∀ b ∈ A, l (a + b) = l a + l b) ∧
      (∀ g ∈ B, ∀ a ∈ A, l (g • a) = l a) ∧ (∀ z, s z ∈ A) ∧ ∀ z, l (s z) = z := by
  classical
  let _ : DistribMulAction B A :=
    { smul := fun g a => ⟨g.1 • a.1, h.stable _ g.2 _ a.2⟩
      one_smul := fun a => Subtype.ext (hM.one _)
      mul_smul := fun x y a => Subtype.ext (hM.mul _ x.2 _ y.2 _)
      smul_zero := fun g => Subtype.ext (smul_zero g.1)
      smul_add := fun g a b => Subtype.ext (smul_add g.1 a.1 b.1) }
  have : Finite A := h.finite
  have : Nontrivial A := A.nontrivial_iff_ne_bot.2 h0
  obtain ⟨l, hs, hl⟩ := exists_invariant_char (p := p) (H := B) (A := A)
    (fun a => (h.torsion a a.2).imp fun k hk => Subtype.ext hk)
    (fun g => (h.pgroup g g.2).imp fun k hk a => Subtype.ext (hk a a.2))
  choose s hs using hs
  obtain ⟨L, hL⟩ : ∃ L : M → ZMod p, ∀ a (ha : a ∈ A), L a = l ⟨a, ha⟩ :=
    ⟨fun a => if ha : a ∈ A then l ⟨a, ha⟩ else 0, fun a ha => dif_pos ha⟩
  have hmem : ∀ a, a ∈ l.ker.map A.subtype ↔ a ∈ A ∧ L a = 0 := fun a =>
    ⟨by rintro ⟨b, hb, rfl⟩; exact ⟨b.2, (hL _ b.2).trans hb⟩,
      fun ⟨ha, e⟩ => ⟨⟨a, ha⟩, (hL a ha).symm.trans e, rfl⟩⟩
  have hle : l.ker.map A.subtype ≤ A := fun a ha => ((hmem a).1 ha).1
  have hinv : ∀ g ∈ B, ∀ a ∈ A, L (g • a) = L a := fun g hg a ha => by
    rw [hL _ (h.stable g hg a ha), hL a ha]; exact hl ⟨g, hg⟩ ⟨a, ha⟩
  have hLs : ∀ z, L (s z) = z := fun z => (hL _ (s z).2).trans (hs z)
  refine ⟨_, L, fun z => s z, hle.lt_of_not_ge fun e => ?_, ⟨h.finite.subset hle, fun g hg a ha => ?_,
    fun a ha => h.torsion a (hle ha), fun g hg => (h.pgroup g hg).imp fun k hk a ha => hk a (hle ha),
    fun t ht htB a ha => h.unram t ht htB a (hle ha)⟩, hmem, fun a ha b hb => ?_, hinv,
    fun z => (s z).2, hLs⟩
  · simpa [hLs] using (hmem _).1 (e (s 1).2)
  · rw [hmem] at ha ⊢
    exact ⟨h.stable g hg a ha.1, (hinv g hg a ha.1).trans ha.2⟩
  · rw [hL _ (add_mem ha hb), hL a ha, hL b hb, ← map_add]; rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul G M] [MulAction G X]

theorem continuous_transp {c : G → G → M} (hc : Continuous (Function.uncurry c)) (g : G) (m : M)
    {b : G → M} (hb : Continuous b) : Continuous (transp c g m b) := by
  unfold transp; fun_prop

theorem continuous_d1 {b : G → M} (hb : Continuous b) : Continuous (Function.uncurry (d1 b)) := by
  unfold d1; fun_prop

structure Sys (p : ℕ) (𝒟 : X → Subgroup G) (Z : Set X) (J : Set G) (B₀ : Subgroup G)
    (Ok : Subgroup G → Prop) : Prop where
  le : ∀ B, Ok B → B ≤ B₀
  loc_le : ∀ B, Ok B → ∀ v ∈ Z, 𝒟 v ≤ B
  loc_conj : ∀ g ∈ B₀, ∀ v, ∀ x ∈ 𝒟 (g • v), g⁻¹ * x * g ∈ 𝒟 v
  inertia_conj : ∀ t ∈ J, ∀ g ∈ B₀, g⁻¹ * t * g ∈ J
  base : BaseCase p 𝒟 Z J Ok

theorem Sys.solve {𝒟 : X → Subgroup G} {Z : Set X} {J : Set G} {B₀ : Subgroup G}
    {Ok : Subgroup G → Prop} (S : Sys p 𝒟 Z J B₀ Ok) (hM : ActsOn B₀ M) (A : AddSubgroup M)
    (hA : Small p J B₀ A) (B : Subgroup G) (hB : Ok B) (c : G → G → M)
    (hcc : Continuous (Function.uncurry c)) (hcA : ∀ x ∈ B, ∀ y ∈ B, c x y ∈ A) (hc : IsTwoCocycleOn₂ B c)
    (hcJ : Inv2 J B c) (Λ : X → Set (G → M)) (hΛ : LocCond 𝒟 Z B A c Λ) :
    ∃ B', Ok B' ∧ B' ≤ B ∧ ∃ b : G → M, Continuous b ∧ (∀ x, b x ∈ A) ∧
      (∀ x ∈ B', ∀ y ∈ B', d1 b x y = c x y) ∧ Inv1 J B' b ∧ ∀ v ∈ Z, b ∈ Λ v := by
  induction hn : (A : Set M).ncard using Nat.strong_induction_on generalizing A B c Λ with | _ n ih =>
  have hB0 := S.le B hB
  have hD := S.loc_le B hB
  by_cases h0 : A = ⊥
  · subst h0
    simp only [AddSubgroup.mem_bot] at hcA
    refine ⟨B, hB, le_rfl, fun _ => 0, continuous_const, fun _ => zero_mem _,
      fun x hx y hy => by simp [d1, hcA x hx y hy], fun _ _ _ _ _ => rfl, fun v hv => ?_⟩
    obtain ⟨b, hb, -, hb0, -⟩ := hΛ.exists_mem v hv
    simp only [AddSubgroup.mem_bot] at hb0
    have := hΛ.conj v hv b hb 1 (one_mem _) 0 (zero_mem _) (fun _ => 0)
    rw [one_smul] at this
    exact this fun x hx => by
      simp [transp, hb0 x hx, hcA x (hD v hv hx) 1 (one_mem _), hcA 1 (one_mem _) x (hD v hv hx)]
  obtain ⟨A', l, s, hlt, hA', hmem, op_add₂, linv, hsA, hls⟩ := hA.exists_step hM h0
  let R : M → ZMod p → Prop := fun a z => a ∈ A ∧ l a = z
  have Radd : ∀ {a b z w}, R a z → R b w → R (a + b) (z + w) := fun h k =>
    ⟨add_mem h.1 k.1, by rw [op_add₂ _ h.1 _ k.1, h.2, k.2]⟩
  have Rsub : ∀ {a b z w}, R a z → R b w → R (a - b) (z - w) := fun h k =>
    ⟨sub_mem h.1 k.1, by rw [eq_sub_iff_add_eq, ← k.2, ← op_add₂ _ (sub_mem h.1 k.1) _ k.1]; simpa using h.2⟩
  have Rsmul : ∀ {g a z}, g ∈ B → R a z → R (g • a) z := fun hg h =>
    ⟨hA.stable _ (hB0 hg) _ h.1, (linv _ (hB0 hg) _ h.1).trans h.2⟩
  have Rs : ∀ z, R (s z) z := fun z => ⟨hsA z, hls z⟩
  have Rl : ∀ {a}, a ∈ A → R a (l a) := fun h => ⟨h, rfl⟩
  have Rc : ∀ {x y}, x ∈ B → y ∈ B → R (c x y) (l (c x y)) := fun hx hy => Rl (hcA _ hx _ hy)
  have l0 : l 0 = 0 := by simpa using (Rsub (Rs 0) (Rs 0)).2
  have lc : Continuous l := continuous_of_discreteTopology
  obtain ⟨B₁, hB₁, hle, β, hβc, hβ, hβJ, hβΛ⟩ := S.base B hB (fun x y => l (c x y)) (lc.comp hcc)
    (fun x hx y hy z hz => by
      rw [← (Rsub (Radd (Rsub (Rsmul hx (Rc hy hz)) (Rc (mul_mem hx hy) hz))
        (Rc hx (mul_mem hy hz))) (Rc hx hy)).2, hc x hx y hy z hz, l0])
    (fun t ht htB x hx y hy => (hcJ t ht htB x hx y hy).imp (congrArg l) (congrArg l))
    (fun v => {β | ∃ b ∈ Λ v, Continuous b ∧ (∀ x ∈ 𝒟 v, R (b x) (β x)) ∧
      ∀ x ∈ 𝒟 v, ∀ y ∈ 𝒟 v, d1 b x y = c x y})
    (fun v hv => by
      obtain ⟨b, hb, hbc, hbA, hbd⟩ := hΛ.exists_mem v hv
      refine ⟨fun x => l (b x), ⟨b, hb, hbc, fun x hx => Rl (hbA x hx), hbd⟩, lc.comp hbc, fun x hx y hy => ?_⟩
      rw [← hbd x hx y hy]
      exact (Radd (Rsub (Rsmul (hD v hv hx) (Rl (hbA y hy))) (Rl (hbA _ (mul_mem hx hy)))) (Rl (hbA x hx))).2.symm)
    (by
      rintro v hv β ⟨b, hb, hbc, hbA, hbd⟩ g hg β' hβ'
      have k := S.loc_conj g (hB0 hg) v
      have k' : ∀ x ∈ 𝒟 (g • v), x ∈ B := fun x hx => by
        simpa [mul_mem_cancel_right hg, mul_mem_cancel_left (inv_mem hg)] using hD v hv (k x hx)
      refine ⟨transp c g 0 b, hΛ.conj v hv b hb g hg 0 (zero_mem _) _ fun _ _ => rfl,
        continuous_transp hcc g 0 hbc, fun x hx => ?_, fun x hx y hy =>
        d1_transp (hM.mono hB0) hc hg (k' x hx) (k' y hy) 0 (hbd _ (k x hx) _ (k y hy))⟩
      rw [hβ' x hx, transp, smul_zero, add_zero, sub_zero]
      exact Rsub (Radd (Rsmul hg (hbA _ (k x hx))) (Rc (k' x hx) hg)) (Rc hg (hD v hv (k x hx))))
  obtain ⟨b₁, hb₁c, hb₁, hb₁J⟩ : ∃ b₁ : G → M, Continuous b₁ ∧ (∀ x, R (b₁ x) (β x)) ∧ Inv1 J B₁ b₁ :=
    ⟨fun x => s (β x), continuous_of_discreteTopology.comp hβc, fun x => Rs _,
      fun t ht htB x hx => congrArg s (hβJ t ht htB x hx)⟩
  have hM₁ := hM.mono (S.le B₁ hB₁)
  obtain ⟨B₂, hB₂, hle₂, b₂, hb₂c, hb₂A, hb₂, hb₂J, hb₂Λ⟩ :=
    ih _ (hn ▸ Set.ncard_lt_ncard hlt hA.finite) A' hA' B₁ hB₁ (fun x y => c x y - d1 b₁ x y)
    (hcc.sub (continuous_d1 hb₁c))
    (fun x hx y hy => (hmem _).2 (by
      have := Rsub (Rc (hle hx) (hle hy)) (Radd (Rsub (Rsmul (hle hx) (hb₁ y)) (hb₁ (x * y))) (hb₁ x))
      rwa [hβ x hx y hy, sub_self] at this))
    (fun x hx y hy z hz => by
      simp only [smul_sub]
      linear_combination (norm := abel) hc x (hle hx) y (hle hy) z (hle hz) - factorSet₂_d1 hM₁ b₁ x hx y hy z hz)
    (fun t ht htB x hx y hy => by
      have h1 := hcJ t ht (hle htB) x (hle hx) y (hle hy)
      have h2 := inv2_d1 (fun t ht g hg => S.inertia_conj t ht g (S.le B₁ hB₁ hg)) hM₁ hb₁J
        (fun t ht htB y _ => hA.unram t ht (S.le B₁ hB₁ htB) _ (hb₁ y).1) t ht htB x hx y hy
      simp only [h1, h2, and_self])
    (fun v => {b | b + b₁ ∈ Λ v})
    ⟨fun v hv => by
      obtain ⟨b, hb, hbc, hbA, hbd⟩ := hβΛ v hv
      refine ⟨b - b₁, by simpa using hb, hbc.sub hb₁c, fun x hx => (hmem _).2 ?_, fun x hx y hy => ?_⟩
      · have := Rsub (hbA x hx) (hb₁ x)
        rwa [sub_self] at this
      · simp only [← hbd x hx y hy, d1, Pi.sub_apply, smul_sub]; abel,
     fun v hv b hb g hg m hm b' hb' => hΛ.conj v hv _ hb g (hle hg) (m + b₁ g)
      (add_mem (hlt.le hm) (hb₁ g).1) _ fun x hx => by
        have e : g * (g⁻¹ * x * g) = x * g := by group
        simp only [Pi.add_apply, hb' x hx, transp, d1, smul_add, e]; abel⟩ rfl
  refine ⟨B₂, hB₂, hle₂.trans hle, b₂ + b₁, hb₂c.add hb₁c, fun x => add_mem (hlt.le (hb₂A x)) (hb₁ x).1,
    fun x hx y hy => ?_, fun t ht htB x hx => ?_, hb₂Λ⟩
  · have := hb₂ x hx y hy
    simp only [d1, Pi.add_apply, smul_add] at this ⊢
    linear_combination (norm := abel) this
  · simp only [Pi.add_apply, hb₂J t ht htB x hx, hb₁J t ht (hle₂ htB) x (hle₂ hx)]

end ArtinSoluble.R.LayerTower
