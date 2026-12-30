import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.ExcessBound

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃.Script
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit FormsAsCovers.Summit.Diagonal FormsAsCovers.Summit.Far.Line Filter Topology
open GaussianFoundations.TestsBoundedBy (even odd)
open Words (length Case)
open scoped NNReal

variable {P P' K Ψ Φ α ι Arr N : Type} [Divisors P] [Divisors P'] {d d' n : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ]
  [OpField Φ] [Consts K Φ] [Serves K Φ] [Fintype α] [DecidableEq α] [Fintype ι] {list : Option α → Terms X X'} {H : (Summit.convex P).Convex} {g : Deg H} {U : P' → ℝ} {S : Diagonal.Pairing X'}
  {f : Lined ι X X'} {Λ₀ : Degrees K Ψ} {δ : f.link.Lowering S Λ₀} (s : Script list δ n g U) {ψ : Ψ →ₒ Φ} {κ : X.k →ₒ K}

theorem definesAt_of_hom {θ ε c count b part 𝒰} {I : Type} {𝓘 : Ultrafilter I} {Y : I → Case K Φ Arr N (WildSymbols X X' α) (OwnSymbol X) (Shared X) (even '' s.Q)} (tied : s.IsTied κ θ)
    (limit : Case.IsLimit c count b part (.map Y 𝓘) 𝒰) (ring : ∀ i, ∀ x ∈ s.flat, ψ x ∈ (Y i).F.ring) (letter : ∀ i e, (Y i).F.letter e = ψ (s.letter e))
    (const : ∀ i x, Lies s.Q x → (Y i).w (.inr x) = (Y i).P.φ (ψ (ev (emb K Ψ (κ x))))) {μ} (μ0 : 0 < μ) (large : ∀ᶠ i in 𝓘, μ ≤ (Y i).len)
    (generic : ∀ x ∈ s.flat, ∀ η > 0, ∀ᶠ i in 𝓘, IsGeneric (Y i).P.φ (wordOf (Y i)) (Y i).len η (ψ x))
    (idem : ∀ i p, letI e : FreeRing (Words.Slot _ _ _) := .of (.inr (p, .inl none)); ((Y i).lift part).type (.image (e * e - e)) = 0) (pos : 0 ≤ ε) (small : ∀ i, (Y i).R.C * θ ≤ ε * c)
    (e) (used : .inr (.inr e) ∈ usedBy list) : Orders.DefinesAt (Case.views 𝒰 1) (Case.views 𝒰 0) (.range .inl) (.of (.inr e)) ε := by
  obtain ⟨m, rfl, one, holds⟩ := tied used (l := 𝓘) (W := (Y · |>.unlifted)) (m := (Y · |>.len)) (ρ := fun i x => (wordOf (Y i)).act ((Y i).P.φ (ψ x)))
    ⟨fun i => have mem (x : s.flat) : (Y i).P.φ (ψ x) ∈ (wordOf (Y i)).ring := let h := sends_word (Y i) (ring i x x.2); ⟨h.1, h.2⟩
      ⟨.mk' ⟨⟨fun x => (wordOf (Y i)).act ((Y i).P.φ (ψ x)), by simp only [OneMemClass.coe_one, map_one]; exact Words.Pair.act_one⟩,
        fun x y => .trans (by simp only [Subring.coe_mul, map_mul]) (Words.Pair.act_mul (mem x) (mem y))⟩
        fun x y => .trans (congrArg (wordOf (Y i)).act (by simp only [Subring.coe_add, map_add])) (Words.Pair.act_add (mem x) (mem y)), fun _ => rfl⟩,
    fun {x} m => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun η p => by
      filter_upwards [large, generic x m _ (mul_pos p μ0)] with i l h
      have z := μ0.trans_le l
      rw [Line.IsGeneric, OpHom.rank_map, (congrArg RamanujanBound.rank (congrFun (spaces_ops (wordOf (Y i)) (Y i).P.φ) _)).trans (Lift.Worlds.rank_spaceMap _)] at h
      rw [Metric.mem_closedBall, Real.dist_eq, div_sub' z.ne', abs_div, abs_of_pos z, div_le_iff₀ z, mul_comm (Y i).len]
      exact h.trans (mul_le_mul_of_nonneg_left l p.le), large.mono fun _ => μ0.trans_le⟩
    (fun i e => congrArg (fun x => (wordOf (Y i)).act ((Y i).P.φ x)) (letter i e)) fun i x l => congrArg (wordOf (Y i)).act (const i x l)
  refine limit.definesAt pos (one ▸ idem) ((holds.and large).mono fun i h => ⟨_, h.1, ?_⟩)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (small i) (μ0.le.trans h.2)

variable (ψ κ) in
structure Reads (Y : Case K Φ Arr N (WildSymbols X X' α) (OwnSymbol X) (Shared X) (even '' s.Q)) : Prop where
  ring : ∀ x ∈ s.flat, ψ x ∈ Y.F.ring
  letter (e : OwnSymbol X ⊕ Shared X) : Y.F.letter e = ψ (s.letter e)
  const (x : X.k) : Lies s.Q x → Y.w (.inr x) = Y.P.φ (ψ (ev (emb K Ψ (κ x))))

variable (list δ n g U ψ κ Arr) in
theorem eventually_accurate [RamanujanBound.IsHard (lin K)] {σ : Type} [Fintype σ] {w : σ → N → ℤ} {π : Fin 3 ↪ N} (C : ℝ≥0)
    (bits : ∀ k p, Lift.Worlds.weight w (some ∘ π) k p = 0 ∨ Lift.Worlds.weight w (some ∘ π) k p = 1) {c₀ : ℝ≥0} (c0 : 0 < c₀) (c₁ : ℝ≥0) (M : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ θ in 𝓝[>] 0, ∀ s : Script list δ n g U, s.IsTied κ θ → ∀ c ∈ Set.Icc c₀ c₁, ∀ ⦃I : Type⦄ ⦃𝓘 : Ultrafilter I⦄ ⦃Y : I → Case K Φ Arr N _ _ _ _⦄ ⦃count b⦄,
      (∀ i, s.Reads ψ κ (Y i) ∧ ∃ R : σ → Lift.Worlds.Family Arr C, (Y i).R = Lift.Worlds.rule R w) → (∀ᶠ i in 𝓘, (Y i).len ≤ M) →
      (∀ x ∈ s.flat, ∀ η > 0, ∀ᶠ i in 𝓘, IsGeneric (Y i).P.φ (wordOf (Y i)) (Y i).len η (ψ x)) →
      (∀ μ > 0, (∀ᶠ i in 𝓘, μ ≤ (Y i).len) → ∃ 𝒰 𝒱, Case.IsLimit c count b (some ∘ π) (.map Y 𝓘) 𝒰 ∧ Orders.Compares (𝒰.map (.comap (.op <| .own ·))) 𝒱 none) →
        ∀ᶠ i in 𝓘, letI x := (Y i).excess (some ∘ π) none ((Orders.Formula.map ⊤ (polyOf list false)).comap (polyOf list true)); x 0 - x 1 ≤ ε := by
  obtain ⟨e, e0, small⟩ := exists_pos_mul_lt pos (c₁ * M)
  obtain ⟨γ, γ0, main⟩ := (eventually_mem_nhdsWithin.and (Case.eventually_excess_lt.{0} (K := K) (made_poly list) e0)).exists
  obtain ⟨θ₀, θ0, tight⟩ := exists_pos_mul_lt (mul_pos γ0.out (NNReal.coe_pos.2 c0)) (Fintype.card σ * C)
  obtain ⟨μ, μ0, short⟩ := exists_pos_mul_lt pos (4 * (Fintype.card σ * C))
  filter_upwards [Ioc_mem_nhdsGT θ0] with θ fine s tied c bounds I 𝓘 Y count b reads size generic decides
  choose reads R rule using reads
  have one i : (Y i).F.letter (.inl none) = 1 := Subtype.ext (((reads i).letter _).trans (map_one ψ))
  obtain large | tiny := 𝓘.em fun p => μ ≤ (Y p).len
  · obtain ⟨𝒰, 𝒱, limit, compares⟩ := decides μ μ0 large
    filter_upwards [large, size, main limit compares (s.definesAt_of_hom (Y := Y) tied limit (reads · |>.ring) (reads · |>.letter) (reads · |>.const) μ0 large generic
      (fun p => Lift.Worlds.rank_idem (X := Y p) (rule p) (one p) bits) γ0.out.le fun p => rule p ▸ (mul_le_mul_of_nonneg_left fine.2 (NNReal.coe_nonneg _)).trans
        (tight.le.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 bounds.1) γ0.out.le)))] with p a bound b
    exact ((div_lt_iff₀ (mul_pos (NNReal.coe_pos.2 (c0.trans_le bounds.1)) (μ0.trans_le a))).1 b).le.trans
      (by have := μ0.le.trans a; grw [NNReal.coe_le_coe.2 bounds.2, bound]; linarith only [small])
  filter_upwards [tiny, generic 1 (one_mem _) μ μ0] with p a b
  rw [Line.IsGeneric, map_one, map_one, onPairs_id ⟨le_rfl, le_rfl⟩ (by simp), RamanujanBound.rank_id, norm_one] at b
  have each k := (excess_mem (Y := Y p) (rule p) (one p) bits (polyOf list) k).trans
    (show _ ≤ Fintype.card σ * (C * (2 * μ)) by gcongr; linarith only [le_of_abs_le b, not_le.1 a])
  linarith only [short, le_of_abs_le (each 0), neg_le_of_abs_le (each 1)]

end FormsAsCovers.Summit.Far.Subquotient₃.Script
