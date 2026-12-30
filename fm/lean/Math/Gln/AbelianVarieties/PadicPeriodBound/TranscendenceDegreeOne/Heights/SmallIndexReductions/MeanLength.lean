import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.SmallIndexReductions.JointLaw

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open ValLat PeriodBoundGradedLattices
universe u
variable {𝒰 : Ultrafilter ℕ} {I : Type u}
section
variable {T T' : ℕ → Type} [∀ j, RkLat (T j)] [∀ j, RkLat (T' j)] {N N' : Type} [RkLat N] [RkLat N'] (U : RkLat.IsUltra 𝒰 T N) (U' : RkLat.IsUltra 𝒰 T' N')
  {P : ℕ → Type} [∀ j, Fintype (P j)]
def Pcs (π : ∀ j, P j → T j →o T' j) : Prop := ∀ j x, ∑ p, val (π j p x) = card (P j) * val x
variable {π : ∀ j, P j → T j →o T' j} {C : ℝ}
theorem Pcs.lip (h : Pcs π) {j} (c : (card (P j) : ℝ) ≤ C) (p : P j) (a s : T j) (l : s ≤ a) : val (π j p a) - val (π j p s) ≤ C * (val a - val s) := by
  refine le_trans (Finset.single_le_sum (f := fun p => val (π j p a) - val (π j p s)) (fun p _ => sub_nonneg.2 (val_mono ((π j p).monotone l)))
    (Finset.mem_univ p)) ?_
  rw [Finset.sum_sub_distrib, h, h, ← mul_sub]
  exact mul_le_mul_of_nonneg_right c (sub_nonneg.2 (val_mono l))
theorem Pcs.ex (h : Pcs π) (c : ∀ j, (card (P j) : ℝ) ≤ C) (q : ∀ j, P j) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun j => π j (q j) (a j)) ∧ ∀ a s, rel (F a) (F s) ≤ C * rel a s :=
  let ⟨F, a, l⟩ := U.exists_map U' (fun j => π j (q j)) C (.of_forall fun j => ⟨(π j _).monotone, h.lip (c j) _⟩); ⟨F, a, rel_lip F.monotone l⟩
end
namespace NearJoinPreservingMaps
variable {Φ : Filter I} [CountableInterFilter Φ] {wt : ℕ → ℝ} {E : NearJoinPreservingMaps 𝒰 Φ wt} {α α' : E.N} {z z' : ∀ i, E.N' i}
theorem JointLawSecondRelation.jointLawSecondRelation_pieces {E₂ : NearJoinPreservingMaps 𝒰 Φ wt} {P : ℕ → Type} [∀ j, Fintype (P j)] {π : ∀ j, P j → E.T j →o E₂.T j} {π' : ∀ i j, P j → E.T' i j →o E₂.T' i j}
    (h : E.JointLawSecondRelation α z) (s : Pcs π) (s' : ∀ i, Pcs (π' i)) {C : ℝ} (c : ∀ j, (card (P j) : ℝ) ≤ C) (q : ∀ j, P j)
    (lo : ∀ D, ∃ D', ∀ᶠ j in (𝒰 : Filter ℕ), ∀ p, ∀ x ∈ E.g.Low D j, π j p x ∈ E₂.g.Low D' j)
    (cm : ∀ i D, ∀ ε > 0, ∀ᶠ j in (𝒰 : Filter ℕ), ∀ p, ∀ x ∈ E.g.Low D j, rel (E₂.ev i j (π j p x)) (π' i j p (E.ev i j x)) ≤ ε) {β w}
    (e : ∀ a, E.U.cls a = α → β = E₂.U.cls fun j => π j (q j) (a j))
    (e' : ∀ i a, (E.U' i).cls a = z i → w i = (E₂.U' i).cls fun j => π' i j (q j) (a j)) : E₂.JointLawSecondRelation β w := by
  obtain ⟨F, f, l⟩ := s.ex E.U E₂.U c q
  choose F' f' l' using fun i => (s' i).ex (E.U' i) (E₂.U' i) c q
  obtain rfl : β = F α := let ⟨a, k⟩ := E.U.surj α; (e a k).trans (k ▸ (f a).symm)
  obtain rfl : w = fun i => F' i (z i) := funext fun i => let ⟨a, k⟩ := (E.U' i).surj (z i); (e' i a k).trans (k ▸ (f' i a).symm)
  have p : 0 < C := lt_of_lt_of_le (Nat.cast_pos.2 (card_pos_iff.2 ⟨q 0⟩)) (c 0)
  refine ⟨h.1.map p fun u ⟨D, lu⟩ => ?_, ev_eps (11 * C) fun ε pe => ?_⟩
  · obtain ⟨D', k⟩ := lo D
    refine ⟨fun j => π j (q j) (u j), ⟨D', (k.and lu).mono fun j a => a.1 _ _ a.2⟩, f u ▸ l _ _, .of_forall fun i => le_trans (rel_mono_left ?_ _) (l' i _ _)⟩
    exact (cls_le _ fun ε e => ((cm i D ε e).and lu).mono fun j a => a.1 _ _ a.2).trans_eq (f' i _).symm
  obtain ⟨u, ⟨D, lu⟩, r⟩ := h.rep pe
  obtain ⟨D', k⟩ := lo D
  filter_upwards [r, E₂.lb D' (fun j => Set.range fun p => π j p (u j)) (fun _ => Set.finite_range _)
    ((k.and lu).mono fun j a => Set.range_subset_iff.2 fun p => a.1 _ _ a.2)] with i ⟨r₁, r₂, r₃⟩ lb
  have t : val (F' i (E.cv i u)) - val (F (E.U.cls u)) ≤ C * (5 * ε) := by
    rw [cv, f, f']
    refine le_of_tendsto (((E₂.U' i).tendsto_val _).sub (E₂.U.tendsto_val _)) ?_
    filter_upwards [lb ε pe, cm i D ε pe, lu, (((E.U' i).tendsto_val fun j => E.ev i j (u j)).sub (E.U.tendsto_val u)).eventually_lt_const
      (show _ < 3 * ε by rw [cv] at r₃; linarith)] with j a d lu v
    have := Finset.single_le_sum (f := fun p => val (π' i j p (E.ev i j (u j))) - val (π j p (u j)) + 2 * ε) (fun p _ => by
      linarith [E₂.wt_le (a _ ⟨p, rfl⟩) pe, d p _ lu, val_le_rel (E₂.ev i j (π j p (u j))) (π' i j p (E.ev i j (u j)))]) (Finset.mem_univ (q j))
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, s j, s' i j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [c j, (Nat.cast_nonneg (card (P j)) : (0 : ℝ) ≤ _)]
  rw [d1_eq] at r₁ r₂
  nlinarith [val_le_rel (F' i (z i)) (F' i (E.cv i u)), val_le_rel (F (E.U.cls u)) (F α), l' i (z i) (E.cv i u), l (E.U.cls u) α,
    rel_nonneg α (E.U.cls u), rel_nonneg (E.cv i u) (z i)]
variable (E) in
structure Gd where
  n : ℕ → ℕ
  c : ∀ j, ℕ → E.T j
  c' : ∀ i j, ℕ → E.T' i j
  le : ∀ j, n j ≤ wt j
  chn : ∀ j, Chn (c j) (n j) ∧ ∀ i, Chn (c' i j) (n j) ∧ ∀ k, E.ev i j (c j k) ≤ c' i j k ∧ val (c' i j k) = val (c j k)
  lo : ∃ C, ∀ᶠ j in (𝒰 : Filter ℕ), ∀ k, c j k ∈ E.g.Low C j
  M : Type
  [rM : RkLat M]
  M' : I → Type
  [rM' : ∀ i, RkLat (M' i)]
  G : LengthPreservingMonotoneMap E.N M
  G' : ∀ i, LengthPreservingMonotoneMap (E.N' i) (M' i)
  jt : ∀ x y, Tendsto (fun j => jt (c j) (n j) (x j) (y j)) 𝒰 (𝓝 (val (G.f (E.U.cls x) ⊔ G.f (E.U.cls y))))
  jt' : ∀ i x y, Tendsto (fun j => PeriodBoundGradedLattices.jt (c' i j) (n j) (x j) (y j)) 𝒰 (𝓝 (val ((G' i).f ((E.U' i).cls x) ⊔ (G' i).f ((E.U' i).cls y))))
attribute [instance] Gd.rM Gd.rM'
theorem JointLawSecondRelation.gd (γ : E.Gd) (h : E.JointLawSecondRelation α z) (h' : E.JointLawSecondRelation α' z') :
    ∀ᶠ i in Φ, val ((γ.G' i).f (z i) ⊔ (γ.G' i).f (z' i)) = val (γ.G.f α ⊔ γ.G.f α') := by
  refine (ev_eps (f := fun i => |val ((γ.G' i).f (z i) ⊔ (γ.G' i).f (z' i)) - val (γ.G.f α ⊔ γ.G.f α')|) (g := 0) 19 fun ε e => ?_).mono
    fun i k => sub_eq_zero.1 (abs_nonpos_iff.1 k)
  obtain ⟨u, ⟨D, lu⟩, r⟩ := h.rep e
  obtain ⟨u', ⟨D', lu'⟩, r'⟩ := h'.rep e
  obtain ⟨C, lc⟩ := γ.lo
  obtain ⟨D₁, k₁⟩ := E.g.lat D C
  obtain ⟨D₂, k₂⟩ := E.g.lat D₁ C
  obtain ⟨D₁', k₁'⟩ := E.g.lat D' C
  obtain ⟨D₂', k₂'⟩ := E.g.lat D₁' C
  obtain ⟨D₃, k₃⟩ := E.g.lat D₂ D₂'
  let a := fun (u : ∀ j, E.T j) j k => u j ⊓ γ.c j k ⊔ γ.c j (k + 1)
  have lo : ∀ᶠ j in (𝒰 : Filter ℕ), ∀ k, (u j ⊓ γ.c j k ∈ E.g.Low D₁ j ∧ a u j k ∈ E.g.Low D₂ j) ∧ u' j ⊓ γ.c j k ∈ E.g.Low D₁' j ∧ a u' j k ∈ E.g.Low D₂' j := by
    filter_upwards [lu, lu', lc, k₁, k₂, k₁', k₂'] with j lu lu' lc k₁ k₂ k₁' k₂' k
    exact ⟨⟨(k₁ _ lu _ (lc _)).2, (k₂ _ (k₁ _ lu _ (lc _)).2 _ (lc _)).1⟩, (k₁' _ lu' _ (lc _)).2, (k₂' _ (k₁' _ lu' _ (lc _)).2 _ (lc _)).1⟩
  filter_upwards [r, r', E.lb D₃ (fun j => (fun k => a u j k ⊔ a u' j k) '' Set.Iio (γ.n j) ∪ (fun k => a u j k ⊓ a u' j k) '' Set.Iio (γ.n j))
    (fun _ => ((Set.finite_Iio _).image _).union ((Set.finite_Iio _).image _)) ((lo.and k₃).mono fun j l => by
      rintro _ (⟨k, -, rfl⟩ | ⟨k, -, rfl⟩); exacts [(l.2 _ (l.1 k).1.2 _ (l.1 k).2.2).1, (l.2 _ (l.1 k).1.2 _ (l.1 k).2.2).2])] with i r r' lb
  have t : ∀ᶠ j in (𝒰 : Filter ℕ), jt (γ.c j) (γ.n j) (u j) (u' j) - 4 * ε ≤ jt (γ.c' i j) (γ.n j) (E.ev i j (u j)) (E.ev i j (u' j)) ∧
      jt (γ.c' i j) (γ.n j) (E.ev i j (u j)) (E.ev i j (u' j)) + val (u j) + val (u' j) ≤
        jt (γ.c j) (γ.n j) (u j) (u' j) + val (E.ev i j (u j)) + val (E.ev i j (u' j)) + 3 * ε := by
    filter_upwards [lb ε e, lo, lc, E.sup i D₁ C ε e, E.sup i D₁' C ε e, E.sup i D₂ D₂' ε e] with j lb lo lc s₁ s₂ s₃
    have p : 0 < wt j := one_pos.trans_le (E.one j)
    have q := joint_chain_map_bounds (E.ev i j) (γ.chn j).1 ((γ.chn j).2 i).1 (fun k => (((γ.chn j).2 i).2 k).1) (fun k => (((γ.chn j).2 i).2 k).2) (u j) (u' j)
      (δ := ε / wt j) (by
        rintro k l _ _ rfl rfl
        simp only [le_div_iff₀' p]
        exact ⟨s₁ _ (lo k).1.1 _ (lc _), s₂ _ (lo k).2.1 _ (lc _), s₃ _ (lo k).1.2 _ (lo k).2.2, lb _ (.inl ⟨k, l, rfl⟩), lb _ (.inr ⟨k, l, rfl⟩)⟩)
    have : γ.n j * (ε / wt j) ≤ ε := (mul_le_mul_of_nonneg_right (γ.le j) (div_pos e p).le).trans_eq (mul_div_cancel₀ _ p.ne')
    constructor <;> linarith [q.1, q.2]
  have t₁ := le_of_tendsto_of_tendsto ((γ.jt u u').sub_const _) (γ.jt' i _ _) (t.mono fun _ a => a.1)
  have t₂ := le_of_tendsto_of_tendsto (((γ.jt' i _ _).add (E.U.tendsto_val u)).add (E.U.tendsto_val u'))
    ((((γ.jt u u').add ((E.U' i).tendsto_val _)).add ((E.U' i).tendsto_val _)).add_const _) (t.mono fun _ a => a.2)
  have j₁ := abs_le.1 (Gd.abs_join γ.G α α' (E.U.cls u) (E.U.cls u'))
  have j₂ := abs_le.1 (Gd.abs_join (γ.G' i) (E.cv i u) (E.cv i u') (z i) (z' i))
  simp only [cv] at j₂ r r'
  rw [Pi.zero_apply, abs_le]
  constructor <;> linarith [j₁.1, j₁.2, j₂.1, j₂.2, r.1, r.2.1, r.2.2, r'.1, r'.2.1, r'.2.2]
theorem Rel.gd (γ : E.Gd) {x x' y y'} (h : E.Rel x y) (h' : E.Rel x' y') :
    ∀ᶠ i in Φ, Dist.dist ((γ.G' i).fil (y i)) ((γ.G' i).fil (y' i)) = Dist.dist (γ.G.fil x) (γ.G.fil x') :=
  (rat2 fun a c => ((h a).eq.and (h' a).eq).and ((h a).gd γ (h' c))).mono fun i k => dist_of_join
    (((congrArg val γ.G.ht).symm.trans (γ.G.hv _)).trans ((E.mass i).trans (((γ.G' i).hv _).symm.trans (congrArg val (γ.G' i).ht))))
    (fun a => (LengthPreservingMonotoneMap.hv _ _).trans ((k a a).1.1.trans (LengthPreservingMonotoneMap.hv _ _).symm)) (fun a => (LengthPreservingMonotoneMap.hv _ _).trans ((k a a).1.2.trans (LengthPreservingMonotoneMap.hv _ _).symm)) fun a c => (k a c).2
end NearJoinPreservingMaps

end TranscendenceDegreeOne.E
