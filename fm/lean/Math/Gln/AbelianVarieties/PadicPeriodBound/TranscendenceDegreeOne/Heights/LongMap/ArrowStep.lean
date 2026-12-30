import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.MembershipStep

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
variable {v : Win c.F} {σ τ : Type} [Fintype σ] [Fintype τ] {N m M R R' D s s₀ μ μ' : ℕ → ℕ} {ν : σ → ℕ → ℕ} {B : σ → Prop} {h : c.IntegralMapPair} {p : σ → LetterRow g δ × ℕ}
  {X : Set ℕ} {f : ℕ → ℕ} {b i a i' a' x x' o J : ℕ} {y y' : Lt} {e e' e₀ : BoxSides c.b c.V} {w w' : c.S.X (P v)} {q : SignedMove} {S : Set (c.S.X (P v))} {cp : ℕ × TT g → ℕ} {ε : ℝ}
variable {H : TwoLevelData v} {𝒯 : Set (CarrierSpace v H.e')} {𝒟 : Set (CarrierSpace v H.e)} {ρ : CarrierSpace v H.e → CarrierSpace v H.e'} {F : c.S.X (P v) → CarrierSpace v H.e'} {β : Bool} {u u' : ℕ} {κ κ' : ℕ → ℕ}
omit [Fact l.Prime] in
theorem move_admissible_append {ε : ℤ} {Y Y' : Lt} (e : IsUnit ε) (k : SignedMove.IsAdmissibleMove δ [(1, Y, Y')]) (k' : SignedMove.IsAdmissibleMove δ [(1, y, y')]) (o : Y.c < 2 ∧ Y'.c < 2 ∧ 2 ≤ y.c ∧ 2 ≤ y'.c) :
    SignedMove.IsAdmissibleMove δ [(ε, Y, Y')] ∧ SignedMove.IsAdmissibleMove δ [(ε, Y, Y'), (1, y, y')] ∧ Y' ≠ Y ∧ Y' ≠ y ∧ y' ≠ Y ∧ y' ≠ y ∧ y ≠ Y := by
  have n₁ : Y' ≠ y := fun e => by subst e; omega
  have n₂ : y' ≠ Y := fun e => by subst e; omega
  have n₃ : Y ≠ y := fun e => by subst e; omega
  simp only [SignedMove.IsAdmissibleMove, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at k k' ⊢
  exact ⟨⟨by simp, by simp, e, k.2.2.2⟩, ⟨by simp, by simp [n₃], ⟨e, k.2.2.2.1, k.2.2.2.2.1, ⟨k.2.2.2.2.2.1, n₁⟩, k.2.2.2.2.2.2⟩,
    isUnit_one, k'.2.2.2.1, k'.2.2.2.2.1, ⟨n₂, k'.2.2.2.2.2.1⟩, k'.2.2.2.2.2.2⟩, k.2.2.2.2.2.1, n₁, n₂, k'.2.2.2.2.2.1, n₃.symm⟩
variable (z : CarrierHypotheses v) (d : ScaleComparison c 0 (c.wt (Rc.pw v 1)) D) (d' : ScaleComparison c 4 D H.u)
include z d d'
theorem preservesSet_family {q : τ → SignedMove} (o : ∀ t, (q t).IsAdmissibleMove δ) : PreservesSet (hE v H.e' q D) {y | Fam H.e' y} := fun f ⟨_, t, m⟩ _ n =>
  (((tl z H.L'.l0).hat _ D (o t) d (lt' d' H.le.1)).2 f m).2.1.1 n
theorem fixed_average {q' : τ → SignedMove} (k : q.IsAdmissibleMove δ) (o : ∀ t, (q' t).IsAdmissibleMove δ ∧ (q ++ q' t).IsAdmissibleMove δ) {y} (n : Fam H.e' y) (a : IsFixedByMove₂ v H.e' q D y) : IsFixedByMove₂ v H.e' q D ((hE v H.e' q' D).av y) := fun f m =>
  have j := ((tl z H.L'.l0).hat _ D k d (lt' d' H.le.1)).2 f m
  (P3 ((IsClosedConvex.of (z.Mo.cone _ _ H.L'.1).2 (z.Mo.cone _ _ H.L'.1).1).inter (cc_eq j.1 Iso.id)) ⟨n, a f m⟩ fun f' r y b => ⟨preservesSet_family z d d' (fun t => (o t).1) f' r y b.1,
    let ⟨t, r⟩ := r.2; (j.2.2.2.1 _ (o t).2 (o t).1.1 f' r y b.1).trans (congrArg f' b.2)⟩).2
theorem joint {Y Y' : Lt} {r : τ → Lt} (k : SignedMove.IsAdmissibleMove δ [(1, Y, Y')]) (k' : ∀ t, SignedMove.IsAdmissibleMove δ [(1, r t, y')]) (o : ∀ t, Y.c < 2 ∧ Y'.c < 2 ∧ 2 ≤ (r t).c ∧ 2 ≤ y'.c) {w} (n : Fam H.e' w) (t) :
    (IsFixedByMove₂ v H.e' [(1, Y, Y')] D w → IsFixedByMove₂ v H.e' [(1, r t, y')] D w → IsFixedByMove₂ v H.e' [(1, Y, Y'), (1, r t, y')] D w) ∧
    (IsFixedByMove₂ v H.e' [(-1, Y, Y')] D w → IsFixedByMove₂ v H.e' [(1, Y, Y'), (1, r t, y')] D w → IsFixedByMove₂ v H.e' [(1, r t, y')] D w) := by
  obtain ⟨-, a, b⟩ := move_admissible_append isUnit_one k (k' t) (o t)
  exact ⟨fun p p' => (tl z H.L'.l0).add _ _ _ 1 D w k (k' t) a (by simp [b]) (by simp [b]) (.of_forall fun _ _ _ => by simp [SignedMove.nil]) d (lt' d' H.le.1) n fun f m => m.elim (p f) (p' f),
    fun p p' => (tl z H.L'.l0).add _ _ _ 1 D w (move_admissible_append isUnit_one.neg k (k' t) (o t)).1 a (k' t) (by simp [b]) (by simp [b]) (.of_forall fun _ _ _ => by simp [SignedMove.nil]) d (lt' d' H.le.1) n
      fun f m => m.elim (p f) (p' f)⟩
variable (W : Tw' H 𝒟 ρ) (hT : ∀ t ∈ 𝒯, IsPointOnFirstCopies H t) (Jj : H.IsJetSystem) (V : H.LongMapFirstCondition) (r : IsCellRepresentation S F s M H.N R) (us : ScaleComparison c 0 H.u s) (r' : IsCellRepresentation (Sd' 𝒟) (fun w => ρ (cr H.e H.u H.M w)) H.u H.M H.N H.R)
  (ok : ∀ x x', x ≠ x' → SignedMove.IsAdmissibleMove δ [(1, ⟨i, a, x⟩, ⟨i', a', x'⟩)]) (ci : Injective cp) (cx : ∀ t, x < cp t) (x2 : 2 ≤ x) (bd : i ≤ 1 ∧ a ≤ δ ∧ i' ≤ 1 ∧ a' ≤ δ ∧ u < 2 ∧ u' < 2 ∧ u ≠ u')
  {I A' I' A'' : ℕ} (eI : I = 2 * cond β δ 0 + i ∧ A' = cond β δ 0 + a ∧ I' = 2 * cond β δ 0 + i' ∧ A'' = cond β δ 0 + a') (ok' : SignedMove.IsAdmissibleMove δ [(1, ⟨I, A', u⟩, ⟨I', A'', u'⟩)])
  (dv : ∀ᶠ j in c.UU, (κ j ∣ H.N j ∧ κ' j ∣ H.N j ∧ R j * κ j ≤ κ' j) ∧ μ j ∣ H.N j ∧ μ' j ∣ H.N j) (n₁ : k1 v H.N κ I A' u True ∈ S) (n₂ : k1 v H.N κ' I' A'' u' True ∈ S)
  {t t'} (e₁ : t = F (k1 v H.N κ I A' u True)) (e₂ : t' = F (k1 v H.N κ' I' A'' u' True)) (t₁ : t ∈ 𝒯) (t₂ : t' ∈ 𝒯)
  (m₀ : ∀ x ≥ 2, k1 v H.N μ i a x True ∈ SourcePoints 𝒯 𝒟 ρ ∧ Arr (H.G β i a x u) (H.r t) (H.r (ρ (cr H.e H.u H.M (k1 v H.N μ i a x True)))))
  (m₁ : k1 v H.N 1 i' a' x True ∈ SourcePoints 𝒯 𝒟 ρ) (m₂ : k1 v H.N μ' i' a' x True ∈ SourcePoints 𝒯 𝒟 ρ)
include r bd n₁ n₂ e₁ e₂ t₁ t₂
omit d d' in
theorem perp2 (l : 2 ≤ b) : Perp {t} ({t'} ∪ HigherCopyPoints 𝒯 b) ∧ Perp {t, t'} (HigherCopyPoints 𝒯 b) := by
  subst e₁ e₂
  have a := perp1 z r.toRl l bd.2.2.2.2.1 n₁ t₁ (A₁ := {F (k1 v H.N κ' I' A'' u' True)}) (by
    rintro _ rfl
    exact ⟨fun _ => r.off z p1_inj n₂ boundedMultiplier_one (spareCopy_notMem (lt_of_mem_singleton_of_lt (by omega))) fun _ => bd.2.2.2.2.2.2.symm,
      ((r.see.ip n₁ n₂).trans (rowCarrier_sum_elim_and_inner_eq_zero z.H z.I (sum_elim_injective_of_ne p1_inj p1_inj fun _ _ => bd.2.2.2.2.2.2)).2).ge⟩)
  exact ⟨a, a.ins ((perp1 z r.toRl l bd.2.2.2.2.2.1 n₂ t₂ (A₁ := ∅) (by simp)).mono le_rfl Set.subset_union_right)⟩
include W hT Jj V r' ci cx x2 dv m₀ m₁
variable (wb : ∀ α, 2 ≤ (upwardIndexFamily g δ i a i' a' x J cp α).2 ∧ (upwardIndexFamily g δ i a i' a' x J cp α).2 < b) {y₀} (e₀' : y₀ = (t ⊞₂ t') ⊞₂ ρ (cr H.e H.u H.M (wU v H.N 1 μ i a i' a' x J cp))) (xb : x < b)
include wb e₀' xb
omit d d' in
theorem start_fix : H.G β i' a' x u' (H.r y₀) = H.r y₀ ∧ ∀ τ : Fin J × TT g, H.G β i a (cp (τ.1, τ.2)) u (H.r y₀) = H.r y₀ := by
  have cx' := fun t => (cx t).ne'
  have c2 := fun t => x2.trans (cx t).le
  have b2 : 2 ≤ b := by omega
  have P := (perp2 z r bd n₁ n₂ e₁ e₂ t₁ t₂ b2).2
  have l : HigherCopyPoints 𝒯 b ⊆ {y | Fam H.e' y} := fun _ a => a.1.1
  have f₁ := e₁ ▸ r.fam _ n₁
  have f₂ := e₂ ▸ r.fam _ n₂
  have j₁ := upwardPosition_injective (g := g) (δ := δ) (i := i) (a := a) (i' := i') (a' := a') (J := J) ci cx'
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := bd
  subst e₀'
  refine ⟨?_, fun τ => ?_⟩
  · have k := rowCarrier_of_forall_single_mem z.H z.I (membership_second_set_condition (𝒯 := 𝒯) z W) (μ := fun _ => μ) (B := fun _ => True) (injective_comp_prod_eta (J := J) ci) fun _ => (m₀ _ (c2 _)).1
    have xu : x ≠ u' := by omega
    have s := V β i' b₃ a' b₄ x u'
    have a₁ := s _ xu (r.fam _ (r.see.cn.box n₂ (r.full i' a' x).1)) ((r.pi i' a' x u' p1_inj (dv.mono fun _ a _ => a.1.2.1) n₂).2 xu fun _ => xu.symm)
    rw [r.box n₂ (r.full i' a' x).1, (r.full i' a' x).2, ← (r'.full i' a' x).2, ← e₂] at a₁
    rw [show ρ (cr H.e H.u H.M (wU v H.N 1 μ i a i' a' x J cp)) = _ from (congrArg (fun w => ρ (cr H.e H.u H.M w)) (rowCarrier_sum_elim_and_inner_eq_zero z.H z.I j₁).1).trans (r'.box m₁.1 k.1), box_comm t]
    exact four_fix Jj.see (Jj.iso β i' b₃ a' b₄ x u' xu).1 l (P.mono (Set.pair_comm _ _).le le_rfl) f₂ f₁ (mem_higherCopyPoints_of_two_le z r'.toRl b2 p1_inj m₁.1 m₁.2 (fun _ => x2) :)
      (mem_higherCopyPoints_of_two_le z r'.toRl b2 (pT_inj (injective_comp_prod_eta ci)) k.1 k.2 (fun _ => c2 _) :) a₁ (s _ xu f₁ (e₁ ▸ (r.pi i' a' x u' p1_inj (dv.mono fun _ a _ => a.1.1) n₁).1 fun _ => b₇))
      (s _ xu k.2.1 ((r'.pi i' a' x u' (pT_inj (injective_comp_prod_eta ci)) (dv.mono fun _ a _ => a.2.1) k.1).1 fun α => (b₆.trans_le (c2 _)).ne'))
  · have bj : (Sum.elim Subtype.val fun α => .inr (τ, α) : {α // (upwardIndexFamily g δ i a i' a' x J cp α).2 ≠ cp (τ.1, τ.2)} ⊕ _ → _).Bijective := ⟨by
      rintro (⟨α, a⟩ | α) (⟨β, b⟩ | β) e <;> cases e
      exacts [rfl, (a rfl).elim, (b rfl).elim, rfl], by
      rintro (α | ⟨t, α⟩)
      exacts [⟨.inl ⟨.inl α, (cx' _).symm⟩, rfl⟩, (Classical.em (t = τ)).elim (fun e => ⟨.inr α, e ▸ rfl⟩) fun e => ⟨.inl ⟨.inr (t, α), (injective_comp_prod_eta ci).ne e⟩, rfl⟩]⟩
    have j₂ := j₁.comp (Subtype.val_injective (p := fun α => (upwardIndexFamily g δ i a i' a' x J cp α).2 ≠ cp (τ.1, τ.2)))
    have o : ∀ y ∈ ({cp (τ.1, τ.2)} : Set ℕ), 2 ≤ y ∧ y < b + cp (τ.1, τ.2) + 1 := by rintro _ rfl; exact ⟨c2 _, by omega⟩
    have k := (mem_sourcePoints_and_chain z W hT j₁ (cellSum_mem_cone z (membership_second_set_condition z W) ci cx' m₁ fun _ => (m₀ _ (c2 _)).1) o
      (drop (ν := Sum.elim (fun _ => 1) fun _ => μ) (B := Sum.elim (fun _ => True) fun _ => True) z.H z.I bj (H.pw z) j₁ (fun α => by have := (wb α).2; omega) (fun y e => (o y e).2) (fun α => α.2) fun _ => rfl)).1
    have s₁ := carrier_sum_of_bijective (N := H.N) (ν := Sum.elim (fun _ => 1) fun _ => μ) (B := Sum.elim (fun _ => True) fun _ => True) z.H z.I bj (inj j₁) rfl rfl
    obtain ⟨m, A⟩ := m₀ _ (c2 (τ.1, τ.2))
    have xu : cp (τ.1, τ.2) ≠ u := (b₅.trans_le (c2 _)).ne'
    have s := V β i b₁ a b₂ (cp (τ.1, τ.2)) u
    rw [show ρ (cr H.e H.u H.M (wU v H.N 1 μ i a i' a' x J cp)) = _ from (congrArg (fun w => ρ (cr H.e H.u H.M w)) (s₁.1.trans (box_comm _ _))).trans (r'.box m.1 k.1)]
    exact four_fix Jj.see A.iso l P f₁ f₂ (mem_higherCopyPoints_of_two_le z r'.toRl b2 p1_inj m.1 m.2 (fun _ => c2 _) :) (mem_higherCopyPoints_of_two_le z r'.toRl b2 j₂ k.1 k.2 (fun _ => (wb _).1) :)
      ((congrArg _ (map_box_of_mem₂ Jj.see f₁ m.2.1)).trans (A.sum.trans (map_box_of_mem₂ Jj.see f₁ m.2.1).symm) :) (s _ xu f₂ (e₂ ▸ (r.pi i a _ u p1_inj (dv.mono fun _ a _ => a.1.2.1) n₂).1 fun _ => b₇.symm))
      (s _ xu k.2.1 ((r'.pi i a _ u j₂ (dv.mono fun _ a => by rintro ⟨α | α, -⟩; exacts [one_dvd _, a.2.1]) k.1).1 fun α => (b₅.trans_le (wb _).1).ne'))
include us ok' in
omit hT Jj V t₁ t₂ xb in
theorem start_fixed : IsFixedByMove₂ v H.e' [(1, ⟨I, A', u⟩, ⟨I', A'', u'⟩)] D y₀ ∧ (SignedMove.IsAdmissibleMove δ [(-1, ⟨I, A', u⟩, ⟨I', A'', u'⟩)] → IsFixedByMove₂ v H.e' [(-1, ⟨I, A', u⟩, ⟨I', A'', u'⟩)] D y₀) := by
  have cx' := fun t => (cx t).ne'
  have n := bd.2.2.2.2.2.2
  have j₀ := sum_elim_injective_of_ne (p1_inj (g := g) (δ := δ) (i := I) (a := A')) (p1_inj (i := I') (a := A'')) fun _ _ => n
  have k := (rowCarrier_sum_elim_and_inner_eq_zero (N := H.N) (ν := fun _ => κ) (ν' := fun _ => κ') (B := fun _ => True) (B' := fun _ => True) z.H z.I j₀).1
  have a₁ : IsFixedByMove v [(1, ⟨I, A', u⟩, ⟨I', A'', u'⟩)] M _ := k ▸ fixed_by_move z.H z.I z.Mo (H.pw z) j₀ n.symm r.num.1 r.num.2 (dv.mono fun _ a => by rintro (α | α); exacts [a.1.1, a.1.2.1]) (by
    rintro (α | α) ρ e o
    exacts [(n e).elim, ⟨.inl ⟨ρ, o⟩, rfl, id, dv.mono fun _ a => a.1.2.2⟩])
  have a₂ : IsFixedByMove v [(1, ⟨I, A', u⟩, ⟨I', A'', u'⟩)] H.M (wU v H.N 1 μ i a i' a' x J cp) := fixed_by_move z.H z.I z.Mo (H.pw z) (upwardPosition_injective ci cx') n.symm r'.num.1 r'.num.2
    (dv.mono fun _ a => by rintro (α | α); exacts [one_dvd _, a.2.1]) fun α _ e => ((bd.2.2.2.2.2.1.trans_le (wb α).1).ne' e).elim
  have m := (cellSum_mem_cone (J := J) z (membership_second_set_condition (𝒯 := 𝒯) z W) ci cx' m₁ fun _ => (m₀ _ (x2.trans (cx _).le)).1).1
  have : ∀ q : SignedMove, q.IsAdmissibleMove δ → IsFixedByMove v q M _ → IsFixedByMove v q H.M _ → IsFixedByMove₂ v H.e' q D y₀ := fun q o p p' => by
    rw [e₀', e₁, e₂, ← r.box n₁ n₂]
    exact fixed_boxSum z H.L'.l0 o d (lt' d' H.le.1) (r.fx q D _ (r.see.cn.box n₁ n₂) o d (lt' d' us) p) (r'.fx q D _ m o d d' p')
  exact ⟨this _ ok' a₁ a₂, fun o => this _ o (isFixedByMove_neg_one a₁) (isFixedByMove_neg_one a₂)⟩
include us ok' ok eI m₂
omit e₀' in
theorem dist_arrow_le_two_mul (U : dist ((hE v H.e (mU i a i' a' x J cp) D).av (cr H.e H.u H.M (wU v H.N 1 μ i a i' a' x J cp))) (cr H.e H.u H.M (wU v H.N μ' μ i a i' a' x J cp)) ≤ ε) {y}
    (e : y = H.r ((t ⊞₂ t') ⊞₂ ρ (cr H.e H.u H.M (k1 v H.N μ' i' a' x True)))) : dist (H.G β i' a' x u' y) y ≤ 2 * ε := by
  have cx' := fun t => (cx t).ne'
  have c2 := fun t => x2.trans (cx t).le
  have b2 : 2 ≤ b := by omega
  have P : Perp {t ⊞₂ t'} (HigherCopyPoints 𝒯 b) := (perp2 z r bd n₁ n₂ e₁ e₂ t₁ t₂ b2).2.mono' (Set.singleton_subset_iff.2 ((cone_convexHull _).box (sub_co _ (by simp)) (sub_co _ (by simp)))) (sub_co _)
  have l : HigherCopyPoints 𝒯 b ⊆ {y | Fam H.e' y} := fun _ a => a.1.1
  have f := Jj.see.cn.box (e₁ ▸ r.fam _ n₁) (e₂ ▸ r.fam _ n₂)
  have j₁ := upwardPosition_injective (g := g) (δ := δ) (i := i) (a := a) (i' := i') (a' := a') (J := J) ci cx'
  have s₁ := cellSum_mem_cone (J := J) z (membership_second_set_condition (𝒯 := 𝒯) z W) ci cx' m₁ fun _ => (m₀ _ (c2 _)).1
  have s₂ := cellSum_mem_cone (J := J) z (membership_second_set_condition (𝒯 := 𝒯) z W) ci cx' m₂ fun _ => (m₀ _ (c2 _)).1
  have k₂ := mem_higherCopyPoints_of_two_le z r'.toRl b2 j₁ s₂.1 s₂.2 fun α => (wb α).1
  have o : ∀ τ, (mU i a i' a' x J cp τ).IsAdmissibleMove δ := fun _ => ok _ _ (cx' _)
  have d₁ : ScaleComparison c 4 D H.u' := lt' d' H.le.1
  obtain ⟨g₁, g₂⟩ := start_fix z W hT Jj V r r' ci cx x2 bd dv n₁ n₂ e₁ e₂ t₁ t₂ m₀ m₁ wb rfl xb
  obtain ⟨g₃, g₄⟩ := start_fixed z d d' W r us r' ci cx x2 bd ok' dv n₁ n₂ e₁ e₂ m₀ m₁ wb rfl
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := bd
  have xu : x ≠ u' := by omega
  have oc : ∀ τ : Fin J × TT g, u < 2 ∧ u' < 2 ∧ 2 ≤ cp (τ.1, τ.2) ∧ 2 ≤ x := fun _ => ⟨b₅, b₆, c2 _, x2⟩
  have o₁ := (move_admissible_append isUnit_one.neg ok' (ok _ _ (Nat.succ_ne_self x)) ⟨b₅, b₆, x2.trans (Nat.le_succ x), x2⟩).1
  let q : Option (Fin J × TT g) → SignedMove := fun τ => τ.elim [(-1, ⟨I, A', u⟩, ⟨I', A'', u'⟩)] fun τ => [(1, ⟨I, A', u⟩, ⟨I', A'', u'⟩), (1, ⟨i, a, cp (τ.1, τ.2)⟩, ⟨i', a', x⟩)]
  have oq : ∀ τ, (q τ).IsAdmissibleMove δ := by rintro (_ | τ); exacts [o₁, (move_admissible_append isUnit_one ok' (o τ) (oc τ)).2.1]
  have f₀ := Jj.see.cn.box f s₁.2.1
  have f₁ := P3 (.of Jj.see.cl Jj.see.cn) f₀ (preservesSet_family z d d' o)
  obtain ⟨a₁, a₂⟩ := average_mem_and_map_average z W o d d' s₁.1.2
  have i₀ := (Jj.iso β i' b₃ a' b₄ x u' xu).1
  have X : ∀ y ∈ Set.Ioo x b, 2 ≤ y ∧ y < b := fun _ a => ⟨x2.trans a.1.le, a.2⟩
  subst e
  refine drop_abs Jj.see i₀ l P f k₂ (fun n => ?_) (mem_sourcePoints_and_chain z W hT j₁ s₂ X (membership_step_drop z ci cx fun α => (wb α).2)).2 (step_abs Jj.see i₀ (E := hE v H.e' q D) l (membership_condition_of_two_le z b2) P f (preservesSet_family z d d' oq)
    ((preservesSet_moves z hT ok d d' cx x2).2 xb) ((IsometryFamily.cone_fixedSet _).box (fun f ⟨_, τ, m⟩ => (hT t t₁).2 _ _ D (o τ) (cx _).ne x2 d d' f m) fun f ⟨_, τ, m⟩ => (hT t' t₂).2 _ _ D (o τ) (cx _).ne x2 d d' f m)
    (mem_higherCopyPoints_of_two_le z r'.toRl b2 j₁ s₁.1 s₁.2 fun α => (wb α).1) ((mem_fixedSet_iff_forall_fixed_move z H.L'.l0 oq d d₁).2 ?_) (fun y n p => (mem_fixedSet_iff_forall_fixed_move z H.L'.l0 o d d₁).2 fun τ =>
      have p := (mem_fixedSet_iff_forall_fixed_move z H.L'.l0 oq d d₁).1 p; (joint z d d' ok' o oc n τ).2 (p none) (p (some τ))) g₁ ?_ k₂ (by rwa [← a₂, W.1.iso _ a₁ _ s₂.1.2]))
  · have j := transport_isometry (v := v) (e := H.e') (shear_unimodular_of_lt (fun y k => (X y k).2) n)
    obtain ⟨T, k, k'⟩ := Jj.tm (Set.Ioo x b) (sp b n) (spareCopy_notMem fun _ a => a.2)
    exact ⟨j, (j.box _ _).trans (congrArg₂ _ ((hT t t₁).1 _ b n X) ((hT t' t₂).1 _ b n X)), transform_mem_higherCopyPoints z hT b2 X k₂, T, k,
      k' β i' b₃ a' b₄ x (fun a => a.1.false) u' xu fun _ _ => ((b₆.trans_le b2).trans_le le_spareCopy).ne'⟩
  · rintro (_ | τ)
    exacts [fixed_average z d d' o₁ (fun τ => ⟨o τ, (move_admissible_append isUnit_one.neg ok' (o τ) (oc τ)).2.1⟩) f₀ (g₄ o₁), (joint z d d' ok' o oc f₁ τ).1
      (fixed_average z d d' ok' (fun τ => ⟨o τ, oq (some τ)⟩) f₀ g₃) ((mem_fixedSet_iff_forall_fixed_move z H.L'.l0 o d d₁).1 (IsometryFamily.average_mem_fix _ _) τ)]
  · rintro φ ⟨-, τ, m⟩
    obtain ⟨φ', k, k'⟩ := Jj.hat _ D (oq τ) d d₁ φ m
    rcases τ with _ | τ
    · exact ⟨φ', k, id, rfl, (k' β i' b₃ a' b₄ x u' xu).1 (by simpa [q] using ⟨xu.symm, b₇⟩)⟩
    · have n : cp (τ.1, τ.2) ≠ u := (b₅.trans_le (c2 _)).ne'
      refine ⟨φ', k, _, average_fixed_of_liesOverOn Jj.see (Jj.iso β i b₁ a b₂ _ u n).1 (preservesSet_family z d d' o) f₀ (g₂ τ) fun ψ ⟨_, τ', m⟩ => ?_,
        (k' β i b₁ a b₂ _ u n).2 i' b₃ a' b₄ x u' (by have := cx (τ.1, τ.2); simp; omega) (by rw [← eI.1, ← eI.2.1, ← eI.2.2.1, ← eI.2.2.2]; rfl)⟩
      obtain ⟨ψ', k, k'⟩ := Jj.hat _ D (o τ') d d₁ ψ m
      exact ⟨ψ', k, fun e => by rw [← (k' β i b₁ a b₂ _ u n).1 (by simpa using ⟨(cx _).ne, (b₅.trans_le (c2 _)).ne'⟩), e]⟩
omit wb e₀' xb in
theorem arrow_step (U : ∀ ε > 0, ∃ J, dist ((hE v H.e (mU i a i' a' x J cp) D).av (cr H.e H.u H.M (wU v H.N 1 μ i a i' a' x J cp))) (cr H.e H.u H.M (wU v H.N μ' μ i a i' a' x J cp)) ≤ ε) :
    Arr (H.G β i' a' x u') (H.r t') (H.r (ρ (cr H.e H.u H.M (k1 v H.N μ' i' a' x True)))) := by
  have e := dist_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε p => let ⟨J, k⟩ := U _ (half_pos p); let ⟨b, w⟩ := ex_b (i := i) (a := a) (i' := i') (a' := a') (δ := δ) cx x2 J
    (dist_arrow_le_two_mul z d d' W hT Jj V r us r' ok ci cx x2 bd eI ok' dv n₁ n₂ e₁ e₂ t₁ t₂ m₀ m₁ m₂ w (by omega) k rfl).trans_eq (by ring)) dist_nonneg)
  have P := perp2 z r bd n₁ n₂ e₁ e₂ t₁ t₂ le_rfl
  have k := mem_higherCopyPoints_of_two_le z r'.toRl le_rfl p1_inj m₂.1 m₂.2 fun _ => x2
  have A := (P.1.mono le_rfl (Set.pair_subset (.inl rfl) (.inr k))).assoc
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := bd
  have xu : x ≠ u' := by omega
  have f₁ := e₁ ▸ r.fam _ n₁
  have f₂ := e₂ ▸ r.fam _ n₂
  have s := V β i' b₃ a' b₄ x u'
  have i₀ := (Jj.iso β i' b₃ a' b₄ x u' xu).1
  refine ⟨i₀, (Jj.see.ip f₂ m₂.2.1).trans (P.2.ip0 (by simp) k), s _ xu m₂.2.1 ((r'.pi i' a' x u' p1_inj (dv.mono fun _ a _ => a.2.2) m₂.1).1 fun _ => xu), ?_⟩
  rw [← map_box_of_mem₂ Jj.see f₂ m₂.2.1]
  refine last_abs Jj.see i₀ (T := H.T {u} 2) f₁ (Jj.see.cn.box f₂ m₂.2.1) A.2.1 (s _ xu f₁ (e₁ ▸ (r.pi i' a' x u' p1_inj (dv.mono fun _ a _ => a.1.1) n₁).1 fun _ => b₇)) (A.1 ▸ e)
    (fun n => ?_) (e₁ ▸ r.free z p1_inj n₁ (H.pw z) (lt_of_mem_singleton_of_lt b₅) fun _ => rfl)
  obtain ⟨T, o, o'⟩ := Jj.tm {u} (sp 2 n) (spareCopy_notMem (lt_of_mem_singleton_of_lt b₅))
  exact ⟨fam_T z (lt_of_mem_singleton_of_lt b₅) f₁, ((transport_isometry (shear_unimodular_of_lt (lt_of_mem_singleton_of_lt b₅) n)).box _ _).trans (congrArg₂ _ (e₂ ▸ r.off z p1_inj n₂ boundedMultiplier_one (spareCopy_notMem (lt_of_mem_singleton_of_lt b₅)) fun _ => b₇.symm) (k.2 u b₅ n)),
    T, o, o' β i' b₃ a' b₄ x (b₅.trans_le x2).ne' u' xu fun _ _ => (b₆.trans_le le_spareCopy).ne'⟩

end TranscendenceDegreeOne.E.Ca
