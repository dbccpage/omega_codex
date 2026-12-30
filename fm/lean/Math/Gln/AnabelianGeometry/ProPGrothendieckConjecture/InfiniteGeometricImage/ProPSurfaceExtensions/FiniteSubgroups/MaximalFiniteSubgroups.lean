import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.OpenCentralizer

noncomputable section
namespace ProPGrothendieck.SO.D
open ProPGrothendieck.SO.V ProPGrothendieck.SO.U ProPGrothendieck.SO.C MulAction Multiplicative Subgroup
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
theorem exists_maximal_finite_subgroups {p : ℕ} [hp : Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B] (pr : AbsoluteGrothendieck.SecondMomentDistributions.ProP p B) {G : Subgroup B} [G.Normal] (o : IsOpen (G : Set B)) (tf : ∀ z ∈ G, z ^ p = 1 → z = 1)
    (fx : ∀ c : B, orderOf c = p → Finite (centralizer {c})) (cl : ∃ R : Set B, R.Finite ∧ ∀ c : B, orderOf c = p → ∃ r ∈ R, IsConj r c) :
    ∃ (n : ℕ) (M : Fin n → Subgroup B), (∀ i, Finite (M i)) ∧ ∀ A : Subgroup B, Finite A → A ≠ ⊥ → ∃! s : Σ i, B ⧸ M i, A ≤ stabilizer B s.2 := by
  have := profinite_t2Space (B := B)
  have := G.quotient_finite_of_isOpen o
  have pg : ∀ A : Subgroup B, Finite A → IsPGroup p A := fun A _ => (pro_sub pr A ⊥ (isOpen_discrete _) inferInstance).elim fun _ q => .of_card (index_bot.symm.trans q)
  have t : ∀ (k : ℕ), ∀ z ∈ G, z ^ p ^ k = 1 → z = 1 := fun k => k.rec (by simp) fun k h z m e => h z m (tf _ (pow_mem m _) (by rwa [← pow_mul]))
  have ind : ∀ P : Subgroup B → Prop, (∀ A : Subgroup B, Finite A → (∀ A' : Subgroup B, Finite A' → A < A' → P A') → P A) → ∀ A : Subgroup B, Finite A → P A := fun P h A f => by
    induction e : G.index - Nat.card A using Nat.strong_induction_on generalizing A with | _ n ih =>
    refine h A f fun A' f' l => ih _ ?_ A' f' rfl
    have a : Nat.card A' ≤ G.index := Nat.card_le_card_of_injective ((QuotientGroup.mk' G).comp A'.subtype) ((injective_iff_map_eq_one _).2 fun z m => (pg A' f' z).elim fun k q =>
      Subtype.ext (t k _ ((QuotientGroup.eq_one_iff _).1 m) (congrArg Subtype.val q)))
    have b : Nat.card A < Nat.card A' := not_le.1 fun q => l.ne (eq_of_le_of_card_ge l.le q)
    omega
  let X (M : Subgroup B) := Finite M ∧ ∀ M' : Subgroup B, Finite M' → ¬ M < M'
  have ex : ∀ A : Subgroup B, Finite A → ∃ M, X M ∧ A ≤ M := ind _ fun A f h => by_contra fun n => n ⟨A, ⟨f, fun M a l => n ((h M a l).imp fun _ q => ⟨q.1, l.le.trans q.2⟩)⟩, le_rfl⟩
  have op : ∀ A : Subgroup B, Finite A → A ≠ ⊥ → ∃ c ∈ A, orderOf c = p := fun A f n => by
    obtain ⟨c, q⟩ := exists_prime_orderOf_dvd_card' p (((pg A f).card_eq_or_dvd).resolve_left (mt card_eq_one.1 n))
    exact ⟨c, c.2, (orderOf_coe c).trans q⟩
  have nf : ∀ A : Subgroup B, Finite A → A ≠ ⊥ → Finite (normalizer (A : Set B)) := fun A f n => by
    obtain ⟨c, m, q⟩ := op A f n
    have := fx c q
    exact A.normalizerMonoidHom.finite_iff_finite_ker_range.2 ⟨.of_injective (fun g => (⟨g.1.1, centralizer_le (Set.singleton_subset_iff.2 m) (A.normalizerMonoidHom_ker.le g.2)⟩ : centralizer {c}))
      fun a b e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :)), inferInstance⟩
  have uq : ∀ A : Subgroup B, Finite A → A ≠ ⊥ → ∀ M M', X M → X M' → A ≤ M → A ≤ M' → M = M' := ind _ fun A f h n => by
    obtain ⟨N, x, l⟩ := ex _ (nf A f n)
    suffices ∀ M, X M → A ≤ M → M = N from fun M M' a b c d => (this M a c).trans (this M' b d).symm
    intro M a c
    obtain rfl | c' := c.eq_or_lt
    · exact (le_normalizer.trans l).eq_of_not_lt (a.2 N x.1)
    have := a.1
    have := (pg M a.1).isNilpotent
    obtain ⟨z, u, v⟩ := SetLike.exists_of_lt (normalizerCondition_of_isNilpotent (A.subgroupOf M) (lt_top_iff_ne_top.2 fun e => c'.not_ge (subgroupOf_eq_top.1 e)))
    rw [← subgroupOf_normalizer_eq c] at u
    have w : A < M ⊓ normalizer (A : Set B) := (le_inf c le_normalizer).lt_of_not_ge fun q => v (q ⟨z.2, u⟩)
    exact h _ (.of_injective _ (inclusion_injective inf_le_left)) w w.ne_bot M N a x inf_le_left (inf_le_right.trans l)
  have st : ∀ (M : Subgroup B) (g x : B), x ∈ stabilizer B (g : B ⧸ M) ↔ g⁻¹ * x * g ∈ M := fun M g x => eq_comm.trans (QuotientGroup.eq.trans (by rw [mul_assoc]; rfl))
  have sf : ∀ (M : Subgroup B) (g : B), Finite M → Finite (stabilizer B (g : B ⧸ M)) := fun M g _ => .of_injective (fun x => (⟨_, (st M g x.1).1 x.2⟩ : M)) fun a b e => by simpa using e
  have sx : ∀ M (g : B), X M → X (stabilizer B (g : B ⧸ M)) := fun M g a => ⟨sf M g a.1, fun M' f l => a.2 _ (sf M' g⁻¹ f) (lt_of_le_not_ge (fun x m => (st ..).2 (l.le ((st ..).2 (by simpa [mul_assoc] using m))))
    fun q => l.not_ge fun x m => (st ..).2 (q ((st ..).2 (by simpa [mul_assoc] using m))))⟩
  obtain ⟨R, r, cl⟩ := cl
  have := (r.subset (Set.inter_subset_left (t := {c | orderOf c = p}))).to_subtype
  have zf : ∀ c : B, orderOf c = p → Finite (zpowers c) ∧ zpowers c ≠ ⊥ := fun c q => ⟨Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, q]; exact hp.out.ne_zero), fun e => hp.out.ne_one (by rw [← q, zpowers_eq_bot.1 e, orderOf_one])⟩
  choose M m1 m2 using fun c : ↥(R ∩ {c | orderOf c = p}) => ex _ (zf c c.2.2).1
  let Z : Setoid _ := ⟨fun a b => ∃ g : B, ∀ x, x ∈ M b ↔ g⁻¹ * x * g ∈ M a, fun _ => ⟨1, by simp⟩, fun ⟨g, h⟩ => ⟨g⁻¹, fun x => by simp [h, mul_assoc]⟩, fun ⟨g, h⟩ ⟨k, l⟩ => ⟨k * g, fun x => by simp [h, l, mul_assoc]⟩⟩
  obtain ⟨n, ⟨η⟩⟩ := Finite.exists_equiv_fin (Quotient Z)
  refine ⟨n, fun i => M (η.symm i).out, fun i => (m1 _).1, fun A f a => existsUnique_of_exists_of_unique ?_ ?_⟩
  · obtain ⟨c, m, q⟩ := op A f a
    obtain ⟨N, x, l⟩ := ex A f
    obtain ⟨s, u, v⟩ := cl c q
    obtain ⟨g, rfl⟩ := isConj_iff.1 v
    let s' : ↥(R ∩ {c | orderOf c = p}) := ⟨s, u, ((MulAut.conj g).orderOf_eq s).symm.trans q⟩
    obtain ⟨k, h⟩ := Quotient.mk_out (s := Z) s'
    rw [← η.symm_apply_apply ⟦s'⟧] at h
    exact ⟨⟨η ⟦s'⟧, (g * k : B)⟩, l.trans_eq (uq _ (zf _ q).1 (zf _ q).2 _ _ x (sx _ _ (m1 _)) (zpowers_le.2 (l m)) (zpowers_le.2 ((st ..).2 (by simpa [mul_assoc] using (h s).1 (m2 s' (mem_zpowers _))))))⟩
  rintro ⟨i, ⟨g⟩⟩ ⟨k, ⟨g'⟩⟩ u v
  have e : ∀ x, x ∈ M (η.symm k).out ↔ (g'⁻¹ * g)⁻¹ * x * (g'⁻¹ * g) ∈ M (η.symm i).out := fun x => by
    simpa [st, mul_assoc] using (SetLike.ext_iff.1 (uq A f a _ _ (sx _ g (m1 _)) (sx _ g' (m1 _)) u v) (g' * x * g'⁻¹)).symm
  obtain rfl : i = k := η.symm.injective (Quotient.out_equiv_out.1 ⟨_, e⟩)
  exact congrArg _ (QuotientGroup.eq.2 ((le_normalizer.eq_of_not_lt ((m1 _).2 _ (nf _ (m1 _).1 (ne_bot_of_le_ne_bot (zf _ (η.symm i).out.2.2).2 (m2 _))))).ge (mem_normalizer_iff.2 (by simpa using e))))
end ProPGrothendieck.SO.D
