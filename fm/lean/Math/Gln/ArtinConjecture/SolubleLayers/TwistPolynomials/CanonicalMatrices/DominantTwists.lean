import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points

namespace ArtinSoluble.G.Can
open R Charts BundledLayer Filter Finset
attribute [local irreducible] Ctx.coef

variable {p : ℕ} [Fact p.Prime] {D : Setting p} (C : Ctx D)

include C in
theorem BundledLayer.exists_more (𝓒 : Finset (Case D)) (n : ℕ) :
    ∃ N : Finset D.Probe, N.card = n ∧ ∀ x ∈ 𝓒, x.L.Splits (x.Q ∪ N) := by
  obtain ⟨_, 𝓕, h𝓕, -⟩ := (Setting.memOpenSet_bot (D := D) (X := C.X.toSliceRing)).exists_generic
  have new (Q : Finset D.Probe) := h𝓕.notMem ((D.isPrimeSet_primesUnderProbes Q).mono D.setting_le_conjugationFixedField)
  induction n with
  | zero => exact ⟨∅, rfl, fun x _ => by simpa using x.splits⟩
  | succ n ih =>
    obtain ⟨N, rfl, hN⟩ := ih
    obtain ⟨q, h1, h2⟩ := h𝓕.exists <| (new N).and <| 𝓒.eventually_all.2 fun x _ => (new (x.Q ∪ N)).and (h𝓕.split x.L)
    refine ⟨insert q N, card_insert_of_notMem fun k => h1 ⟨q, k, Place.mem_prime_self _ _⟩, fun x hx => ?_⟩
    rw [union_insert]
    constructor <;> simp only [forall_mem_insert]
    · exact ⟨⟨by simp, fun a ha k => ((h2 x hx).1 ⟨a, ha, PlaceDescent.mem_prime_symm k⟩).elim⟩,
        fun a ha => ⟨fun k => ((h2 x hx).1 ⟨a, ha, k⟩).elim, (hN x hx).distinct a ha⟩⟩
    · exact ⟨(h2 x hx).2, (hN x hx).split⟩

abbrev BundledLayer.cut {C : Ctx D} (g : Pair D.Probe C.Ω) (Q : Finset D.Probe) : Pair Q C.Ω :=
  fun t => (g t).submatrix Subtype.val Subtype.val

theorem BundledLayer.eventually_kernel (T : Finset D.Probe) : ∀ᶠ χ in big C, ∃ g : Pair D.Probe C.Ω,
    ∀ Q ⊆ T, (K D).Splits Q → enough (rk D D.K) ≤ Q.card → BasePair χ (cut g Q) := by
  obtain ⟨r, r1, r2⟩ : ∃ r : D.Probe → D.Probe, (∀ q, (r q).w.prime D.K = q.w.prime D.K) ∧
      ∀ q q', q.w.prime D.K = q'.w.prime D.K → r q = r q' :=
    let s := Setoid.ker fun q : D.Probe => q.w.prime D.K
    ⟨fun q => (Quotient.mk s q).out, Quotient.mk_out (s := s), fun _ _ e => congrArg Quotient.out (Quotient.sound e)⟩
  have inj {Q} (h : (K D).Splits Q) : Set.InjOn r Q := fun a ha b hb e =>
    h.distinct a ha b hb (by rw [← r1, e, r1]; exact Place.mem_prime_self _ _)
  by_cases en : enough (rk D D.K) ≤ (T.image r).card
  swap
  · exact .of_forall fun _ => ⟨0, fun Q hQ h k =>
      (en (k.trans (card_le_card_of_injOn r (fun _ a => mem_image_of_mem r (hQ a)) (inj h)))).elim⟩
  have sp : (K D).Splits (T.image r) := ⟨forall_mem_image.2 fun a _ => forall_mem_image.2 fun b _ k =>
    r2 _ _ (by rw [← r1 a, ← r1 b, Place.prime_eq_of_mem k]), fun _ _ => inf_le_right⟩
  have : Nonempty (T.image r) := (card_pos.1 (by unfold enough at en; omega)).to_subtype
  choose! f hf using fun q (h : q ∈ T) => (⟨⟨_, mem_image_of_mem r h⟩, rfl⟩ : ∃ a : T.image r, a.1 = r q)
  filter_upwards [eventually_base C sp en] with χ ⟨⟨g, hg⟩, _⟩
  refine ⟨fun t => (g t).submatrix f f, fun Q hQ h _ => ⟨⟨fun t a b => hg.skew t _ _,
    (Matrix.rank_submatrix_le (diff g) (fun q : Q => f q) fun q : Q => f q).trans hg.rank⟩, fun t => ?_⟩⟩
  have e (q : Q) := hf q (hQ q.2)
  refine (part_pminor_eq_pminor_submatrix (f := fun q : Q => f q) (fun a b k => Subtype.ext (inj h a.2 b.2 ?_)) (g t)).symm.trans ?_
  · rw [← e, ← e]; exact congrArg _ k
  rw [hg.poly, ← Ctx.P_comp]
  unfold groundTwistPolynomial Ctx.P
  rw [Ctx.A_congr_prime (w := fun q : Q => q.1.w) fun q => ?_]
  rw [← r1, ← e]; exact Place.mem_prime_self _ _

variable {C} in
theorem BundledLayer.Sol.restrict {χ : C.UnitValuedFunctions} {L : BundledLayer D} {g} {Q Q' : Finset D.Probe} {G G'} (s : Sol χ L (cut g Q) G)
    (s' : Sol χ L (cut g Q') G') (le : Q ⊆ Q') (t) :
    (G' t).submatrix (Prod.map (Subtype.impEmbedding _ _ le) id) (Prod.map (Subtype.impEmbedding _ _ le) id) = G t := by
  refine (s t).1.unique ?_ ⟨fun z q => (s' t).1.row (⟨_, le z.1.2⟩, z.2) ⟨_, le q.2⟩,
    fun z q => (s' t).1.col (⟨_, le z.1.2⟩, z.2) ⟨_, le q.2⟩⟩
  rw [← part_pminor_eq_pminor_submatrix ((Function.Embedding.injective _).prodMap Function.injective_id), (s t).2, (s' t).2, ← Ctx.P_comp]
  rfl

abbrev BundledLayer.ofSafe {L : D.Layer} (h : L.Safe) : BundledLayer D := ⟨L.U, .inr ⟨L, h, rfl⟩⟩

theorem BundledLayer.pushes_apply {Q H H' K : Type} [Field K] [Fintype Q] [DecidableEq Q] [Fintype H'] [DecidableEq H] {φ : H' → H}
    {G' : Matrix (Q × H') (Q × H') K} {G} (h : Pushes (Prod.map id φ) G' G) (q q' x k) :
    G (q, φ x) (q', k) = ∑ y with φ y = k, G' (q, x) (q', y) := by
  simpa [sum_filter, Fintype.sum_prod_type, ite_and] using (h (q, x) (q', k)).symm

theorem eventually_solves (𝓒 : Finset (Case D)) : ∀ᶠ χ in big C, ∃ G : Ker D C.Ω,
    ∀ x ∈ 𝓒, Solves C χ G x.L x.Q ∧ Rational (coefField C χ) G x.L x.Q := by
  obtain ⟨𝓛, fin, mem⟩ : ∃ 𝓛 : Set (BundledLayer D), 𝓛.Finite ∧ ∀ B, B ∈ 𝓛 ↔ ∃ x ∈ 𝓒, x.L.U ≤ B.U :=
    ⟨_, 𝓒.finite_toSet.biUnion fun x _ => (ofSafe x.safe).finite_ge, by simp⟩
  obtain ⟨n, hn⟩ : ∃ n, ∀ m ≥ n, ∀ B ∈ 𝓛, B.Large m :=
    eventually_atTop.1 (fin.eventually_all.2 fun B _ => (eventually_ge_atTop _).and (eventually_ge_atTop _))
  obtain ⟨N, rfl, hN⟩ := exists_more C 𝓒 n
  obtain ⟨T, hT⟩ : ∃ T, ∀ x ∈ 𝓒, x.Q ∪ N ⊆ T := ⟨_, fun _ => subset_biUnion_of_mem fun x : Case D => x.Q ∪ N⟩
  have lg {M} (hM : M ∈ 𝓛) {Q} (h : N ⊆ Q) (B : BundledLayer D) (le : M.U ≤ B.U) : B.Large Q.card :=
    hn _ (card_le_card h) B ((mem B).2 (((mem M).1 hM).imp fun _ k => ⟨k.1, k.2.trans le⟩))
  have H := fin.eventually_all.2 fun M hM => T.powerset.eventually_all.2 fun Q _ =>
    eventually_all.2 fun h : M.Splits Q ∧ N ⊆ Q => eventually_final C h.1 (lg hM h.2)
  filter_upwards [H, eventually_kernel C T] with χ H ⟨g, hg⟩
  let ok (M : BundledLayer D) (Q) := M ∈ 𝓛 ∧ Q ⊆ T ∧ M.Splits Q ∧ N ⊆ Q
  have base {M Q} (h : ok M Q) := hg Q h.2.1 (h.2.2.1.mono M.le_K) (lg h.1 h.2.2.2 (K D) M.le_K).1
  replace H {M Q} (h : ok M Q) := H M h.1 Q (mem_powerset.2 h.2.1) h.2.2 _ (base h)
  have (t) (M : BundledLayer D) (a b : D.Probe × M.Gal) : ∃ v, ∀ Q G, ok M Q → Sol χ M (cut g Q) G →
      ∀ ha hb, v = G t (⟨a.1, ha⟩, a.2) (⟨b.1, hb⟩, b.2) := by
    by_cases h : ok M (insert a.1 (insert b.1 N))
    · obtain ⟨G₀, f⟩ := H h
      exact ⟨_, fun Q G k s ha hb => (congrFun₂ (f.sol.restrict s (insert_subset ha (insert_subset hb k.2.2.2)) t)
        (⟨a.1, mem_insert_self _ _⟩, a.2) (⟨b.1, mem_insert_of_mem (mem_insert_self _ _)⟩, b.2)).symm⟩
    · refine ⟨0, fun Q G ⟨k1, k2, k3, k4⟩ _ ha hb => (h ?_).elim⟩
      have le := insert_subset ha (insert_subset hb k4)
      exact ⟨k1, le.trans k2, ⟨fun _ a _ b => k3.distinct _ (le a) _ (le b), fun _ a => k3.split _ (le a)⟩,
        (subset_insert _ _).trans (subset_insert _ _)⟩
  choose! Γ hΓ using fun t (L : D.Layer) (a b : D.Probe × L.Gal) (s : L.Safe) => this t (ofSafe s) a b
  refine ⟨Γ, fun x hx => ?_⟩
  have ok' {L} (le : x.L ≤ L) : ok (ofSafe (x.safe.mono le)) (x.Q ∪ N) :=
    ⟨(mem _).2 ⟨x, hx, le⟩, hT x hx, ⟨(hN x hx).distinct, ((hN x hx).mono le).split⟩, subset_union_right⟩
  have bp := base (ok' le_rfl)
  obtain ⟨G, f⟩ := H (ok' le_rfl)
  let i : x.Q ↪ ↥(x.Q ∪ N) := Subtype.impEmbedding _ _ fun _ => mem_union_left _
  let j : x.L.Places x.Q ↪ ↥(x.Q ∪ N) × (ofSafe x.safe).Gal := i.prodMap (.refl _)
  have e (t) (q q' : x.Q) (a b) : Γ t x.L (q, a) (q', b) = G t (j (q, a)) (j (q', b)) :=
    hΓ t _ _ _ _ _ G (ok' le_rfl) f.sol _ _
  have e1 (t) : x.L.on x.Q (Γ t x.L) = (G t).submatrix j j := Matrix.ext fun _ _ => e t _ _ _ _
  have e2 (t) : x.L.block x.Q (Γ t x.L) 1 = (cut g (x.Q ∪ N) t).submatrix i i := Matrix.ext fun q q' =>
    (Fintype.sum_congr _ _ fun y => (mul_one _).trans (e t q q' 1 y)).trans ((f.sol t).1.row (i q, 1) (i q'))
  refine ⟨⟨⟨fun t => ?_, fun t q hq q' hq' k a b => ?_, fun t L le q hq q' hq' a k => ?_, fun ι _ _ a b lt => ?_⟩,
    fun t => ?_, fun t => ?_⟩, fun t z w c d => ?_⟩
  · rw [e1]; exact fun z w => f.skew t (j z) (j w)
  · rw [e t ⟨q, hq⟩ ⟨q', hq'⟩, e t ⟨q, hq⟩ ⟨q', hq'⟩]; exact f.inv t k _ _ a b
  · obtain ⟨G₁, s, P⟩ := f.push (ofSafe (x.safe.mono le)) le
    simp only [e t ⟨q, hq⟩ ⟨q', hq'⟩]
    exact (hΓ t L _ _ _ _ G₁ (ok' le) s _ _).trans (pushes_apply (P t) (i ⟨q, hq⟩) (i ⟨q', hq'⟩) a k)
  · rw [e1, e1]
    by_contra k
    have := (Matrix.rank_submatrix_le (diff G) (j ∘ a) (j ∘ b)).trans f.rank
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (by exact k)))] at this
    exact lt.not_ge this
  · rw [e1, ← part_pminor_eq_pminor_submatrix j.injective, (f.sol t).2, ← Ctx.P_comp]; rfl
  · rw [e2, ← part_pminor_eq_pminor_submatrix i.injective, bp.poly, ← Ctx.P_comp]; rfl
  · rw [e1, e2]
    let y : Case D := ⟨x.L, _, x.safe, hN x hx⟩
    exact rational (F := coefField C χ) (f.sol false).1.base (f.sol t).1 bp.rank f.uniq
      (fun s => Subfield.subset_closure ⟨y, s.1, .inr ⟨s.2, (congrFun (bp.poly _) _).symm⟩⟩)
      (fun J => Subfield.subset_closure ⟨y, t, .inl ⟨J, (congrFun (f.sol t).2 _).symm⟩⟩) (j z) (j w) (i c) (i d)

end ArtinSoluble.G.Can
