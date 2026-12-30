import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.FreeVariation
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Blocks
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.FieldOfDefinition

noncomputable section

namespace ArtinSoluble.G.Can.BundledLayer
open R Charts Setting Matrix Filter
open TwistRankBound (Sp)
attribute [local irreducible] Ctx.coef deg

variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {Q : Finset D.Probe} {χ : C.UnitValuedFunctions} {M B L : BundledLayer D}
  {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq μ]

variable (χ) in
structure BasePair (g : Pair Q C.Ω) : Prop extends SkewPair id (rk D D.K) g where
  poly : ∀ t, pminor (g t) = groundTwistPolynomial C χ Q t

variable (L) in
def Large (n : ℕ) : Prop := enough (rk D L.U) ≤ n ∧ 2 ^ Fintype.card L.Gal * (2 * Fintype.card L.Gal + 2) ≤ n

theorem exists_bracket_eq_inc_of_full {w : ι → Place p} {r} (h : Full id r (C.P D.K C.red χ w).uncurry) (t) {a b} (n : a ≠ b) :
    ∃ o, C.red o ≠ 0 ∧ br (C.P D.K C.inc χ w t) a b = C.inc o := by
  obtain ⟨U, hU⟩ := exists_univ (two_ne C) (c := (id : ι → ι)) (fun _ => rfl) r
  obtain ⟨S, hS⟩ := Sp.of_spec (h U hU.toSkewPair)
  have : S.R (br (C.P D.K C.red χ w t) a b) (br (pminor (U t)) a b) := (hS (t, _)).sub ((hS (t, _)).mul (hS (t, _)))
  rw [bracket_principalMinor _ n] at this
  refine ⟨br (C.A D.K χ w t) a b, ?_, by simp [br, Ctx.P]⟩
  simpa [br, Ctx.P] using this.ne_zero
    (neg_ne_zero.2 (mul_ne_zero (hU.ne_zero (fun _ => rfl) t n.symm) (hU.ne_zero (fun _ => rfl) t n)))

variable (C) in
theorem eventually_full_of_splits (h : L.Splits Q) :
    ∀ᶠ χ in big C, Full id (rk D D.K) (C.P D.K C.red χ fun q : Q => q.1.w).uncurry :=
  (eventually_full C h.linesK fun q => ⟨_, q.2, Place.mem_prime_self _ _⟩).mono fun _ => And.left

variable (C) in
theorem eventually_base (h : L.Splits Q) (en : enough (rk D D.K) ≤ Q.card) : ∀ᶠ χ in big C,
    (∃ g : Pair Q C.Ω, BasePair χ g) ∧ ∀ g : Pair Q C.Ω, BasePair χ g → (∀ t, IsBase (g t)) ∧
      ∀ g', polys g' = polys g → (diff g').rank ≤ rk D D.K → Equivalent g' g := by
  filter_upwards [eventually_full_of_splits C h, eventually_up C h] with χ full u
  obtain ⟨G, U, hU, sk, gen, sp, hG⟩ := exists_skewPair h.linesK ⟨u.nice.twist, u.nice.reg, fun _ => u.nice.through _⟩
    u.nice.anti full (by simpa using en)
  refine ⟨⟨G, sk, hG⟩, fun g hg => ?_⟩
  have e : polys g = polys G := funext fun x => by simp only [polys, hg.poly, hG]
  refine ⟨fun t => ⟨hg.skew t, fun a a' b b' ha hb => ?_⟩,
    fun g' k r => gen.unique (by rw [k, e]; exact .refl _) r hg.rank k.symm⟩
  obtain ⟨s, d, hd, rfl⟩ := exists_act (gen.unique (.refl _) sk.rank hg.rank e)
  obtain ⟨S, hS⟩ := Sp.of_spec sp
  have k {a a' b b'} (ha : a ≠ a') (hb : b ≠ b') : ((G t).submatrix ![a, a'] ![b, b']).det ≠ 0 :=
    (Sp.M.submatrix (G := G t) (G' := U t) (fun i j => hS (t, i, j)) _ _).det.ne_zero
      (by rw [det_fin_two]; exact sub_ne_zero.2 (hU.minor_ne (fun _ => rfl) t ha hb))
  have := det_act hd (k ha hb) (k hb ha) s
  rw [det_fin_two] at this
  exact sub_ne_zero.1 this

theorem invariant (u : M.Up χ) (le : M.U ≤ L.U) (h : L.Splits Q) {g G t} (f : RigidityCriterion g G) (e : pminor G = L.poly Q χ t)
    (k q q' x y) : G (q, k * x) (q', k * y) = G (q, x) (q', y) := by
  refine f.invariant (.mulLeft k) ?_ q q' x y
  obtain ⟨k, rfl⟩ := L.toGal_surjective k
  rw [e, ← Ctx.P_comp]
  unfold poly Ctx.P
  rw [← ((u.reg le).conj (χ' := χ) (u.nice.twist.isChar.mono L.le_K) k.2 (L.gal.conj_mem _ k.2) (fun x hx => ?_)
    fun z => u.through h (L.place_mem_primesUnderProbes z)).2.2, Ctx.A_congr_prime fun z => (h.smul_mem k z _).2 rfl]
  · rfl
  · have m := u.nice.twist.isChar.map_mul
    have a : ↑k * x ∈ D.K := mul_mem k.2 (L.le_K hx)
    have b : (↑k)⁻¹ ∈ D.K := inv_mem k.2
    rw [m _ a _ b, mul_comm, ← m _ b _ a, inv_mul_cancel_left]

variable (C) in
theorem eventually_step (st : Step D B.U L.U) (h : L.Splits Q) (en : enough (rk D D.K) ≤ Q.card) (lg : L.Large Q.card)
    (t) : ∀ᶠ χ in big C, ∀ g G G', RigidityCriterion g G → Cover G G' (res (L := L) (B := B) st.galois.le) →
      pminor g = groundTwistPolynomial C χ Q t → pminor G = B.poly Q χ t → pminor G' = L.poly Q χ t → RigidityCriterion g G' := by
  have le : L.U ≤ B.U := st.galois.le
  have pr := step_prime st
  have := NeZero.mk pr.ne_zero
  obtain ⟨η, ker, pow, om, dual⟩ := st.exists_char C
  have hub := eventually_huge st h en (η := fun j : {j : Fin (L.U.toSubgroup.relIndex B.U) // j ≠ 0} => η ^ j.1.1)
    (fun j => dual.isFin j.1) (fun j g hg => ⟨fun k => (ker g hg).1 ((pow_eq_one_iff_of_coprime
      (Nat.coprime_of_lt_prime (by simpa using j.2) j.1.2 pr)).1 ⟨congrFun pow g, k⟩), dual.triv j.1 g⟩)
    (fun χ u j => u.dual le_rfl h dual j.1) t
  filter_upwards [hub, eventually_up C h, eventually_full_of_splits C h,
    eventually_full C (h.mono (B := K D) L.le_K).lines ((K D).place_mem_primesUnderProbes (Q := Q))] with χ hub u full full' g G G' f cov eg eG eG'
  obtain ⟨V, huge, hV⟩ := hub g f.base.alt eg
  have du := u.dual le_rfl h dual
  have one (j : Fin (L.U.toSubgroup.relIndex B.U)) : B.poly Q (χ * η ^ j.1) t ∅ = 1 := (congrArg C.inc ((du j).1.A_empty _ t)).trans (map_one _)
  have artin (x) : ev (pminor G') (x ∘ Prod.map id (res le)) =
      ∏ j : Fin (L.U.toSubgroup.relIndex B.U), ev (B.poly Q (χ * η ^ j.1) t) x := by
    rw [eG', poly, Ctx.IsArtinFormalismSituation.artin ⟨dual, h.above le, u.nice.twist.isChar.mono B.le_K, u.movesOn le_rfl B, u.reg le_rfl,
      fun z => u.through h (L.place_mem_primesUnderProbes z)⟩]
    refine Finset.prod_congr rfl fun j _ => congrArg _ (funext fun z => ?_)
    rw [Ctx.down, if_pos ((du j).2 z), PlaceDescent.deg_eq_one.2 fun _ k => h.split' (B.place_mem_primesUnderProbes z) ⟨k.1, B.le_K k.2⟩]; simp
  have bdd (s) (hs : ∀ x, res le (s x) = x) (θ : (res le).ker →* C.Ω) (hθ : θ ≠ 1) : Bounded V.valuation (blk G' s θ) := by
    refine bounded_of_mem (cov.blk_mem (V := V) hs (a := fun j : Fin (L.U.toSubgroup.relIndex B.U) =>
      B.poly Q (χ * η ^ j.1) t) one artin (s₀ := 0) ?_ ?_ hθ)
    · rw [eG, Fin.val_zero, pow_zero, mul_one]
    · simpa only [Subtype.forall] using hV
  have sep {g₁ : Matrix Q Q C.Ω} {G₁ : Matrix (Q × B.Gal) (Q × B.Gal) C.Ω} {G₂}
      (c : Cover G₁ G₂ (res le)) (s : Sep G₁) (sums : Sums g₁ G₁) (e : pminor G₂ = pminor G')
      (e' : pminor g₁ = pminor g) (alt : ∀ a b, g₁ b a = -g₁ a b)
      (inv : ∀ k q q' x y, G₁ (q, k * x) (q', k * y) = G₁ (q, x) (q', y)) : Sep G₂ := by
    rcases st.degree with ⟨a, b⟩ | k
    · refine c.sep_of_bracket_principalMinor_ne_zero s fun s hs => c.bracket_principalMinor_block_ne_zero hs
        (a := fun j : Fin (L.U.toSubgroup.relIndex B.U) => B.poly Q (χ * η ^ j.1) t) one (by rw [e]; exact artin) (fun ⟨j, hj⟩ x y n => ?_) (by rw [card_ker]; simp)
      obtain rfl : B = K D := BundledLayer.ext a
      rw [Subsingleton.elim (⇑(K D).cGal) id, Prod.map_id] at full'
      obtain ⟨o, h1, h2⟩ := exists_bracket_eq_inc_of_full (χ := χ * η ^ j) (w := (K D).pl Q) (r := rk D D.K) (by
        rw [b, Fld.relIndex_Kω] at hj
        interval_cases j
        exacts [by simpa using full'.1, by simpa [om b] using full'.2]) t n
      exact h2.trans_ne ((map_ne_zero_iff _ C.inc_injective).2 (ne_zero_of_map h1))
    · obtain ⟨S, hS⟩ := exists_red C
      obtain ⟨W, hW⟩ := exists_valuationSubring_of_minorSpecialisation S
      refine c.sep_of_bounded (v := W.valuation) s sums inv (fun a b n => not_lt.1 fun lt => ?_) ?_
        (bounded_of_mem fun J => by rw [e, eG']; exact (hW (hS _)).1)
      · obtain ⟨o, h1, h2⟩ := exists_bracket_eq_inc_of_full full t n
        refine h1 ((hW (hS o)).2.1 ?_)
        unfold groundTwistPolynomial at eg
        rwa [← h2, ← eg, ← e', bracket_principalMinor _ n, alt a b, mul_neg, neg_neg, ← sq, map_pow, pow_lt_one_iff two_ne_zero]
      · rw [card_ker, k]; simpa using (hW (hS p)).2
  have inv := invariant u le (h.mono le) f eG
  have : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.1 (by have := f.four; omega)
  exact ⟨cov.sums f.toSums, f.base, by simpa using lg.2, cov.spread bdd huge f.toSums f.spread,
    sep cov f.sep f.toSums rfl rfl f.base.alt inv,
    sep cov.transpose f.sepT f.toSums.transpose (ArtinSoluble.G.pminor_transpose _) (ArtinSoluble.G.pminor_transpose _) f.base.transpose.alt
      fun _ _ _ _ _ => inv .., cov.once bdd huge.one_lt f.once, cov.once bdd (fun a b n => huge.one_lt b a n.symm) f.onceT⟩

variable (χ L) in
def Sol (g : Pair Q C.Ω) (G : Pair (Q × L.Gal) C.Ω) : Prop := ∀ t, RigidityCriterion (g t) (G t) ∧ pminor (G t) = L.poly Q χ t

variable (C) in
theorem eventually_start (h : M.Splits Q) (lg : (K D).Large Q.card) :
    ∀ᶠ χ in big C, ∀ g : Pair Q C.Ω, BasePair χ g → ∃ G, Sol χ (K D) g G ∧ IsLimit χ M (K D) G := by
  have hK := h.mono (B := K D) M.le_K
  filter_upwards [eventually_up C h, eventually_base C h lg.1, eventually_full C hK.lines (K D).place_mem_primesUnderProbes]
    with χ u base full g hg
  obtain ⟨P₀, -, -, -, gen, -, e₀⟩ := exists_skewPair hK.lines
    ⟨u.nice.twist, u.nice.reg, fun z => u.through hK (place_mem_primesUnderProbes _ z)⟩ u.nice.anti full.1 (lg.1.trans (card_le _ _))
  let G : Pair (Q × (K D).Gal) C.Ω := fun t => (g t).submatrix Prod.fst Prod.fst
  have e (t) : pminor (G t) = (K D).poly Q χ t := by
    rw [← part_pminor_eq_pminor_submatrix Prod.fst_injective, hg.poly, ← Ctx.P_comp]
    unfold poly Ctx.P
    rw [Ctx.A_congr_prime (L := D.K) (w₁ := (K D).pl Q) fun z => PlaceDescent.smul_mem_prime ((K D).lift z.2).2 z.1.1.w]; rfl
  obtain ⟨S, hS⟩ := Sp.of_spec (Spec.refl fun x : C.Ω => x)
  have once {g G} : Once (K := C.Ω) (Q := Q) (H := (K D).Gal) g G := fun _ _ _ x y => by rw [Subsingleton.elim x y]
  have sep {G} : Sep (K := C.Ω) (Q := Q) (H := (K D).Gal) G := fun _ _ _ _ _ _ => Subsingleton.elim _ _
  exact ⟨G, fun t => ⟨⟨⟨fun _ _ => Fintype.sum_unique _, fun _ _ => Fintype.sum_unique _⟩, (base.2 g hg).1 t,
    (Fintype.card_coe Q).symm ▸ lg.2, fun _ _ _ _ _ _ x hx y => Subsingleton.elim x y ▸ hx, sep, sep, once, once⟩, e t⟩,
    χ, S, P₀, G, u.nice.twist, gen, e₀, e, (rank_submatrix_le (diff g) _ _).trans hg.rank, fun _ _ _ => hS _,
    fun N a _ => ⟨u.reg a, fun z => u.through (h.mono a) (N.place_mem_primesUnderProbes z), fun _ _ => hS _⟩⟩

omit [DecidableEq ι] in
theorem pushes_trans {π : ι → κ} {ρ : κ → μ} {A : Matrix ι ι C.Ω} {A' A''} (h : Pushes π A A') (k : Pushes ρ A' A'') :
    Pushes (ρ ∘ π) A A'' := fun a q => by
  rw [Function.comp_apply, ← k]
  simp only [← h _ _, Finset.sum_fiberwise_eq_sum_filter]; simp

variable (χ M) in
structure Final (g : Pair Q C.Ω) (G : Pair (Q × M.Gal) C.Ω) : Prop where
  sol : Sol χ M g G
  rank : (diff G).rank ≤ rk D M.U
  inv : ∀ t k q q' x y, G t (q, k * x) (q', k * y) = G t (q, x) (q', y)
  skew : ∀ t, IsSkew (Prod.map id M.cGal) (G t)
  push : ∀ (B : BundledLayer D) (le : M.U ≤ B.U), ∃ G₁, Sol χ B g G₁ ∧ ∀ t, Pushes (Prod.map id (res le)) (G t) (G₁ t)
  uniq : ∀ g', polys g' = polys g → (diff g').rank ≤ rk D D.K → Equivalent g' g

variable (C) in
theorem eventually_final (h : M.Splits Q) (lg : ∀ B : BundledLayer D, M.U ≤ B.U → B.Large Q.card) :
    ∀ᶠ χ in big C, ∀ g : Pair Q C.Ω, BasePair χ g → ∃ G, Final χ M g G := by
  have lK := lg (K D) M.le_K
  have step := M.finite_ge.eventually_all.2 fun B _ => M.finite_ge.eventually_all.2 fun L (a : M.U ≤ L.U) =>
    eventually_all.2 fun st : Step D B.U L.U => eventually_all.2 (eventually_step C st (h.mono a) lK.1 (lg L a))
  filter_upwards [step, eventually_up C h, eventually_base C h lK.1, eventually_start C h lK] with χ step u base start g hg
  have climb {B G} (s : Sol χ B g G) (lim : IsLimit χ M B G) (L : BundledLayer D) (a : M.U ≤ L.U) (b : L.U ≤ B.U) :
      ∃ G', Sol χ L g G' ∧ IsLimit χ M L G' ∧ ∀ t, Pushes (Prod.map id (res b)) (G' t) (G t) := by
    refine B.is.induction (P := fun U => ∀ L : BundledLayer D, L.U = U → ∀ b : L.U ≤ B.U, ∃ G', Sol χ L g G' ∧ IsLimit χ M L G' ∧
      ∀ t, Pushes (Prod.map id (res b)) (G' t) (G t)) L.is b (fun L e b => ?_) ?_ L rfl b
    · obtain rfl := BundledLayer.ext e
      have : ⇑(res b) = id := funext (L.toGal_surjective.forall.2 fun _ => rfl)
      exact ⟨G, s, lim, fun t z w => by simp [this, Finset.sum_filter]⟩
    · rintro U _ hU - h1 h2 st ih N' rfl b
      obtain ⟨N, rfl⟩ : ∃ N : BundledLayer D, N.U = U := ⟨⟨U, hU⟩, rfl⟩
      have le : N'.U ≤ N.U := st.galois.le
      replace a := a.trans h1
      obtain ⟨G₁, s₁, l₁, p₁⟩ := ih N rfl h2
      obtain ⟨G₂, l₂, cov⟩ := l₁.step (fun t => (s₁ t).1.rigid.irred) st a (h.mono a) (lg _ a).1
      refine ⟨G₂, fun t => ⟨step N (a.trans le) N' a st t _ _ _ (s₁ t).1 (cov t) (hg.poly t) (s₁ t).2 (l₂.poly a t),
        l₂.poly a t⟩, l₂, fun t => ?_⟩
      rw [show ⇑(res b) = res h2 ∘ res le from funext (N'.toGal_surjective.forall.2 fun _ => rfl)]
      exact pushes_trans (cov t).pushes (p₁ t)
  obtain ⟨G₀, s₀, l₀⟩ := start g hg
  obtain ⟨G, s, lim, -⟩ := climb s₀ l₀ M le_rfl M.le_K
  refine ⟨G, s, lim.rank_le, fun t => invariant u le_rfl h (s t).1 (s t).2, fun t z => ?_, fun B le => ?_, (base.2 g hg).2⟩
  · have inv : Function.Involutive M.cGal := fun x => congrArg Prod.snd (h.lines.invol M.is.isFld (z.1, x))
    refine (s t).1.skew (inv.toPerm _) ?_ z
    rw [(s t).2]
    intro J
    have := (Ctx.Passes.fe ⟨u.nice.twist.mono M.le_K, u.reg le_rfl, fun z => u.through h (M.place_mem_primesUnderProbes z)⟩ M.is.isFld h.lines
      fun x hx => u.nice.anti x (M.le_K hx)).2 t J
    simpa [poly, Ctx.P] using congrArg C.inc this
  · obtain ⟨G₁, s₁, l₁, -⟩ := climb s₀ l₀ B le B.le_K
    obtain ⟨G₂, s₂, -, H⟩ := climb s₁ l₁ M le_rfl le
    exact ⟨G₁, s₁, fun t => (s t).1.unique ((s₂ t).2.trans (s t).2.symm) (s₂ t).1.toSums ▸ H t⟩

end ArtinSoluble.G.Can.BundledLayer
