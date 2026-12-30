import Gln.GaussianModel.FormsAsCovers.Cover.Hartogs.MatrixCompletion
import Gln.GaussianModel.FormsAsCovers.Cover.Hartogs.Sections

noncomputable section

namespace FormsAsCovers.Cover.Hartogs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology MeasureTheory FormsAsCovers.Powers.Bands
open Grand (link link_mem)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {X X' : L.Place → ℝ} {δ ε e η : ℝ} {D D' : (Wide L).Div}
  {a f x x' : L.Sub (Unit ⊕ Unit)} {K K' S S' Q : L.Sub Unit} {Φ : L.Sub ((Unit ⊕ Unit) ⊕ Unit)} {T T' U V : Set Site} {n : ℕ}

variable (c X δ ε D x) in
structure IsTiny : Prop where
  alg : c.Alg x
  bdl : Bdl x
  isMatrix : IsMatrix x
  nonneg : 0 ≤ D
  small : ddeg D ≤ δ
  poles_le : poles (L := Wide L) D x ≤ 4 * ε
  le_ht : ddeg D ≤ ht x + 8 * ε
  allows {n : ℕ} {a : L.Sub (Unit ⊕ Unit)} {e : ℝ} : Vanishes (n • (X ⊓ 0)) a e → poles (L := Wide L) (n • D) a ≤ e + n * ε

theorem exists_tiny (rich : (consts c).Rich) (m : c.Alg a) (iso : NearIso a ε) (h : HasDiv X a ε) (small : (∫ v, |X v|) + ε ≤ δ) (one : δ ≤ 1) :
    ∃ x D, dist a x ≤ 3 * ε ∧ IsTiny c X δ ε D x := by
  obtain ⟨D, z, i, l, t⟩ := exists_wide h
  obtain ⟨g, k⟩ := (Formula.left a m h.1).exists_matrix rich (.of_forall fun _ => ⟨iso.1, iso.2.2⟩)
  obtain ⟨y, ⟨m, low, d⟩, -⟩ := k.exists
  have neg : ∀ᵐ v, orders D⁻ v = max (-orders D v) 0 := ((orders_posPart (-D)).and (orders_neg D)).mono fun _ e => e.2 ▸ e.1
  have deg : ddeg D⁻ ≤ δ := (integral_mono_ae (integrable_orders _) (h.2.1.abs.add i) (neg.mono fun v e => by rw [e, Pi.add_apply]; grind)).trans
    (by rw [integral_add' h.2.1.abs i]; linarith)
  obtain ⟨p, q⟩ := poles_of_near (L := Wide L) z h.1 (g.mem y).1.2 m iso t low d (deg.trans one)
  refine ⟨_, D⁻, d, (g.mem y).1.1, (g.mem y).1.2, m, negPart_nonneg _, deg, p, q, fun {n a e} v => ?_⟩
  refine (poles_eq (L := Wide L)).trans_le (le_trans (v.2 (-(n • D⁻)) (i.const_mul n) (fun _ => by positivity) ?_) (by rw [integral_const_mul]; gcongr))
  filter_upwards [neg, orders_neg (n • D⁻), orders_smul D⁻ n] with v a b c
  rw [b, ← Nat.cast_smul_eq_nsmul ℝ n D⁻, c, a, Pi.smul_apply, nsmul_eq_mul, ← mul_neg, ← mul_add, Pi.inf_apply, Pi.zero_apply]
  gcongr; clear * -; grind

theorem IsRow.h1_bot_le (h : IsRow T n c K S x) (t : IsTiny c X δ ε D x) : h1 ⊥ K δ ≤ n * (4 * ε) := by
  grw [h.h1_le, h1_anti (isSubbundlePair_bot t.bdl) t.small]
  gcongr
  exact GaussianFoundations.h1_le (isSubbundlePair_bot t.bdl) fun w b _ l => (@ht_graph_le (Wide L) instWorldWide x w D t.bdl b t.isMatrix l t.nonneg).trans t.poles_le

theorem IsRow.tight (h : IsRow T n c K S x) (t : IsTiny c X δ ε D x) (c' : IsCompl K' S') (k : Neutral K' ∧ Neutral S') (o : On T' K' ∧ On T' S') (d : Disjoint T T')
    (q : Neutral Q) (cQ : IsCompl Q (S ⊓ S')) (oQ : On (T ∪ T') Q) (b : Bdl f) (m : IsMatrix f) (of : On U f) (dU : Disjoint U (T ∪ T'))
    (pf : poles (L := Wide L) (n • D) f ≤ e) (e0 : 0 ≤ e) (ε0 : 0 ≤ ε) (p : IsPacking Φ) (N : Neutral Φ) (oΦ : On V Φ) (dV : Disjoint (U ∪ (T ∪ T')) V) :
    letI E := pack Φ (glue f (K ⊔ K') (S ⊓ S') Q); letI P := pack Φ vertical
    Beside T K P ∧ On (U ∪ (T ∪ T') ∪ V) E ∧ rk (E ⊔ P) = 1 ∧ ∃ C, (Neutral C ∧ On Tᶜ C ∧ C ≤ P) ∧ On (U ∪ (T ∪ T') ∪ V) C ∧ C ⊔ K ⊓ P ≤ E ∧
      (rk P - rk C) * h1 K ⊤ (-(n * ddeg D)) ≤ lack (n * ddeg D) E + (e + 16 * n * ε) := by
  have pos := nsmul_nonneg t.nonneg n; have s := c.C.neutral h.const; have deg : ddeg (n • D) = n * ddeg D := by simp
  have poly : Poly Neutral x n (proj K S) := by
    have := h.poly; generalize proj K S = a at this; clear * - this
    induction this with
    | const a b => exact .const (c.C.neutral a) b
    | copy g => exact .copy g
    | mul _ _ a b => exact a.mul b
    | add _ _ a b => exact a.add b
  have row := (@Poly.poles_le (Wide L) instWorldWide _ x D n poly t.bdl t.isMatrix t.nonneg).trans (mul_le_mul_of_nonneg_left t.poles_le n.cast_nonneg)
  obtain ⟨compl, eq⟩ := proj_sup h.compl c' h.on o d
  have N' := link_mem k.1 (Class.top _) k.2
  have both := poles_relComp (L := Wide L) (D' := n • D) N'.1 (poly.bundle_of_polynomial t.bdl) (isMatrix_proj c') (isMatrix_proj h.compl) le_rfl
  replace both : poles (L := Wide L) (n • D) (proj (K ⊔ K') (S ⊓ S') : L.Sub _) ≤ n * (4 * ε) + 0 := by
    rw [add_zero (n • D)] at both
    exact eq ▸ both.trans (add_le_add row ((poles_eq.trans (by rw [neg_zero])).trans ((Grand.Theta.twistHt_zero (L := Wide L) _).trans N'.2)).le)
  have oK : On (T ∪ T') (K ⊔ K') := Class.sup _ (On.mono h.on.1 (by simp)) (On.mono o.1 (by simp))
  have oS : On (T ∪ T') (S ⊓ S') := Class.inf _ (On.mono h.on.2 (by simp)) (On.mono o.2 (by simp))
  have high : ht (glue f (K ⊔ K') (S ⊓ S') Q) ≤ n * (4 * ε) + 0 + rk (S ⊓ S') * (e + n * ddeg D) :=
    have u := Bdl.sup h.bdl k.1.1; have v := Class.inf _ s k.2; have i := On.indep of oS dU
    (@ht_glue (Wide L) instWorldWide f (K ⊔ K') (S ⊓ S') Q (n • D) b m u v q i pos).trans
      (add_le_add both (mul_le_mul_of_nonneg_left (add_le_add pf deg.le) (rk_nonneg _)))
  have oE : On (U ∪ (T ∪ T')) (glue f (K ⊔ K') (S ⊓ S') Q) :=
    Class.sup _ (Class.inf _ (On.mono of (by simp)) (On.mono (Class.pow _ oS) (by simp))) (On.mono (Class.prod _ oQ oK) (by simp))
  have bE : Bdl (glue f (K ⊔ K') (S ⊓ S') Q) := Bdl.sup (Bdl.inf b (Class.pow _ (Bdl.inf s.1 k.2.1))) (Bdl.prod q.1 (Bdl.sup h.bdl k.1.1))
  have i := On.indep oE oΦ dV
  have oP : On V (pack Φ vertical) := Class.pack _ oΦ (by in_class)
  have side : Beside T K (pack Φ vertical) := ⟨h.bdl, h.on.1, Class.pack _ N (by in_class), On.mono oP (dV.mono_left (by grind)).subset_compl_left⟩
  refine ⟨side, Class.pack _ (On.mono oΦ (by simp)) (On.mono oE Set.subset_union_left), ?_, K' ⊓ pack Φ vertical,
    ⟨Class.inf _ k.1 side.neutral, Class.inf _ (On.mono o.1 d.subset_compl_left) side.off, inf_le_right⟩,
    Class.inf _ (On.mono o.1 (by grind)) (On.mono oP (by simp)), ?_, ?_⟩
  · have dom : (glue f (K ⊔ K') (S ⊓ S') Q).map .fst = ⊤ := by
      rw [glue, Lin.Sub.map_sup, map_inf_pow (On.indep of oS dU), m.1]; simpa using cQ.symm.sup_eq_top
    have : glue f (K ⊔ K') (S ⊓ S') Q ⊔ vertical = ⊤ := eq_top_iff.2 <| rel_le_iff.2 fun u v _ => by
      obtain ⟨w, r⟩ := mem_map_fst.1 (dom.ge (show u ∈ _ by simp))
      rw [← add_zero u, ← add_sub_cancel w v]; exact (rel_le_iff.1 le_sup_left _ _ r).add (rel_le_iff.1 le_sup_right _ _ (by simp))
    rw [← p.packs.pack_sup i.base (by indep), this, p.packs.pack_top]; simp
  · refine le_trans (b := pack Φ (vertical ⊓ (K ⊔ K').pow _)) ?_ (pack_mono (le_sup_of_le_right (rel_le_iff.2 (by simp +contextual))))
    rw [p.packs.pack_inf_pow (On.indep oΦ oK (dV.mono_left (by simp)).symm), Lin.Sub.pow_unit]; order
  have top : h0 K ⊤ (-(n * ddeg D)) ≤ n * (4 * ε) := h0_le (isSubbundlePair_top h.bdl) fun Y y l _ =>
    le_trans (by rw [neg_mul, ← sub_eq_add_neg, ← deg]; rfl) ((@ht_ker_le (Wide L) instWorldWide K S Y (n • D) h.bdl s.1 y h.compl l pos).trans row)
  have one := h0_sub_h1 K ⊤ (-(n * ddeg D))
  have r : rk (glue f (K ⊔ K') (S ⊓ S') Q) ≤ 2 - rk (S ⊓ S') := by
    have u := (isCompl_iff_rk.1 compl).2; have v := (isCompl_iff_rk.1 cQ).2
    grw [glue, rk_sup_le, rk_inf_pow (On.indep of oS dU), m.rk_eq, rk_prod]
    simp only [Nat.card_unique, Nat.cast_one] at u v ⊢; linarith
  grw [show rk (pack Φ vertical) - rk (K' ⊓ pack Φ vertical) ≤ 1 from (sub_le_self _ (rk_nonneg _)).trans (rk_le_one _), lack, p.rk_pack i, p.ht_pack N bE i]
  swap; exact h1_nonneg (isSubbundlePair_top h.bdl) _
  simp only [Nat.card_sum, rk_top, ht_top, Nat.card_unique, Nat.cast_add, Nat.cast_one, h.one_sub_rk_eq_rk, h.ht_eq] at one ⊢
  linarith [mul_le_mul_of_nonneg_left r (mul_nonneg n.cast_nonneg (divisor_degree_nonneg t.nonneg)), mul_le_mul_of_nonneg_left t.le_ht (mul_nonneg n.cast_nonneg (rk_nonneg S)),
    mul_le_of_le_one_left (mul_nonneg n.cast_nonneg ε0) (rk_le_one S), mul_le_of_le_one_left e0 (rk_le_one (S ⊓ S')), mul_nonneg n.cast_nonneg ε0]

theorem IsRow.value (h : IsRow T n c K S x) : ∀ᶠ y : c.Point in c.generic, IsCompl (y K) S := by
  filter_upwards [c.eventually_dom h.alg, c.eventually_dom (c.alg_of_const h.const)] with y d d'
  rw [← y.map_const h.const]
  exact .of_eq (by simp [← PHom.map_inf _ d d', h.compl.inf_eq_bot]) (by simp [← PHom.map_sup _ d d', h.compl.sup_eq_top])

theorem eventually_relations (n : ℕ) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (η0 : 0 < η) : ∀ᶠ ε in 𝓝[>] 0, ∀ ⦃X X' D D' x x' T T' K K' S S' Q Φ U V⦄ ⦃f : Formula c _⦄ ⦃E : Formula c _⦄,
    IsTiny c X δ ε D x → IsTiny c X' δ ε D' x' → IsRow T n c K S x → IsRow T' n c K' S' x' → Disjoint T T' → c.C Q → IsCompl Q (S ⊓ S') → On (T ∪ T') Q →
    U.Countable → Disjoint U (T ∪ T') → IsPacking Φ → c.C Φ → On V Φ → V.Countable → Disjoint (U ∪ (T ∪ T')) V →
    (∀ᶠ y : c.Point in c.generic, IsMatrix (f.first y) ∧ On U (f.first y) ∧ poles (L := Wide L) (n • D) (f.first y) ≤ (4 * n + 1) * ε ∧
      E.first y = pack Φ (glue (f.first y) (K ⊔ y K') (S ⊓ S') Q)) →
    (∀ᶠ y : c.Point in c.generic, IsMatrix (f.second y) ∧ On U (f.second y) ∧ poles (L := Wide L) (n • D') (f.second y) ≤ (4 * n + 1) * ε ∧
      E.second y = pack Φ (glue (f.second y) (y K ⊔ K') (S ⊓ S') Q)) →
    ∃ (T₁ T₂ : Set Site) (k₁ k₂ I : L.Sub Unit), IsCell c δ T₁ k₁ ∧ IsCell c δ T₂ k₂ ∧ Disjoint (U ∪ (T ∪ T') ∪ V) T₁ ∧ Disjoint (U ∪ (T ∪ T') ∪ V ∪ T₁) T₂ ∧ c.C I ∧
      ∀ᶠ y : c.Point in c.generic, exc I (k₂ ⊔ y k₁ ⊔ E.second y) ≤ η * ((1 - rk k₂) * (1 - rk k₁)) ∧
        exc ⊤ (I ⊔ (k₂ ⊔ y k₁ ⊔ pack Φ vertical)) ≤ η * ((1 - rk k₂) * (1 - rk k₁)) := by
  obtain ⟨θ, θ0, little⟩ := exists_pos_mul_lt (mul_pos δ0 η0) (2 * (1 + n))
  let e (ε : ℝ) := (4 * n + 1) * ε + 16 * n * ε
  have lim := Continuous.tendsto' (f := fun ε => (1 + n) * ((e ε + n * (4 * ε)) / δ + θ) + (e ε + n * e ε) / θ + n * (4 * ε)) (by fun_prop) 0 ((1 + n) * θ) (by simp [e])
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lim.eventually_le_const (u := δ * η) (little.trans_le' (by nlinarith)))] with ε (ε0 : 0 < ε) (small : _ ≤ _)
  intro X X' D D' x x' T T' K K' S S' Q Φ U V f E t t' h h' d q cQ oQ cU dU p k oΦ cV dV first second
  have e0 : 0 ≤ e ε := by positivity
  have kP : c.C (pack Φ vertical) := Class.pack _ k (by in_class)
  have oP : On (U ∪ (T ∪ T') ∪ V) (pack Φ vertical) := Class.pack _ (On.mono oΦ (by simp)) (by in_class)
  replace first := (first.and h'.value).mono fun y ⟨⟨m, o, l, e⟩, v⟩ => And.intro e <|
    h.tight t v ⟨y.neutral _, c.C.neutral h'.const⟩ ⟨y.on h'.on.1, h'.on.2⟩ d (c.C.neutral q) cQ oQ (f.mem y).1.2 m o dU l (by positivity) ε0.le p (c.C.neutral k) oΦ dV
  replace second := (second.and h.value).mono fun y ⟨⟨m, o, l, e⟩, v⟩ => And.intro e <|
    h'.tight t' v ⟨y.neutral _, c.C.neutral h.const⟩ ⟨y.on h.on.1, h.on.2⟩ d.symm (c.C.neutral q) (inf_comm S S' ▸ cQ) (Set.union_comm T T' ▸ oQ) (f.mem y).2.2 m o
      (Set.union_comm T T' ▸ dU) l (by positivity) ε0.le p (c.C.neutral k) oΦ (Set.union_comm T T' ▸ dV)
  simp only [Set.union_comm T' T, inf_comm S' S, sup_comm K'] at second
  have B := divisor_degree_nonneg t.nonneg; have B' := divisor_degree_nonneg t'.nonneg
  obtain ⟨T₁, T₂, k₁, k₂, I, c₁, c₂, d₁, d₂, i, big, near⟩ := exists_sections (B := n * ddeg D') (ρ := (e ε + n * (4 * ε)) / δ) second.exists.choose_spec.2.1
    (by positivity) kP ((cU.union (h.1.union h'.1)).union cV) (by grind) oP δ0 θ0 e0 E
    (first.mono fun y ⟨eq, side, o, r, C, a, _, b⟩ => eq ▸ ⟨o, by
      have := Tight.sections side (by positivity) δ0.le ⟨eq ▸ (E.mem y).1.2, C, a, b⟩
      rw [r] at this; rw [mul_sub δ _ (_ / δ), mul_div_cancel₀ _ δ0.ne']; linarith [h.h1_bot_le t]⟩)
    (second.mono fun y ⟨eq, _, o, r, b⟩ => eq ▸ ⟨o, by rwa [r, sub_self], b⟩)
  grw [h'.h1_bot_le t', t'.small.trans δ1, mul_one, show δ + n ≤ 1 + n by linarith, small, ← mul_sub, mul_le_mul_iff_right₀ δ0] at big
  have q := mul_pos (sub_pos.2 c₂.lt) (sub_pos.2 c₁.lt)
  refine ⟨T₁, T₂, k₁, k₂, I, c₁, c₂, d₁, d₂, i, ?_⟩
  filter_upwards [near, c.eventually_dom c₁.alg] with y ⟨a, b⟩ dom
  rw [sup_assoc k₂, sup_assoc k₂]
  refine ⟨a.trans (by gcongr; nlinarith), ?_⟩
  rw [exc.eq_1 I (_ ⊔ _), (On.indep c₂.on (Class.sup _ (On.mono (y.on c₁.on) (by simp)) (On.mono oP Set.subset_union_left)) d₂.symm).rk_sup,
    (On.indep (y.on c₁.on) oP d₁.symm).rk_sup, y.emb.rk_eq dom] at b
  simp only [exc, top_sup_eq, rk_top, Nat.card_unique, Nat.cast_one]
  linarith [mul_le_mul_of_nonneg_left big q.le]

end FormsAsCovers.Cover.Hartogs
