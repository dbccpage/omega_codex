import Gln.GaussianModel.FormsAsCovers.Cover.Hartogs.VerticalPoles
import Gln.GaussianModel.Foundations.CodesAndCurves.Rigidity.AnyConstant

noncomputable section

namespace FormsAsCovers.Cover.Hartogs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory Grand Grand.Place FormsAsCovers.Powers FormsAsCovers.Powers.Bands

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {ι : Type} [Finite ι] {δ ε σ : ℝ} {T : Set Site} {n : ℕ}

local notation "𝔽" => CoverField.of N

instance : Laurent.Products (𝔽).Sq := Volume.Exact.products (𝔽).sqConsts

variable (N) in
abbrev SquarePlaces := ModeratePlaces (listed (𝔽).sqSizes) (hyperfilter ℕ)

theorem rk_back {X : L'.Sub ι} (x : R.curve.Alg X) : ∀ᶠ p in R.ext.copies, rk (back N p X) = rk X :=
  (incl_back R x).mono fun p d => by rw [← (𝔽).incl.rk_eq, d.2, p.emb.rk_eq d.1]

theorem back_mem {X : L'.Sub ι} (x : R.curve.C X) : ∀ᶠ p in R.ext.copies, (𝔽).sqConsts ((𝔽).leg₁ (back N p X)) ∧ (𝔽).leg₂ (back N p X) = (𝔽).leg₁ (back N p X) :=
  (back_const R x).mono fun _ ⟨Y, e⟩ => e ▸ ⟨⟨Y, trivial, rfl⟩, by simp⟩

section
variable (f g : Formula R.curve ι)

theorem _root_.FormsAsCovers.Cover.Formula.back_eval : R.curve.Alg (f.eval id id) ∧ ∀ᶠ p in R.ext.copies, back N p (f.eval id id) = f.eval (back N p ·) (back N p ·) := by
  induction f with
  | left _ a => exact ⟨a, by simp⟩
  | right _ a => exact ⟨a, by simp⟩
  | inf _ _ h k => exact ⟨Class.inf _ h.1 k.1, by filter_upwards [h.2, k.2, back_inf R h.1 k.1] with p a b c using by simp [*]⟩
  | map m _ h => exact ⟨Class.map _ h.1, by filter_upwards [h.2, back_map R h.1 m] with p a b using by simp [*]⟩
  | comap m _ h => exact ⟨Class.comap _ h.1, by filter_upwards [h.2, back_comap R h.1 m] with p a b using by simp [*]⟩
  | perm g _ h => exact ⟨R.curve.alg_perm.2 h.1, by filter_upwards [h.2, back_perm R h.1] with p a b using by simp [*]⟩
  | sup _ _ h k =>
    refine ⟨Class.sup _ h.1 k.1, ?_⟩
    filter_upwards [h.2, k.2, incl_back R h.1, incl_back R k.1, incl_back R (Class.sup _ h.1 k.1)] with p a b x y z
    rw [Formula.eval, Formula.eval, ← a, ← b, ← (𝔽).incl.eq_iff, Hom.map_sup, x.2, y.2, z.2]; exact p.emb.map_sup x.1 y.1
  | relComp _ _ h k =>
    refine ⟨Class.relComp _ h.1 k.1, ?_⟩
    filter_upwards [h.2, k.2, incl_back R h.1, incl_back R k.1, incl_back R (Class.relComp _ h.1 k.1)] with p a b x y z
    rw [Formula.eval, Formula.eval, ← a, ← b, ← (𝔽).incl.eq_iff, Hom.map_relComp, x.2, y.2, z.2]; exact p.emb.map_relComp x.1 y.1

theorem _root_.FormsAsCovers.Cover.Formula.rk_copy {P : ℝ → Prop} (h : ∀ᶠ y in R.curve.generic, P (rk (f.first y))) : ∀ᶠ p in R.ext.copies, P (rk (f.copy p)) :=
  let ⟨_, a, b⟩ := f.tied.choose_spec.1.exists_rk; let ⟨_, a, h⟩ := (a.and h).exists; b.mono fun _ e => a.trans e.symm ▸ h

theorem _root_.FormsAsCovers.Cover.Formula.excess_copy₂ : ∃ r, (∀ᶠ y in R.curve.generic, exc (f.first y) (g.first y) = r ∧ exc (f.second y) (g.second y) = r) ∧
    ∀ᶠ p in R.ext.copies, exc (f.copy p) (g.copy p) = r := (f.exists_excess_slices_eq g).imp fun r e => ⟨e, by
  obtain ⟨s, a, b⟩ := g.tied.choose_spec.1.exists_rk
  filter_upwards [b, (f.sup g).rk_copy (P := (· - s = r)) ((e.and a).mono fun _ h => h.2 ▸ h.1.1)] with p b c using by rwa [exc, b]⟩

theorem _root_.FormsAsCovers.Cover.Formula.eventually_excess_copy_le (h : ∀ᶠ y in R.curve.generic, exc (f.second y) (g.second y) ≤ ε) : ∀ᶠ p in R.ext.copies, exc (f.copy p) (g.copy p) ≤ ε :=
  let ⟨_, a, b⟩ := f.excess_copy₂ g; let ⟨_, a, h⟩ := (a.and h).exists; b.mono fun _ e => a.2.trans e.symm ▸ h

theorem _root_.FormsAsCovers.Cover.Formula.dist_copy (h : ∀ᶠ y in R.curve.generic, dist (f.first y) (g.first y) ≤ ε) : ∀ᶠ p in R.ext.copies, dist (f.copy p) (g.copy p) ≤ ε :=
  let ⟨_, a, b⟩ := f.tied.choose_spec.1.exists_dist g.tied.choose_spec.1; let ⟨_, a, h⟩ := (a.and h).exists; b.mono fun _ e => a.trans e.symm ▸ h

theorem _root_.FormsAsCovers.Cover.Formula.isCompl_copy (h : ∀ᶠ y in R.curve.generic, IsCompl (f.first y) (g.first y)) : ∀ᶠ p in R.ext.copies, IsCompl (f.copy p) (g.copy p) := by
  simp only [isCompl_iff_rk, ← rk_sup_add_inf (f.first _), ← rk_sup_add_inf (f.copy _)] at h ⊢
  filter_upwards [(f.inf g).rk_copy (P := (· = 0)) (h.mono fun _ => And.left), (f.sup g).rk_copy (P := (· + 0 = (Nat.card ι : ℝ))) (h.mono fun _ h => h.1 ▸ h.2)]
    with p (a : rk (_ ⊓ _) = _) b using ⟨a, by rwa [a]⟩

theorem _root_.FormsAsCovers.Cover.Formula.isMatrix_copy (f : Formula R.curve (Unit ⊕ Unit)) (h : ∀ᶠ y in R.curve.generic, IsMatrix (f.first y)) : ∀ᶠ p in R.ext.copies, IsMatrix (f.copy p) := by
  simp only [isMatrix_iff_rk] at h ⊢
  exact (f.rk_copy (P := (· = 1)) (h.mono fun _ => And.left)).and ((f.comap .inr).rk_copy (P := (· = 0)) (h.mono fun _ => And.right))

end

theorem Poly.back {x a} (h : Poly R.curve.C.toClass x n a) (m : R.curve.Alg x) (b : Bdl x) :
    ∀ᶠ p in R.ext.copies, Poly (𝔽).const.range.toClass (back N p x) n (back N p a) := by
  let F {n a} (h : Poly R.curve.C.toClass x n a) : Formula R.curve _ :=
    .left a (h.mem (fun _ _ _ => R.curve.alg_of_const) (by simp [m])) (h.mem (fun _ _ _ => R.curve.finiteHeight_of_const) (by simp [b]))
  induction h with
  | const k m =>
    filter_upwards [back_const R k, (Formula.const _ k).isMatrix_copy (.of_forall fun _ => m)] with p k (m : IsMatrix ((𝔽).leg₁ _))
    exact .const (k.imp fun _ => .intro trivial) (by rwa [isMatrix_iff_rk, ← Hom.map_comap, Emb.rk_eq, Emb.rk_eq, ← isMatrix_iff_rk] at m)
  | copy g => exact (back_perm R m).mono fun p e => e g ▸ .copy g
  | mul u v h k => filter_upwards [h, k, ((F u).relComp (F v)).back_eval.2] with p h k e using (congrArg _ e).mpr (h.mul k)
  | add u v h k =>
    filter_upwards [h, k, ((((F u).comap (.pull (Sum.map id .inl))).inf ((F v).comap (.pull (Sum.map id .inr)))).map
      (.pair .fst (.pull (.inr ∘ .inl) + .pull (.inr ∘ .inr)) : Mat (Unit ⊕ Unit ⊕ Unit) _)).back_eval.2] with p h k e using (congrArg _ e).mpr (h.add k)

theorem IsRow.back {K S x} (h : IsRow T n R.curve K S x) (m : R.curve.Alg x) (b : Bdl x) : ∀ᶠ p in R.ext.copies, ∀ τ : SitedFieldEmbedding (𝔽).lin (𝔽).Sq,
    (∀ {ι : Type} [Finite ι] (Y : (Far.Const L).Sub ι), τ ((𝔽).const Y) = (𝔽).sqConst Y) → letI K := τ (back N p K); letI S := τ (back N p S)
      IsCompl K S ∧ (On T K ∧ On T S) ∧ (𝔽).sqConsts S ∧ rk S = (1 / 2) ^ n ∧ Poly (𝔽).sqConsts.toClass (τ (back N p x)) n (proj K S) := by
  have s := R.curve.alg_of_const h.const
  let k := Formula.left K h.alg h.bdl
  filter_upwards [k.isCompl_copy (.const S h.const) (.of_forall fun _ => h.compl), on_back R h.alg h.on.1, on_back R s h.on.2, back_const R h.const, rk_back s,
    h.poly.back m b, (((Formula.const S h.const).comap .snd).inf (k.comap (.fst - .snd))).back_eval.2]
    with p (c : IsCompl ((𝔽).leg₁ _) ((𝔽).leg₁ _)) o o' ⟨Y, e⟩ r poly eq τ fix
  refine ⟨by simpa only [isCompl_iff_rk, ← Hom.map_inf, Emb.rk_eq] using c, ⟨τ.on o, τ.on o'⟩, ⟨Y, trivial, by rw [← e, fix]⟩, by rw [Emb.rk_eq, r, h.rk_eq], ?_⟩
  have same {Ω : Lin} (K S : Ω.Sub Unit) : proj K S = S.comap .snd ⊓ K.comap (.fst - .snd) := congrArg (· ⊓ _) (rel_ext (by simp))
  simp only [Formula.eval, k, id] at eq
  rw [same, eq] at poly
  simpa [same] using poly.emb (k' := (𝔽).sqConsts.toClass) τ fun ⟨Y, _, e⟩ => ⟨Y, trivial, by rw [← e, fix]⟩

theorem IsCell.size {k} (h : IsCell R.curve δ T k) : ∀ᶠ p in R.ext.copies, ∀ P, Neutral ((𝔽).sight P) → On Tᶜ P →
    HasSize ((𝔽).sight ((𝔽).leg₁ (back N p k) ⊔ P)) (2 * δ * (1 - rk ((𝔽).leg₁ (back N p k) ⊔ P))) 0 := by
  filter_upwards [(Tied.left (R := R) h.alg h.bdl).size, on_back R h.alg h.on, rk_back h.alg] with p s o r P n o'
  rw [hasSize_zero] at s
  rw [Hom.map_sup, Indep.rk_sup ⟨T, (𝔽).leg₁.on o, o'⟩, Emb.rk_eq, r]
  refine .of_height_le₂ (Bdl.sup s.1 n.1) ?_
  rw [Indep.ht_sup ⟨T, (𝔽).sight.on ((𝔽).leg₁.on o), (𝔽).sight.on o'⟩ s.1 n.1, n.2, Emb.rk_eq]
  linarith [mul_le_mul_of_nonneg_left (s.2.trans h.ht_le) (sub_nonneg.2 (rk_le_one P))]

theorem IsCell.sizes {k k' T'} (h : IsCell R.curve δ T k) (h' : IsCell R.curve δ T' k') (d : Disjoint T T') : ∀ᶠ p in R.ext.copies, ∀ P, (𝔽).sqConsts P → On Tᶜ P →
    On T'ᶜ P → letI Y := (𝔽).leg₂ (back N p k') ⊔ (𝔽).leg₁ (back N p k) ⊔ P; ∀ h ∈ (𝔽).sqSizes, HasSize (h.emb Y) (2 * δ * (1 - rk Y)) 0 := by
  filter_upwards [h.size, h'.size, on_back R h.alg h.on, on_back R h'.alg h'.on] with p s s' o o'
  rintro _ ⟨P, -, rfl⟩ u u'
  have n (X) : Neutral ((𝔽).sight ((𝔽).leg₂ X ⊔ (𝔽).sqConst P)) := by rw [← CoverField.leg₂_const, ← Hom.map_sup, CoverField.sight_leg₂]; exact (𝔽).neutral_frozen _
  refine (𝔽).forall_sqSizes.2 ⟨?_, ?_⟩
  · rw [sup_assoc, sup_left_comm]; exact s _ (n _) (Class.sup _ (On.mono ((𝔽).leg₂.on o') d.subset_compl_left) u)
  change HasSize ((𝔽).sight ((𝔽).swap _)) _ _
  rw [← (𝔽).swap.rk_eq, show (𝔽).swap ((𝔽).leg₂ (back N p k') ⊔ (𝔽).leg₁ (back N p k) ⊔ (𝔽).sqConst P) = (𝔽).leg₁ (back N p k') ⊔ ((𝔽).leg₂ (back N p k) ⊔ (𝔽).sqConst P) by
    simp [sup_assoc]]
  exact s' _ (n _) (Class.sup _ (On.mono ((𝔽).leg₂.on o) d.subset_compl_right) u')

section
variable {c : GaussianFoundations.Curve L' Z} {Φ : L'.Sub ((Unit ⊕ Unit) ⊕ Unit)} {K K' S S' Q : L'.Sub Unit} {x x' : L'.Sub (Unit ⊕ Unit)} {T' : Set Site}

def packed (k : c.C Φ) (f : Formula c (Unit ⊕ Unit)) : Formula c Unit := ((Formula.const Φ k).inf (f.comap .fst)).map .snd

def relations (f : Formula c (Unit ⊕ Unit)) (h : IsRow T n c K S x) (h' : IsRow T' n c K' S' x') (q : c.C Q) (k : c.C Φ) : Formula c Unit :=
  letI slot := (Formula.const S h.const).inf (.const S' h'.const)
  letI prod (u v : Formula c Unit) := (u.comap (.fst : Mat (Unit ⊕ Unit) _)).inf (v.comap .snd)
  packed k ((f.inf (prod slot slot)).sup (prod (.const Q q) (.sup (.left K h.alg h.bdl) (.right K' h'.alg h'.bdl))))

theorem eval_relations {Ω : Lin} [Tensor Ω] (a b : ∀ {ι : Type} [Finite ι], L'.Sub ι → Ω.Sub ι) (f) (h : IsRow T n c K S x) (h' : IsRow T' n c K' S' x') (q : c.C Q)
    (k : c.C Φ) : (relations f h h' q k).eval a b = pack (a Φ) (glue (f.eval a b) (a K ⊔ b K') (a S ⊓ a S') (a Q)) := by
  rw [glue, show (a S ⊓ a S').pow (Unit ⊕ Unit) = (a S ⊓ a S').prod (a S ⊓ a S') from rel_ext fun _ _ => rel_pow.trans rel_prod.symm]; rfl

theorem low_of_relations {f : Formula R.curve _} {X X' D D' U V T₁ T₂ k₁ k₂ I} {η : ℝ} (t : IsTiny R.curve X δ ε D x) (t' : IsTiny R.curve X' δ ε D' x')
    (h : IsRow T n R.curve K S x) (h' : IsRow T' n R.curve K' S' x') (dT : Disjoint T T') (kQ : R.curve.C Q) (cQ : IsCompl Q (S ⊓ S')) (oQ : On (T ∪ T') Q)
    (cU : Set.Countable U) (dU : Disjoint U (T ∪ T')) (pΦ : IsPacking Φ) (kΦ : R.curve.C Φ) (oΦ : On V Φ) (cV : V.Countable) (dV : Disjoint (U ∪ (T ∪ T')) V)
    (c₁ : IsCell R.curve δ T₁ k₁) (c₂ : IsCell R.curve δ T₂ k₂) (d₁ : Disjoint (U ∪ (T ∪ T') ∪ V) T₁) (d₂ : Disjoint (U ∪ (T ∪ T') ∪ V ∪ T₁) T₂) (kI : R.curve.C I)
    (rel : ∀ᶠ y : R.curve.Point in R.curve.generic, exc I (k₂ ⊔ y k₁ ⊔ (relations f h h' kQ kΦ).second y) ≤ η * ((1 - rk k₂) * (1 - rk k₁)) ∧
      exc ⊤ (I ⊔ (k₂ ⊔ y k₁ ⊔ pack Φ vertical)) ≤ η * ((1 - rk k₂) * (1 - rk k₁))) :
    ∀ᶠ p in R.ext.copies, IsMatrix (f.copy p) → On U (f.copy p) → ∀ (𝓢 : SquarePlaces N) {d d' θ}, Margin 𝓢 δ σ → d ≤ 0 → d' ≤ 0 → Low 𝓢 ((𝔽).leg₁ (back N p x)) d θ →
      Low 𝓢 ((𝔽).leg₂ (back N p x')) d' θ → 0 < θ → (2 * n + 2) * θ ≤ min σ η → 12 * η ≤ σ * ((1 / 2) ^ n * (1 / 2) ^ n) → Low 𝓢 (f.copy p) (n • d + n • d') (2 * σ + σ) := by
  let cell := (Formula.right k₂ c₂.alg c₂.bdl).sup (.left k₁ c₁.alg c₁.bdl)
  have alg := @R.curve.alg_of_const
  filter_upwards [h.back t.alg t.bdl, h'.back t'.alg t'.bdl, back_mem h'.const, back_mem kQ, back_mem kΦ, back_mem kI, on_back R (alg kQ) oQ, on_back R (alg kΦ) oΦ,
    incl_back R (alg kΦ), c₁.sizes c₂ (d₂.mono_left (by simp)), on_back R c₁.alg c₁.on, on_back R c₂.alg c₂.on, rk_back c₁.alg, rk_back c₂.alg,
    (Formula.const Q kQ).isCompl_copy (.inf (.const S h.const) (.const S' h'.const)) (.of_forall fun _ => cQ),
    (Formula.const I kI).eventually_excess_copy_le (cell.sup (relations f h h' kQ kΦ)) (rel.mono fun y h => (congrArg (exc · _) (y.map_const kI)).trans_le h.1),
    (Formula.const ⊤ (Class.top _)).eventually_excess_copy_le (.sup (.const I kI) (cell.sup (packed kΦ (.const (ker .fst) (by in_class)))))
      (rel.mono fun y h => le_trans (le_of_eq (by simp [cell, packed, Formula.second, y.map_const kI, y.map_const kΦ, pack, vertical, Lin.Sub.prod, Lin.Sub.ker])) h.2),
    back_top R (ι := Unit), back_ker R (.fst : Mat (Unit ⊕ Unit) Unit)]
    with p r r' kS' mQ mΦ mI oQ oΦ eΦ size o₁ o₂ r₁ r₂ cQ follows onto top ker m of 𝓢 d d' θ margin neg neg' low low' θ0 small little
  obtain ⟨c, o, kS, rS, poly⟩ := r (𝔽).leg₁ (by simp)
  obtain ⟨c', o', -, rS', poly'⟩ := r' (𝔽).leg₂ (by simp)
  rw [kS'.2] at c' o' rS' poly'
  obtain ⟨cK, eq⟩ := proj_sup c c' o o' dT
  obtain ⟨_, _⟩ := le_min_iff.1 small
  replace low := eq ▸ (low.poly neg poly θ θ0).relComp (low'.poly neg' poly' θ θ0)
  have q : 1 - rk ((𝔽).leg₂ (back N p k₂) ⊔ (𝔽).leg₁ (back N p k₁)) = (1 - rk k₂) * (1 - rk k₁) := by
    rw [(On.indep ((𝔽).leg₂.on o₂) ((𝔽).leg₁.on o₁) (d₂.mono_left (by simp)).symm).rk_sup]; simp [r₁, r₂]
  simp only [Formula.copy, Formula.eval, eval_relations, packed, top, ker, cell, ← q] at follows onto cQ
  have sub : T ∪ T' ∪ V ⊆ U ∪ (T ∪ T') ∪ V := Set.union_subset_union_left _ Set.subset_union_right
  replace d₂ := d₂.mono_left Set.subset_union_left
  have i : T ⊆ T ∪ T' ∪ V := fun _ m => .inl (.inl m); have i' : T' ⊆ T ∪ T' ∪ V := fun _ m => .inl (.inr m)
  refine margin.low m cK cQ (Class.inf _ kS kS'.1) mQ.1 mΦ.1 mI.1
    ((SubField.isPacking_of_emb (𝔽).incl (eΦ.2 ▸ Rigid.isPacking_map p.emb eΦ.1 pΦ)).hom (𝔽).leg₁.toHom)
    (On.indep ((𝔽).leg₁.on oQ) ((𝔽).leg₁.on oΦ) (dV.mono_left Set.subset_union_right)) of (Class.sup _ (On.mono o.1 i) (On.mono o'.1 i'))
    (Class.inf _ (On.mono o.2 i) (On.mono o'.2 i')) (On.mono ((𝔽).leg₁.on oQ) Set.subset_union_left) (On.mono ((𝔽).leg₁.on oΦ) Set.subset_union_right)
    (dU.union_right (dV.mono_left Set.subset_union_left)) (cU.union ((h.1.union h'.1).union cV))
    (Set.union_assoc .. ▸ Class.sup _ (On.mono ((𝔽).leg₂.on o₂) d₂.subset_compl_left) (On.mono ((𝔽).leg₁.on o₁) d₁.subset_compl_left))
    (sub_pos.1 (q ▸ mul_pos (sub_pos.2 c₂.lt) (sub_pos.2 c₁.lt)))
    (fun P k o b => size P k (On.mono o (sub.trans d₁.subset_compl_right)) (On.mono o (sub.trans d₂.subset_compl_right)) _ (listed_mem b))
    follows (le_trans (le_of_eq (by simp [pack, vertical, Lin.Sub.prod, Lin.Sub.ker])) onto) low (by linarith) ?_ ?_
  all_goals rw [(On.indep o.2 o'.2 dT).rk_inf, rS, rS']
  exacts [by positivity, by linarith]

end

variable (R) in
structure IsCoordinate (δ ε : ℝ) (X : L'.Place → ℝ) (A : L'.Sub (Unit ⊕ Unit)) : Prop where
  alg : R.curve.Alg A
  iso : NearIso A ε
  div : HasDiv X A ε
  small : ∫ v, |X v| ≤ δ / 2

theorem eventually_hartogs (rich : (consts R.curve).Rich) (n : ℕ) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (σ0 : 0 < σ) : ∀ᶠ ε in 𝓝[>] 0, ∀ ⦃X X' A A'⦄ (f : Formula R.curve (Unit ⊕ Unit)),
    IsCoordinate R δ ε X A → IsCoordinate R δ ε X' A' → (∀ᶠ y in R.curve.generic, (1 - ε ≤ rk (f.first y) ∧ rk ((f.first y).comap .inr) ≤ ε) ∧
      Vanishes (n • (X ⊓ 0)) (f.first y) ε ∧ Vanishes (n • (X' ⊓ 0)) (f.second y) ε) →
    ∀ᶠ p in R.ext.copies, ∀ (S : SquarePlaces N) d d', Margin S δ σ → d ≤ 0 → d' ≤ 0 → Low S ((𝔽).leg₁ (back N p A)) d ε → Low S ((𝔽).leg₂ (back N p A')) d' ε →
      Low S (f.copy p) (n • (d + d')) (4 * σ) := by
  obtain ⟨η, η0, little⟩ := exists_pos_mul_lt (show 0 < σ * ((1 / 2) ^ n * (1 / 2) ^ n) by positivity) 12
  have lim (C : ℝ) {r : ℝ} (p : 0 < r) : ∀ᶠ ε in 𝓝[>] 0, C * ε ≤ r := nhdsWithin_le_nhds (((continuous_const_mul C).tendsto' 0 0 (by simp)).eventually_le_const p)
  filter_upwards [self_mem_nhdsWithin, eventually_relations (c := R.curve) n δ0 δ1 η0, lim 2 δ0, lim 3 σ0, lim (8 * n + 8) (lt_min σ0 η0)]
    with ε (ε0 : 0 < ε) main l₁ l₂ l₃ X X' A A' f a a' van
  obtain ⟨x, D, near, t⟩ := exists_tiny rich a.alg a.iso a.div (by linarith [a.small]) δ1
  obtain ⟨x', D', near', t'⟩ := exists_tiny rich a'.alg a'.iso a'.div (by linarith [a'.small]) δ1
  obtain ⟨g, same⟩ := f.exists_matrix rich (van.mono fun _ => And.left)
  obtain ⟨⟨U, u, oU, oC⟩, U', u', oU', -⟩ := g.tied.choose_spec.imp Tied.exists_on Tied.exists_on
  have cU := u.union u'
  obtain ⟨T, K, S, dT, h⟩ := exists_row rich t.alg t.bdl t.isMatrix n cU
  obtain ⟨T', K', S', dT', h'⟩ := exists_row rich t'.alg t'.bdl t'.isMatrix n (cU.union h.1)
  obtain ⟨Φ, V, cV, dV, oΦ, pΦ, kΦ⟩ := exists_packing rich (cU.union (h.1.union h'.1))
  rw [Set.disjoint_union_left] at dT'
  obtain ⟨Q, kQ, cQ, oQ⟩ : ∃ Q, R.curve.C Q ∧ IsCompl Q (S ⊓ S') ∧ On (T ∪ T') Q := let ⟨y, u, v⟩ := (h.value.and h'.value).exists
    ⟨_, Class.sup _ (y.const K) (y.const K'), (proj_sup u v ⟨y.on h.on.1, h.on.2⟩ ⟨y.on h'.on.1, h'.on.2⟩ dT'.2).1,
      Class.sup _ (On.mono (y.on h.on.1) (by simp)) (On.mono (y.on h'.on.1) (by simp))⟩
  have bound {X D x a b} (t : IsTiny R.curve X δ ε D x) (v : Vanishes (n • (X ⊓ 0)) a ε) (l : ht b ≤ ht a ∧ dist a b ≤ 3 * ε) :
      poles (L := Wide L') (n • D) b ≤ (4 * n + 1) * ε := by
    have : poles (L := Wide L') (n • D) b - ht b ≤ poles (L := Wide L') (n • D) a - ht a + ddeg (n • D) * dist b a := poles_sub_le (L := Wide L') (nsmul_nonneg t.nonneg n) b a
    grw [t.allows v, map_nsmul, nsmul_eq_mul, t.small.trans δ1, dist_comm, l.2] at this; linarith [l.1]
  obtain ⟨T₁, T₂, k₁, k₂, I, c₁, c₂, d₁, d₂, kI, rel⟩ := main (f := g) (E := relations g h h' kQ kΦ) t t' h h' dT'.2 kQ cQ oQ cU (dT.union_right dT'.1) pΦ kΦ oΦ cV dV
    (by filter_upwards [same, van, oU] with y s v o using ⟨s.1.1, On.mono o (by simp), bound t v.2.1 s.1.2, eval_relations ..⟩) (by
      filter_upwards [same, van, oU'] with y s v o
      exact ⟨s.2.1, On.mono o (by simp), bound t' v.2.2 s.2.2, by
        rw [Formula.second, eval_relations, y.map_const kΦ, y.map_const kQ, y.map_const h.const, y.map_const h'.const]; rfl⟩)
  filter_upwards [low_of_relations (σ := σ) t t' h h' dT'.2 kQ cQ oQ cU (dT.union_right dT'.1) pΦ kΦ oΦ cV dV c₁ c₂ d₁ d₂ kI rel, oC,
    g.isMatrix_copy (same.mono fun _ h => h.1.1), f.dist_copy g (same.mono fun _ h => h.1.2.2),
    (Formula.left A a.alg a.div.1).dist_copy (.left x t.alg t.bdl) (.of_forall fun _ => near),
    (Formula.left A' a'.alg a'.div.1).dist_copy (.left x' t'.alg t'.bdl) (.of_forall fun _ => near')]
    with p k o m close (dx : dist ((𝔽).leg₁ _) ((𝔽).leg₁ _) ≤ _) (dx' : dist ((𝔽).leg₁ _) ((𝔽).leg₁ _) ≤ _) 𝓢 d d' margin neg neg' low low'
  rw [Emb.dist_eq, dist_comm] at dx dx'
  exact (k m (On.mono o (by simp)) 𝓢 (θ := 4 * ε) margin neg neg' (low.move (by rw [Emb.dist_eq]; linarith) (by simp)) (low'.move (by rw [Emb.dist_eq]; linarith) (by simp))
    (by positivity) (by linarith) little.le).move (by linarith) (by simp [mul_add])

end FormsAsCovers.Cover.Hartogs
