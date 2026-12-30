import Gln.GaussianModel.FormsAsCovers.Cover.DivisorEquations.Jets
import Gln.GaussianModel.FormsAsCovers.Cover.DivisorEquations.ZerosAndPoles
import Gln.GaussianModel.FormsAsCovers.Cover.DivisorEquations.DivisorDegrees

noncomputable section

namespace FormsAsCovers.Cover.Eqns
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Rules Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory GaussianFoundations.Flow FormsAsCovers.Powers FormsAsCovers.Powers.Bands
open Maass (GraphIso)

variable {L L' : Lin} [World L] [Grand.Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (Grand.thetaCode L) Z} {R : Realisation N L'}
  {D E : Triple L' Z} {s w w' δ η ε : ℝ} {θ φ χ ψ : Z → ℝ} {J J' : L'.Place → ℝ}

def below (θ : Z → ℝ) : Filter (Z → ℝ) := map Subtype.val (atTop : Filter {ψ // IsOpenProfile ψ ∧ ψ ≤ θ})

theorem below_neBot (p : 0 ≤ θ) : (below θ).NeBot :=
  (atTop_neBot_iff.2 ⟨⟨0, .zero, p⟩, ⟨fun a b => ⟨⟨a ⊔ b, a.2.1.sup b.2.1, sup_le a.2.2 b.2.2⟩, le_sup_left (a := a.1), le_sup_right (a := a.1)⟩⟩⟩).map _

theorem eventually_below (o : IsOpenProfile φ) (l : φ ≤ θ) : ∀ᶠ ψ in below θ, IsOpenProfile ψ ∧ φ ≤ ψ ∧ ψ ≤ θ :=
  eventually_map.2 ((eventually_ge_atTop ⟨φ, o, l⟩).mono fun ψ h => ⟨ψ.2.1, h, ψ.2.2⟩)

variable (R) in
structure Locus (D : Triple L' Z) : Prop where
  nonneg : 0 ≤ D.1
  degrees : D.HasDegrees
  first : Stable R D.2.1
  second : Stable R D.2.2
  near : ∀ η > 0, ∃ χ ψ, Rules.Within χ ψ ∧ IsOpenProfile ψ ∧ ψ ≤ D.1 ∧ mass D.1 - η ≤ mass χ ∧ comass D.1 - η ≤ comass χ

theorem Locus.of_open (o : IsOpenProfile φ) (j : Stable R J) : Locus R (φ, J, 0) :=
  ⟨o.nonneg, ⟨o.profile.2, o.adj.profile.2, j.integrable, integrable_zero ..⟩, j, .zero, fun _ p => (o.exists_within p).imp fun _ h => ⟨φ, h.1, o, le_rfl, h.2.1.le, h.2.2.le⟩⟩

theorem _root_.FormsAsCovers.Cover.Effective.locus (h : Effective R D) : Locus R D := ⟨h.1.nonneg, h.hasDegrees, h.2, h.3, fun η p => by
  obtain ⟨φ, o, l, m⟩ := exists_open_le h.1.nonneg h.1.continuous h.1.null.integrable (half_pos p)
  obtain ⟨ψ, o', ge, le, m'⟩ := h.1.null.exists_above o l (half_pos p)
  obtain ⟨χ, k, a, b⟩ := o'.exists_within (half_pos p)
  exact ⟨χ, ψ, k, o', le, by linarith [mass_mono o.profile o'.profile ge], by linarith⟩⟩

namespace Cells
variable (x : Cells R.curve)

abbrev low (w : ℝ) (z : Z) (y : R.curve.Point) : L'.Sub (Fin x.m) := (x.a.jet z ⊓ x.a.T w ⊔ y (x.b.jet z)).pow _

theorem low_le (w z y) : x.low w z y ≤ x.ker z y ∧ (x.a.T w).pow _ ⊓ x.ker z y ≤ x.low w z y := ⟨pow_mono (sup_le_sup_right inf_le_left _), by
  rw [low, inf_sup_indep (On.indep (x.a.on_K _) (y.on (x.b.on_K _)) x.apart) (On.indep (x.a.on_T _) (y.on (x.b.on_K _)) x.apart), pow_inf, inf_comm]
  exact inf_le_inf_left _ (pow_mono le_sup_left)⟩

theorem degree_le (a : R.curve.square.Diagonal η x.a.α) (l : mass x.a.α < w) (l' : w ≤ x.a.width) (z) :
    Bdl (x.a.jet z ⊓ x.a.T w) ∧ x.m * (mass x.b.α / x.b.width * ht (x.a.jet z ⊓ x.a.T w)) ≤ Z.exp z * (w + η) := by
  have s := a.fin.shift z; have := x.b.diagonal.mass_pos; have := x.b.width_pos; have ez := Z.exp_pos z
  refine (x.a.bundle_kernel_inf_truncation s.1 l').imp_right fun k => ?_
  rw [s.2, comass_shift, a.comass, mass_shift, max_eq_left (by linarith)] at k
  have : ht (x.a.jet z ⊓ x.a.T w) ≤ Z.exp z * (w + η) * mass x.a.α / x.a.width :=
    (le_div_iff₀' x.a.width_pos).2 (by linarith [mul_le_mul_of_nonneg_left a.E_le ez.le, show 0 ≤ Z.exp z * mass x.a.α ^ 2 by positivity])
  grw [this]; apply le_of_eq; linear_combination Z.exp z * (w + η) * x.one

structure Kills (w : ℝ) (D : Triple L' Z) (η : ℝ) (X : L'.Sub (Fin x.m)) : Prop where
  le : X ≤ (x.a.T w).pow _
  band : Integrable D.1
  stable : Stable R D.2.1
  thin : R.curve.square.Diagonal η x.a.α
  lt : mass x.a.α < w
  wide : w ≤ x.a.width
  len : ∃ χ, IsOpenProfile χ ∧ χ ≤ D.1 ∧ mass D.1 - η ≤ mass χ ∧
    ∀ t, ∀ᶠ y : R.curve.Point in R.curve.generic, excMod (Real.exp t • (y.graph χ + D.2.1)) X (x.low w (flowAt N t) y) ≤ Real.exp t * η

theorem eventually_kills (k : Rules.Within χ ψ) (o : IsOpenProfile ψ) (le : ψ ≤ D.1) (m : mass D.1 - η ≤ mass χ) (i : Integrable D.1) (j : Stable R D.2.1)
    (rich : (consts R.curve).Rich) (p : 0 < η) (w0 : 0 < w) : ∀ᶠ x in fine R.curve, ∀ X ≤ (x.b.Γ (x.a.K ψ) ⊓ x.a.T w ⊓ x.a.zeros D.2.1).pow _, x.Kills w D η X := by
  obtain ⟨δ, van, δ0⟩ := ((exists_vanishes R.curve.square k o).and self_mem_nhdsWithin).exists
  filter_upwards [both (Cell.eventually_wide w), both (Cell.eventually (eventually_vanishes rich j.regular p)), both (Cell.eventually_thin
    ((R.curve.square.eventually_diagonal δ0).and ((R.curve.square.eventually_diagonal p).and (R.curve.square.eventually_mass_le (half_pos w0)))))]
    with x ⟨wide, _⟩ ⟨small, _⟩ ⟨⟨a, thin, lt⟩, b, _⟩ X sub
  replace lt := lt.trans_lt (half_lt_self w0)
  refine ⟨sub.trans (pow_mono (by order)), i, j, thin, lt, wide, χ, k.isOpen, (k.le o).trans le, m, fun t => ?_⟩
  have et := Real.exp_nonneg t; have d := x.apart; have j' := j.smul et; have q := (k.isOpen.smul et).profile
  let V := x.a.van ⟨_, j.regular⟩
  have cV : R.curve.C V := x.a.const_van _; have oV : On x.a.sites V := x.a.on_van _
  change _ * excMod _ V _ ≤ _ at small
  have moves : excMod _ (R.curve.tr _ _) (R.curve.tr _ _) = _ :=
    excMod_moves (stretches R _) (j.carries t) ⟨R.curve.alg_of_const cV, R.curve.C.bundle_of_constant cV⟩ ⟨x.a.alg_K _, x.a.bundle_kernel_of_finite a.fin⟩
  rw [x.a.tr_K', R.curve.tr_const cV, exp_flowAt] at moves
  have same : carry (flowAt N t) (flowAt N t) χ = Real.exp t • χ := funext fun u => by rw [carry_apply, exp_flowAt, ← mul_assoc, (commute_flowAt t u).mul_inv_cancel]; rfl
  generalize flowAt N t = z at *
  have th {α} (a : R.curve.square.Diagonal δ α) : Rules.Thin δ z (Z.shift z α) := by simpa using a.thin.shift z
  obtain ⟨B, bB, oB, inB, v⟩ := van d (th a) (th b) o le_rfl w x.b.width
  rw [polys, x.b.T_width, inf_top_eq] at inB; rw [same] at v; rw [x.a.zeros_eq j.regular] at sub
  have bK := (x.degree_le thin lt wide z).1
  have far := @PurePlaces.regular_near L' _ _ _ Z R.curve inferInstance inferInstance _ j.regular
  filter_upwards [Curve.fine, eventually_comap.1 (v.and x.b.val_K), far, x.eventually_ker z] with y f v near ⟨r, _⟩
  obtain ⟨v, val⟩ := v ⟨y, f⟩ rfl
  have g := f.regular q; have oY := y.on (x.b.on_K (Z.shift z x.b.α))
  change excMod (Subtype.val (R.curve.square.graph ⟨y, f⟩ _)) _ _ ≤ 0 at v
  rw [R.curve.square_graph ⟨y, f⟩ q, ← (val _ (th b).1).2] at v
  have band : excMod (y.graph (Real.exp t • χ)) X (x.low w z y) ≤ 0 := by
    refine (excMod_mono g.integrable g.nonneg (sub.trans (pow_mono ?_)) le_rfl).trans (excMod_pow_le g.integrable g.nonneg bK bB (y.isBundle_point_apply _) (by member) oB oY v)
    rw [inf_sup_indep (On.indep (x.a.on_K _) oB d) (On.indep (x.a.on_T _) oB d)]
    exact le_inf (inf_le_left.trans inB) (le_sup_of_le_left (inf_le_left.trans inf_le_right))
  have leg : excMod (Real.exp t • D.2.1) X (x.low w z y) ≤ Real.exp t * η := by
    have cut : excMod (Real.exp t • D.2.1) (V ⊓ x.a.T w) (x.a.jet z ⊓ x.a.T w) ≤ _ := (integral_mono (integrable_excessUpToDepth _ _ j'.integrable)
      (integrable_excessUpToDepth _ _ j'.integrable) fun v => (Crossings.clean_T _ (a.fin.shift z).1 (by rwa [mass_shift]) wide v).excTo_cut _ _).trans moves.le
    have := b.mass_pos; have := x.b.width_pos
    refine (excMod_mono j'.integrable j'.nonneg (X' := (y (x.b.jet z) ⊔ V ⊓ x.a.T w).pow _)
      (sub.trans (pow_mono (le_sup_of_le_right (le_inf inf_le_right (inf_le_left.trans inf_le_right))))) (pow_mono (sup_comm ..).le)).trans ?_
    grw [excMod_sup_pow (S := x.a.sites) j'.integrable j'.nonneg (y.isBundle_point_apply _) (Bdl.inf (R.curve.C.bundle_of_constant cV) (x.a.neutral_T w).1) bK (On.mono oY d.subset_compl_left)
      (Class.inf _ oV (x.a.on_T w)) (by member), r, sub_sub_cancel, cut, (le_div_iff₀' x.a.width_pos).2 small, Nat.card_fin]
    apply le_of_eq; linear_combination Real.exp t * η * x.one
  refine le_trans ?_ ((add_le_add band leg).trans_eq (zero_add _))
  rw [smul_add, ← y.graph_smul, excMod, excMod, excMod, ← integral_add (integrable_excessUpToDepth _ _ g.integrable) (integrable_excessUpToDepth _ _ j'.integrable)]
  refine (integral_congr_ae (near.mono fun v h => ?_)).le
  obtain z | z := (y.unit_nonneg v).eq_or_lt
  · simp [Curve.Point.graph, ← z]
  · simp [h (Curve.Point.pure_of_unit z).near]

variable {x} {Φ Ψ : L'.Sub (Fin x.m ⊕ Unit)}

theorem Kills.nearly (h : x.Kills w D η (Φ.map .fst)) (k : x.Kills w E η (Ψ.map .fst)) (p : R.curve.C Φ) (q : R.curve.C Ψ) (iso : GraphIso Ψ ⊥ (Ψ.map .fst) ⊥ ⊤)
    (onto : x.Onto (Ψ.map .fst) η) (η0 : 0 ≤ η) (l : w ≤ E.deg₁ + η) (big : D.deg₁ + 5 ≤ s) (t) : ∀ᶠ y : R.curve.Point in R.curve.generic,
      Nearly (Real.exp t • (D - E).slice y) (ratio (x.ker (flowAt N t) y) Φ Ψ) (Real.exp t * (s * η)) := by
  obtain ⟨⟨χ, o, le, m, v⟩, χ', o', le', m', v'⟩ := And.intro h.len k.len
  have et := Real.exp_nonneg t
  filter_upwards [v t, v' t, Curve.fine, onto.eventually (flowAt N t), x.eventually_ker (flowAt N t)] with y v v' f onto ⟨r, _⟩
  have part {D X χ} (h : x.Kills w D η X) (o : IsOpenProfile χ) (le : χ ≤ D.1) : Motives.GaloisCurveConstruction.Divisible (Real.exp t • (y.graph χ + D.2.1)) ∧
      ∫ v, (Real.exp t • (y.graph χ + D.2.1)) v = Real.exp t * (mass χ + ∫ v, D.2.1 v) ∧ Integrable (Real.exp t • y.graph (D.1 - χ)) ∧
        ∫ v, |(Real.exp t • y.graph (D.1 - χ)) v| = Real.exp t * (mass D.1 - mass χ) := by
    refine ⟨.smul (.add (fun s p => y.graph_smul s ▸ (f.regular (o.smul p).profile).imp fun _ h => h.2) h.stable.divisible) et, (integral_const_mul ..).trans ?_,
      (f.integrable_graph (h.band.sub o.profile.2)).smul _, .trans (integral_congr_ae (.of_forall fun v => abs_of_nonneg
        (mul_nonneg et (mul_nonneg (y.unit_nonneg v) (sub_nonneg.2 (le _)))))) ((integral_const_mul ..).trans (congrArg _ ?_))⟩
    · rw [integral_add' (f.integrable_graph o.profile.2) h.stable.integrable, f.integral_graph o.profile.2.1]; rfl
    · exact (f.integral_graph (h.band.sub o.profile.2).1).trans (integral_sub h.band o.profile.2)
  obtain ⟨⟨j, d, i, e⟩, j', d', i', e'⟩ := And.intro (part h o le) (part k o' le')
  obtain ⟨bK, deg⟩ := x.degree_le h.thin h.lt h.wide (flowAt N t)
  obtain ⟨b, tw⟩ := twist_ratio_le j j' (Class.pow _ (Bdl.sup bK (y.isBundle_point_apply _))) (R.curve.C.neutral p) (R.curve.C.neutral q) iso (x.low_le w _ y).1
    ((inf_le_inf_right _ (sup_le h.le k.le)).trans (x.low_le ..).2) onto
  rw [ht_pow (Bdl.sup bK (y.isBundle_point_apply _)), (On.indep (Class.inf _ (x.a.on_K _) (x.a.on_T w)) (y.on (x.b.on_K _)) x.apart).ht_sup bK (y.isBundle_point_apply _), (y.neutral _).2, r, d, d',
    Nat.card_fin] at tw
  rw [exp_flowAt] at deg; rw [Triple.deg₁] at l big
  have μ : mass χ ≤ mass D.1 := integral_mono o.profile.2 h.band le
  refine ⟨b, ((f.integrable_graph (h.band.sub k.band)).add (h.stable.integrable.sub k.stable.integrable)).smul _, _, _, j, j',
    (HasDiv.integral_abs_le i i'.neg fun v => ?_).trans ?_, ?_⟩
  · simp [Triple.slice, Curve.Point.graph]; ring
  · simp only [Pi.neg_apply, abs_neg, e, e', ← mul_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mass_nonneg o.profile, integral_nonneg_of_ae h.stable.nonneg]) et
  · linarith [mul_le_mul_of_nonneg_left (show w + η + η * (mass χ + ∫ v, D.2.1 v) - (mass χ' + ∫ v, E.2.1 v) + 2 * η ≤ s * η by nlinarith) et]

variable (x) in
def eqn (p : R.curve.C Φ) (q : R.curve.C Ψ) : Eqn R.curve :=
  ⟨x.m, x.a.K x.a.α, x.b.K x.b.α, On.indep (x.a.on_K _) (x.b.on_K _) x.apart, Φ, Ψ, ⟨x.a.alg_K _, x.a.bundle_kernel_of_finite x.a.diagonal.fin⟩, ⟨x.b.alg_K _, x.b.bundle_kernel_of_finite x.b.diagonal.fin⟩, p, q⟩

theorem slice_eqn (p : R.curve.C Φ) (q : R.curve.C Ψ) (z) : ∀ᶠ y in R.curve.generic, (x.eqn p q).slice z z y = ratio (x.ker z y) Φ Ψ :=
  (x.eventually_ker z).mono fun _ h => congrArg (ratio · Φ Ψ) h.2.2

theorem Onto.nearIso (a : x.Onto (Φ.map .fst) η) (b : x.Onto (Ψ.map .fst) η) (p : GraphIso Φ ⊥ (Φ.map .fst) ⊥ ⊤) (q : GraphIso Ψ ⊥ (Ψ.map .fst) ⊥ ⊤) (z) :
    ∀ᶠ y in R.curve.generic, NearIso (ratio (x.ker z y) Φ Ψ) η := by
  filter_upwards [a.eventually z, b.eventually z, x.eventually_ker z] with y a b ⟨_, r, _⟩
  rw [exc] at a b; exact nearIso_ratio p q r (by linarith) (by linarith)

theorem Kills.size (h : x.Kills w D η (Φ.map .fst)) (k : x.Kills w E η (Ψ.map .fst)) (p : R.curve.C Φ) (q : R.curve.C Ψ) :
    ∀ᶠ i in R.ext.copies, Grand.HasSize ((CoverField.of N).sight ((x.eqn p q).copy 1 1 i)) (w + η) 0 := by
  obtain ⟨bK, deg⟩ := x.degree_le h.thin h.lt h.wide 1
  have aK : R.curve.square.Alg (x.a.jet 1 ⊓ x.a.T w) := by member
  let e : Eqn R.curve := ⟨x.m, _, x.b.jet 1, On.indep (by member) (x.b.on_K _) x.apart, Φ, Ψ, ⟨aK, bK⟩, ⟨x.b.alg_K _, x.b.bundle_jet 1⟩, p, q⟩
  obtain ⟨r, a, b⟩ := ((x.eqn p q).tied 1 1).choose_spec.exists_dist (e.tied 1 1).choose_spec
  obtain ⟨y, a, eq, dom⟩ := (a.and ((slice_eqn p q 1).and (R.curve.eventually_dom (x.b.alg_K (Z.shift 1 x.b.α))))).exists
  have : e.slice 1 1 y = ratio (x.low w 1 y) Φ Ψ := by simp only [Eqn.slice, e, R.curve.tr_one, PHom.map_pow y.emb.toPHom dom, ← pow_sup]
  rw [eq, this, ratio_eq_link le_rfl inf_le_right (K := x.low w 1 y),
    ratio_eq_link (x.low_le w 1 y).1 ((inf_le_inf_right _ (sup_le h.le k.le)).trans (x.low_le ..).2), dist_self] at a
  filter_upwards [b, e.size_copy] with i b size
  exact dist_eq_zero.1 (b.trans a.symm) ▸ size.mono (by simpa only [Eqn.degree, e, x.b.rk_jet, sub_sub_cancel, Flow.exp_one, one_mul] using deg) le_rfl

end Cells

open Cells

theorem Locus.kills (h : Locus R D) (rich : (consts R.curve).Rich) (p : 0 < η) (w0 : 0 < w) (w0' : 0 < w') :
    ∀ᶠ ψ in below D.1, ∀ᶠ x in fine R.curve, ∀ X ≤ (x.ideal ψ D.2 w w').pow _, x.Kills w D η X ∧ x.flip.Kills w' D.flip η X := by
  obtain ⟨χ, φ, k, o, le, m, m'⟩ := h.near η p
  filter_upwards [eventually_below o le] with ψ ⟨o', ge, _⟩
  filter_upwards [eventually_kills k o le m h.degrees.1 h.first rich p w0, tendsto_flip.eventually
    (eventually_kills (D := D.flip) k.adj o.adj (adj_mono le) (by simpa [Triple.flip] using m') h.degrees.2 h.second rich p w0')] with x a b X sub
  replace sub := sub.trans (pow_mono (x.ideal_anti o o' ge))
  refine ⟨a X (sub.trans (pow_mono ?_)), b X (sub.trans (pow_mono ?_))⟩ <;> simp only [Cells.ideal, polys, Triple.flip, ← Rules.Factor.symm x.apart o] <;> clear * - <;> order

theorem _root_.FormsAsCovers.Cover.Effective.le_rk (h : Effective R D) (o : IsOpenProfile ψ) (l : ψ ≤ D.1) (p : 0 < δ) :
    ∀ᶠ x in fine R.curve, δ ^ 2 ≤ x.vol * rk (x.ideal ψ D.2 (D.deg₁ + δ) (D.deg₂ + δ)) := by
  filter_upwards [Cells.both (Cell.eventually_wide (D.deg₁ + δ)), Cells.both (Cell.eventually_wide (D.deg₂ + δ))] with x a b
  rw [x.rk_ideal o h.2.regular h.3.regular a.1 b.2, sq]
  convert h.1.null.le_V o l p p using 2 <;> simp only [Triple.deg₁, Triple.deg₂] <;> ring

theorem _root_.FormsAsCovers.Cover.Effective.exists_onto (h : Effective R D) (rich : (consts R.curve).Rich) (p : 0 < δ) (q : 0 < η) (η1 : η ≤ 1) :
    ∀ᶠ ψ in below D.1, ∀ᶠ x in fine R.curve, ∀ M, R.curve.C M → x.vol * exc (x.ideal ψ D.2 (D.deg₁ + δ) (D.deg₂ + δ)) M ≤ η / 2 * δ ^ 2 →
      ∃ Φ : L'.Sub (Fin x.m ⊕ Unit), R.curve.C Φ ∧ GraphIso Φ ⊥ (Φ.map .fst) ⊥ ⊤ ∧ Φ.map .fst ≤ (x.ideal ψ D.2 (D.deg₁ + δ) (D.deg₂ + δ) ⊓ M).pow _ ∧
        x.Onto (Φ.map .fst) η := by
  have e : 0 < η * δ / 8 := by positivity
  obtain ⟨χ, φ, k, o, le, m, m'⟩ := h.locus.near _ e
  filter_upwards [eventually_below o le] with ψ ⟨o', ge, le'⟩
  filter_upwards [h.le_rk o' le' p, Cells.both (Cell.eventually_thin (R.curve.square.eventually_mass_le e)),
    eventually_share (d := δ + η * δ / 8) (w := D.deg₁ + δ) (w' := D.deg₂ + δ) k o h.2.regular h.3.regular (by positivity) (by rw [Triple.deg₁]; linarith)
      (by rw [Triple.deg₂]; linarith [comass_mono k.1 o.profile (k.le o)])] with x r ⟨a, b⟩ share M cM l
  rw [excess_eq_rank_sub_rank_inf₂] at l
  replace r : (1 - η / 2) * δ ^ 2 ≤ x.vol * rk (x.ideal ψ D.2 (D.deg₁ + δ) (D.deg₂ + δ) ⊓ M) := by linarith
  have c : R.curve.C (x.ideal ψ D.2 (D.deg₁ + δ) (D.deg₂ + δ) ⊓ M) := Class.inf _ (x.const_ideal ..) cM
  replace share := share _ (inf_le_left.trans (x.ideal_anti o o' ge)) c
  generalize x.ideal ψ D.2 (D.deg₁ + δ) (D.deg₂ + δ) ⊓ M = M at *
  have := x.a.diagonal.mass_pos; have := x.b.diagonal.mass_pos; have := rk_nonneg M
  refine Cells.exists_onto rich c ?_ (share.mono fun y s => ?_)
  · grw [Cells.vol, ← x.card, a, b, η1] at r
    exact le_of_mul_le_mul_left (by nlinarith) (pow_pos p 2)
  · have := exc_nonneg M (x.a.K x.a.α ⊔ y (x.b.K x.b.α))
    grw [a, b] at s
    exact le_of_mul_le_mul_left (by linarith [show 0 ≤ δ ^ 2 * η ^ 2 by positivity, show 0 ≤ δ ^ 2 * η ^ 3 by positivity]) (show 0 < (δ + η * δ / 4) ^ 2 by positivity)

structure Cells.IsBasis (x : Cells R.curve) (w w' : ℝ) (D : Triple L' Z) (η : ℝ) (Φ : L'.Sub (Fin x.m ⊕ Unit)) : Prop where
  const : R.curve.C Φ
  iso : GraphIso Φ ⊥ (Φ.map .fst) ⊥ ⊤
  onto : x.Onto (Φ.map .fst) η
  kills : x.Kills w D η (Φ.map .fst) ∧ x.flip.Kills w' D.flip η (Φ.map .fst)

theorem _root_.FormsAsCovers.Cover.Effective.exists_basis (h : Effective R D) (rich : (consts R.curve).Rich) (q : 0 < η) (η1 : η ≤ 1) :
    ∀ᶠ x in fine R.curve, ∃ Φ, x.IsBasis (D.deg₁ + η) (D.deg₂ + η) D η Φ := by
  have := below_neBot h.1.nonneg
  obtain ⟨ψ, a, b⟩ := ((h.exists_onto rich q q η1).and (h.locus.kills rich q (add_pos_of_nonneg_of_pos h.deg_nonneg.1 q) (add_pos_of_nonneg_of_pos h.deg_nonneg.2 q))).exists
  filter_upwards [a, b] with x a b
  exact (a ⊤ (Class.top _) (by rw [excess_eq_zero₂.2 le_top, mul_zero]; positivity)).imp fun Φ ⟨c, i, l, o⟩ => ⟨c, i, o, b _ (by simpa using l)⟩

structure Solves (e : Eqn R.curve) (D : Triple L' Z) (s ε : ℝ) : Prop where
  slice (t) : ∀ᶠ y : R.curve.Point in R.curve.generic,
    NearIso (e.slice (flowAt N t) (flowAt N t) y) ε ∧ HasDiv (Real.exp t • D.slice y) (e.slice (flowAt N t) (flowAt N t) y) (Real.exp t * ε)
  size : ∀ᶠ p in R.ext.copies, Grand.HasSize ((CoverField.of N).sight (e.copy 1 1 p)) s 0

theorem Sized.exists_eqn (h : Sized R D s) (rich : (consts R.curve).Rich) (p : 0 < ε) : ∃ e : Eqn R.curve, Solves e D (s + 2) ε ∧ Solves e.swap D.flip (s + 2) ε := by
  have s0 := h.nonneg
  obtain ⟨D, E, a, b, e₁, e₂, l, rfl⟩ := h
  obtain ⟨η, η0, η1, small⟩ : ∃ η > 0, η ≤ 1 ∧ η * (4 * (s + 5)) ≤ ε := ⟨min 1 (ε / (4 * (s + 5))), by positivity, by simp, (le_div_iff₀ (by positivity)).1 (by simp)⟩
  obtain ⟨x, ⟨Φ, u⟩, Ψ, v⟩ := ((a.exists_basis rich η0 η1).and (b.exists_basis rich η0 η1)).exists
  rw [e₁, e₂] at v
  have key {x : Cells R.curve} {D E : Triple L' Z} {Φ Ψ w w'} (u : x.IsBasis w w' D η Φ) (v : x.IsBasis w w' E η Ψ) (a : D.HasDegrees) (b : E.HasDegrees)
      (e : E.deg₁ = D.deg₁) (eq : w = D.deg₁ + η) (l : D.deg₁ ≤ s) : Solves (x.eqn u.1 v.1) (D - E) (s + 2) ε := by
    refine ⟨fun t => ?_, (u.kills.1.size v.kills.1 u.1 v.1).mono fun _ h => h.mono (by linarith) le_rfl⟩
    filter_upwards [slice_eqn u.1 v.1 (flowAt N t), u.onto.nearIso v.onto u.iso v.iso (flowAt N t), Curve.fine,
      u.kills.1.nearly (s := s + 5) v.kills.1 u.1 v.1 v.iso v.onto η0.le (by linarith) (by linarith) t] with y eq iso f near
    rw [eq]
    refine ⟨iso.mono (by nlinarith), (near.hasDiv ((integral_const_mul ..).trans ?_)).mono (by nlinarith [Real.exp_pos t])⟩
    rw [(Triple.linear_slice y).map_sub, integral_sub' (a.integrable f) (b.integrable f), a.integral f, b.integral f, e]; ring
  have flip {D Φ w w'} (u : x.IsBasis w w' D η Φ) : x.flip.IsBasis w' w D.flip η Φ := ⟨u.1, u.2, u.3.flip, u.4.2, by simpa [Triple.flip] using u.4.1⟩
  refine ⟨_, key u v a.hasDegrees b.hasDegrees e₁ rfl (by linarith [a.deg_nonneg.2]), ?_⟩
  rw [Triple.linear_flip.map_sub]
  exact key (flip u) (flip v) a.hasDegrees.flip b.hasDegrees.flip (by simpa) (by simp) (by rw [Triple.deg₁_flip]; linarith [a.deg_nonneg.1])

end FormsAsCovers.Cover.Eqns
