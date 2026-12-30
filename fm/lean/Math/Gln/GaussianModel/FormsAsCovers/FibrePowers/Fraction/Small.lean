import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Factor
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Hulls

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology Fraction
open Grand.Volume (Exact IsUnits Rep Apt vol)
open Grand.Variety (late)
open scoped Pointwise Grand.Volume

namespace Factor
variable (𝓕 : Factor) {X Y : ℕ → Sys 𝓕.F} {P : Val 𝓕.E → ℝ} {A : Set 𝓕.E} {ε : ℝ} {t : ℚ}

def Inside (X Y : ℕ → Sys 𝓕.F) : Prop := ∃ Z, 𝓕.H.Negligible late Z ∧ ∀ ε > 0, ∀ᶠ n in late, Ratio 𝓕.k ε (X n) (Z n * Y n)

variable {𝓕}

theorem inside_of_below {N : ℕ → Finset (Op 𝓕.F)} (p : IsPolytope P) (r : ∀ᶠ n in late, Row 𝓕.k (X n) (N n)) (o : 1 ≤ N)
    (b : (𝓕.isUnits.monos 𝓕.stable).Below N (Toric.points P)) : 𝓕.isUnits.Holds 𝓕.stable Y (Toric.points P) → 𝓕.Inside X Y := by
  rintro ⟨W, y, i, w⟩
  obtain ⟨g, a⟩ := Volume.exists_separatedFamilies_smul N N
  obtain ⟨S, ⟨Z, z, one, neg⟩, c, f⟩ := 𝓕.exists_frac p p le_rfl (fun _ _ => le_rfl) (b.sup (b.copy g)) w
  have mem n := Finset.one_subset.1 (i.trans (Volume.le_mul_of_one one W) n)
  exact ⟨Z, neg, fun ε e => (r.and (f ε e)).mono fun n h =>
    ⟨_, _, g n, h.1, Finset.one_subset.1 (o n), mul_comm (Y n) _ ▸ .of_rep ((y n).mul (z n) (c.1 n)) (mem n), mem n, a.symm.1 n, h.2⟩⟩

theorem inside_of_holds (p : IsPolytope P) (x : 𝓕.isUnits.Holds 𝓕.stable X A) (y : 𝓕.isUnits.Holds 𝓕.stable Y (Toric.points P)) (le : A ⊆ Toric.points P) :
    𝓕.Inside X Y :=
  let ⟨_, r, o, f⟩ := x; inside_of_below p (.of_forall fun n => .of_rep (r n) (Finset.one_subset.1 (o n))) o (f.1.mono le) y

theorem inside_one (x : 𝓕.H.Negligible late X) : 𝓕.Inside X 1 := by
  have this n : ∃ Y S, Rep 𝓕.k Y S ∧ 1 ≤ S ∧ ((X n).Over 𝓕.k ⊤ → Row 𝓕.k (X n) S ∧ 𝓕.H.tilt Y 1 ≤ 𝓕.H.tilt (X n) 1) := by
    by_cases o : (X n).Over 𝓕.k ⊤
    · obtain ⟨Q, S, q, r, one⟩ := Volume.exists_rep o
      have : 𝓕.H.tilt Q 1 = 0 := Finset.sum_eq_zero fun h _ => Q.sys_source ▸ h.tilt_const q.source q.kernel zero_le_one
      exact ⟨_, S, r, Finset.one_subset.2 one, fun _ => ⟨⟨o, Q, q, r⟩, by linarith [𝓕.H.tilt_mul_le_two o q.top zero_le_one]⟩⟩
    · exact ⟨1, 1, .one, le_rfl, (absurd · o)⟩
  choose Y N r o h using this
  have neg : 𝓕.H.Negligible late Y := fun δ z => Eventually.mono (x δ z) fun n x => ⟨(r n).over (Finset.one_subset.1 (o n)), (h n x.1).2.trans x.2⟩
  refine inside_of_below (P := 0) .zero (x.systems.mono fun n x => (h n x).1) o ?_ (by simpa using (𝓕.isUnits.fills_one 𝓕.stable).holds)
  rw [Toric.points_zero]
  exact Volume.Monos.Fills.one.1.of_sub <| .of_small <|
    (Volume.tendsto_small 𝓕.stable (l := pure ()) (fun _ => r) (fun _ => o) neg).frequently (.of_forall fun _ => ⟨1, .one, .of_le (by simp)⟩)

namespace Ruler
variable (R : 𝓕.Ruler)

abbrev along (t : ℚ) : ℕ → Sys 𝓕.F := fun n => 𝓕.φ.flow t (R.X n)

theorem holds (p : 0 < t) : 𝓕.isUnits.Holds 𝓕.stable (R.along t) (Toric.points ((t : ℝ) • R.Q)) := Volume.points_smul p R.Q ▸ R.fills t p

theorem inside (p : 0 < t) (x : 𝓕.isUnits.Holds 𝓕.stable X A) (le : A ⊆ t • Toric.points R.Q) : 𝓕.Inside X (R.along t) :=
  inside_of_holds (R.polytope.smul p.le) x (R.holds p) (Volume.points_smul p R.Q ▸ le)

theorem exists_ratio (p : 0 < t) (e : 0 < ε) : ∃ δ > 0, ∀ X, 𝓕.H.Within late X 1 δ →
    ∃ Z, 𝓕.H.Negligible late Z ∧ ∀ᶠ n in late, Ratio 𝓕.k ε (X n) (Z n * R.along t n) := by
  obtain ⟨W, y, i, w⟩ := R.holds p
  obtain ⟨δ, pos, move⟩ := 𝓕.exists_frac_of_tiny (R.polytope.smul p.le) ((Volume.vol_smul _ R.polytope.toric t).trans_gt (mul_pos (by positivity) R.big)) w i e
  refine ⟨δ / 3, by positivity, fun X x => ?_⟩
  choose! N r o _ using fun n (o : (X n).Over 𝓕.k ⊤) => exists_row o ∅
  obtain ⟨g, a⟩ := Volume.exists_separatedFamilies_smul N N
  obtain ⟨S, ⟨Z, z, one, neg⟩, c, f⟩ := move (N ⊔ g • N) <| Eventually.mono x fun n ⟨x, l⟩ => by
    obtain ⟨v, Q, q, r⟩ := (r n x).mul ((r n x).copy (g n)) (a.symm.1 n)
    have o' : 1 ∈ g n • N n := Finset.mem_smul_finset.2 ⟨1, o n x, smul_one _⟩
    exact ⟨_, _, ⟨Q, _, q, r, Finset.subset_mul_left _ o' (o n x), rfl⟩,
      Finset.coe_subset.2 (Finset.union_subset (Finset.subset_mul_left _ o') (Finset.subset_mul_right _ (o n x))), v, by linarith [𝓕.H.tilt_mul_le_two x x zero_le_one]⟩
  have mem n := Finset.one_subset.1 (i.trans (Volume.le_mul_of_one one W) n)
  exact ⟨Z, neg, (x.systems.and f).mono fun n h =>
    ⟨_, _, g n, r n h.1, o n h.1, mul_comm (R.along t n) _ ▸ .of_rep ((y n).mul (z n) (c.1 n)) (mem n), mem n, a.symm.1 n, h.2⟩⟩

end Ruler

theorem exists_spans_size {β : Type} [Fintype β] (g : Option β → 𝓕.F.Map Unit Unit) (one : g none = 1) :
    ∃ X, Lower.Spans 𝓕.k X g ∧ X.size ≤ (Fintype.card β + 1) * X.rank := by
  obtain ⟨S, c, o⟩ := exists_on_family fun b => (g b).graph
  obtain ⟨Φ, p, m, i⟩ := Lower.exists_packing 𝓕.stable.rich (Option β) c
  have j : On S (Lower.rels g) := Class.relPreimage _ (Class.HasMap.sum fun b _ => Class.HasMap.comp (o b) (.ofMat _)) (Class.bot _)
  have e := p.excess_pack_eq_div_card Indep.top_left (On.indep_compl j i)
  refine ⟨_, Lower.spans_pack 𝓕.stable.rich p m fun b => On.indep_compl (o b) i, (Sys.size_le_one _).trans ?_⟩
  rw [p.packs.pack_top] at e
  rw [Sys.rank_sys, e, excess_eq_rank_sub_rank_inf₂, top_inf_eq, rk_top, Lower.rels, Lin.Map.rk_preimage, (Lin.Map.surjective_iff _).1 fun y => ⟨(·.elim (y ()) 0), by simp [one, ← Pi.zero_def]⟩]
  simp; field_simp; rfl

theorem Ruler.exists_digits (R : 𝓕.Ruler) : ∃ (B : ℕ → Sys 𝓕.F) (c : ℝ), Systems 𝓕.k late B ∧ (∀ n, (B n).size ≤ c * (B n).rank) ∧
    𝓕.Inside (R.along 2) (R.X * B) := by
  obtain ⟨s, zero, e⟩ := Volume.exists_digits R.polytope R.nonneg
  let a (b : Option s) : ℕ → Auto 𝓕.F := b.elim 1 fun ψ n => (𝓕.u ψ n).rep
  choose B spans size using fun n => exists_spans_size (fun b => (a b n).1) rfl
  have f := 𝓕.isUnits.fills_row 𝓕.stable (ψ := fun b : Option s => b.elim 0 (↑)) (a := a) (X := B)
    (Option.forall.2 ⟨𝓕.isUnits.agrees_one, fun _ => 𝓕.isUnits.agrees_rep _⟩) (o := none) rfl fun n => .of_spans (spans n)
  rw [show (Set.range fun b : Option s => b.elim 0 (↑) : Set 𝓕.E) = s by ext; simp +contextual [Option.exists, eq_comm, zero]] at f
  refine ⟨B, _, f.systems, size, inside_of_holds (R.polytope.smul zero_le_two) (R.holds two_pos) ?_ le_rfl⟩
  convert (f.mul R.fills).holds using 1
  exacts [mul_comm .., (Volume.points_smul two_pos _).trans e.symm]

end Factor

namespace Compositum
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {J : Type} [Fintype J] {𝓕 : J → Factor} {φ : Flow k} (𝓚 : Compositum 𝓕 φ) {X Y : ∀ j, ℕ → Sys (𝓕 j).F} {δ ε : ℝ}

variable {𝓚} in
theorem Tiny.nonneg {X} : 𝓚.Tiny δ X → 0 ≤ δ
  | ⟨x, _, n, c⟩ => by simpa [x.hull_of_le_one zero_le_one le_rfl, (𝓚.over_prod (n · |>.1)).hull_of_le_one zero_le_one le_rfl] using c.hull_le zero_le_one

def smallness : Smallness φ where
  Tiny := 𝓚.Tiny
  «over» h := h.1
  mono := fun ⟨x, N, n, c⟩ l => ⟨x, N, fun j => ⟨(n j).1, (n j).2.trans l⟩, c.mono l⟩
  one p := ⟨.one, 1, fun j => ⟨.one, (Sizes.tilt_one _ zero_le_one).trans_le p.le⟩, map_one 𝓚.prod ▸ (Sys.Covers.refl k 1).mono p.le⟩
  mul := fun h@⟨x, N, n, c⟩ ⟨y, M, m, d⟩ => ⟨x.mul y, N * M,
    fun j => ⟨(n j).1.mul (m j).1, (Sizes.tilt_mul_le_two _ (n j).1 (m j).1 zero_le_one).trans (by linarith [(n j).2, (m j).2])⟩,
    map_mul 𝓚.prod N M ▸ (c.mul d (𝓚.over_prod (m · |>.1)) x).mono (by linarith [Tiny.nonneg h])⟩
  covers := fun h@⟨_, N, n, c⟩ y d => ⟨y, N, fun j => ⟨(n j).1, by linarith [(n j).2, Tiny.nonneg h]⟩, (c.trans d).mono (by simp)⟩
  flow := fun {δ t X} h@⟨x, N, n, c⟩ p => by
    have z := Tiny.nonneg h
    refine ⟨φ.over_flow p x, _, fun j => ⟨(𝓕 j).φ.over_flow t (n j).1, ?_⟩, 𝓚.flow_prod p N ▸ (φ.covers_flow p c).mono (le_mul_of_one_le_left z (by simp))⟩
    grw [Sizes.tilt_flow' (𝓕 j).stable.scales _ p zero_le_one, Sizes.tilt_le_max _ _ (by positivity), (n j).2, ← mul_assoc, mul_max_of_nonneg _ _ p.le]
    simp [p.ne', max_comm]

theorem tiny_prod {N : ∀ j, Sys (𝓕 j).F} (z : 0 ≤ δ) (h : ∀ j, (N j).Over (𝓕 j).k ⊤ ∧ (𝓕 j).H.tilt (N j) 1 ≤ δ) : 𝓚.smallness.Tiny δ (𝓚.prod N) :=
  ⟨𝓚.over_prod (h · |>.1), N, h, (Sys.Covers.refl k _).mono z⟩

theorem systems_family (h : ∀ j, Systems (𝓕 j).k late (X j)) : Systems k late (𝓚.family X) := (eventually_all.2 h).mono fun _ => 𝓚.over_prod

theorem small_family (z : 0 ≤ δ) (h : ∀ j, (𝓕 j).H.Within late (X j) 1 δ) : 𝓚.smallness.Small late δ (𝓚.family X) :=
  (eventually_all.2 h).mono fun _ => 𝓚.tiny_prod z

theorem small_emb (j) {X : ℕ → Sys (𝓕 j).F} (h : (𝓕 j).H.Within late X 1 δ) : 𝓚.smallness.Small late δ fun n => sysMap (𝓚.emb j) (X n) := by
  classical
  have z := h.nonneg zero_le_one
  filter_upwards [h] with n h
  rw [← 𝓚.prod_single]
  refine 𝓚.tiny_prod z fun i => ?_
  obtain rfl | ne := eq_or_ne i j
  exacts [by simpa, by simpa [ne, Sizes.tilt_one]]

theorem negligible_family (h : ∀ j, (𝓕 j).H.Negligible late (X j)) : 𝓚.smallness.Negligible late (𝓚.family X) := fun δ p => 𝓚.small_family p.le (h · δ p)

theorem bounded_family (h : ∀ j, (𝓕 j).H.Bounded late (X j)) : 𝓚.smallness.Bounded late (𝓚.family X) := fun δ p => by
  have cast : Tendsto ((↑) : ℚ → ℝ) (𝓝[>] 0) (𝓝[>] 0) :=
    (Rat.continuous_coe_real.tendsto' 0 0 (by simp)).inf (tendsto_principal_principal.2 fun _ h => by simpa using h)
  filter_upwards [self_mem_nhdsWithin, cast.eventually (eventually_all.2 fun j => (h j).eventually_flow (𝓕 j).stable.scales one_pos p)] with t z h
  exact 𝓚.along_family z X ▸ 𝓚.small_family p.le h

theorem exists_under {Z : ℕ → Sys Ω} (z : 𝓚.smallness.Negligible late Z) : ∃ X, (∀ j, (𝓕 j).H.Negligible late (X j)) ∧ Under k late Z (𝓚.family X) := by
  obtain ⟨δ, -, h⟩ := exists_errors z
  choose! N small c using fun n (h : 𝓚.Tiny (δ n) (Z n)) => h.2
  exact ⟨fun j n => N n j, fun j ε e => (h ε e).mono fun n h => ⟨(small n h.2 j).1, (small n h.2 j).2.trans h.1⟩, fun ε e => (h ε e).mono fun n h => (c n h.2).mono h.1⟩

variable [Complete Ω] [Products Ω] [Exact k]

theorem ratio_family (h : ∀ j, ∀ᶠ n in late, Ratio (𝓕 j).k δ (X j n) (Y j n)) (l : Fintype.card J * δ ≤ ε) : ∀ᶠ n in late, Ratio k ε (𝓚.family X n) (𝓚.family Y n) :=
  (eventually_all.2 h).mono fun n h => .mono l <| by
    simp only [family, prod_apply, ← Finset.card_univ]
    induction (Finset.univ : Finset J) using Finset.cons_induction with
    | empty => simpa using .one
    | cons j s _ ih => rw [Finset.prod_cons, Finset.prod_cons]; exact (((h j).emb (𝓚.const j)).mul ih).mono (by rw [Finset.card_cons]; push_cast; linarith)

theorem exists_ratio (h : ∀ j, (𝓕 j).Inside (X j) (Y j)) :
    ∃ P, 𝓚.smallness.Negligible late P ∧ ∀ ε > 0, ∀ᶠ n in late, Ratio k ε (𝓚.family X n) ((P * 𝓚.family Y) n) := by
  choose Z z h using h
  refine ⟨_, 𝓚.negligible_family z, fun ε e => ?_⟩
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt e (Fintype.card J)
  exact 𝓚.family_mul Z Y ▸ 𝓚.ratio_family (h · δ p) l.le

theorem le_of_inside (h : ∀ j, (𝓕 j).Inside (X j) (Y j)) : 𝓚.smallness.LeUpToNegligible late (𝓚.family X) (𝓚.family Y) :=
  (𝓚.exists_ratio h).imp fun _ => .imp_right fun h ε e => (h ε e).mono fun _ => Ratio.covers

theorem le_of_holds {A : ∀ j, Set (𝓕 j).E} {P : ∀ j, Val (𝓕 j).E → ℝ} (p : ∀ j, IsPolytope (P j)) (x : ∀ j, (𝓕 j).isUnits.Holds (𝓕 j).stable (X j) (A j))
    (y : ∀ j, (𝓕 j).isUnits.Holds (𝓕 j).stable (Y j) (Toric.points (P j))) (le : ∀ j, A j ⊆ Toric.points (P j)) :
    𝓚.smallness.LeUpToNegligible late (𝓚.family X) (𝓚.family Y) := 𝓚.le_of_inside fun j => Factor.inside_of_holds (p j) (x j) (y j) (le j)

theorem exists_ratio_small (R : ∀ j, (𝓕 j).Ruler) {t : ℚ} (p : 0 < t) (e : 0 < ε) : ∃ δ > 0, ∀ X : ∀ j, ℕ → Sys (𝓕 j).F, (∀ j, (𝓕 j).H.Within late (X j) 1 δ) →
    ∃ P, 𝓚.smallness.Negligible late P ∧ ∀ᶠ n in late, Ratio k ε (𝓚.family X n) ((P * φ.along t (𝓚.ruler R)) n) := by
  obtain ⟨η, z, l⟩ := exists_pos_mul_lt e (Fintype.card J)
  choose d pos h using fun j => (R j).exists_ratio p z
  obtain ⟨δ, q, le⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun j => Ioc_mem_nhdsGT (pos j))).exists
  refine ⟨δ, q, fun X x => ?_⟩
  choose Z z h using fun j => h j _ ((x j).mono (le j).2)
  exact ⟨_, 𝓚.negligible_family z, by rw [𝓚.along_family p, ← family_mul]; exact 𝓚.ratio_family h l.le⟩

end Compositum
end FormsAsCovers.Powers
