import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.LatticeCoordinateChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.LatticeTranslates

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport PartialClassEmbedding Tests.Filtration Filter Topology
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Mods (res)
open scoped ENNReal NNReal

variable {P A R V : Type} [Divisors P] [Ring A] {d : ℕ} (F : Tests.Filtration (convex P) d A) [F.IsWhole] [Ring R] [BigLength R] [AddCommGroup V] [Module R V]
  (w : A →+* Module.End R V) (Λ : (P → ℝ) → Submodule R V) (𝒩 : Set (P → ℝ))

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

structure Nearby (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  mean : Convex ℝ 𝒩
  sup {a b} : a ∈ 𝒩 → b ∈ 𝒩 → a ⊔ b ∈ 𝒩
  nef {a} : a ∈ 𝒩 → IsConvex a ∧ 0 ≤ a
  lowers {a b} {t : ℝ} : a ∈ 𝒩 → b ∈ 𝒩 → 0 ≤ t → ∃ s ∈ F.sec ((t * δ) • a), IsUnit s ∧ ∀ x ∈ F.sec (t • b), s * x ∈ F.sec (t • a + (t * δ) • a)

structure Steady (K : ℕ) (δ : ℝ) (m η : ℝ≥0) : Prop where
  keeps {U D s} : s ∈ F.sec (D - U) → ∀ v ∈ Λ U, w s v ∈ Λ D
  gap {a b n} : a ∈ 𝒩 → b ∈ 𝒩 → n ≤ K → 𝔤 (Λ (n • a + (K * δ) • a)) (Λ (n • b)) ≤ η
  bounded {a n} : a ∈ 𝒩 → n ≤ K → 𝔤 (Λ (n • a)) ⊥ ≤ m * η

abbrev act (H : (convex P).Convex) : F.Alg H →+* Module.End R V := (IsAction.of (sec := fun g : Deg H => F.sec g) w).hom

abbrev eqn {H : (convex P).Convex} (g : Deg H) : Form (F.deg H) := .of (F.cen g 1) (of_mem g 1)

variable {F w Λ 𝒩} {H p : (convex P).Convex} {K b : ℕ} {δ : ℝ} {m η : ℝ≥0} {h : P → ℝ}

theorem sec_le {U D s} (l : U ≤ D) (m : s ∈ F.sec U) : s ∈ F.sec D := by simpa using F.mul m (F.one (sub_nonneg.2 l))

theorem act_one {g : Deg H} (m : 1 ∈ F.sec g) : act F w H (eqn F g).x = 1 := (IsAction.hom_of _ m).trans (map_one w)

theorem act_eqn {g : Deg H} (z : 0 ≤ g.1) : act F w H (eqn F g).x = 1 := act_one (F.one z)

theorem ambient (z : 0 ≤ H.1) : IsAmbient (F.axes H) (act F w H) := .of_form (eqn F (Tests.Space.polar H))
  ((F.rich H).irrelevant 1 one_pos _ (by rw [one_smul]; exact of_mem ..)) (by rw [act_eqn z]; exact Function.bijective_id)

theorem exists_sum {g : Deg H} {s} (𝔹 : Axes (F.deg H) d) [Same (F.axes H) 𝔹] (n : IsConvex 𝔹.h.1) (c : IsConvex (g - (d + 1) • 𝔹.h).1) (m : s ∈ F.sec g) :
    ∃ u : Fin (d + 1) → A, (∀ i, u i ∈ F.sec ↑(g - 𝔹.h)) ∧ ∑ i, u i * F.value (𝔹.x i) = s := by
  obtain ⟨u, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (mem_span (A := F.rich H) (𝔸' := 𝔹) n c (of_mem (F := F) g s))
  have k := IsAction.of (sec := fun g : Deg H => F.sec g) (.id A)
  refine ⟨fun i => F.value (DirectSum.decompose (F.deg H) (u i) (g - 𝔹.h)).1, fun _ => value_mem (Subtype.prop _), .trans ?_ (k.hom_of m)⟩
  rw [← DirectSum.decompose_of_mem_same (F.deg H) (of_mem g s), ← e, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← sub_add_cancel g 𝔹.h, DirectSum.coe_decompose_mul_add_of_right_mem _ (𝔹.mem i), map_mul, k.hom_eq (Subtype.prop _), k.hom_eq (𝔹.mem i)]
  rfl

variable (F H) in
theorem exists_central : ∃ x : Fin (d + 1) → Subring.center A, ∀ i, (x i).1 ∈ F.sec H ∧ (F.axes H).x i = F.of (Tests.Space.polar H) (x i) :=
  let ⟨x, _, m, e⟩ := (F.exists_params (g' := Tests.Space.polar H) H.2).choose_spec.2.1; ⟨x, fun i => ⟨m i, e i⟩⟩

namespace Steady

variable (s : Steady F w Λ 𝒩 K δ m η) (near : Nearby F 𝒩 δ)

include s

theorem mono : Monotone Λ := fun _ _ l v m => by simpa using s.keeps (F.one (sub_nonneg.2 l)) v m

theorem lattice (H) : Keeps (F.deg H) (act F w H) (Λ ·) := (IsAction.keeps _).2 fun _ _ _ => s.keeps

include near

theorem close {a b n} (x : a ∈ 𝒩) (y : b ∈ 𝒩) (l : n ≤ K) : 𝔤 (Λ (n • a)) (Λ (n • b)) ≤ η :=
  (s.gap x y l).trans' ((𝔤).mono_left (s.mono (le_add_of_nonneg_right (smul_nonneg (mul_nonneg K.cast_nonneg near.1) (near.nef x).2))))

set_option maxHeartbeats 800000 in
theorem isNearlyRegular_change_polarisation {x : Fin (d + 1) → Subring.center A} {π : MvPolynomial (Fin (d + 1)) ℤ →+* Module.End R V} (old : h ∈ 𝒩) (new : p.1 ∈ 𝒩) (wide : b + (d + 2) * (d + 5) ≤ K)
    (e : ∀ i, (x i).1 ∈ F.sec h ∧ π (.X i) = w (x i)) (reg : ∀ a : ℤ, d < a → a ≤ K → koszulIrregularity π (fun n => Λ (n • h)) a ≤ η) :
    IsNearlyRegularLattice (F.axes p) (act F w p) b (Λ ·) ((Robustness.Hodge.flawCostConstant d (d + 1) * (1 + 2 ^ (d + 2)) + 2 ^ (d + 2)) * η) := by
  have mem := near.sup old new
  let S : (convex P).Convex := ⟨_, (near.nef mem).1⟩
  let axes (x : Fin (d + 1) → Subring.center A) := (IsAmple.polar (A := F.rich S)).axesOf (F.of (Tests.Space.polar S) <| x ·) (fun _ => of_mem ..)
    fun i y => (Subring.mem_center_iff.1 (F.cen _ (x i)).2 y).symm
  have one {a} {x : Fin (d + 1) → Subring.center A} {π : MvPolynomial (Fin (d + 1)) ℤ →+* Module.End R V} (m : a ∈ 𝒩) (le : a ≤ S.1) (e : ∀ i, (x i).1 ∈ F.sec a ∧ π (.X i) = w (x i))
      (n : ℤ) (u : d < n) (v : n ≤ K) : letI f := koszulIrregularity ((act F w S).comp (axes x).toSpace.ring) ((Λ ·.1) ∘ (axes x).toSpace.deg) n; letI g := koszulIrregularity π (fun n => Λ (n • a)) n
      f ≤ g + 2 ^ (d + 2) * η ∧ g ≤ f + 2 ^ (d + 2) * η := by
    rw [MvPolynomial.ringHom_ext' (f := (act F w S).comp (axes x).toSpace.ring) (g := π) (Subsingleton.elim ..) fun i =>
      ((congrArg (act F w S) ((axes x).toSpace.ring_x i)).trans (IsAction.hom_of _ (sec_le le (e i).1))).trans (e i).2.symm]
    have keeps {b} (l : a ≤ b) : Keeps (spaceDeg d) π fun n => Λ (n • b) := .of_vars fun i n => Submodule.map_le_iff_le_comap.2 <|
      (e i).2 ▸ s.keeps (sec_le (by simpa [add_mul] using l) (e i).1)
    have rows (k) (x : n - (d + 1) ≤ k) (y : k ≤ n) : 𝔤 (Λ (k • S.1)) (Λ (k • a)) ≤ η ∧ 𝔤 (Λ (k • a)) (Λ (k • S.1)) ≤ η := by
      lift k to ℕ using by omega
      simp only [natCast_zsmul]; exact ⟨s.close near mem m (by omega), s.close near m mem (by omega)⟩
    exact ⟨(keeps le).koszulIrregularity_le_add (keeps le_rfl) rows, (keeps le_rfl).koszulIrregularity_le_add (keeps le) (rows · · · |>.symm)⟩
  have finite {a n} (m : a ∈ 𝒩) (l : n ≤ K) := ne_top_of_le_ne_top (by finiteness) (s.bounded m l)
  obtain ⟨⟨y, chart⟩, σ, narrow, unit, low⟩ := And.intro (exists_central F p) (near.lowers new mem (d + 1).cast_nonneg)
  have pos := mul_nonneg (Nat.cast_nonneg (α := ℝ) (d + 1)) near.1
  have small : ↑(d + 1) * δ ≤ K * δ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by nlinarith)) near.1
  simp only [Nat.cast_smul_eq_nsmul] at low
  generalize ↑(d + 1) * δ = t at narrow low pos small
  replace narrow : σ ∈ F.sec ↑(t • Tests.Space.polar S) := sec_le (smul_le_smul_of_nonneg_left le_sup_right pos) narrow
  have inj := ((Module.End.isUnit_iff _).1 (unit.map w)).1
  have change := fair_of_coordinate_change (𝔸 := axes x) (𝔹 := axes y) (b := b) (η := η + 2 ^ (d + 2) * η) ⟨fun n l => finite mem (l.trans wide), fun n u v =>
    (one old le_sup_left e n u (by omega)).1.trans (by grw [reg n u (by omega)]; simp)⟩ (s.lattice S) rfl (of_mem (t • Tests.Space.polar S) σ) (by rwa [IsAction.hom_of _ narrow])
    (fun z deg => ?_) fun n l => ?_
  · refine ⟨fun n l => finite new (by omega), fun n u v => (one new le_sup_right (fun i => ⟨(chart i).1,
      (congrArg (act F w p) (((F.axes p).toSpace.ring_x i).trans (chart i).2)).trans (IsAction.hom_of _ (chart i).1)⟩) n u (by omega)).2.trans ?_⟩
    exact (add_le_add (change.flaw n u v) le_rfl).trans_eq (by push_cast; ring)
  · obtain ⟨z, m, rfl⟩ := exists_of deg
    have := Same.refl (𝔸 := F.axes p)
    obtain ⟨u, k, sum⟩ := exists_sum (g := (d + 1) • (F.axes p).h + t • (F.axes p).h) (F.axes p) p.2 (by rw [add_sub_cancel_left]; exact Divisors.smul_mem pos p.2) (low z m)
    replace k (i) : u i ∈ F.sec ↑((d + t) • Tests.Space.polar S) :=
      sec_le (le_of_eq_of_le (by change (d + 1) • p.1 + t • p.1 - p.1 = _; module) (smul_le_smul_of_nonneg_left (le_sup_right : p.1 ≤ S.1) (by positivity))) (k i)
    have up (i) : (y i).1 ∈ F.sec ↑(Tests.Space.polar S) := sec_le le_sup_right (chart i).1
    simp only [chart, value_of (g := Tests.Space.polar p) (chart _).1] at sum
    rw [← of_mul narrow m (show _ = (d + t) • Tests.Space.polar S + Tests.Space.polar S by change _ + _ • Tests.Space.polar S = _; module), ← sum, of_sum fun i _ => F.mul (k i) (up i)]
    exact sum_mem fun i _ => of_mul (k i) (up i) rfl ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  rw [IsAction.hom_of _ narrow, ENNReal.coe_add]
  refine le_add_right (ENNReal.le_of_add_le_add_right (finite mem (l.trans wide)) ?_)
  nth_rw 1 [← gauge_map (φ := w σ) (by simp [LinearMap.ker_eq_bot.2 inj]) (Λ (n • S.1)) ⊥, Submodule.map_bot]
  exact ((𝔤).add_of_le (Submodule.map_le_iff_le_comap.2 (s.keeps (sec_le (add_sub_cancel_left ..).ge narrow))) bot_le).trans_le (((𝔤).triangle ..).trans
    (add_le_add ((s.gap mem mem (l.trans wide)).trans' ((𝔤).mono_left (s.mono (add_le_add le_rfl (smul_le_smul_of_nonneg_right small (near.nef mem).2))))) le_rfl))

end Steady

variable (F 𝒩 p) in
def Sees (a : Deg p) : Prop := a.1 ∈ 𝒩 ∧ Dom (F.rich p) ((3 : ℝ) • (F.axes p).h) a ∧ ∃ S : Deg p, S.1 ∈ 𝒩 ∧ Dom (F.rich p) ((3 : ℝ) • (F.axes p).h) S ∧ a.1 ≤ S ∧ p.1 ≤ S

variable (F w Λ 𝒩) in
structure Common (b : ℕ) (η : ℝ≥0) (E : (F.axes p).Mod R) (f : E.obj ⟶ ((F.axes p).of R).obj (amb _ (act F w p))) : Prop where
  rounds : Rounds b (fun g : Deg p => Λ g) η E f
  rows {a n} : Sees F 𝒩 p a → n ≤ b → Row (fun g : Deg p => Λ g) η f (n • a)
  thick {γ : Deg p} : (∀ t > (0 : ℝ), 1 ∈ F.sec ↑(t • γ)) → Infinity.Thickness.Thick (fun t => eqn F (t • γ)) E

theorem size_le_of_rounds {N : Deg p → Submodule R V} {E : (F.axes p).Mod R} {f} (o : Rounds (ρ := act F w p) d N η E f) (l : ∀ n ≤ d, 𝔤 (N (n • (F.axes p).h)) ⊥ ≤ m) :
    size (F.axes p).h E ≤ (d + 1) * (η + m + (d + 1) * η) := by
  refine (size_eq_sum ..).trans_le ((Finset.sum_le_card_nsmul _ _ (η + m + (d + 1) * η : ℝ) fun n k => ?_).trans_eq (by simp [-smul_add]))
  rw [Finset.mem_range_succ_iff] at k
  refine ENNReal.toReal_le_coe_of_le_coe (b := η + m + (d + 1) * η) ((ite_eq_left (by_contra fun no => (Large.esum_cohomologyLength_lt_top E.2 (n • (F.axes p).h)).ne (ite_eq_right no))).trans_le <|
    (ENNReal.summable.tsum_add_tsum_compl (f := E.obj.hl (n • (F.axes p).h)) (s := {0}) ENNReal.summable).ge.trans ?_)
  grw [tsum_singleton, o.homologyLength_le_add₂ k, l n k, o.tsum_le k (by simp)]; simp

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_common [NeZero d] (b : ℕ) : ∃ (K : ℕ) (C : ℝ≥0), ∀ m : ℝ≥0, ∀ᶠ δ : ℝ in 𝓝 0, ∀ {P A R V : Type} [Divisors P] [Ring A] {F : Tests.Filtration (convex P) d A} [F.IsWhole]
    [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup V] [Module R V] {w : A →+* Module.End R V} {Λ 𝒩 η h} (p : (convex P).Convex) {x : Fin (d + 1) → Subring.center A}
    {π : MvPolynomial (Fin (d + 1)) ℤ →+* Module.End R V}, Steady F w Λ 𝒩 K δ m η → Nearby F 𝒩 δ → h ∈ 𝒩 → p.1 ∈ 𝒩 → (∀ i, (x i).1 ∈ F.sec h ∧ π (.X i) = w (x i)) →
      (∀ a : ℤ, d < a → a ≤ K → koszulIrregularity π (fun n => Λ (n • h)) a ≤ η) → ∃ (E : (F.axes p).Mod R) (f : _), Common F w Λ 𝒩 b (C * η) E f := by
  obtain ⟨B, window, rows, first, base⟩ := ((eventually_ge_atTop ((d + 2) ^ (d + 1) * (3 * b) + (d + 1))).and ((eventually_ge_atTop (d * (6 * b))).and
    ((eventually_ge_atTop b).and (eventually_ge_atTop d)))).exists
  obtain ⟨M, lt, round⟩ := exists_rounds d B
  obtain ⟨c, eq⟩ : ∃ c : ℝ≥0, M * (Robustness.Hodge.flawCostConstant d (d + 1) * (1 + 2 ^ (d + 2)) + 2 ^ (d + 2) : ℝ≥0) = c := ⟨_, rfl⟩
  have c₁ := cost_twist_constant_pos d 1; have c₂ := cost_twist_constant_pos d (6 * b); have c₃ := Robustness.Hodge.fractionCostConstant_nonneg (r := d)
  obtain ⟨C, one, le, big⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop c).and ((NNReal.tendsto_coe_atTop.2 tendsto_id).eventually_ge_atTop
    (cost d 1 * (Robustness.Hodge.fractionCostConstant d * (cost d (6 * b) * (M * ((d + 1) * (c + 1 + (d + 1) * c))) + (d + 1) * (2 * ((d + 1) * c)))))))).exists
  rw [id] at big
  refine ⟨M + (d + 2) * (d + 5), C + C + C, fun m => ?_⟩
  have lim := (continuous_const_mul (3 * b : ℝ)).tendsto' 0 0 (mul_zero _)
  filter_upwards [lim.eventually_lt_const one_half_pos, (lim.mul_const (m : ℝ)).eventually_le_const (u := 1) (by simp), eventually_le_nhds one_pos]
    with δ half small unit P A R V _ _ F _ _ _ _ _ _ w Λ 𝒩 η h p x π s near old new e reg
  have pδ := near.1; have nef := (F.rich p).mem
  obtain ⟨E, f, o, thin⟩ := round (F.rich p) (ambient (near.nef new).2) (s.lattice p) (s.isNearlyRegular_change_polarisation near old new le_rfl e reg)
  rw [← mul_assoc, eq] at o
  replace thin {g : Deg p} (z : 1 ∈ F.sec g) (t) := thin (y := eqn F g) (δ := t) (by rw [act_one z]; exact (𝔤).eq_zero fun _ => id)
  have size := size_le_of_rounds (m := m * η) (o.mono base le_rfl) fun n l => s.bounded new (by omega)
  have main {a S : Deg p} {n : ℕ} (ma : a.1 ∈ 𝒩) (mS : S.1 ∈ 𝒩) (da : Dom (F.rich p) ((3 : ℝ) • (F.axes p).h) a) (dS : Dom (F.rich p) ((3 : ℝ) • (F.axes p).h) S) (up : a.1 ≤ S) (l : n ≤ b) :
      Tests.Mods.row (res (eqn F (n • S - n • a)) E) (n • a) ≤ (C * η : ℝ≥0) := by
    have cast : (n : ℝ) ≤ b := mod_cast l
    have dom {g t} (k : Dom (F.rich p) ((3 : ℝ) • (F.axes p).h) g) (z : 0 ≤ t) (l : t ≤ (2 * b : ℝ)) : Dom (F.rich p) ((6 * b) • (F.axes p).h) (t • g) :=
      ((k.smul z).of_le k.nef l).congr (by module) rfl
    have dom' {g} (k : Dom (F.rich p) ((3 : ℝ) • (F.axes p).h) g) := Nat.cast_smul_eq_nsmul ℝ n g ▸ dom k n.cast_nonneg (by linarith [b.cast_nonneg (α := ℝ)])
    obtain ⟨σ, narrow, inv, low⟩ := near.lowers ma mS n.cast_nonneg
    simp only [Nat.cast_smul_eq_nsmul] at low
    obtain ⟨y, deg, no⟩ := (F.rich p).sections (nsmul_mem (show S ∈ (F.rich p).nef from (near.nef mS).1) n)
    have divides (i) : Robustness.Hodge.Divides (eqn F (n • S - n • a)) (y i) ((n * δ) • a) (F.of ((n * δ) • a) σ) := by
      obtain ⟨t, k, e⟩ := exists_of (deg i ▸ (y i).mem)
      refine ⟨F.of (n • a + (n * δ) • a) (σ * t), by convert of_mem (F := F) (n • a + (n * δ) • a) (σ * t) using 2; rw [deg]; change _ - (n • S - n • a) = _; abel, ?_⟩
      rw [((y i).central _).eq, ← e, ← of_mul narrow k rfl]
      exact (of_mul (g' := n • S - n • a) (low t k) (F.one (sub_nonneg.2 (nsmul_le_nsmul_right up n))) (by abel)).symm.trans (congrArg _ (mul_one _))
    have loss := Finset.sum_le_sum fun k (m : k ∈ Finset.range (d + 1)) => lossAt_le o ((Nat.mul_le_mul_right _ (Finset.mem_range_succ_iff.1 m)).trans rows) (of_mem ((n * δ) • a) σ)
      (by rw [IsAction.hom_of _ narrow]; exact ((Module.End.isUnit_iff _).1 (inv.map w)).1) (eqn F ((n * δ) • a)).x
    simp only [mul_smul _ (6 * b), Finset.sum_add_distrib, ← loss_eq_sum, Finset.sum_const, Finset.card_range] at loss
    have lin := thin (g := (n * δ) • a) (F.one (smul_nonneg (a := n * δ) (by positivity) (near.nef ma).2)) (3 * b * δ) (by positivity) half
      (((da.smul (by positivity : 0 ≤ n * δ)).of_le da.nef (mul_le_mul_of_nonneg_right cast pδ)).congr (by module) rfl)
    rw [← size_polar, ← size_polar] at lin
    have little : 3 * b * δ * Transport.size (F.axes p).h E ≤ (d + 1) * (c + 1 + (d + 1) * c) * η := by
      grw [size]
      calc _ = (d + 1) * (3 * b * δ * c + 3 * b * δ * m + (d + 1) * (3 * b * δ * c)) * η := by push_cast; ring
        _ ≤ _ := by grw [small, half.trans one_half_lt_one, one_mul]
    grw [little] at lin
    replace lin := (size_le nef (K := 6 * b) (a := (6 * b) • (F.axes p).h) ((Dom.refl (nsmul_mem nef (6 * b))).congr (by module) rfl) _).trans (mul_le_mul_of_nonneg_left lin c₂.le)
    rw [Robustness.Hodge.size_res] at lin
    grw [row_le (nsmul_mem nef (6 * b)) (K := 1) (by simpa only [Nat.cast_one, one_smul] using dom' da), Robustness.Hodge.size_res,
      Robustness.Hodge.loss_le_of_divides no (of_mem ..) ((dom (t := 2 * n) (((dS.sub da).smul one_half_pos.le).congr (by module) rfl) (by positivity) (by linarith)).congr rfl
        (by change _ = n • S - n • a; module)) (dom da (by positivity) (by nlinarith [n.cast_nonneg (α := ℝ)])) (fun i => ⟨deg i ▸ dom' dS, divides i⟩), loss.trans (add_le_add lin le_rfl),
      NNReal.coe_mul C, ← big]
    exact le_of_eq (by push_cast [nsmul_eq_mul]; ring)
  refine ⟨E, f, o.mono first (by gcongr; exact le_add_left le), fun {a n} ⟨ma, da, S, mS, dS, u, v⟩ l => ?_, fun {γ} z => ?_⟩
  · have le₁ : (η : ℝ≥0∞) ≤ ↑(C * η) := ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' one)
    rw [add_mul, add_mul]
    exact (row_of_rounds (o.mono first (mul_le_mul_left le η)) l).move o.1 ⟨act_eqn (sub_nonneg.2 (nsmul_le_nsmul_right v n)), act_eqn (sub_nonneg.2 (nsmul_le_nsmul_right u n))⟩
      ((add_sub_cancel ..).trans (add_sub_cancel ..).symm) (main (a := (F.axes p).h) new mS (((Dom.refl nef).congr (one_smul ℝ _).symm rfl).of_le nef (by simp)) dS v l) (main ma mS da dS u l)
      ⟨(s.close near new ma (by omega)).trans le₁, (s.close near ma new (by omega)).trans le₁⟩ (clean (F.rich p) (o.mono window le_rfl) (nsmul_mem (show a ∈ (F.rich p).nef from (near.nef ma).1) n)
        (by convert ((da.smul n.cast_nonneg).of_le da.nef (Nat.cast_le.2 l)).2 using 1; module))
  obtain ⟨k, pos, dom⟩ := ((eventually_gt_atTop 0).and ((IsAmple.polar (A := F.rich p)).eventually γ)).exists
  have t : Tendsto (· * k) (𝓝[>] 0) (𝓝 0) := ((continuous_mul_const k).tendsto' 0 0 (zero_mul k)).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun _ => FinPart.norm_nonneg _) ?_ (by simpa using (t.mul_const ‖E‖).const_mul (M : ℝ))
  filter_upwards [eventually_mem_nhdsWithin, t.eventually_lt_const one_half_pos] with θ (u : 0 < θ) l
  exact thin (z θ u) _ (mul_pos u pos).le l (mul_smul θ k (F.axes p).h ▸ dom.smul u.le)

end FormsAsCovers.Summit.Diagonal.LatticeTranslates
