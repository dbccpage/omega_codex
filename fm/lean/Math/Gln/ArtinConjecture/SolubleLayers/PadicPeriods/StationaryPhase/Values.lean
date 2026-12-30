import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.BanachRingSums
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.AnalyticFunctions
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscSeries

open Filter Topology
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.Val
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] {B : Boundary p C} {σ : Type} [Fintype σ]

variable (B) in
structure Gens where
  s : Finset C
  int : ∀ c ∈ s, B.j.IsIntegralElem c

namespace Gens
variable (S : Gens B)

def O : Subring C := Subring.closure (Set.range B.j ∪ S.s)

theorem mem_O {x : C} (h : x ∈ S.O) : algebraMap C B.F x ∈ B.O S.s := by
  refine (Subring.closure_le (t := (B.O S.s).comap (algebraMap C B.F))).2 ?_ h
  rintro y (⟨y, rfl⟩ | h)
  · exact Subring.subset_closure (R := B.F) (.inl ⟨_, B.witt_map_eq_algebraMap y⟩)
  · exact Subring.subset_closure (R := B.F) (.inr ⟨y, h, rfl⟩)

theorem norm_le (x : S.O) : ‖(x : C)‖ ≤ 1 := by simpa using B.norm_O S.int (S.mem_O x.2)

theorem bdd (a : MvPowerSeries σ S.O) : Bdd (a.map S.O.subtype) := ⟨1, fun _ => S.norm_le _⟩

theorem _root_.ArtinSoluble.P.Phase.Val.ev_one (χ : Chars p σ) : ev (1 : MvPowerSeries σ C) χ = 1 := by
  simpa [Disc.mon] using Disc.ev_monomial 0 (1 : C) χ

def at' (χ : Chars p σ) : MvPowerSeries σ S.O →+* C where
  toFun a := ev (a.map S.O.subtype) χ
  map_zero' := by simp [Disc.ev_eq]
  map_one' := by rw [map_one, Val.ev_one]
  map_add' a b := by rw [map_add, Disc.add_ev (S.bdd a) (S.bdd b)]
  map_mul' a b := by rw [map_mul, Disc.mul_ev (S.bdd a) (S.bdd b)]

theorem hasSum_at (χ : Chars p σ) (a : MvPowerSeries σ S.O) : HasSum (fun m => (a.coeff m : S.O) * Disc.mon C χ m) (S.at' χ a) :=
  Disc.hasSum_ev (S.bdd a) χ

@[simp] theorem at_C (χ : Chars p σ) (c : S.O) : S.at' χ (.C c) = c := by
  simpa [Disc.mon, at'] using Disc.ev_monomial 0 (c : C) χ

theorem exists_group (g : Multiplicative (σ → ℤ_[p])) :
    ∃ a : MvPowerSeries σ S.O, a.constantCoeff = 1 ∧ ∀ χ, S.at' χ a = algebraMap (PadicAlgCl p) C (χ g) := by
  let i : ℤ_[p] →+* C := (algebraMap (PadicAlgCl p) C).comp ((algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom)
  have ni (x) : ‖i x‖ = ‖x‖ := (norm_algebraMap' C _).trans (norm_algebraMap' (PadicAlgCl p) (x : ℚ_[p]))
  let a (g : Multiplicative (σ → ℤ_[p])) : MvPowerSeries σ S.O := fun m =>
    ⟨i (∏ s, mahler (m s) (g.toAdd s)), Subring.subset_closure (.inl (B.padicInt_mem _))⟩
  have ha (g m) : (((a g).coeff m : S.O) : C) = i (∏ s, mahler (m s) (g.toAdd s)) := rfl
  refine ⟨a g, Subtype.ext ((ha g 0).trans (by simp [mahler_apply])), fun χ => ?_⟩
  refine Disc.dense_ofNat.induction_on g (isClosed_eq ?_ ((continuous_algebraMap _ _).comp (Units.continuous_val.comp χ.continuous))) fun n => ?_
  · simp only [← (S.hasSum_at χ _).tsum_eq]
    refine continuous_tsum (fun m => ?_) ((Disc.summable_wt χ).mul_left 1) fun m g => Disc.norm_term_le (S.norm_le _) χ m
    simp only [ha]
    exact ((AddMonoidHomClass.isometry_of_norm i ni).continuous.comp (continuous_finsetProd _ fun s _ =>
      (mahler _).continuous.comp ((continuous_apply s).comp continuous_toAdd))).mul_const _
  · rw [Disc.apply_ofNat]
    refine (Disc.ev_binom n 1 1 (fun m => (ha _ m).trans ?_) χ).trans (by simp)
    simp [Disc.ofNat, mahler_natCast_eq]

variable (σ) in
def I : Ideal (MvPowerSeries σ S.O) where
  carrier := {a | ‖((a.constantCoeff : S.O) : C)‖ ≤ (p : ℝ)⁻¹}
  zero_mem' := by simp
  add_mem' a b := norm_add_le_of_le_ultrametric₄ (V := C) a b
  smul_mem' c a h := by
    change ‖(((c * a).constantCoeff : S.O) : C)‖ ≤ _
    rw [map_mul]; exact nmul (S.norm_le _) h

theorem mem_I {a} : a ∈ S.I σ ↔ ‖((a.constantCoeff : S.O) : C)‖ ≤ (p : ℝ)⁻¹ := Iff.rfl

theorem coeff_le {k : ℕ} {a} (h : a ∈ S.I σ ^ k) : ∀ m, ‖((a.coeff m : S.O) : C)‖ ≤ (p : ℝ)⁻¹ ^ (k - m.degree) := by
  classical
  induction k generalizing a with
  | zero => simp [S.norm_le]
  | succ k ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h (fun a ha b hb m => ?_) fun a b ha hb m => norm_add_le_of_le_ultrametric₄ (ha m) (hb m)
    have hb (m) : ‖((b.coeff m : S.O) : C)‖ ≤ (p : ℝ)⁻¹ ^ (1 - m.degree) := by
      rcases eq_or_ne m 0 with rfl | e
      · simpa using S.mem_I.1 hb
      · rw [show 1 - m.degree = 0 by have := (Finsupp.degree_eq_zero_iff m).not.2 e; omega]; exact S.norm_le _
    rw [MvPowerSeries.coeff_mul]; push_cast
    refine norm_sum_le_of_le_ultrametric (by positivity) fun x hx => (norm_mul_le_of_le (ih ha _) (hb _)).trans ?_
    rw [← pow_add, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, map_add]
    exact pow_le_pow_of_le_one (by positivity) (Nat.cast_inv_le_one p) (by omega)

theorem at_le (χ : Chars p σ) : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ (k : ℕ), ∀ a ∈ S.I σ ^ k, ‖S.at' χ a‖ ≤ η ^ k := by
  obtain ⟨η, η1, h1, h2⟩ := ((eventually_gt_nhds (inv_lt_one_of_one_lt₀ (pR (p := p)))).and
    (eventually_all.2 fun s => eventually_ge_nhds (Disc.coord_lt χ s))).exists_lt
  have η0 : 0 < η := lt_of_le_of_lt (by positivity) h1
  refine ⟨η, η0, η1, fun k => ?_⟩
  induction k with
  | zero => exact fun a _ => Disc.norm_ev_le (fun _ => S.norm_le _) χ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    refine fun a h => Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => by rw [map_add]; exact norm_add_le_of_le_ultrametric₄ ha hb
    rw [map_mul]
    refine norm_mul_le_of_le (ih a ha) (Disc.norm_hasSum_le (S.hasSum_at χ b) η0.le fun m => ?_)
    rcases eq_or_ne m 0 with rfl | e
    · exact nmul' ((S.mem_I.1 hb).trans h1.le) (by simp [Disc.mon])
    obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 e
    exact nmul (S.norm_le _) ((Disc.norm_mon χ m).trans_le ((Disc.prod_le_single (fun _ => by positivity)
      (fun s => pow_le_one₀ (norm_nonneg _) (Disc.coord_lt χ s).le) s).trans
        ((pow_le_of_le_one (norm_nonneg _) (Disc.coord_lt χ s).le hs).trans (h2 s))))

variable (B) in
def _root_.ArtinSoluble.P.Phase.Val.Rb (m : ℕ) : Subring B.F := Subring.closure {y | B.Bounded m {y}}

structure Rep (a : MvPowerSeries σ B.F) (u : Chars p σ × ℕ → C) : Prop where
  int : ∀ μ, a.coeff μ ∈ B.O S.s
  coeff : ∀ μ, ∀ᶠ m in atTop, a.coeff μ ∈ Rb B m
  val : ∀ χ, ∀ᶠ n in atTop, ev a χ ∈ Rb B n ∧ (ev a χ, u (χ, n)) ∈ B.graph n

variable {S} in
theorem Rep.bdd {a : MvPowerSeries σ B.F} {u} (h : S.Rep a u) : Bdd a := ⟨1, fun μ => B.norm_O S.int (h.int μ)⟩

open Classical in
variable (σ) in
def pairs : Subring (MvPowerSeries σ B.F × (Chars p σ × ℕ → C)) where
  carrier := {x | S.Rep x.1 x.2}
  zero_mem' := ⟨by simp, by simp, by simp [Disc.ev_eq, Prod.mk_zero_zero]⟩
  one_mem' := ⟨by simp [MvPowerSeries.coeff_one, ite_mem], by simp [MvPowerSeries.coeff_one, ite_mem], by simp [Val.ev_one, Prod.mk_one_one]⟩
  neg_mem' {x} h := ⟨fun μ => neg_mem (h.int μ), fun μ => (h.coeff μ).mono fun _ => neg_mem, fun χ => (h.val χ).mono fun n h => by
    rw [show ev (-x).1 χ = -ev x.1 χ by simp [Disc.ev_eq, tsum_neg]]; exact ⟨neg_mem h.1, neg_mem h.2⟩⟩
  add_mem' h k := ⟨fun μ => add_mem (h.int μ) (k.int μ), fun μ => ((h.coeff μ).and (k.coeff μ)).mono fun _ h => add_mem h.1 h.2,
    fun χ => ((h.val χ).and (k.val χ)).mono fun n e => by
      rw [Prod.fst_add, Disc.add_ev h.bdd k.bdd]; exact ⟨add_mem e.1.1 e.2.1, add_mem e.1.2 e.2.2⟩⟩
  mul_mem' h k := by
    refine ⟨fun μ => ?_, fun μ => ?_, fun χ => ((h.val χ).and (k.val χ)).mono fun n e => ?_⟩ <;> rw [Prod.fst_mul]
    · rw [MvPowerSeries.coeff_mul]; exact sum_mem fun _ _ => mul_mem (h.int _) (k.int _)
    · rw [MvPowerSeries.coeff_mul]
      filter_upwards [(eventually_all_finset (Finset.HasAntidiagonal.antidiagonal μ)).2 fun x _ => (h.coeff x.1).and (k.coeff x.2)] with m H
      exact sum_mem fun x hx => mul_mem (H x hx).1 (H x hx).2
    · rw [Disc.mul_ev h.bdd k.bdd]; exact ⟨mul_mem e.1.1 e.2.1, mul_mem e.1.2 e.2.2⟩

def Fam {α : Type} (u : α → Chars p σ × ℕ → C) : Prop :=
  ∃ a : α → MvPowerSeries σ B.F, (∀ i, S.Rep (a i) (u i)) ∧ (∀ μ, ∀ᶠ m in atTop, B.Null m fun i => (a i).coeff μ) ∧
    ∀ χ : Chars p σ, ∀ᶠ m in atTop, B.Null m (fun i => ev (a i) χ) ∧ ∀ i, (ev (a i) χ, u i (χ, m)) ∈ B.graph m

variable {S} in
theorem Fam.sum {α ι : Type} [Fintype ι] (c : ι → S.pairs σ) {u : ι → α → Chars p σ × ℕ → C} (h : ∀ i, S.Fam (u i)) :
    S.Fam fun a => ∑ i, (c i).1.2 * u i a := by
  classical
  choose x h1 h2 h3 using h
  refine ⟨fun a => ∑ i, (c i).1.1 * x i a, fun a => ?_, fun μ => ?_, fun χ => ?_⟩
  · have : S.Rep _ _ := (S.pairs σ).sum_mem (t := .univ) fun i _ => mul_mem (c i).2 (show (x i a, u i a) ∈ S.pairs σ from h1 i a)
    simpa [Prod.fst_sum, Prod.snd_sum] using this
  · filter_upwards [(eventually_all_finset (Finset.univ ×ˢ Finset.HasAntidiagonal.antidiagonal μ)).2 fun e _ => ((c e.1).2.coeff e.2.1).and (h2 e.1 e.2.2)] with m H
    simpa only [map_sum, MvPowerSeries.coeff_mul, Finset.sum_product] using B.null_sum _ _ _ (fun e h => (H e h).1) fun e h => (H e h).2
  · filter_upwards [eventually_all.2 fun i => ((c i).2.val χ).and (h3 i χ)] with m H
    have b (a i) : Bdd ((c i).1.1 * x i a) := Rep.bdd ((S.pairs σ).mul_mem (c i).2 (show (x i a, u i a) ∈ S.pairs σ from h1 i a))
    simp only [Disc.ev_sum _ (b _), Disc.mul_ev (Rep.bdd (c _).2) (h1 _ _).bdd]
    refine ⟨B.null_sum _ _ _ (fun i _ => (H i).1.1) fun i _ => (H i).2.1, fun a => ?_⟩
    rw [Finset.sum_apply, prod_mk_sum]
    exact sum_mem fun i _ => mul_mem (H i).1.2 ((H i).2.2 a)

theorem fam_tsum {m : ℕ} (R : B.Banach m) {ω α : Type} {deg : ω → ℕ} (hdeg : Tendsto deg cofinite atTop) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (y : ω → MvPowerSeries σ S.O) (hy : ∀ w, y w ∈ S.I σ ^ deg w) (c : α → ω → R.R) {δ : α → ℝ}
    (hδ : Tendsto δ cofinite (𝓝 0)) (hc : ∀ a w, ‖c a w‖ ≤ δ a * Λ ^ deg w) :
    S.Fam fun a x => ∑' w, S.at' x.1 (y w) * B.ιW x.2 (R.incl (c a w)) := by
  have q0 := inv_pos.2 (pR0 (p := p))
  have q1 := inv_lt_one_of_one_lt₀ (pR (p := p))
  let b (a w) : MvPowerSeries σ B.F := fun μ => (((y w).coeff μ : S.O) : C) • B.wit (R.incl (c a w))
  have hb (a w μ) : (b a w).coeff μ = algebraMap C B.F ((y w).coeff μ : S.O) * B.wit (R.incl (c a w)) := Algebra.smul_def _ _
  have bO (a w μ) : (b a w).coeff μ ∈ B.O S.s := hb a w μ ▸ mul_mem (S.mem_O (Subtype.prop _)) (Subring.subset_closure (.inl ⟨_, rfl⟩))
  let x (a) : MvPowerSeries σ B.F := fun μ => ∑' w, (b a w).coeff μ
  have dg (μ : σ →₀ ℕ) := (tendsto_sub_atTop_nat μ.degree).comp hdeg
  have su (a μ) : HasSum (fun w => (b a w).coeff μ) ((x a).coeff μ) :=
    (summable_of_le ((tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).comp (dg μ)) fun w => by
      rw [hb]; exact nmul' ((norm_algebraMap' _ _).trans_le (S.coeff_le (hy w) μ)) (B.norm_witt_le_one _)).hasSum
  have e (a χ) : ev (x a) χ = ∑' w, S.at' χ (y w) • B.wit (R.incl (c a w)) := by
    rw [← (Disc.hasSum_ev_of_coeff zero_le_one (fun w μ => B.norm_O S.int (bO a w μ)) (su a) χ).tsum_eq]
    refine tsum_congr fun w => ?_
    rw [← ((S.hasSum_at χ (y w)).smul_const _).tsum_eq, Disc.ev_eq]
    refine tsum_congr fun μ => ?_
    simp only [hb, Algebra.smul_def, map_mul, Disc.mon, map_prod, map_pow, ← IsScalarTower.algebraMap_apply]; ring
  have h1 (μ) := B.sum_dagger R S.int _ (dg μ) q0 q1 hΛ (fun w => ((y w).coeff μ : S.O)) (fun w => ⟨Subtype.prop _, S.coeff_le (hy w) μ⟩) c
    (δ · * Λ ^ μ.degree) (by simpa using hδ.mul_const (Λ ^ μ.degree)) fun a w => (hc a w).trans (by
      have := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hc a w)) (by positivity)
      rw [mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ le_add_tsub) this)
  have h2 (χ) : ∀ᶠ n in atTop, B.Null n (fun a => ev (x a) χ) ∧
      ∀ a, (ev (x a) χ, ∑' w, S.at' χ (y w) * B.ιW n (R.incl (c a w))) ∈ B.graph n := by
    classical
    obtain ⟨η, η0, η1, H⟩ := S.at_le χ
    let S' : Gens B := ⟨S.s ∪ .image (fun i => algebraMap _ C (coord χ i)) .univ, Finset.forall_mem_union.2
      ⟨S.int, Finset.forall_mem_image.2 fun i _ => B.isIntegralElem_of_norm_le (Disc.coord_lt χ i).le⟩⟩
    simp only [e]
    refine B.sum_dagger R S'.int _ hdeg η0 η1 hΛ _ (fun w => ⟨?_, H _ _ (hy w)⟩) c δ hδ hc
    rw [← (S.hasSum_at χ _).tsum_eq]
    obtain ⟨ι, _, e, o, -, sp⟩ := Bdry.exists_lattice S'.int
    refine tsum_mem (o.isClosed (Bdry.emb_boundary_j B) S'.O (fun x => Subring.subset_closure (.inl ⟨x, rfl⟩)) sp) fun μ => mul_mem (Subring.closure_mono (Set.union_subset_union_right _ (by simp [S'])) ((y w).coeff μ).2) ?_
    simp only [Disc.mon, map_prod, map_pow]
    exact prod_mem fun i _ => pow_mem (Subring.subset_closure (.inr (by simp [S']))) _
  have mem {m} {z : α → B.F} (h : B.Null m z) (a) : z a ∈ Rb B m :=
    let ⟨c, M, u, v⟩ := h.1
    Subring.subset_closure ⟨c, M, u, Set.singleton_subset_iff.2 (v ⟨a, rfl⟩)⟩
  exact ⟨x, fun a => ⟨fun μ => tsum_mem (B.isClosed_O S.int) (bO a · μ), fun μ => (h1 μ).mono fun _ h => mem h.1 a,
    fun χ => (h2 χ).mono fun _ h => ⟨mem h.1 a, h.2 a⟩⟩, fun μ => (h1 μ).mono fun _ h => h.1, h2⟩

variable {S} in
theorem Fam.pair {u : Chars p σ × ℕ → C} (h : S.Fam fun _ : Unit => u) : ∃ x : S.pairs σ, x.1.2 = u :=
  let ⟨a, h, _⟩ := h; ⟨⟨(a (), u), h ()⟩, rfl⟩

theorem exists_pair (y : MvPowerSeries σ S.O) (t : B.T) : ∃ x : S.pairs σ, x.1.2 = fun x => S.at' x.1 y * B.tm x.2 t := by
  obtain ⟨R⟩ := B.nonempty_banach 0
  have := S.fam_tsum R (ω := Unit) (α := Unit) (deg := 0) (by simp) le_rfl (fun _ => y) (by simp) (fun _ _ => R.τ.tm t)
    (δ := fun _ => ‖R.τ.tm t‖) (by simp) (by simp)
  simp only [← R.ι_eq _ (Nat.zero_le _), R.iota_teichmuller, tsum_fintype, Fintype.sum_unique] at this
  exact this.pair

end Gens
end
end ArtinSoluble.P.Phase.Val
