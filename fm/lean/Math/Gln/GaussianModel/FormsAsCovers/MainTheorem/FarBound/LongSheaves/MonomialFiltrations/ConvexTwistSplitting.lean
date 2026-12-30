import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.MonomialsThroughHulls
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.DivisorTransfer

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Supply

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit Filter Topology Diagonal Finset
open Diagonal.LatticeTranslates (spanned_le mem_spanned spanned_keeps spanned_mono sec_le)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open Wide (acting)
open Second (large_smul)
open Fibres.Finer (sec_congr)
open scoped Pointwise

variable {P E : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {N : Native X} {a b w z A D R U W : P → ℝ} {S T : Set X.self.Ring} {V : N.Sub} {c : ℝ}

variable (X D) in
def centralSections : Set X.self.Ring := {s | s ∈ Subring.center X.self.Ring ∧ s ∈ X.self.all.sec D}

theorem centralSections_mono (l : D ≤ U) : centralSections X D ⊆ centralSections X U := fun _ => And.imp_right (sec_le l)

variable (S V) in
abbrev multiples : N.Sub := ⨆ s ∈ S, V.map (acting N s)

theorem exists_room (cv : IsConvex U) (large : IsLarge U) (k : IsConvex W) : ∃ c > (0 : ℝ), ∃ w ∈ Set.Icc 0 U, IsConvex w ∧ IsConvex (w - c • W) := by
  obtain ⟨M, le⟩ := Divisors.exists_le k
  obtain ⟨t, big, p⟩ := ((large.eventually_le (isConvex_smul Divisors.majorant_mem |M|)).and (eventually_gt_atTop 0)).exists
  have bound q := abs_le.1 ((le q).trans ((mul_le_mul_of_nonneg_right (le_abs_self M) (Divisors.majorant_pos q).le).trans (big q)))
  exact ⟨(2 * t)⁻¹, by positivity, (2 * t)⁻¹ • (W + t • U), ⟨smul_nonneg (by positivity) fun q => neg_le_iff_add_nonneg.1 (bound q).1,
    (inv_smul_le_iff_of_pos (by positivity)).2 (by rw [two_mul, add_smul]; exact add_le_add (bound · |>.2) le_rfl)⟩,
    isConvex_smul (isConvex_add₂ k (isConvex_smul cv t)) _, isConvex_congr (isConvex_smul (isConvex_smul cv t) (2 * t)⁻¹)⟩

variable (X) in
theorem exists_steady (cv : IsConvex W) : ∃ x : Fin (d + 1) → X.self.Ring, (∀ i, x i ∈ centralSections X W) ∧ ∀ ⦃D s⦄, IsConvex D → s ∈ X.self.wide.sec (D + (d + 1) • W) →
    ∃ b : _ → X.self.flat.Fn, (∀ i, b i ∈ X.self.wide.sec (D + d • W)) ∧ ∑ i, X.self.steady (x i) * b i = s := by
  obtain ⟨x, chart, mem, -⟩ := X.self.all.params cv
  refine ⟨(x ·), fun i => ⟨(x i).2, mem i⟩, fun D s k m => ?_⟩
  obtain ⟨b, m, e⟩ := Model.Over.koszul_wide (c := fun S => if S = univ then s else 0) chart cv k
    (fun S => by split_ifs with e; exacts [sec_congr (F := X.self.wide) m (by rw [e, card_fin] <;> module), zero_mem _])
    (funext fun S => sum_eq_zero fun i _ => by simp [show S.erase i ≠ univ from fun e => by simpa using e.ge (mem_univ i)])
  exact ⟨fun i => RamanujanBound.Koszul.sign i univ • b (univ.erase i), fun i => zsmul_mem (sec_congr (F := X.self.wide) (m (univ.erase i))
    (by rw [card_erase_of_mem (mem_univ i), card_fin, Nat.add_sub_cancel] <;> module)) _, (sum_congr rfl fun _ _ => mul_smul_comm ..).trans ((congrFun e univ).trans (by simp))⟩

variable [NeZero d] (L : N.Limit)

theorem map_steady {s} (m : s ∈ Subring.center X.self.Ring) : (L.hull V D).map (L.w (X.self.steady s)) = L.hull (V.map (acting N s)) D :=
  L.map_hull (fun _ => ((Model.Over.steadyCenter (Y := X.self) ⟨s, m⟩).2.comm _).map L.w) (L.map (X.self.fn s))

theorem hull_multiples (few : S.Finite) (sub : S ⊆ centralSections X A) : L.hull (multiples S V) D ≤ L.hull V (D + A) := by
  obtain ⟨S, rfl⟩ := few.exists_finset_coe
  exact (L.hull_mono (S.sup_eq_iSup _).ge).trans <| sup_induction (p := (L.hull · D ≤ _)) ((Double.hull_bot L).trans_le bot_le) (fun _ x _ y => (Double.hull_sup L).trans_le (sup_le x y))
    fun s m => (map_steady L (sub m).1).ge.trans (Submodule.map_le_iff_le_comap.2 (spanned_keeps (sec_congr (F := X.self.wide) (Model.Over.steady_mem (sub m).2))))

variable (S A w) in
def Splits : Prop := ∀ ⦃N : Native X⦄ (L : N.Limit) (V : N.Sub) ⦃D⦄, IsConvex (D - w) → L.hull V (D + A) ≤ L.hull (multiples S V) D

variable (X) in
theorem exists_splits (cv : IsConvex A) (pos : 0 < c) : ∃ S ⊆ centralSections X A, S.Finite ∧ Splits (c • A) A S := by
  obtain ⟨n, z, large⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (d / c))).exists
  replace z : (0 : ℝ) < n := mod_cast z
  obtain ⟨W, k, rfl⟩ : ∃ W, IsConvex W ∧ n • W = A := ⟨_, isConvex_smul cv (n : ℝ)⁻¹, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ z.ne']⟩
  suffices ∀ n : ℕ, ∃ S ⊆ centralSections X (n • W), S.Finite ∧ Splits (d • W) (n • W) S from (this n).imp fun S => .imp_right <| .imp_right fun h _ L V _ room =>
    h L V (isConvex_congr (isConvex_add₂ room (isConvex_smul k _ (sub_nonneg.2 ((div_le_iff₀ pos).1 large)))))
  obtain ⟨x, mem, sum⟩ := exists_steady X k
  refine Nat.rec ⟨{1}, Set.singleton_subset_iff.2 ⟨one_mem _, X.self.all.one (by simp)⟩, by simp, fun _ L V D _ => by simp [multiples, Module.End.one_eq_id]⟩
    fun n ⟨S, sub, few, h⟩ => ⟨S * .range x, Set.mul_subset_iff.2 fun s m => Set.forall_mem_range.2 fun i => ⟨mul_mem (sub m).1 (mem i).1,
      sec_congr (X.self.all.mul (sub m).2 (mem i).2) (succ_nsmul ..).symm⟩, few.mul (Set.finite_range x), fun N L V D room => spanned_le fun s m v o => ?_⟩
  obtain ⟨b, each, rfl⟩ := sum (isConvex_add₂ room (isConvex_nsmul k n)) (sec_congr m (by rw [succ_nsmul W n]; module))
  rw [map_sum, LinearMap.sum_apply]
  refine sum_mem fun i _ => L.hull_mono (iSup₂_le fun s m => le_iSup₂_of_le (s * x i) (Set.mul_mem_mul (s := S) m (Set.mem_range_self (f := x) i)) (Wide.map_mul_eq (y := acting N) ..).ge) (h L (V.map (acting N (x i))) room ?_)
  rw [map_mul]; exact (map_steady L (mem i).1).le ⟨_, mem_spanned (sec_congr (each i)) o, rfl⟩

theorem Splits.roomy (h : Splits w A S) (cv : IsConvex (a - w)) : Splits a A S := fun _ L V _ k => h L V (isConvex_congr (isConvex_add₂ k cv))

variable (X) in
theorem exists_narrow (cv : IsConvex U) (large : IsLarge U) (k : IsConvex A) : ∃ w ∈ Set.Icc 0 U, IsConvex w ∧ ∃ S ⊆ centralSections X A, S.Finite ∧ Splits w A S :=
  let ⟨_, p, w, i, x, y⟩ := exists_room cv large k
  ⟨w, i, x, (exists_splits X k p).imp fun _ => .imp_right <| .imp_right (·.roomy y)⟩

theorem hull_skoda (x : IsConvex U) (y : IsConvex W) (room : IsConvex (D - d • (U ⊔ W))) : L.hull V (D + U ⊔ W) ≤ L.hull V (D + U) ⊔ L.hull V (D + W) := spanned_le fun s m v o => by
  obtain ⟨a, p, b, q, rfl⟩ := Fibres.Finer.skoda_one (F := X.self.wide) rfl room x y (sec_congr m)
  rw [map_add]; exact Submodule.add_mem_sup (mem_spanned (sec_congr p) o) (mem_spanned (sec_congr q) o)

theorem hull_steps (cv : IsConvex A ∧ IsConvex z ∧ IsConvex b ∧ IsConvex R) (le : A + b ≤ (z + b) ⊔ (A + R)) (top : A ⊔ z ≤ U ∧ R ≤ b) (i j : ℕ)
    (room : IsConvex (D - d • ((z + b) ⊔ (A + R)))) : L.hull V (D + (i • A + j • b)) ≤ L.hull V (D + (i • z + j • b)) ⊔ L.hull V (D + (i • U + j • R)) := by
  obtain ⟨high, more⟩ := sup_le_iff.1 top.1
  induction i generalizing j D with
  | zero => simp only [zero_smul]; exact le_sup_left
  | succ i first =>
    induction j generalizing D with
    | zero => exact le_sup_of_le_right (spanned_mono (by grw [zero_smul, zero_smul, high]))
    | succ j second =>
      refine (spanned_mono (le_of_eq_of_le (by module) (add_le_add le_rfl le))).trans ((hull_skoda L (D := D + (i • A + j • b)) (isConvex_add₂ cv.2.1 cv.2.2.1) (isConvex_add₂ cv.1 cv.2.2.2)
        (isConvex_congr (isConvex_add₂ room (isConvex_add₂ (isConvex_nsmul cv.1 i) (isConvex_nsmul cv.2.2.1 j))))).trans (sup_le ?_ ?_))
      · exact (congrArg (L.hull V) (by module)).trans_le ((first (D := D + z) (j + 1) (isConvex_congr (isConvex_add₂ room cv.2.1))).trans (sup_le_sup (congrArg (L.hull V) (by module)).le
          (spanned_mono (sub_nonneg.1 ((sub_nonneg.2 more).trans_eq (by module))))))
      exact (congrArg (L.hull V) (by module)).trans_le ((second (D := D + R) (isConvex_congr (isConvex_add₂ room cv.2.2.2))).trans (sup_le_sup
        (spanned_mono (sub_nonneg.1 ((sub_nonneg.2 top.2).trans_eq (by module)))) (congrArg (L.hull V) (by module)).le))

theorem Splits.exists_deep (h : Splits a (z + R⁺) S) (cv : IsConvex a ∧ IsConvex A ∧ IsConvex z ∧ IsConvex R ∧ IsConvex U) (large : IsLarge U) (le : A + R⁺ ≤ (z + R⁺) ⊔ (A + R)) :
    ∃ w ∈ Set.Icc 0 U, IsConvex w ∧ ∃ T ⊆ centralSections X (A ⊔ z + R), T.Finite ∧ Splits (a + w) A (S ∪ T) := by
  obtain ⟨ca, cA, cz, cR, cU⟩ := cv
  have cb : IsConvex R⁺ := Divisors.sup_mem cR Wild.Base.convex_zero
  have cW : IsConvex ((z + R⁺) ⊔ (A + R)) := Divisors.sup_mem (isConvex_add₂ cz cb) (isConvex_add₂ cA cR)
  have half := large_smul (c := 2⁻¹) (by simp) large
  obtain ⟨⟨c, pos, u, i, cu, room⟩, w, j, cw, T, sub, few, split⟩ := And.intro (exists_room (isConvex_smul cU 2⁻¹) half cW) (exists_narrow X (isConvex_smul cU 2⁻¹) half (Divisors.sup_mem cA cz |> (isConvex_add₂ · cR)))
  refine ⟨u + w, ⟨add_nonneg i.1 j.1, (add_le_add i.2 j.2).trans_eq (by module)⟩, isConvex_add₂ cu cw, T, sub, few, fun N L V D k => ?_⟩
  obtain ⟨n, p, large⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (d / c))).exists
  replace p : (0 : ℝ) < n := mod_cast p
  have q := (inv_pos.2 p).le
  have sup (x y : P → ℝ) : (n : ℝ)⁻¹ • x ⊔ (n : ℝ)⁻¹ • y = (n : ℝ)⁻¹ • (x ⊔ y) := funext fun _ => (mul_max_of_nonneg _ _ q).symm
  have steps := hull_steps L (V := V) (D := D) ⟨isConvex_smul cA _ q, isConvex_smul cz _ q, isConvex_smul cb _ q, isConvex_smul cR _ q⟩ (by simpa only [← smul_add, sup] using smul_le_smul_of_nonneg_left le q)
    ⟨(sup ..).le, smul_le_smul_of_nonneg_left (le_posPart R) q⟩ n n
    (by simp only [← smul_add, sup]; exact isConvex_congr (isConvex_add₂ (isConvex_add₂ (isConvex_add₂ k (isConvex_add₂ ca cw)) room) (isConvex_smul cW _ (sub_nonneg.2 ((div_le_comm₀ pos p).1 large)))))
  simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ p.ne'] at steps
  exact (spanned_mono (add_le_add le_rfl (le_add_of_nonneg_right (posPart_nonneg R)))).trans (steps.trans (sup_le
    ((h L V (isConvex_congr (isConvex_add₂ k (isConvex_add₂ cu cw)))).trans (L.hull_mono (biSup_mono fun _ => .inl))) ((split L V (isConvex_congr (isConvex_add₂ k (isConvex_add₂ ca cu)))).trans (L.hull_mono (biSup_mono fun _ => .inr)))))

theorem exists_monomials [AddCommGroup E] [Module ℚ E] {μ : Torus E X} {Ω} (poly : μ.IsPolytope A Ω) (up : 0 ≤ A) (pos : 0 < c) :
    ∃ S ⊆ Double.monomial μ '' Ω, S.Finite ∧ 1 ∈ S ∧ S ⊆ centralSections X A ∧ Splits (c • A) A S :=
  (Double.exists_split (h := ⟨A, poly.convex⟩) (g := (Summit.convex P).polar _) poly up pos).imp fun _ => .imp_right fun h => ⟨h.1.finite, h.1.one, h.1.le, h.2⟩

theorem hull_lattice {h : (Summit.convex P).Convex} {Z : Deg h → N.Sub} (k : N.Lattice Z) (pos : 0 < c) (room : IsConvex (b - c • h.1)) {e : Deg h} (cv : IsConvex e.1) (x) :
    L.hull (Z x) (b + e.1) ≤ L.hull (Z (x + e)) b := by
  obtain ⟨t, dom, p⟩ := (((Transport.IsAmple.polar (A := X.self.all.rich h)).eventually e).and (eventually_gt_atTop 0)).exists
  obtain ⟨S, sub, -, split⟩ := exists_splits X cv (div_pos pos p)
  have less : IsConvex (t • h.1 - e.1) := dom.2
  exact (split L _ (isConvex_congr (isConvex_add₂ room (isConvex_smul less (c / t))) (by match_scalars <;> field_simp; ring))).trans
    (L.hull_mono (iSup₂_le fun s m => Submodule.map_le_iff_le_comap.2 (k.maps s (by simpa using (sub m).2))))

end FormsAsCovers.Summit.Far.Supply
