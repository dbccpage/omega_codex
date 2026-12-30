import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.ApproximateCommutation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.DefectRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NearbyPolarisationRegularity

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Tame

open CategoryTheory Limits RamanujanBound GenericFibreTheory.Rational Filter Topology Finset Transport Robustness.Ranks Robustness.Hodge Tests.Filtration
open Grand.Limit (Divisors IsConvex)
open Grand.Variety (late)
open _root_.FormsAsCovers.Summit.Near (EvenSiteBaseChange)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {P α β : Type} [Fintype α] [Fintype β] [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y}
  {S : GrMod (Y.all.deg H) (Spaces 𝕋.base.Cᵐᵒᵖ)} {a b c g k u o : Deg H} {η ρ : ℝ} {𝒞 : Set (Deg H)} {i j : ℕ}

theorem of_comb {x : α → Y.Ring} (m : ∀ i, x i ∈ Y.all.sec g) (z : α → ℤ) : ∑ i, z i • x i ∈ Y.all.sec g ∧ Y.all.of g (∑ i, z i • x i) = ∑ i, z i • Y.all.of g (x i) :=
  ⟨sum_mem fun i _ => zsmul_mem (m i) _, (of_sum fun i _ => zsmul_mem (m i) _).trans (sum_congr rfl fun i _ =>
    map_zsmul (AddMonoidHom.mk' (fun s : Y.all.sec g => Y.all.of g s) fun s t => of_add s.2 t.2) (z i) ⟨_, m i⟩)⟩

theorem of_central {x : Subring.center Y.Ring} (_ : x.1 ∈ Y.all.sec g) (y) : Commute (Y.all.of g x) y := (Subring.mem_center_iff.1 (Y.all.cen g x).2 y).symm

theorem exists_coef (U T : Finset (Fin (d + 1))) : ∃ z : _ → ℤ, ∀ {B : Type} [Ring B] (x : _ → Subring.center B), (Koszul.coef x U T).1 = ∑ i, z i • (x i).1 :=
  ⟨fun i => if i ∈ U then if U.erase i = T then Koszul.sign i U else 0 else 0, fun x => by simp [Koszul.coef, ite_smul, apply_ite Subtype.val, Units.smul_def]⟩

variable {Γ : GrMod (𝕋.base.flat.all.deg H) (Spaces 𝕋.base.flat.Cᵐᵒᵖ)} {W : Deg H → Spaces 𝕋.base.flat.Cᵐᵒᵖ} {φ : ∀ c, Γ.obj c ⟶ W c} {G : Deg H → Deg H → ℝ → Prop}

open GaussianFoundations QuaternionForms Grand Grand.Variety Model Model.Over _root_.FormsAsCovers.Summit.Near in
theorem IsCover.exists_axes (cov : IsCover S Γ u o 𝒞 η G φ) (pos : 0 < η) (am : IsAmple (Y.all.rich H) g) (nef : IsConvex u.1) (weak : ∃ c > (0 : ℝ), c • X.weak ≤ u)
    (u0 : 0 ≤ u.1) : ∃ (𝔸 : Axes (𝕋.base.flat.all.deg H) d) (𝔹 : ℕ → Axes (Y.all.deg H) d), 𝔸.h = g ∧
      (∀ᶠ n in late, (𝔹 n).h = g + u ∧ ∀ w ∈ Y.all.deg H ((d + 1) • g), Y.all.of (u + u) 1 * w ∈ Ideal.span (.range (𝔹 n).x)) ∧
      ∀ {a b}, a ∈ 𝒞 → b ∈ 𝒞 → b - a = g → ∀ {α β : Type} [Fintype α] [Fintype β] (z : α → β → _ → ℤ), ∀ᶠ n in late,
        blockMatrixRank (fun i j => S.act (a + o) (b + o + u) (∑ l, z i j l • (𝔹 n).x l)) ≤
          blockMatrixRank (fun i j => Γ.act a b (∑ l, z i j l • 𝔸.x l) ≫ φ b) + Fintype.card α * (len (S.obj (a + o)) - rank (φ a) + Fintype.card β * (5 * η)) + η := by
  obtain ⟨Q, q⟩ := X.exists_near am.nef
  choose y N chart t span mem using fun n => 𝕋.exists_slow_chart (q.polytope n)
  obtain ⟨x, eq⟩ : ∃ v : _ → Subring.center 𝕋.base.flat.Ring, ∀ i, (v i).1 = fun n => twice _ (𝕋.change.hom (Y.fn (y n i))) :=
    ⟨fun i => Tests.Tower.scalar (T := 𝕋.base.flat.tower) fun n => ⟨_, map_central (twice _) (map_central 𝕋.change.hom (Subring.mem_center_iff.2
      ((Laurent.UltraPower.mk_surjective late).forall.2 fun s => Commute.map (Subring.mem_center_iff.1 (y n i).2 s) Y.fn)))⟩, fun _ => rfl⟩
  have sec i : (x i).1 ∈ 𝕋.base.flat.all.sec g := eq i ▸ (Tests.Tower.mem_sec (T := 𝕋.base.flat.tower) q).2 (.of_mem (mem · i))
  have all : ∀ᶠ n in late, ∃ 𝔹 : Axes (Y.all.deg H) d, (𝔹.h = g + u ∧ ∀ w ∈ Y.all.deg H ((d + 1) • g), Y.all.of (u + u) 1 * w ∈ Ideal.span (.range 𝔹.x)) ∧
      ∀ i, (y n i).1 ∈ Y.all.sec ↑(g + u) ∧ 𝔹.x i = Y.all.of (g + u) (y n i) := by
    obtain ⟨c, c0, weak⟩ := weak
    obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt one_pos (2 * d + 1 : ℝ)
    filter_upwards [q.lim _ (mul_pos δ0 c0)] with n l
    replace l p : |Q n (X.val n p) - g.1 p| ≤ δ * u.1 p := (l p).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (weak p) δ0.le)
    replace l p := And.intro (abs_le.1 (l p)) (And.intro (mul_le_mul_of_nonneg_right lt.le (u0 p)) (mul_nonneg δ0.le (u0 p)))
    have := d.cast_nonneg (α := ℝ)
    have m i : (y n i).1 ∈ Y.all.sec ↑(g + u) := Y.sec_le (fun p => by simp; nlinarith [l p]) (Y.mem_of_isChart (chart n) i)
    refine ⟨(am.add (g := u) nef).axesOf _ (fun i => of_mem _ (y n i).1) (of_central <| m ·), ⟨rfl, fun w k => ?_⟩, (⟨m ·, rfl⟩)⟩
    obtain ⟨w, hw, rfl⟩ := exists_of k
    obtain ⟨b, n', e⟩ := Summit.Near.exists_sum_chart (D := ((d + 1) * δ) • u.1) (chart n)
      (Divisors.smul_mem (show 0 ≤ (d + 1) * δ by positivity) nef) <| Y.sec_le (fun p => by
        change (d + 1) • g.1 p ≤ (d + 1) * δ * u.1 p + (d + 1) • Q n (X.val n p)
        push_cast [nsmul_eq_mul]; nlinarith [(l p).1.1]) hw
    replace n' i : b i ∈ Y.all.sec ↑(d • g + u) := Y.sec_le (fun p => by simp; nlinarith [l p]) (n' i)
    have deg : g + u + (d • g + u) = u + u + (d + 1) • g := by module
    rw [← of_mul (g := u + u) (Y.all.one (add_nonneg u0 u0)) hw rfl, one_mul, ← e, ← deg, of_sum fun i _ => Y.all.mul (m i) (n' i)]
    exact sum_mem fun i _ => by rw [of_mul (m i) (n' i) rfl, (of_central (m i) _).eq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨𝔹, all⟩ := all.choice
  refine ⟨IsAmple.axesOf (A := 𝕋.base.flat.all.rich H) am _ (fun i => of_mem _ (x i).1) (of_central <| sec ·), 𝔹, rfl, all.mono fun _ => And.left, ?_⟩
  rintro a b ma mb rfl α β _ _ z
  by_contra lt
  refine (cov.blocks ma mb (x := fun i j => ∑ l, z i j l • (x l).1) (y := fun i j n => ∑ l, z i j l • y n l) (fun i j => ⟨(of_comb sec _).1, _, _, q, fun n => ⟨_, t n, fun _ => ?_⟩, ?_⟩)
    ((all.and (Ultrafilter.eventually_not.2 lt)).mono fun n k => And.intro ?_ ((not_le.1 k.2).le.trans_eq ?_))).not_gt ?_
  · simp only [AddSubmonoidClass.coe_finsetSum, AddSubgroupClass.coe_zsmul, map_sum, map_zsmul]; exact sum_mem fun l _ => zsmul_mem (span n l) _
  · refine congrArg 𝕋.base.flat.fn (a₁ := fun n => twice _ (𝕋.change.hom (Y.fn (∑ l, z i j l • y n l).1))) (funext fun n => ?_)
    simp [eq]
  · simpa using fun i j => (of_comb (k.1.2 · |>.1) (z i j)).1
  · simp only [AddSubmonoidClass.coe_finsetSum, AddSubgroupClass.coe_zsmul, (of_comb (k.1.2 · |>.1) _).2, (k.1.2 _).2]
  · simp only [(of_comb sec _).2]; exact lt_add_of_pos_right _ pos

variable (X) in
def DominatedByMultiple (k : Deg H) (j : ℕ) (a : Deg H) : Prop := Dom (X.self.all.rich H) (j • k) a

theorem DominatedByMultiple.add (p : DominatedByMultiple X k i a) (q : DominatedByMultiple X k j b) : DominatedByMultiple X k (i + j) (a + b) := (Dom.add p q).congr

theorem DominatedByMultiple.sub (p : DominatedByMultiple X k i a) (q : DominatedByMultiple X k j b) : DominatedByMultiple X k (i + j) (a - b) := (Dom.sub p q).congr

theorem DominatedByMultiple.smul (p : DominatedByMultiple X k i a) (j : ℕ) : DominatedByMultiple X k (j * i) (j • a) := (Dom.smul p j.cast_nonneg).congr

variable (S) in
def IsWide (k u : Deg H) (ρ η : ℝ) : Prop := ∀ ⦃j a⦄, DominatedByMultiple X k j a → j ≤ 9 * (d + 3) ^ 2 →
  Bijects S u ρ η a ∧ ∀ {g} (am : IsAmple (Y.all.rich H) g), DominatedByMultiple X k 1 g → koszulHomologyLength₃ am.axes S a ≤ η

variable (S) in
structure IsReady (k u o : Deg H) (ρ η : ℝ) : Prop where
  wide : IsWide S k u ρ η
  pos : 0 < η ∧ 0 < ρ
  big : X.IsBig u
  weak : ∃ c > (0 : ℝ), c • X.weak ≤ u
  step : DominatedByMultiple X k 1 u
  origin : DominatedByMultiple X k 1 o

namespace IsReady
variable (w : IsReady S k u o ρ η)
include w

theorem eqn (f : DominatedByMultiple X k j a) (l : j ≤ 9 * (d + 3) ^ 2 := by nlinarith) : isoError (S.act a (a + u) (Y.all.of u 1)) ≤ η :=
  (w.wide f l).1 (Y.all.one w.big.nonneg) (by simp [w.pos.2.le])

theorem chart_koszulDefect_le (am : IsAmple (Y.all.rich H) g) (f : DominatedByMultiple X k 1 g) {𝔹 : Axes (Y.all.deg H) d}
    (e : 𝔹.h = g + u ∧ ∀ w ∈ Y.all.deg H ((d + 1) • g), Y.all.of (u + u) 1 * w ∈ Ideal.span (.range 𝔹.x)) (m : DominatedByMultiple X k j c) (l : j ≤ 2 * d + 5 := by omega) :
    koszulHomologyLength₃ 𝔹 S c ≤ flawCostConstant d (d + 1) * (η + η) := koszulDefect_change_axes (𝔸 := am.axes) (g := u + u) e.2 fun p _ q _ => by
  have n := (m.add (f.smul p)).add ((f.add w.step).smul q); have one := Y.all.one w.big.nonneg
  rw [e.1, ← add_assoc, ← mul_one (1 : Y.Ring), of_mul one one rfl, S.act_mul _ _ (of_mem u 1) (add_comm ..)]
  exact ⟨le_add_of_le_of_nonneg ((w.wide n (by nlinarith)).2 am f) w.pos.1.le,
    (isoError_comp_le ..).trans (add_le_add (w.eqn (n.add (f.smul _))) (w.eqn ((n.add (f.smul _)).add w.step)))⟩

theorem shift {x : α → β → _} (m : ∀ i j, x i j ∈ Y.all.deg H (b - a)) (f : DominatedByMultiple X k 2 a) (l : j ≤ d + 2) :
    len (S.obj a) ≤ len (S.obj (a + j • u)) + j * η ∧ blockMatrixRank (S.act (a + j • u) (b + j • u) <| x · ·) ≤ blockMatrixRank (S.act a b <| x · ·) + Fintype.card α * (j * η) := by
  induction j with
  | zero => rw [zero_smul, add_zero, add_zero]; simp
  | succ j i =>
    have e := w.eqn (f.add (w.step.smul j))
    have comm p q : S.act (a + j • u) _ (Y.all.of u 1) ≫ S.act (a + j • u + u) (b + j • u + u) (x p q) = S.act _ (b + j • u) (x p q) ≫ S.act _ _ (Y.all.of u 1) :=
      (S.act_mul _ _ (of_mem u 1) (by abel)).symm.trans ((of_central (x := 1) (Y.all.one w.big.nonneg) (x p q)).eq ▸ S.act_mul _ _ (m p q) (by abel))
    have le := blockMatrixRank_le_of_fix (Category.comp_id (S.act (a + j • u) _ (Y.all.of u 1))) fun p q => Category.id_comp (S.act (a + j • u + u) (b + j • u + u) (x p q))
    simp only [comm, rank_id] at le
    grw [blockMatrixRank_comp_le] at le
    rw [succ_nsmul, ← add_assoc, ← add_assoc]; rw [isoError_eq] at e
    generalize S.act (a + j • u) _ (Y.all.of u 1) = v at e le
    have := i (by omega); have := (Fintype.card α).cast_nonneg (α := ℝ)
    push_cast; constructor <;> nlinarith [rank_le_src v, rank_le_tgt v]

variable (cov : IsCover S Γ u o 𝒞 η G φ)
include cov

theorem onto (zero : 0 ∈ 𝒞) (m : b ∈ 𝒞) (am : IsAmple (Y.all.rich H) b) (f : DominatedByMultiple X k 1 b) : len (S.obj (b + o)) ≤ rank (φ b) + (2 * flawCostConstant d (d + 1) + 13 * d + 15) * η := by
  obtain ⟨𝔸, 𝔹, -, p, q⟩ := cov.exists_axes w.pos.1 am w.big.convex w.weak w.big.nonneg
  obtain ⟨n, p, q⟩ := (p.and (q zero m (sub_zero b) fun i (_ : Unit) => Pi.single i 1)).exists
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ↓reduceIte] at q
  grw [blockMatrixRank_comp, rank_comp_le_right, rank_copies, cov.onto, blockMatrixRank, ← rank_comp_le_left _ (biproduct.π _ ())] at q
  generalize e : biproduct.matrix (fun i (_ : Unit) => S.act (0 + o) (b + o + u) ((𝔹 n).x i)) ≫ biproduct.π _ () = v at q
  have l W' := gauge_next_row_le (𝔸 := 𝔹 n) (N := (Frame.rowModuleFunctor _ _).obj S) (a := 0 + o) (W := ⊤) (W' := W')
  rw [show 0 + o + (𝔹 n).h = b + o + u by rw [p.1]; abel] at l
  have h := (homology_le_koszulDefect (d + 1)).trans (ENNReal.ofReal_le_ofReal (w.chart_koszulDefect_le am f p (((f.add w.origin).add w.step).sub ((f.add w.step).smul (d + 1)))))
  rw [p.1, sub_add_cancel] at h
  replace l := l (Wild.onPoints v).range fun i x _ => ⟨Wild.onPoints (biproduct.ι _ i) x, by rw [← LinearMap.comp_apply, ← Wild.onPoints_comp, ← e]; simp; rfl⟩
  rw [QuaternionForms.Gauge.eq_zero _ le_rfl, mul_zero, zero_add (homol ..)] at l
  have t := (Grand.ParametrisedFamilies.gauge _).triangle ⊤ (Wild.onPoints v).range ⊥ |>.trans (add_le_add (l.trans h) le_rfl)
  rw [Wild.gauge_top, Wild.gauge_range] at t
  have := w.pos.1; have i := w.eqn (f.add w.origin) (by ring_nf; omega)
  rw [isoError_eq] at i; simp only [Fintype.card_fin, Fintype.card_unit] at q; push_cast at q
  linarith [le_add_of_ofReal t (by positivity) (rank_nonneg _), rank_le_tgt (S.act (b + o) (b + o + u) (Y.all.of u 1))]

end IsReady

end FormsAsCovers.Summit.Far.Tame
