import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.RelationGraph

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open Transport.Frame (irreg)
open RamanujanBound.Descent (cone tri_cone ext_cone ext_comp)
open Lift (Support numbers Rep pencil)

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r K : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {D : Support A} {F Q Y W : 𝔸.Mod R} {M : GrMod 𝒜 (Spaces R)} {e : ℝ} {t : 𝔸.Mod R → ℝ}
local notation "𝐚" => (r + 1) • D.h
local notation "𝐛" => Lift.Numbers.b (numbers r) • D.h
local notation "𝐍" => Lift.Numbers.N (numbers r)
local notation "𝐂" => Lift.Numbers.C (numbers r)

variable (r K) in
def rowCost : ℝ := cost r K * 𝐂

theorem cost_rowErrorConstant_pos : 0 < rowCost r K := mul_pos (cost_twist_constant_pos ..) Lift.C_pos

theorem row_mass {n} (l : n ≤ K) (m : (D.σ R).mass Y ≤ e) : Tests.Mods.row Y (n • D.h) ≤ rowCost r K * e := by
  have := cost_twist_constant_pos r K; have := Lift.C_pos (r := r)
  grw [← Nat.cast_smul_eq_nsmul ℝ, row_le D.ample.nef ((Dom.refl (A.nef.smul_mem n.cast_nonneg D.ample.nef)).of_le D.ample.nef (Nat.cast_le.2 l)),
    (D.window R).le_mass, m, rowCost, mul_assoc]

theorem cut_le (le : 𝐍 ≤ K) (reg : ∀ n ∈ Icc 1 K, irreg Y (n • D.h) ≤ e) :
    (D.σ R).mass ((D.σ R).lo (-(1 / 5)) Y) ≤ 𝐂 * e ∧ (D.σ R).mass ((D.σ R).hi (1 / 5) Y) ≤ 𝐂 * e :=
  have k n m := reg n (Icc_subset_Icc_right le m); ⟨(D.window R).lo_le (neg_le_irreg.trans <| k · ·), (D.window R).hi_le (pos_le_irreg.trans <| k · ·)⟩

theorem irreg_lo (le : 𝐍 ≤ K) (reg : ∀ n ∈ Icc 1 K, irreg Y (n • D.h) ≤ e) : ∀ n ∈ Icc 1 𝐍, irreg ((D.σ R).lo (1 / 5) Y) (n • D.h) ≤ e + rowCost r 𝐍 * (𝐂 * e) := fun n m =>
  (irreg_near ((D.σ R).cuts ..).isExt _).2.trans (add_le_add (reg n (Icc_subset_Icc_right le m)) (row_mass (mem_Icc.1 m).2 (cut_le le reg).2))

theorem ν_cut (h : D.IsTest t) (y : D.Has Y) (θ) : |(D.cls R).ν t Y - (D.cls R).ν t ((D.σ R).lo θ Y)| ≤ 2 * (D.σ R).mass ((D.σ R).hi θ Y) ∧
    |(D.cls R).ν t Y - (D.cls R).ν t ((D.σ R).hi θ Y)| ≤ 2 * (D.σ R).mass ((D.σ R).lo θ Y) := by
  obtain ⟨a, b⟩ := (D.cls R).mem_cut θ y
  rw [h.cls.ν_add ((D.σ R).cuts θ Y).isExt a y b, add_sub_cancel_left, add_sub_cancel_right]; exact ⟨h.cls.abs_ν_le b, h.cls.abs_ν_le a⟩

section
variable (h : D.IsTest t) {U V Z : Rep (Spaces R) (Lift.Arrows D.charts)}
include h

theorem size_le_add (g : U ⟶ V) : (D.rule R).size t V ≤ (D.rule R).size t U + (D.rule R).size t (cokernel g) := by
  linarith [(D.rule R).size_comp h.cls h.cls (fun _ _ => le_rfl) (𝟙 U) g, (D.rule R).size_nonneg h.cls (cokernel (𝟙 U)),
    (D.rule R).size_mono h.cls (cokernelEpiComp (𝟙 U) g).inv]

theorem size_le_rank (g : U ⟶ V) : (D.rule R).size t V ≤ 10 ^ 9 * 𝐂 * rank (g.app .one) + (D.rule R).size t (cokernel g) :=
  (size_le_add h (image.ι g)).trans (add_le_add (((D.rule R).size_le_len h.cls _).trans_eq
    (congrArg _ (rank_eq_len ((factorThruImage g).app _) ((image.ι g).app _) (congr_app (image.fac g) _)).symm)) ((D.rule R).size_mono h.cls (cokernelImageι g).inv))

end

variable {X N N' : Ops (Lift.Sym A) (Spaces R)} {π : X ⟶ N} {π' : N ⟶ N'} [Epi π] [Epi π']

variable (π) in
theorem exists_desc {𝒰 Z} (g : (pencil 𝒰).obj X ⟶ Z) (z : (pencil 𝒰).map (kernel.ι π) ≫ g = 0) : ∃ l, (pencil 𝒰).map π ≫ l = g :=
  have : Epi ((ShortComplex.mk _ _ (kernel.condition π)).map (pencil 𝒰)).g := (pencil 𝒰).map_epi π
  ((ShortComplex.exact_kernel π).map_of_epi_of_preservesCokernel (pencil 𝒰) ‹_› inferInstance).desc' g z

variable (r) in
def roofCostConstant : ℝ := 1000 * (𝐂 * (𝐂 * (1 + rowCost r 𝐍 * 𝐂))) + 𝐂

variable (r) in
def lowerCostExactnessConstant : ℝ := 8000 * 𝐂 * (3 + spread r 𝐍 * (3 * spread r 𝐍 + 3)) * (1 + rowCost r (𝐍 + r + 1) * roofCostConstant r) + 2 * roofCostConstant r

variable (r) in
def upperCostExactnessConstant : ℝ := letI K := 10 ^ 9 * 𝐂; 2 * K + (K + 2 * K ^ 2) * (1 + rowCost r 𝐍 * 𝐂) + 2 * 𝐂

namespace Presents
variable (P : Presents D.h D.charts K e π π' (coh 0 F) (coh 0 Q)) (h : D.IsTest t) (q : D.Has Q) (up : (D.σ R).above (-(1 / 5)) Q)
include P

theorem nonneg : 0 ≤ e := (RamanujanBound.rank_nonneg _).trans P.complete

include h q up

set_option maxHeartbeats 800000 in
theorem upper (reg : ∀ n ∈ Icc 1 𝐍, irreg Q (n • D.h) ≤ e) : D.length t N - D.length t N' ≤ (D.cls R).ν t Q + upperCostExactnessConstant r * e := by
  obtain ⟨V, w, z, u, v, _, -, first, fac, second, small⟩ := P.exists_graph q
  have := P.nonneg; have := Lift.C_pos (r := r); have := cost_rowErrorConstant_pos (r := r) (K := 𝐍)
  have more : e ≤ e + rowCost r 𝐍 * (𝐂 * e) := le_add_of_nonneg_right (by positivity)
  obtain ⟨δ, eδ⟩ : ∃ δ, u ≫ (pencil _).map π = δ := ⟨_, rfl⟩
  rw [eδ] at small
  let c := cokernel.π (kernel.ι v ≫ δ)
  obtain ⟨g, eg⟩ := cokernel.desc' (kernel.ι v) (δ ≫ c) ((Category.assoc ..).symm.trans (cokernel.condition _))
  have near : (D.rule R).Near (Abelian.factorThruCoimage v ≫ toLow q) (e + rowCost r 𝐍 * (𝐂 * e)) := by
    have same l : rank ((Abelian.factorThruCoimage v).app l) = rank (v.app l) :=
      (rank_epi_comp ((Abelian.coimage.π v).app l) _).symm.trans (congrArg _ (congr_app (Abelian.coimage.fac v) l))
    refine ⟨Support.regular (has_lo q up).1.2 ⟨(has_lo q up).2, (has_lo q up).1.1.2⟩ (irreg_lo le_rfl reg), ?_, le_trans ?_ more⟩
    · change _ ≤ rank (_ ≫ inv _) + _
      rw [rank_comp_mono, same, first]
      exact (len_congr (asIso ((cohMap ((D.σ R).loι (1 / 5) Q)).app 𝐚))).trans_le ((P.onto _ P.mem.1).trans (add_le_add le_rfl more))
    change isoError (_ ≫ inv _) ≤ _
    rw [isoError_eq, rank_comp_mono, ← rank_of_mono ((Abelian.factorThruCoimage v).app .one), same, ← rank_epi_comp w, second]
    linarith [P.onto _ P.mem.2, show len ((parallelFamily (D.act ((D.σ R).lo (1 / 5) Q))).obj .one) = _ from len_congr (asIso ((cohMap ((D.σ R).loι (1 / 5) Q)).app 𝐛))]
  let k := (pencil D.charts).map (kernel.ι π') ≫ c ≫ cokernel.π g
  obtain ⟨l, el⟩ := exists_desc π' ((c ≫ cokernel.π g) ≫ cokernel.π k) ((Category.assoc ..).symm.trans (cokernel.condition k))
  have : Epi l := epi_of_epi_fac el
  have tiny : rank (k.app .one) ≤ e := by
    obtain ⟨s, es⟩ : ∃ s, cokernel.π (𝟙 _ - N.e .row) ≫ (c ≫ cokernel.π g).app .one = s := ⟨_, rfl⟩
    have zero : (P.β ≫ π.f) ≫ s = 0 := .trans (by simp [← es, ← eδ, reassoc_of% fac]) (show w ≫ ((δ ≫ c) ≫ cokernel.π g).app .one = 0 by
      rw [← eg, Category.assoc, cokernel.condition]; simp)
    have := rank_add_rank_le (f := kernel.lift π'.f _ P.zero) (g := kernel.ι _ ≫ s) (by rwa [kernel.lift_ι_assoc])
    rw [← rank_comp_mono _ (kernel.ι _), kernel.lift_ι, len_kernel] at this
    rw [← rank_epi_comp (cokernel.π (𝟙 _ - (kernel π').e .row)), show cokernel.π _ ≫ k.app .one = (kernel.ι π').f ≫ s by simp [k, ← es]]
    exact (rank_le_beyond (f := π'.f) (congrArg (·.f) (kernel.condition π')) s).trans (by unfold beyond; linarith [P.fills])
  unfold Support.length upperCostExactnessConstant
  grw [size_le_rank h (kernel.ι v ≫ δ), size_le_add h g, size_le_rank h k, tiny, (D.rule R).size_mono h.cls l, near.size_le h.cls,
    show rank ((kernel.ι v ≫ δ).app .one) ≤ e from (rank_le_beyond (congr_app (kernel.condition v) _) _).trans small]
  linarith [(abs_le.1 (ν_cut h q (1 / 5)).1).1, (cut_le le_rfl reg).2]

set_option maxHeartbeats 800000 in
theorem lower {η} (le : e ≤ η) (f : D.Has F) (high : (D.σ R).above (-(1 / 5)) F) (reg : ∀ n ∈ Icc 1 (𝐍 + r + 1), irreg Q (n • D.h) ≤ η) (x : coh 0 Q ⟶ M) (y : coh 0 W ⟶ M)
    (p : F ⟶ W) (clean : ∀ n ≤ 𝐍, ∀ j < 0, W.obj.hl (n • D.h) j = 0) (kill : P.i ≫ P.β ≫ P.f _ ≫ (cohMap p).app 𝐛 = 0)
    (eq : P.β ≫ P.f _ ≫ (cohMap p).app 𝐚 ≫ y.app _ = P.v _ ≫ x.app _) (inj : len ((coh 0 Q).obj (𝐍 • D.h)) ≤ rank (x.app (𝐍 • D.h)) + η) :
    (D.cls R).ν t Q - lowerCostExactnessConstant r * η ≤ D.length t N - D.length t N' := le_of_forall_gt fun a lt => by
  have := P.nonneg.trans le; have := Lift.C_pos (r := r); have := cost_rowErrorConstant_pos (r := r) (K := 𝐍); have := cost_rowErrorConstant_pos (r := r) (K := 𝐍 + r + 1)
  obtain ⟨⟨F₂, -⟩, Q₂, above⟩ := And.intro (has_lo f high) (has_lo q up)
  have exact : (ShortComplex.mk _ _ P.rel.2.1).Exact := (exact_iff_len _).2 P.rel.2.2
  obtain ⟨Y, k, has, top, dead, univ⟩ := exists_clean_quot F₂ (v := (P.i ≫ P.β) ≫ P.f _ ≫ inv ((cohMap ((D.σ R).loι (1 / 5) F)).app 𝐛)) fun s m U c z => by
    refine .trans ?_ (zero_of_exact exact (k := (P.i ≫ P.β) ≫ X.e (.frac s)) (show _ ≫ π.f = 0 by rw [Category.assoc, π.comm, ← Category.assoc]; exact (P.rel.2.1 =≫ _).trans zero_comp)
      ((Category.assoc ..).symm.trans z))
    simp only [Category.assoc, P.frac_eq_assoc f m P.mem.2]; congr 3
    rw [IsIso.inv_comp_eq, reassoc_of% frac_natural F₂.2 f _ m, IsIso.hom_inv_id_assoc]
  obtain ⟨m, em⟩ := univ ((D.σ R).loι _ _ ≫ p) ((D.window R).above_of fun n l => clean n (mem_Icc.1 l).2) (by simpa [-one_div] using kill)
  obtain ⟨ψ, first, second⟩ : ∃ ψ : (pencil D.charts).obj X ⟶ parallelFamily (D.act Y), ψ.app .zero ≫ (cohMap m).app 𝐚 = P.f _ ≫ (cohMap p).app _ ∧
      (P.i ≫ P.β) ≫ cokernel.π (𝟙 _ - X.e .row) ≫ ψ.app .one = 0 := ⟨P.hom f ≫ toLow f ≫ Support.rowsMap F₂.2 has.2 k, by
    simp [-one_div, show (cohMap k).app 𝐚 ≫ (cohMap m).app _ = _ by simpa [-one_div] using congr((cohMap $em).app 𝐚)], by simpa [-one_div] using dead⟩
  obtain ⟨φ, rfl⟩ := exists_desc π ψ <| eq_zero_of_second has _ <| zero_of_epi_comp (cokernel.π (𝟙 _ - (kernel π).e .row)) <| by
    simpa using zero_of_exact exact (k := (kernel.ι π).f) (congrArg (·.f) (kernel.condition π)) second
  have := (pencil D.charts).map_epi π'
  obtain ⟨T, small, inside⟩ := (D.rule R).exists_quot h.cls ((pencil D.charts).map π') has φ lt
  obtain ⟨V, w, z, u, v, -, eu, ev, -, -, map⟩ := P.exists_graph q
  have more : e ≤ η + rowCost r 𝐍 * (𝐂 * η) := le_add_of_le_of_nonneg le (by positivity)
  obtain ⟨Z, i, j, s, z, spans, left, right, mass⟩ := exists_roof_mass_cone_le Q₂ has above top (irreg_lo (by omega) reg) (v ≫ toLow q) ((u ≫ (pencil _).map π) ≫ φ)
    (by change _ ≤ rank (_ ≫ inv _) + _
        rw [rank_comp_mono, ev]; exact (len_congr (asIso ((cohMap ((D.σ R).loι (1 / 5) Q)).app 𝐚))).trans_le ((P.onto _ P.mem.1).trans (add_le_add le_rfl more)))
    ((beyond_comp _).trans ((comp_beyond (inv ((cohMap ((D.σ R).loι (1 / 5) Q)).app 𝐛))).trans (by rw [rank_of_mono, sub_self, add_zero]; exact map.trans more)))
  replace right : s ≫ (cohMap j).app 𝐚 = (P.β ≫ π.f) ≫ φ.app .zero := eu ▸ right
  replace left : s ≫ (cohMap (i ≫ (D.σ R).loι _ Q)).app 𝐚 = P.v _ := by simp [-one_div, reassoc_of% left, ev]
  obtain ⟨j, rfl⟩ := T.tri.lift j (spans T.has.unit T.has.1.1 _ (by rw [Functor.map_comp, ← Category.assoc]; exact (right =≫ _).trans ((Category.assoc ..).trans (inside _ P.zero))))
  have hi := (cut_le (by omega) reg).2
  have total : (D.σ R).mass (cone (i ≫ (D.σ R).loι _ Q)) ≤ roofCostConstant r * η := by
    grw [(D.σ R).isNorm.le_add (ext_comp (f := i) rfl), mass, (D.σ R).isNorm.iso ((D.σ R).isTri _ Q).coneIso, hi]; unfold roofCostConstant; linarith
  have pos : 0 ≤ rowCost r (𝐍 + r + 1) * (roofCostConstant r * η) := by unfold roofCostConstant; positivity
  have key := ν_le_of h z T.sub (T.tri.isExt.above₁ top T.has.1.1 (by linarith [Real.pi_gt_three])) j (T.i ≫ m) clean <|
    inj_of (e := η + rowCost r (𝐍 + r + 1) * (roofCostConstant r * η)) D.ample ((D.window R).order.2.1.trans (D.window R).order.2.2) (i ≫ (D.σ R).loι _ Q) _ x y s
      (by rw [GrMod.comp_app, reassoc_of% left, ← eq, ← reassoc_of% first, ← Category.assoc j, cohMap_comp, GrMod.comp_app, GrMod.comp_app, Category.assoc, reassoc_of% right]; simp)
      (by rw [left]; linarith [P.onto _ P.mem.1]) (fun n l => ⟨by linarith [reg n l], by linarith [row_mass (mem_Icc.1 l).2 total]⟩) (by linarith)
  have near : (D.cls R).ν t ((D.σ R).lo (1 / 5) Q) ≤ (D.cls R).ν t Z + 2 * (D.σ R).mass (cone i) := by
    unfold Lift.Class.ν
    linarith [le_of_abs_le (h.cls.test_cone i z Q₂), (D.σ R).proj_additive 0 (ext_cone i), (D.σ R).mass_nonneg (cone i), ((D.σ R).proj_le 0 (cone i)).trans ((D.σ R).norm_Z_le _)]
  unfold lowerCostExactnessConstant; unfold roofCostConstant at key ⊢
  linarith only [key, near, small, mass, hi, le_of_abs_le (ν_cut h q (1 / 5)).1]

end Presents

variable (D) in
theorem exists_trim (le : 𝐍 ≤ K) (y : D.Has Y) (reg : ∀ n ∈ Icc 1 K, irreg Y (n • D.h) ≤ e) : letI Z := (D.σ R).hi (-(1 / 5)) Y; letI η := 2 * (rowCost r K * (𝐂 * e))
    D.Has Z ∧ Nonempty (Partial D.h D.charts K η (coh 0 Y) (coh 0 Z)) ∧ ∀ n ∈ Icc 1 K, irreg Z (n • D.h) ≤ e + η := by
  obtain ⟨_, t⟩ := ((D.σ R).isTri (-(1 / 5)) Y).rot
  have small n (m : n ∈ Icc 1 K) := (Tests.Mods.row_shift 1).trans_le (row_mass (mem_Icc.1 m).2 (cut_le le reg).1)
  exact ⟨((D.cls R).mem_cut _ y).2, ⟨.ofSpan (𝟙 _) (cohMap ((D.σ R).hiπ _ Y)) (fun _ _ => inferInstance) fun n m => by grw [isoError_le_row t, small n m]⟩,
    fun n m => by linarith [(irreg_near t.isExt (n • D.h)).1, small n m, reg n m, (Tests.Mods.row_nonneg ..).trans (small n m)]⟩

end

theorem exists_lengths (r : ℕ) [NeZero r] : ∃ K ≥ (numbers r).N + r + 1, ∃ C ≥ 0, ∀ (i : Frame.Case r) (D : Support i.A) {t} {F Q : i.𝔸.Mod i.c.R} {X N N'} {π : X ⟶ N} {π' : N ⟶ N'} {e},
    Epi π → Epi π' → Presents D.h D.charts K e π π' (coh 0 F) (coh 0 Q) → D.IsTest t → D.Has F → D.Has Q → (∀ n ∈ Icc 1 K, irreg F (n • D.h) ≤ e ∧ irreg Q (n • D.h) ≤ e) →
      |D.length t N - D.length t N' - ((Lift.charge D.h Q).re + t Q)| ≤ C * e := by
  by_cases mem : (numbers r).b ∈ Icc 1 (numbers r).N
  swap; · exact ⟨_, le_rfl, 0, le_rfl, fun i D => (mem (by have := (D.window i.c.R).order; grind)).elim⟩
  obtain ⟨K, far, C, C0, target⟩ := exists_target r mem
  have := Lift.C_pos (r := r); have := cost_rowErrorConstant_pos (r := r) (K := K + r + 1)
  obtain ⟨L, L0, l₁, l₂⟩ : ∃ L ≥ 0, lowerCostExactnessConstant r * (1 + 2 * C) ≤ L ∧ upperCostExactnessConstant r ≤ L := ⟨_, le_max_left .., le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..)⟩
  refine ⟨K + r + 1, by omega, L * (1 + 2 * (rowCost r (K + r + 1) * (numbers r).C)) + 2 * (numbers r).C, by positivity, fun i D t F Q X N N' π π' e _ _ P h f q reg => ?_⟩
  obtain ⟨f', ⟨x⟩, first⟩ := exists_trim D (by omega) f (reg · · |>.1)
  obtain ⟨q', ⟨y⟩, second⟩ := exists_trim D (by omega) q (reg · · |>.2)
  have near := abs_le.1 ((ν_cut h q _).2.trans (mul_le_mul_of_nonneg_left (cut_le (by omega) (reg · · |>.2)).1 zero_le_two))
  replace P := P.push x y
  generalize eq : e + 2 * (rowCost r (K + r + 1) * ((numbers r).C * e)) = η at P first second
  have pos := P.nonneg
  obtain ⟨M, x, y, glue⟩ := exists_glue (fun n : Icc 1 (K + r + 1) => P.β ≫ P.f n) (P.v ·) fun m n => by simpa using P.acts m.2 n.2
  obtain ⟨W, p, M', x', y', comm, clean, kill, inj⟩ := target i D.ample x y (e := 2 * η) (by positivity) fun n m => by
    replace m : n ∈ Icc 1 (K + r + 1) := Icc_subset_Icc_right (by omega) m
    exact ⟨by linarith [first n m], by linarith [second n m], by linarith [(glue ⟨n, m⟩).2, P.sound n m]⟩
  have up := P.upper h q' ((D.σ _).above_hi ..) fun n m => second n (Icc_subset_Icc_right (by omega) m)
  have more : η ≤ (1 + 2 * C) * η := le_mul_of_one_le_left pos (by linarith)
  have down := P.lower h q' ((D.σ _).above_hi ..) more f' ((D.σ _).above_hi ..) (fun n m => (second n (Icc_subset_Icc_right (by omega) m)).trans more) (x ≫ x') y' p clean
    (by simpa using zero_of_exact ((ShortComplex.exact_kernel y).map (GrMod.eval _ _ _)) (k := P.i ≫ P.β ≫ P.f (numbers r).b)
          ((Category.assoc ..).trans ((_ ≫= (glue ⟨_, P.mem.2⟩).1).trans (((reassoc_of% P.rel.1) _).trans zero_comp))) kill)
    (by rw [← GrMod.comp_app, ← comm]; simpa using (glue ⟨_, P.mem.1⟩).1 =≫ x'.app _) (by linarith)
  rw [← Support.ν_eq, show (L * (1 + 2 * (rowCost r (K + r + 1) * (numbers r).C)) + 2 * (numbers r).C) * e = L * η + 2 * ((numbers r).C * e) by rw [← eq]; ring]
  exact abs_le.2 ⟨by linarith only [down, near.2, mul_le_mul_of_nonneg_right l₁ pos], by linarith only [up, near.1, mul_le_mul_of_nonneg_right l₂ pos]⟩

end FormsAsCovers.Summit.Far.Subquotient₃
