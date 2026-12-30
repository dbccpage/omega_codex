import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.FreeModuleMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.RegularSubmodule

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Tame

open CategoryTheory Limits RamanujanBound GenericFibreTheory.Rational QuaternionForms Grand.Limit Filter Topology Model Model.Over _root_.FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent Grand.Variety
open FormsAsCovers.Rate.Fast (toSpaces)
open scoped Matrix

local notation "I" => ℕ × ℕ × ℕ

theorem leak_rank_kernel_comp_le_add {C : Type*} [Category C] [Abelian C] [SemiLength C] {U V W : C} (f : U ⟶ V) (g : U ⟶ W) {τ : U ⟶ U} (l : len U ≤ rank τ) :
    rank (kernel.ι f ≫ g) ≤ rank (kernel.ι f ≫ τ ≫ g) + rank (kernel.ι f ≫ τ ≫ f) := by
  let j := kernel.lift f (kernel.ι (kernel.ι f ≫ τ ≫ f) ≫ kernel.ι f ≫ τ) (by simp)
  have a := rank_frobenius j (𝟙 _) (kernel.ι f ≫ g); have b := rank_frobenius (kernel.ι (kernel.ι f ≫ τ ≫ f) ≫ kernel.ι f) (𝟙 _) τ; have c := rank_comp_le_left j (kernel.ι f)
  simp only [j, Category.comp_id, Category.id_comp, kernel.lift_ι_assoc, kernel.lift_ι, Category.assoc, rank_id] at a b c
  linarith [rank_of_mono (kernel.ι (kernel.ι f ≫ τ ≫ f) ≫ kernel.ι f), len_kernel (kernel.ι f ≫ τ ≫ f), rank_comp_le_right (kernel.ι (kernel.ι f ≫ τ ≫ f)) (kernel.ι f ≫ τ ≫ g)]

theorem fill_le {C : Type*} [Category C] [Abelian C] [SemiLength C] {T U V W Z : C} {τ : T ⟶ T} {s : T ⟶ U} {g : U ⟶ W} {σ : W ⟶ Z} {f : T ⟶ V} {e p x} (fix : f ≫ e = f)
    (l : RamanujanBound.rank (((τ ≫ s) ≫ g) ≫ σ - f ≫ p) ≤ x) : rank (e ≫ p) ≤ rank (s ≫ g) + (rank e - rank f) + x := by
  have := rank_frobenius f e p
  grw [← Category.assoc, fix, ← sub_sub_cancel (((τ ≫ s) ≫ g) ≫ σ) (f ≫ p), RamanujanBound.rank_sub_le, l, rank_comp_le_left _ σ, Category.assoc, rank_comp_le_right τ] at this; linarith

theorem exists_rest {K ι A W : Type} [OpField K] [Fintype ι] [AddCommGroup A] [Module Kᵐᵒᵖ A] [AddCommGroup W] [Module Kᵐᵒᵖ W] {Φ : Submodule Kᵐᵒᵖ (A × W)}
    {V : Submodule Kᵐᵒᵖ A} {φ : V →ₗ[Kᵐᵒᵖ] W} (mem : ∀ v, (v.1, φ v) ∈ Φ) {w : ι → W} (m : ∀ j, ∃ v ∈ V, (v, w j) ∈ Φ) : ∃ f g, f + φ ∘ₗ g = Free.comb w ∧ ∀ x, (0, f x) ∈ Φ := by
  choose v i m using m
  refine ⟨_, Free.comb fun j => ⟨v j, i j⟩, sub_add_cancel .., fun x => ?_⟩
  convert sub_mem (sum_mem (t := .univ) fun j _ => Φ.smul_mem (.op (x j)) (m j)) (mem (Free.comb (fun j => ⟨v j, i j⟩) x)) using 1
  ext : 1 <;> simp [Prod.fst_sum, Prod.snd_sum]

variable {P α β : Type} [Fintype α] [Fintype β] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {n : Deg H → ℕ}
  {R : Matrices Y.all 𝕋.base.C n} (S : GrMod (Y.all.deg H) (Spaces 𝕋.base.Cᵐᵒᵖ)) {a b h u o : Deg H} {r η ρ : ℝ} {pos : 0 < r} {𝒞 : Set (Deg H)}

def Bijects (u : Deg H) (ρ η : ℝ) (a : Deg H) : Prop := ∀ ⦃s⦄, s ∈ Y.all.sec u → 1 - ρ ≤ ‖Y.fn s‖ → isoError (S.act a (a + u) (Y.all.of u s)) ≤ η

def IsScalar (x : 𝕋.base.flat.Ring) (y : ℕ → Subring.center Y.Ring) : Prop :=
  ∃ D Q, X.Near D Q ∧ 𝕋.IsSlow Q (fun q => 𝕋.change.hom (Y.fn (y q.1))) ∧ mk₃ (fun q => 𝕋.change.hom (Y.fn (y q.1))) = 𝕋.base.flat.fn x

structure IsCover (Γ : GrMod (𝕋.base.flat.all.deg H) (Spaces 𝕋.base.flat.Cᵐᵒᵖ)) (u o : Deg H) (𝒞 : Set (Deg H)) (η : ℝ) (G : Deg H → Deg H → ℝ → Prop) {W : Deg H → _}
    (φ : ∀ c, Γ.obj c ⟶ W c) : Prop where
  le {a : Deg H} : a ∈ 𝒞 → rank (φ a) ≤ len (S.obj (a + o))
  onto : len (S.obj (0 + o)) ≤ rank (φ 0) + 8 * η
  stable {a b : Deg H} : a ∈ 𝒞 → b ∈ 𝒞 → ∀ s, rank (kernel.ι (φ a) ≫ Γ.act a b s ≫ φ b) ≤ 24 * η
  kill {a b : Deg H} : a ∈ 𝒞 → b ∈ 𝒞 → a.1 ≤ b.1 →
    rank (Γ.act a b (𝕋.base.flat.all.of (b - a) 1) ≫ φ b) ≤ rank (S.act (a + o) (b + o + u) (Y.all.of (b - a + u) 1)) + 6 * η
  blocks {a b : Deg H} : a ∈ 𝒞 → b ∈ 𝒞 → ∀ {α β : Type} [Fintype α] [Fintype β] {x : α → β → _} {y : α → β → _} {r : ℝ},
    (∀ i j, x i j ∈ 𝕋.base.flat.all.sec ↑(b - a) ∧ IsScalar (x i j) (y i j)) →
    (∀ᶠ n in late, (∀ i j, (y i j n).1 ∈ Y.all.sec ↑(b - a + u)) ∧ r ≤ blockMatrixRank fun i j => S.act (a + o) (b + o + u) (Y.all.of (b - a + u) (y i j n))) →
    r ≤ blockMatrixRank (fun i j => Γ.act a b (𝕋.base.flat.all.of (b - a) (x i j)) ≫ φ b) + Fintype.card α * (len (S.obj (a + o)) - rank (φ a) + Fintype.card β * (5 * η))
  unit {a b : Deg H} {r : ℝ} : a ∈ 𝒞 → b ∈ 𝒞 → IsConvex (b - a).1 → G (a + o) (b + o + u) r → ∀ s ∈ 𝕋.base.flat.all.sec ↑(b - a), IsUnit s →
    len (S.obj (b + o + u)) ≤ rank (Γ.act a b (𝕋.base.flat.all.of (b - a) s) ≫ φ b) + (len (S.obj (a + o)) - rank (φ a)) + r + 6 * η

variable {S}

namespace Shows
variable (k : Shows R S)
include k

theorem rk_one (a) : Mx.rk (R.act a a 1) = len (S.obj a) := by rw [k.rk (Y.all.one_mem_sub a), sub_self, Tests.Filtration.of_one, S.act_one, rank_id]

theorem le_rk (j : Bijects S u ρ η a) {s} (m : s ∈ Y.all.sec u) (l : 1 - ρ ≤ ‖Y.fn s‖) : max (len (S.obj a)) (len (S.obj (a + u))) ≤ Mx.rk (R.act a (a + u) s) + η := by
  have e := k.rk (mem_step m a); have := j m l
  rw [add_sub_cancel_left] at e
  generalize S.act a _ _ = g at e this
  rw [isoError_eq] at this; apply max_le <;> linarith [rank_le_src g, rank_le_tgt g]

theorem thick (j : Bijects S u ρ η a) : Thick R u ρ η a := fun s m l => by
  obtain ⟨p, q⟩ := max_le_iff.1 (k.le_rk j m l)
  have e : (row R a).map (Mx.lin (R.act a (a + u) s)) = Mx.img (R.act a (a + u) s) := (Mx.img_mul ..).symm.trans (congrArg _ (R.mul_one (mem_step m a)))
  have x := Rk.real_map_add_ker (Mx.lin (R.act a (a + u) s)) (row R a) (Rk.ne_top _ _)
  have y := congrArg ENNReal.toReal (Rk.add_of_le (show Mx.img (R.act a (a + u) s) ≤ row R _ from Set.range_subset_iff.2 (mem_row R (mem_step m a))) bot_le)
  rw [e] at x; rw [ENNReal.toReal_add (Rk.ne_top _ _) (Rk.ne_top _ _)] at y
  simp only [← k.rk_one, Mx.rk, Gauge.real] at p q x
  constructor <;> exact (ENNReal.ofReal_toReal (Rk.ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal (by linarith))

end Shows

variable (R) in
abbrev proj (a : Deg H) := mx (limitMatrix₂ fun _ => R.act a a 1)

theorem rank_const {K : Type} [GaussianFoundations.Laurent.OpField K] (A : Matrix α β K) : rank (mx (limitMatrix₂ fun _ => A)) = Mx.rk A :=
  (rank_matrixHom _).trans (tendsto_nhds_unique (tendsto_rank_limitMatrix _) tendsto_const_nhds)

theorem tendsto_blockMatrixRank {K : Type} [OpField K] {m n} (A : I → α → β → Matrix (Fin m) (Fin n) K) :
    Tendsto (fun q => blockMatrixRank (mx <| A q · ·)) tripleUltrafilter (𝓝 (blockMatrixRank fun i j => mx (limitMatrix₂ (A · i j)))) := by simp only [blockMatrixRank_eq_rk]; exact tendsto_rank_limitMatrix _

theorem limitMatrix_mul {K α γ : Type} [GaussianFoundations.Laurent.OpField K] (A : I → Matrix α β K) (B : I → Matrix β γ K) : limitMatrix₂ (fun q => A q * B q) = limitMatrix₂ A * limitMatrix₂ B :=
  Matrix.ext fun i j => (congrFun (limitMatrix_mulVec A (B · · j)) i).symm

theorem proj_comp {W : I → Matrix α _ _} (e : ∀ᶠ q in tripleUltrafilter, W q * R.act a a 1 = W q) : proj R a ≫ mx (limitMatrix₂ W) = mx (limitMatrix₂ W) := by
  rw [matrixHom_comp, ← limitMatrix_mul]; exact congr(mx (Matrix.map $(limitMatrix_congr e) (regroup • ·)))

theorem combine_fix {p : List (Y.Ring × _)} {v} (e : R.act a a 1 *ᵥ v = v) (o : ∀ k i, Commute (ev k) (v i)) :
    (combine (R.act a b) p * R.act a a 1) *ᵥ v = ∑ i : Fin p.length, MulOpposite.op (ev (ev p[i.1].2)) • (R.act a b (Y.toEven p[i.1].1) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, e, combine, ← Fin.sum_univ_fun_getElem, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun _ _ => EvenSiteBaseChange.op_smul_mulVec _ (o _)

variable (𝕋 pos) in
theorem hasRows : Rate.Fast.HasRows (Free.module 𝕋.base pos H) := fun a => (Free.isPlain.isOver a).finite

variable (𝕋 pos u) in
abbrev free := (toSpaces.obj ⟨_, hasRows (H := H) 𝕋 pos⟩).twist u

theorem act_eq {M : 𝕋.base.flat.Mod H} (k : Rate.Fast.HasRows M) (s) :
    ((toSpaces.obj ⟨M, k⟩).twist u).act a b (𝕋.base.flat.all.of (b - a) s) = spMap (k _) (k _) (Over.mul M (a + u) (b + u) s).hom := by
  rw [← add_sub_add_right_eq_sub b a u]; rfl

theorem square_eq {K U V : Type} [OpField K] [AddCommGroup U] [Module Kᵐᵒᵖ U] [AddCommGroup V] [Module Kᵐᵒᵖ V] {m} (u v) (s : U →ₗ[Kᵐᵒᵖ] V) (f g) (A : Matrix (Fin m) α K)
    (B : Matrix (Fin m) β K) : (spMap u v s ≫ spMap v _ g) ≫ mx A - spMap u _ f ≫ mx B = spMap u _ (Mx.lin A ∘ₗ g ∘ₗ s - Mx.lin B ∘ₗ f) := by
  rw [map_sub, spMap_comp]; exact congr($(spMap_comp ..) - $(spMap_comp ..))

theorem gap_eq : b + o + u - (a + o) = b - a + u := by abel

theorem IsScalar.ratio {x y} : IsScalar (𝕋 := 𝕋) x y → IsRatio (𝕋.base.flat.fn x) (fun _ => 1) fun q => [((y q.1).1, 1)] :=
  fun ⟨_, _, near, slow, e⟩ => ⟨_, _, _, near, slow, e, Shares.zero.dvd (by simp [EvenSiteBaseChange.value])⟩

theorem ratio_one : IsRatio (𝕋.base.flat.fn 1) (fun _ => 1) fun _ => [(1, 1)] := IsScalar.ratio (y := 1)
  ⟨0, _, .zero, fun n => ⟨_, EvenSiteBaseChange.tendsto_monomials (Y.variety n).toPads (Q := 0) (s := {0}) (by simp) (by simp), fun _ => Submodule.subset_span (by simp)⟩,
    by simpa using! map_one mk₃⟩

theorem exists_ratio (large : X.IsBig H) (wide : ∃ δ > (0 : ℝ), δ • H.1 ≤ u) {D Q x s} {g : Deg H} (near : X.Near D Q) (l : D ≤ g) (slow : 𝕋.IsSlow Q x) (e : s = mk₃ x) :
    ∃ c : 𝕋.Cleared H D x, IsRatio (𝕋 := 𝕋) s c.τ c.p ∧ ∀ᶠ q in tripleUltrafilter, c.τ q ∈ Y.all.sec u ∧ ∀ t ∈ c.p q, t.1 ∈ Y.all.sec ↑(g + u) := by
  obtain ⟨⟨c⟩, δ, p, le⟩ := And.intro (slow.nonempty_cleared large near) wide
  exact ⟨c, ⟨_, _, _, near, slow, e.symm, c.shares⟩, (c.δ.2.2.eventually_le_const p).mono fun q lt => have k := (smul_le_smul_of_nonneg_right lt large.nonneg).trans le
    ⟨Y.sec_le k (c.mem q), fun t m => Y.sec_le (add_le_add l k) (c.terms q t m)⟩⟩

theorem terms_mem {D Q} {s : Y.Ring} (q : X.Near D Q) (m : ∀ n, s n ∈ (Y.variety n).𝒜 (Q n)) : s ∈ Y.all.sec D := (Tests.Tower.mem_sec (T := Y.tower) q).2 (.of_mem m)

theorem right_mem {D s τ} (m : s ∈ Y.all.sec D) (z : τ ∈ Y.all.sec 0) : s * τ ∈ Y.all.sec D := add_zero D ▸ Y.all.mul m z

def kernelCommutationDefectLeak {R : Type} [Ring R] [BigLength R] {Γ : GrMod (Y.all.deg H) (Spaces R)} {U V} (f : Γ.obj a ⟶ U) (g : Γ.obj b ⟶ V) (s : Y.Ring) : ℝ :=
  rank (kernel.ι f ≫ Γ.act a b (Y.all.of (b - a) s) ≫ g)

theorem leak_commutationDefect_le_mul_add {R : Type} [Ring R] [BigLength R] {Γ : GrMod (Y.all.deg H) (Spaces R)} {U V s τ} (f : Γ.obj a ⟶ U) (g : Γ.obj b ⟶ V) (m : s ∈ Y.all.sec ↑(b - a))
    (z : τ ∈ Y.all.sec ↑(a - a)) (l : rank (Γ.act a a (Y.all.of (a - a) τ)) = len (Γ.obj a)) : kernelCommutationDefectLeak f g s ≤ kernelCommutationDefectLeak f g (s * τ) + kernelCommutationDefectLeak f f τ := by
  simpa only [kernelCommutationDefectLeak, ← Tests.Filtration.act_of Γ z m, Category.assoc] using leak_rank_kernel_comp_le_add f _ l.ge

theorem leak_commutationDefect_zero {R : Type} [Ring R] [BigLength R] {Γ : GrMod (Y.all.deg H) (Spaces R)} {U V} (f : Γ.obj a ⟶ U) (g : Γ.obj b ⟶ V) : kernelCommutationDefectLeak f g 0 = 0 := by
  simp [kernelCommutationDefectLeak, show Y.all.of (b - a) 0 = 0 by simpa using Tests.Filtration.of_add (F := Y.all) (g := b - a) (zero_mem _) (zero_mem _)]

theorem leak_exists_sec_rank_eq_commutationDefect {M : Y.Mod H} (k : Rate.Fast.HasRows M) {U V} (f : ((toSpaces.obj ⟨M, k⟩).twist u).obj a ⟶ U) (g : ((toSpaces.obj ⟨M, k⟩).twist u).obj b ⟶ V) (x) :
    ∃ s ∈ Y.all.sec ↑(b - a), rank (kernel.ι f ≫ GrMod.act _ a b x ≫ g) = kernelCommutationDefectLeak f g s := by
  obtain ⟨s, m, e⟩ := exists_part (a + u) (b + u) x
  rw [add_sub_add_right_eq_sub] at m e
  exact ⟨s, m, congrArg (fun x => rank (kernel.ι f ≫ spMap (k _) (k _) (ModuleCat.Hom.hom x) ≫ g)) (e M)⟩

theorem rank_unit {s} (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) (i : IsUnit (𝕋.base.flat.fn s)) :
    rank ((free 𝕋 u pos).act a b (𝕋.base.flat.all.of (b - a) s)) = len ((free 𝕋 u pos).obj a) := by
  rw [act_eq, rank_spMap, Rk.range_left]
  exact (congrArg (fun Z => (Rk ⊤ Z).toReal) (LinearMap.ker_eq_bot.2 (Free.injective (pos := pos) (mem_shift m u) i))).trans (Rate.Fast.len_toSpaces (hasRows 𝕋 pos) (a + u)).symm

theorem FillsOdd.le_rk (k : Shows R S) (f : FillsOdd R a b r) (convex : IsConvex (b - a).1) (η0 : 0 < η) {D x} (c : 𝕋.Cleared H D x) (unit : IsUnit (mk₃ x))
    (sec : ∀ᶠ q in tripleUltrafilter, ∀ t ∈ c.p q, t.1 ∈ Y.all.sec ↑(b - a)) : len (S.obj b) ≤ rank (proj R a ≫ mx (limitMatrix₂ fun q => combine (R.act a b) (c.p q))) + (r + η) := by
  obtain ⟨_, v, odd, fills⟩ := f
  obtain ⟨ε, ε0, lt⟩ := exists_pos_mul_lt η0 (2 * len (S.obj a))
  have lim := (tendsto_mk₃ ((𝕋.change.hom <| Y.fn <| c.τ ·) * x)).eventually_const_le (u := 1 - ε) <| by
    rw [map_mul, rank_mul_unit unit, tendsto_nhds_unique (tendsto_mk₃ _) ((tendsto_mk₃ (Y.fn <| c.τ ·)).congr fun _ => (𝕋.change.hom.rank_map _).symm), ← seq_apply,
      isUnit_iff_rank.1 c.unit]; linarith
  rw [matrixHom_comp, ← limitMatrix_mul, rank_matrixHom]
  refine ge_of_tendsto ((tendsto_rank_limitMatrix _).add_const _) ?_
  filter_upwards [lim, sec, c.shares ε ε0] with q lim sec ⟨y, l, w, e⟩
  generalize c.p q = p at sec e
  have := (fills.complete (ρ := 2 * ε) odd convex).2 (fun i : Fin p.length => Y.toEven p[i.1].1) (fun i => ev p[i.1].2) (fun i => toEven_mem (sec _ (List.getElem_mem i.2))) <| by
    refine le_of_le_of_eq (b := ‖ev (𝕋.value p)‖) ?_ (by simp only [EvenSiteBaseChange.value, ← Fin.sum_univ_fun_getElem, map_sum, map_mul, fn_toEven, map_ev])
    have := (norm_sub_norm_le ..).trans ((congrArg norm e).trans_le ((Laurent.rank_mul_le_left ..).trans ((𝕋.change.hom.rank_map y).trans_le l)))
    rw [Pi.mul_apply] at lim; rw [norm_hom ev]; linarith
  rw [k.rk_one, k.rk_one] at this
  refine this.trans (add_le_add (Rk.real_mono' (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨v j, ?_⟩)) le_rfl) (by linarith))
  exact combine_fix (by simpa using fills.1 j 1) fun k i => ((lies_ev k).apart ((odd.apply j).apply i) disjoint_halves).commute

namespace Maps
variable (F : Maps R h u o pos 𝒞 (2 * η))

abbrev hom (c : Deg H) : (free 𝕋 u pos).obj c ⟶ sp (free_ne_top (Fin (n (c + o))) _) := spMap (hasRows 𝕋 pos (c + u)) _ (F.φ c)

theorem fix {U : Type} [AddCommGroup U] [Module 𝕋.base.flat.Cᵐᵒᵖ U] (fin) {f : U →ₗ[𝕋.base.flat.Cᵐᵒᵖ] _} (m : ∀ x, ∃ v, (v, f x) ∈ F.t.rel F.σ b) :
    spMap fin _ f ≫ proj R b = spMap fin _ f := (spMap_comp ..).trans <| congrArg _ <| LinearMap.ext fun v => by
  obtain ⟨_, -, -, -, -, -, -, x, g, -, (e : _ = f v)⟩ := m v
  have k q : R.act b b 1 *ᵥ (x q).2 = (x q).2 := LinearMap.eqOn_span (f := Mx.lin _ ∘ₗ .snd ..) (g := .snd ..)
    (Set.forall_mem_image.2 fun s _ => (Matrix.mulVec_mulVec ..).trans (congrArg (· *ᵥ _) (R.one_mul s.2))) (g q)
  change _ *ᵥ f v = _
  rw [← e, limitMatrix_mulVec _ (x · |>.2)]; simp only [k]

theorem hom_proj (m : a ∈ 𝒞) : F.hom a ≫ proj R _ = F.hom a := F.fix _ fun v => ⟨_, F.mem m v⟩

variable (k : Shows R S) (big : X.IsBig u) (ρ0 : 0 < ρ) (η0 : 0 < η) (first : Bijects S u ρ η h) (rest : ∀ c ∈ 𝒞, Bijects S u ρ η (c + o) ∧ Bijects S u ρ η (c + o + u))
  (ma : a ∈ 𝒞) (mb : b ∈ 𝒞) {τ : I → Y.Ring} {s : 𝕋.base.flat.Ring}
include k rest

include mb in
theorem cancel (l : ∀ᶠ q in tripleUltrafilter, τ q ∈ Y.all.sec u ∧ 1 - ρ ≤ ‖Y.fn (τ q)‖) {U} {g : U ⟶ _} (e : g ≫ proj R (b + o) = g) :
    rank g ≤ rank (g ≫ mx (limitMatrix₂ fun q => R.act (b + o) (b + o + u) (Y.toEven (τ q)))) + η := by
  have := rank_frobenius g (proj R _) (mx (limitMatrix₂ fun q => R.act (b + o) (b + o + u) (Y.toEven (τ q))))
  rw [proj_comp (l.mono fun _ l => R.mul_one (mem_step (toEven_mem l.1) _)), e, rank_const, k.rk_one, rank_matrixHom] at this
  linarith [ge_of_tendsto ((tendsto_rank_limitMatrix _).add_const η) (l.mono fun _ l =>
    le_of_max_le_left (k.le_rk (rest b mb).1 (toEven_mem l.1) (by rw [fn_toEven, norm_hom ev]; exact l.2)))]

include big ρ0 η0 first

include mb in
theorem small {U : Type} [AddCommGroup U] [Module 𝕋.base.flat.Cᵐᵒᵖ U] (fin) {f : U →ₗ[𝕋.base.flat.Cᵐᵒᵖ] _} (m : ∀ x, f x ∈ F.t.nulls (b + o + u)) :
    rank (spMap fin (free_ne_top _ _) f) ≤ 5 * η := (rank_spMap ..).trans_le <| ENNReal.toReal_le_of_le_ofReal (by positivity) <|
  (Rk.mono_left (Set.range_subset_iff.2 m)).trans (F.t.nulls_le big ρ0 η0 (k.thick first) (k.thick (rest b mb).2))

include ma mb in
theorem comm {p} (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) (ratio : IsRatio (𝕋.base.flat.fn s) τ p)
    (sec : ∀ᶠ q in tripleUltrafilter, τ q ∈ Y.all.sec u ∧ ∀ t ∈ p q, t.1 ∈ Y.all.sec ↑(b - a + u)) :
    rank (((free 𝕋 u pos).act a b (𝕋.base.flat.all.of (b - a) s) ≫ F.hom b) ≫ mx (limitMatrix₂ fun q => R.act (b + o) (b + o + u) (Y.toEven (τ q))) -
      F.hom a ≫ mx (limitMatrix₂ fun q => combine (R.act (a + o) (b + o + u)) (p q))) ≤ 5 * η := by
  rw [← add_sub_add_right_eq_sub b a u] at m
  rw [act_eq, square_eq]
  refine F.small k big ρ0 η0 first rest mb _ fun v => ?_
  have l := F.mem mb (Over.mul (Free.module 𝕋.base pos H) (a + u) (b + u) s v)
  rw [Free.mul_module m v] at l
  exact (Seed.sub_mem_nulls (c := b + o + u) ratio (by rwa [add_sub_cancel_left, gap_eq]) (F.mem ma v) l :)

omit k rest η0 first in
theorem good_one : ∀ᶠ _ : I in tripleUltrafilter, 1 ∈ Y.all.sec u ∧ 1 - ρ ≤ ‖Y.fn 1‖ := .of_forall fun _ => ⟨Y.all.one big.nonneg, by simp [ρ0.le]⟩

theorem onto (zero : 0 ∈ 𝒞) : len (S.obj (0 + o)) ≤ rank (F.hom 0) + 8 * η := by
  obtain ⟨w, l, m⟩ := F.large
  obtain ⟨f, g, eq, z⟩ := exists_rest (F.mem zero) m
  have c := cancel k rest zero (good_one big ρ0) (F.fix (free_ne_top _ _) fun x => ⟨_, z x⟩)
  erw [spMap_comp] at c
  grw [F.small k big ρ0 η0 first rest zero _ (f := _ ∘ₗ f) fun x => ?_] at c; swap
  · simpa only [Matrix.mulVec_zero, sub_zero] using!
      Seed.sub_mem_nulls (a := 0 + o) (c := 0 + o + u) (v := 0) (w := 0) ratio_one (by simp [Y.all.one big.nonneg]) (zero_mem _) (by rw [smul_zero]; exact z x)
  have e := RamanujanBound.rank_add_le (spMap (free_ne_top _ _) _ f) (spMap _ (hasRows 𝕋 pos (0 + u)) g ≫ F.hom 0)
  nth_rw 1 [spMap_comp, ← map_add, eq, rank_spMap, Free.range_comb] at e
  rw [k.rk_one, extent] at l; linarith [rank_comp_le_right (spMap (free_ne_top _ _) (hasRows 𝕋 pos (0 + u)) g) (F.hom 0)]

include ma mb

theorem kill (l : a.1 ≤ b.1) :
    rank ((free 𝕋 u pos).act a b (𝕋.base.flat.all.of (b - a) 1) ≫ F.hom b) ≤ rank (S.act (a + o) (b + o + u) (Y.all.of (b - a + u) 1)) + 6 * η := by
  have m : 1 ∈ Y.all.sec ↑(b - a + u) := Y.all.one (add_nonneg (sub_nonneg.2 l) big.nonneg)
  have c := F.comm k big ρ0 η0 first rest ma mb (𝕋.base.flat.all.one (sub_nonneg.2 l)) ratio_one (.of_forall fun _ => ⟨Y.all.one big.nonneg, List.forall_mem_singleton.2 m⟩)
  refine (cancel k rest mb (good_one big ρ0) (by rw [Category.assoc, F.hom_proj mb])).trans ?_
  grw [← sub_add_cancel (_ ≫ mx _) (F.hom a ≫ mx _), RamanujanBound.rank_add_le, c, rank_comp_le_right, rank_const]
  rw [← gap_eq (o := o)] at m ⊢
  rw [← k.rk m]; simp only [combine, List.map_singleton, List.sum_singleton, map_one, MulOpposite.op_one, one_smul]; linarith

theorem blocks {x : α → β → _} {y : α → β → _} {r : ℝ} (m : ∀ i j, x i j ∈ 𝕋.base.flat.all.sec ↑(b - a) ∧ IsScalar (x i j) (y i j))
    (l : ∀ᶠ n in late, (∀ i j, (y i j n).1 ∈ Y.all.sec ↑(b - a + u)) ∧ r ≤ blockMatrixRank fun i j => S.act (a + o) (b + o + u) (Y.all.of (b - a + u) (y i j n))) :
    r ≤ blockMatrixRank (fun i j => (free 𝕋 u pos).act a b (𝕋.base.flat.all.of (b - a) (x i j)) ≫ F.hom b) +
      Fintype.card α * (len (S.obj (a + o)) - rank (F.hom a) + Fintype.card β * (5 * η)) := by
  replace l := Summit.tendsto_stage.eventually l
  have c i j := F.comm k big ρ0 η0 first rest ma mb (m i j).1 (m i j).2.ratio (l.mono fun _ l => ⟨Y.all.one big.nonneg, List.forall_mem_singleton.2 (l.1 i j)⟩)
  replace c := (blockMatrixRank_le_add c).trans (add_le_add (blockMatrixRank_comp_le ..) le_rfl)
  simp only [combine, List.map_singleton, List.sum_singleton, map_one, MulOpposite.op_one, one_smul, toEven_central] at c
  rw [← gap_eq (o := o)] at l
  have e := blockMatrixRank_le_of_fix (F.hom_proj ma) fun i j => proj_comp (l.mono fun q l => R.mul_one (l.1 i j))
  rw [rank_const, k.rk_one] at e
  linarith [ge_of_tendsto (tendsto_blockMatrixRank fun q i j => R.act (a + o) (b + o + u) (y i j q.1)) (l.mono fun q l => l.2.trans_eq (k.scalars l.1).symm)]

variable (large : X.IsBig H) (wide : ∃ δ > (0 : ℝ), δ • H.1 ≤ u)
include large wide

theorem unit {r} (convex : IsConvex (b - a).1) (fills : FillsOdd R (a + o) (b + o + u) r) (s) (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) (us : IsUnit s) :
    len (S.obj (b + o + u)) ≤ rank ((free 𝕋 u pos).act a b (𝕋.base.flat.all.of (b - a) s) ≫ F.hom b) + (len (S.obj (a + o)) - rank (F.hom a)) + r + 6 * η := by
  obtain ⟨Q, q⟩ := X.exists_near convex
  obtain ⟨N, τ, near, t, st, i⟩ := exists_narrow_terms q m
  obtain ⟨τ', x, -, z, i', slow, -, e, -⟩ := 𝕋.exists_slow st
  obtain ⟨c, ratio, sec⟩ := exists_ratio large wide (g := b - a) (q.add near) (add_zero _).le slow e
  have low := fills.le_rk k (by rw [gap_eq]; exact Divisors.add_mem convex big.convex) η0 c (by rw [← e, map_mul, map_mul]; exact ((us.map _).mul i).mul (i'.map _))
    (by rw [gap_eq]; exact sec.mono fun _ => And.right)
  have le := F.comm k big ρ0 η0 first rest ma mb (right_mem (right_mem m (terms_mem near t)) z) ratio sec
  rw [mul_assoc, ← Tests.Filtration.act_of _ (by rw [sub_self]; exact right_mem (terms_mem near t) z) m] at le
  have fro := fill_le (F.hom_proj ma) le
  rw [rank_const, k.rk_one] at fro; linarith

theorem slow {D Q x} (near : X.Near D Q) (l : D ≤ (b - a).1) (m : s ∈ 𝕋.base.flat.all.sec D) (slow : 𝕋.IsSlow Q x) (e : 𝕋.base.flat.fn s = mk₃ x) :
    kernelCommutationDefectLeak (F.hom a) (F.hom b) s ≤ 6 * η := by
  obtain ⟨c, ratio, sec⟩ := exists_ratio large wide near l slow e
  refine (cancel k rest mb (τ := c.τ) ((sec.mono fun _ => And.left).and ((tendsto_mk₃ _).eventually_const_le (by
    rw [← seq_apply, isUnit_iff_rank.1 c.unit]; linarith))) (by rw [Category.assoc, Category.assoc, F.hom_proj mb])).trans ?_
  have := (rank_comp_le_right (kernel.ι (F.hom a)) _).trans (F.comm k big ρ0 η0 first rest ma mb (sec_le _ l m) ratio sec)
  rw [Preadditive.comp_sub, kernel.condition_assoc, zero_comp, sub_zero, ← Category.assoc] at this; exact (add_le_add this le_rfl).trans_eq (by ring)

theorem stable (s) : rank (kernel.ι (F.hom a) ≫ (free 𝕋 u pos).act a b s ≫ F.hom b) ≤ 24 * η := by
  have ratio {b : Deg H} {s τ} (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) (z : τ ∈ 𝕋.base.flat.all.sec 0) (i : IsUnit (𝕋.base.flat.fn τ)) :=
    have z : τ ∈ 𝕋.base.flat.all.sec ↑(a - a) := by rwa [sub_self]
    leak_commutationDefect_le_mul_add (F.hom a) (F.hom b) m z (rank_unit z i)
  have mid {b D Q s} (mb : b ∈ 𝒞) (q : X.Near D Q) (l : D ≤ (b - a).1) (m : ∀ n, s n ∈ (𝕋.base.flat.variety n).𝒜 (Q n)) : kernelCommutationDefectLeak (F.hom a) (F.hom b) s ≤ 6 * η + 6 * η := by
    obtain ⟨τ, _, _, z, i, x, y, e, e'⟩ := 𝕋.exists_slow m
    exact (ratio (sec_le _ l (terms_mem q m)) z (i.map _)).trans (add_le_add (F.slow k big ρ0 η0 first rest ma mb large wide q l (right_mem (terms_mem q m) z) x e)
      (F.slow k big ρ0 η0 first rest ma ma large wide .zero (by simp) z y e'))
  obtain ⟨s, m, e⟩ := leak_exists_sec_rank_eq_commutationDefect _ (F.hom a) (F.hom b) s
  obtain rfl | ⟨D, Q, q, l, i⟩ := id m
  · exact (e.trans (leak_commutationDefect_zero ..)).trans_le (by positivity)
  obtain ⟨N, τ, near, t, st, i⟩ := exists_narrow_terms (Y := 𝕋.base.flat) q ((Tests.Tower.mem_sec q).2 i)
  exact e.trans_le ((ratio m (terms_mem near t) i).trans ((add_le_add (mid mb (Model.Near.add q near) (by rwa [add_zero]) st) (mid ma near (by simp) t)).trans_eq (by ring)))

omit ma mb in
theorem isCover (zero : 0 ∈ 𝒞) : IsCover S (free 𝕋 u pos) u o 𝒞 η (FillsOdd R) F.hom where
  le m := by rw [← k.rk_one, ← rank_const, ← F.hom_proj m]; exact rank_comp_le_right ..
  onto := F.onto k big ρ0 η0 first rest zero
  stable a b := F.stable k big ρ0 η0 first rest a b large wide
  kill := F.kill k big ρ0 η0 first rest
  blocks a b := F.blocks k big ρ0 η0 first rest a b
  unit a b := F.unit k big ρ0 η0 first rest a b large wide

end Maps

end FormsAsCovers.Summit.Far.Tame
