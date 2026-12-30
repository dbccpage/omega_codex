import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Heights
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Growth
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Kernels
import Gln.GaussianModel.AllRanks.CountingFunctions.LegIncrement

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology Finset Cover
open GaussianFoundations.Integers (constants)
open Grand.Far (Const)
open Grand.Volume (Exact)
variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] {ι : Type} [Finite ι] {Z : GaussianFoundations.Flow}

open GaussianFoundations.Laurent GaussianFoundations.Laurent.Op in
theorem Cover.exact_range {𝒰 : Ultrafilter ℕ} (j : SitedFieldEmbedding (Const L) Ω) (σ : SitedFieldEmbedding Ω (FieldUltrapower 𝒰 L))
    (const : ∀ {ι : Type} [Finite ι] (C : (Const L).Sub ι), σ (j C) = udiag 𝒰 L ((constants L).incl C)) : Exact j.range := by
  have x : Exact (constants L) := ⟨fun ι _ _ => (exists_fresh_packing L ι Set.countable_empty).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩, QuaternionForms.Global.exchanges_constants L⟩
  refine ⟨(SubField.HasPackings.of_image (k := ⊤) (constants L).incl (by rw [← SitedFieldEmbedding.range, SubField.range_incl]; exact x.packings)).image j, fun t _ c g R r fix => ?_⟩
  have := Exact.products (constants L)
  choose X _ e using fun a : Elem Ω => exists_ultralimit_eq (σ a.X)
  obtain ⟨θ, m, u, o, h⟩ := QuaternionForms.Global.exchanges_constants L _ (Set.subset_univ _) (c.image2 Set.countable_univ fun a i => ⟨X a i⟩) g R r fix
  obtain ⟨x, rfl⟩ := (range_graph_iff (constants L).incl).1 ((SubField.range_incl _).ge m)
  obtain ⟨y, unit, graph⟩ := exists_unit ((isPacking_graph.2 (isUnit_iff_rank.2 (show ‖x‖ = 1 by simpa using isUnit_iff_rank.1 u))).hom j.toHom)
  refine ⟨y, ⟨_, trivial, graph.symm⟩, unit, Op.lies_iff.2 (graph ▸ j.on (Op.lies_iff.1 ((OpHom.lies_iff _).1 o))), fun a i => σ.isometry.injective ?_⟩
  have eq (j) := h _ (Set.mem_image2_of_mem i (Set.mem_univ j))
  simp only [graph_ofFEmb] at eq
  rw [graph, map_turn, const, SitedFieldEmbedding.map_perm, ← e, ← ultralimit_perm]
  simp only [← eq]; exact (ultralimit_turn ..).symm

namespace CoverField
variable (F : CoverField L)

instance : Exact F.consts := exact_range _ ((udiag (hyperfilter ℕ) L).comp F.incl) (by simp)
instance : Exact F.sqConsts := exact_range _ ((F.incl.upow _).comp F.slices) fun C => by rw [SitedFieldEmbedding.comp_apply, ← leg₁_const, slices_leg₁]; simp
instance : Laurent.Products F.lin := Exact.products F.consts
instance : Laurent.Products F.Sq := Exact.products F.sqConsts

structure Moderate extends Cells F.consts 1 where
  kernel (q w) : ∃ K, E q w = sys ⊤ K ∧ (range ((4 * q) ^ e * w)).inf (fun j : ℕ => F.flow j K) = ⊥
  dense : toCells.field F.scaling {F.height} = ⊤

theorem moderate_of_finiteDim (N : Integers.Cover (thetaCode L) Z) (dim : FiniteDim Z) : Nonempty (of N).Moderate := by
  choose _ z pos act using exists_act_frob N
  obtain ⟨A, a, gen, e, c, h, c0, h0, cells⟩ := exists_cells N dim (z := fun j => z j) (pos ·)
  obtain ⟨F, hF⟩ : ∃ F, of N = F := ⟨_, rfl⟩
  have field : F.field = N.field := hF ▸ rfl
  have mem (X : F.lin.Sub Unit) : N.field (F.incl X) := field.le (F.field.incl_mem X)
  choose K m corank bot follow using cells
  choose K' eq using fun q w => F.field.exists_incl (field.ge (m q w))
  obtain rfl : (fun q w => F.incl (K' q w)) = K := funext₂ eq
  replace bot (q w : ℕ+) : (range ((4 * q) ^ e * w)).inf (fun j : ℕ => F.flow j (K' q w)) = ⊥ := by
    rw [← rk_eq_zero, ← F.incl.rk_eq, apply_inf_eq_inf_comp (F.incl ·) (by simp) (by simp), ← bot q w]
    simp only [Function.comp_def, incl_flow, act _ (mem _)]
  have cell (q w : ℕ+) : IsCell F.consts (sys ⊤ (K' q w)) (((4 * q) ^ e * w) ^ 1) := isCell_top (by simpa using corank q w) (by
    rintro _ ⟨C, -, rfl⟩
    simpa using exc_le_mul_of_conjugates_inf_bot (B := ⊥) (N := F.const C) (fun j => F.flow j) (by simp) (by simp) (by simp) (bot q w))
  let 𝒞 : Cells F.consts 1 := ⟨Exact.rich _, e, _, cell⟩
  refine hF ▸ ⟨𝒞, fun q w => ⟨_, rfl, bot q w⟩, top_unique fun ι _ X _ => ?_⟩
  suffices N.field ≤ (𝒞.field F.scaling {F.height}).image F.incl from (SubField.preimage_image F.incl).le (this (field.le (F.field.incl_mem X)))
  refine gen.trans (iSup_le fun j => Integers.fieldOf_le.2 ⟨fun _ _ X n => ?_, fun u => ?_⟩)
  · obtain ⟨X, rfl⟩ := F.field.exists_incl (F.constants_le n)
    exact ⟨X, Cells.mem_field (Cells.tame_const (F.consts_iff.2 n)), rfl⟩
  obtain ⟨a, _, fin⟩ := a j
  replace follow q w := follow q w j
  replace c0 : 0 ≤ c j := c0 j
  replace h0 : 0 ≤ h j := h0 j
  generalize A j = A, c j = c, h j = h at a fin follow c0 h0 ⊢
  obtain ⟨B, b⟩ := F.field.exists_incl (field.ge (N.act.mem u a))
  have u0 := Z.exp_pos u
  refine ⟨B, Cells.mem_field ⟨⟨h * Z.exp u + 2 * c * (1 + (Z.exp u)⁻¹), by positivity, fun q w t t0 => ?_⟩, ?_⟩, b⟩
  swap
  · simp only [mem_singleton, forall_eq]; show Bdl (F.field.incl B); rw [b]; exact (fin u).1
  have same : F.incl (F.scaling.emb t B) = N.act (u * z t.log) A := by rw [scaling_emb, incl_flow, ← act _ (mem B), incl, b, N.act.mul_apply _ _ a]
  generalize F.scaling.emb t B = B at same
  obtain rfl | ne := eq_or_ne B ⊤
  · rw [Lower.Cost.const _ F.consts.top]; positivity
  obtain ⟨i, X, n, large, near⟩ := follow q w (u * z t.log)
  obtain ⟨X, rfl⟩ := F.field.exists_incl (F.constants_le n)
  have exp : Z.exp (u * z t.log) = Z.exp u * t := by rw [Z.exp_mul, Flow.exp.eq_1 Z (z _), pos, Real.exp_log t0]
  rw [← (N.act (u * z t.log)).rk_eq a] at large
  simp only [← same, exp, ← Hom.map_sup, Emb.rk_eq, Emb.excess_hom_eq] at i large near
  obtain ⟨S, o, o'⟩ := show Indep B (K' q w) from i.imp fun _ => And.imp F.incl.on_iff.1 F.incl.on_iff.1
  have n0 : 0 < 𝒞.n q w := (cell q w).pos
  have one : 1 - rk (K' q w) = (𝒞.n q w)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [Cells.n, 𝒞] using corank q w)
  have ρ : 0 < 1 - rk B := excess_top_eq_one_sub_rk B ▸ (Sys.over_sys.1 ((over_top (k := F.consts)).2 ne)).2.2
  rw [𝒞.eq_corank_mul_hull_sub_for_cost ne, show 𝒞.E q w = sys ⊤ (K' q w) from rfl, sys_mul (by simp) o (by simp) o', inf_idem, Sys.hull_sys, excess_top_eq_one_sub_rk, Indep.rk_sup ⟨S, o, o'⟩, sub_sub_cancel, one]
  generalize 𝒞.n q w = ν at *
  grw [rawHull_le (by positivity) (F.consts_iff.2 n), excess_top_eq_one_sub_rk, near.le, ← large.le, one]
  refine le_trans (b := ν * (h * Z.exp u * t / w + 2 * c * (1 + (Z.exp u)⁻¹ * t⁻¹) / q)) (le_of_eq (by field_simp; ring)) ?_
  rw [← sub_nonneg]; ring_nf; positivity

theorem moderate_of_lie (N : Integers.Cover (thetaCode L) Z) (lie : Z.Lie) : Nonempty (of N).Moderate := moderate_of_finiteDim N (.of_lie lie)

namespace Moderate
variable {F} (𝓜 : F.Moderate)

abbrev IsTame : Sys F.lin → Prop := 𝓜.toCells.IsTame F.scaling {F.height}

theorem exists_tame : ∃ A : F.lin.Sub Unit, 𝓜.Tame F.scaling {F.height} A ∧ ¬Neutral (F.incl A) := by
  by_contra! h
  obtain ⟨s, t, ne⟩ := (thetaCode L).exists_ne
  obtain ⟨A, e⟩ := F.field.exists_incl (F.int_le ((thetaCode L).mem s))
  have n : Neutral (F.field.incl A) := closure_minimal (t := {A | Neutral (F.incl A)}) h ((closed_neutral _).preimage F.incl.continuous) (Cells.dense_tame 𝓜.dense A)
  exact ne (((closedFlow L).neutral (t - s) (e ▸ n)).symm.trans (((closedFlow L).theta ..).trans (by rw [add_sub_cancel])))

theorem upLow : Count.Sizes.UpLow {F.height} 1 𝓜.IsTame := by
  have sc : ∀ h ∈ ({F.height} : Count.Sizes _), F.scaling.Scales h := by simpa only [mem_singleton, forall_eq] using F.scales
  obtain ⟨A, a, n⟩ := 𝓜.exists_tame
  have x : 𝓜.IsTame (sys ⊤ A) := ⟨A, by rintro rfl; simp at n, a, rfl⟩
  obtain ⟨s, size⟩ := x.size
  obtain ⟨C, h⟩ := Scaling.Leg.gains ⟨F.scales, x.size, fun h => n h.ht_eq_zero⟩ 𝓜.rich
  refine Cells.upLow 𝓜.dense sc ⟨C + ⌈s⌉₊, ((eventually_ge_atTop 1).mono fun t one => ?_).frequently⟩
  obtain ⟨y, y0, p, rfl, g⟩ := h t one
  exact ⟨_, (x.flow sc y0).pow p, ((size.flow sc y0).pow p).mono (by push_cast; nlinarith [Nat.le_ceil s, C.cast_nonneg (α := ℝ)]), g.mono subset_rfl (by simp)⟩

@[simps] def square : Cells F.sqConsts 2 := ⟨Exact.rich _, 𝓜.e, fun q w => sysMap F.leg₁ (𝓜.E q w) * sysMap F.leg₂ (𝓜.E q w), fun q w => by
  obtain ⟨K, e, bot⟩ := 𝓜.kernel q w
  have size := (𝓜.isCell q w).size
  obtain ⟨g, S, o, o'⟩ := exists_indep (F.leg₁ K) (F.leg₂ K)
  have inf {f : F.lin.Sub Unit → F.Sq.Sub Unit} (a b) := (apply_inf_eq_inf_comp f a b).symm.trans (congrArg f bot)
  have eq : sysMap F.leg₁ (sys ⊤ K) * sysMap F.leg₂ (sys ⊤ K) = sys ⊤ (F.leg₁ K ⊔ perm g (F.leg₂ K)) := by
    rw [sysMap_sys, sysMap_sys, ← sys_perm g _ (F.leg₂ K), sys_mul (by simp) o (by simp) o']; simp
  rw [e, eq]
  refine isCell_top ?_ ?_
  · rw [Indep.rk_sup ⟨S, o, o'⟩]
    replace size : (4 * q) ^ 𝓜.e * w * (1 - rk K) = 1 := by simpa [e, excess_top_eq_one_sub_rk] using size.symm
    simp only [Emb.rk_eq, sub_sub_cancel, ← sq, ← mul_pow, size, one_pow]
  rintro _ ⟨C, -, rfl⟩
  have a := exc_le_mul_of_conjugates_inf_bot (n := (4 * q) ^ 𝓜.e * w) (N := F.sqConst C) (fun j => F.flows j 0) ⟨S, o, o'⟩ (by simp) (by simp)
    (by simpa [Function.comp_def] using inf (f := (F.leg₁ ·)) (by simp) (by simp))
  have b := exc_le_mul_of_conjugates_inf_bot (n := (4 * q) ^ 𝓜.e * w) (K := perm g (F.leg₂ K)) (B := ⊥) (N := F.sqConst C) (fun j => F.flows 0 j) (by simp) (by simp) (by simp)
    (by simpa [Function.comp_def] using inf (f := fun X => perm g (F.leg₂ X)) (by simp) (by simp))
  grw [sup_bot_eq, a] at b
  simpa [sq, mul_assoc] using b⟩

abbrev IsSqTame : Sys F.Sq → Prop := 𝓜.square.IsTame F.sqScaling F.sqSizes

theorem lipschitz_leg {a b : SitedFieldEmbedding F.lin F.Sq} (e : ∀ q w, 𝓜.square.E q w = sysMap a (𝓜.E q w) * sysMap b (𝓜.E q w))
    (const : ∀ C : (Const L).Sub Unit, a (F.const C) = F.sqConst C) (flow : ∀ t (X : F.lin.Sub Unit), F.flows t t (a X) = a (F.flow t X))
    {A : F.lin.Sub Unit} : 𝓜.Lipschitz F.scaling A → 𝓜.square.Lipschitz F.sqScaling (a A) := by
  refine fun ⟨C, C0, h⟩ => ⟨C, C0, fun q w t t0 => ?_⟩
  replace h := h q w t t0
  rw [sqScaling_emb, flow]; rw [scaling_emb] at h
  generalize F.flow t.log A = A at h
  obtain rfl | ne := eq_or_ne A ⊤
  · rw [(𝓜.square.cost q w).const ⟨⊤, trivial, by simp⟩]; positivity
  have ne' : a A ≠ ⊤ := by simpa using a.isometry.injective.ne ne
  have c : IsCell _ _ (𝓜.n q w) := 𝓜.isCell q w
  have n0 := c.pos
  have o (σ : SitedFieldEmbedding F.lin F.Sq) : (sysMap σ (𝓜.E q w)).Over F.sqConsts ⊤ := by
    obtain ⟨K, e, -⟩ := 𝓜.kernel q w
    rw [e, sysMap_sys, Sys.over_sys, Emb.excess_hom_eq]; exact ⟨⟨⊤, trivial, by simp⟩, trivial, by simpa [e] using c.over.pos⟩
  have l := (hull_mul_le_of_size (R := 𝓜.n q w) (Λ := 2 * 𝓜.n q w) 𝓜.square.rich ((over_top.2 ne').mul (o a)) (o b) (by simpa using c.size.le) (by positivity))
  have k := hull_map_le (k := F.consts) (k' := F.sqConsts) (Λ := 2 * 𝓜.n q w) a (by rintro _ ⟨C, -, rfl⟩; exact ⟨C, trivial, (const C).symm⟩) (sys ⊤ A * 𝓜.E q w) (by positivity)
  rw [map_mul, sysMap_sys, show a (⊤ : F.lin.Sub Unit) = ⊤ by simp] at k
  have ρ := sub_nonneg.2 (rk_le_one A)
  rw [Cells.eq_corank_mul_hull_sub_for_cost _ ne] at h
  rw [Cells.eq_corank_mul_hull_sub_for_cost _ ne', Emb.rk_eq, e, ← mul_assoc (sys _ _), show 𝓜.square.n q w = 𝓜.n q w * 𝓜.n q w by simp [Cells.n, sq], mul_left_comm 2]
  grw [l, k]; linear_combination 𝓜.n q w * h

theorem tame_legs {A : F.lin.Sub Unit} (a : 𝓜.Tame F.scaling {F.height} A) :
    𝓜.square.Tame F.sqScaling F.sqSizes (F.leg₁ A) ∧ 𝓜.square.Tame F.sqScaling F.sqSizes (F.leg₂ A) := by
  have x : Bdl (F.sight (F.leg₁ A)) := by rw [sight_leg₁]; exact (stay L).bdl_iff.2 (a.2 _ (mem_singleton_self _))
  have y : Bdl (F.sight (F.leg₂ A)) := by rw [sight_leg₂]; exact (F.neutral_frozen A).1
  exact ⟨⟨𝓜.lipschitz_leg (fun _ _ => rfl) (by simp) (by simp) a.1, F.forall_sqSizes.2 ⟨x, show Bdl (F.sight (F.swap _)) by rwa [swap_leg₁]⟩⟩,
    𝓜.lipschitz_leg (fun _ _ => mul_comm ..) (by simp) (by simp) a.1, F.forall_sqSizes.2 ⟨y, show Bdl (F.sight (F.swap _)) by rwa [swap_leg₂]⟩⟩

theorem sq_dense : 𝓜.square.field F.sqScaling F.sqSizes = ⊤ := by
  have key (σ : SitedFieldEmbedding F.lin F.Sq) (c : ∀ {ι : Type} [Finite ι] (C : (Const L).Sub ι), σ (F.const C) = F.sqConst C)
      (h : ∀ A : F.lin.Sub Unit, 𝓜.Tame F.scaling {F.height} A → 𝓜.square.Tame F.sqScaling F.sqSizes (σ A))
      ⦃ι : Type⦄ [Finite ι] (X : F.lin.Sub ι) : (𝓜.square.field F.sqScaling F.sqSizes).preimage σ X := by
    let G := (𝓜.square.field F.sqScaling F.sqSizes).preimage σ
    obtain _ | _ := isEmpty_or_nonempty ι
    · exact top_unique (a := X) (fun y _ => Subsingleton.elim 0 y ▸ zero_mem X) ▸ G.top
    obtain ⟨S, s, o⟩ := exists_on X
    obtain ⟨_, packs, ⟨Φ, -, rfl⟩, off⟩ := Lower.exists_packing 𝓜.rich ι s
    have := G.toClass.unpack (Ψ := F.const Φ) (Cells.mem_field (Cells.tame_const ⟨Φ, trivial, (c Φ).symm⟩))
      (map_mem_closure σ.continuous (Cells.dense_tame 𝓜.dense (pack (F.const Φ) X)) h)
    rw [packs.packs.unpack_pack] at this
    exact Class.IsCopyClosedClass.of_inf_pow (P := G.toClass) ⟨G.closed, G.perm_mem⟩ ⟨S, o, (On _).packBase off⟩ packs.base_ne_bot this
  exact top_unique fun _ _ A _ => mem_of_legs (key F.leg₁ (by simp) fun _ a => (𝓜.tame_legs a).1) (key F.leg₂ (by simp) fun _ a => (𝓜.tame_legs a).2) A

theorem sq_upLow : F.sqSizes.UpLow 2 𝓜.IsSqTame := by
  obtain ⟨A, a, n⟩ := 𝓜.exists_tame
  have ne (σ : SitedFieldEmbedding F.lin F.Sq) : σ A ≠ ⊤ := by simpa using σ.isometry.injective.ne (show A ≠ ⊤ by rintro rfl; simp at n)
  have x : 𝓜.IsSqTame (sys ⊤ (F.leg₁ A)) := ⟨_, ne _, (𝓜.tame_legs a).1, rfl⟩
  have y : 𝓜.IsSqTame (sys ⊤ (F.leg₂ A)) := ⟨_, ne _, (𝓜.tame_legs a).2, rfl⟩
  have sub₁ : {F.height₁} ⊆ F.sqSizes := by simp [sqSizes]
  have sub₂ : {F.height₂} ⊆ F.sqSizes := by simp [sqSizes]
  replace n : ¬Neutral (F.sight (F.leg₁ A)) := by simpa using n
  obtain ⟨⟨s, size⟩, s', size'⟩ := And.intro x.size y.size
  obtain ⟨C, h⟩ := Scaling.Leg.gains ⟨F.scales₁, ⟨_, size.subset sub₁⟩, fun h => n h.ht_eq_zero⟩ 𝓜.square.rich
  obtain ⟨C', h'⟩ := Scaling.Leg.gains ⟨F.scales₂, ⟨_, size'.subset sub₂⟩, fun h => n (F.swap_leg₂ A ▸ h.ht_eq_zero)⟩ 𝓜.square.rich
  obtain ⟨D, both⟩ := Count.Sizes.Gains.mul (k := F.sqConsts) 1 1 (C + C')
  have flat : Neutral (F.height₂.emb (F.leg₁ A)) := show Neutral (F.sight (F.swap _)) by simpa using F.neutral_frozen A
  have zero := Count.Sizes.Size.of_ht (H := {F.height₂}) x.over (by simpa only [mem_singleton, forall_eq] using flat.1)
  rw [sum_singleton, flat.2, zero_div] at zero
  refine Cells.upLow 𝓜.sq_dense F.sqScales ⟨D + ⌈s + s'⌉₊, ((eventually_ge_atTop 1).mono fun t one => ?_).frequently⟩
  obtain ⟨⟨u, u0, p, e, g⟩, v, v0, q, e', g'⟩ := And.intro (h t one) (h' t one)
  refine ⟨_, ((x.flow F.sqScales u0).pow p).mul ((y.flow F.sqScales v0).pow q), (((size.flow F.sqScales u0).pow p).mul ((size'.flow F.sqScales v0).pow q)).mono ?_,
    (both _ _ _ _ _ t 𝓜.square.rich sub₁ sub₂ (g.mono subset_rfl (by simp)) (g'.mono subset_rfl (by simp)) ?_).mono subset_rfl (by simp)⟩
  · rw [← mul_assoc, ← mul_assoc, e, e']; push_cast; nlinarith [Nat.le_ceil (s + s'), D.cast_nonneg (α := ℝ)]
  · exact (((zero.flow (by simpa only [mem_singleton, forall_eq] using F.scales₂) u0).pow p).le (by positivity)).trans (by simp only [mul_zero]; positivity)

end Moderate
end CoverField
end FormsAsCovers.Powers
