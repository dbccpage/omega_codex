import Gln.GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Exponents
import Gln.GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Maps
import Gln.GaussianModel.FormsAsCovers.FibrePowers.BaseChange.Main
import Gln.GaussianModel.FormsAsCovers.Sheaf.GenericFibre.Defs

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open GaussianFoundations.Laurent QuaternionForms
open Grand.Variety (late ev od HasPoints Consts)
open Grand.Volume (Exact)
open Grand.Chow (of)
open Exponents (both part)
open scoped Grand.Volume

variable {F Ω : Lin} [Tensor F] [Tensor Ω] [Complete F] [Complete Ω] [Products F] [Products Ω] {k₁ : SubField F} {k₀ k : SubField Ω} [Exact k₁] [Exact k₀] [Exact k]
  {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] {𝓕 : J → Factor} {φ₁ : Flow k₁} {φ₀ : Flow k₀} {φ : Flow k} {g : J' → J}

theorem vol_pos_of_smul_le {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d} (X : Grand.Variety K E d) {t : ℚ} {P} (p : 0 < t) (l : (t : ℝ) • X.H ≤ P) : 0 < X.vol P := by
  obtain ⟨v, q, s⟩ := X.axioms.stable t p
  exact ENNReal.ofReal_pos.1 ((ENNReal.ofReal_pos.2 q).trans_le (Variety.Pads.Rk_space s ▸ X.axioms.Rk_Γ P ▸ Rk.mono_left ((X.space_mono l).trans (X.space_le_Γ P))))

theorem IsRatio.baseChange {K K' E : Type} [OpField K] [OpField K'] [AddCommGroup E] [Module ℚ E] {j : K →ₒ K'} {X : Variety.Pads K E} {Y} {s} (h : IsRatio X {s})
    (b : BaseChange j X Y) : IsRatio Y {b.hom s} := fun ε e => (h ε e).imp fun D => .imp_right fun h => h.mono fun i ⟨σ, m, u, g, y, n, h⟩ => by
  have map {A x} := Variety.map_mem_span (T := A) (x := x) j.toRingHom b.hom.toRingHom.toAddMonoidHom (by simp [b.const])
  obtain ⟨x, k, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (h s rfl)
  refine ⟨b.hom σ, by simpa [b.pad, Set.image_union, Set.singleton_one] using map m, u.map _, g, b.hom y, by simpa, ?_⟩
  rintro _ rfl
  exact Submodule.mem_sup.2 ⟨b.hom x, by simpa [b.pad, Set.image_image] using map k, _, ⟨b.hom w, rfl⟩, by simpa using congrArg b.hom e⟩

def IsFixed {K k E E' E'' : Type} [OpField K] [OpField k] [Consts K k] [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E'] [AddCommGroup E''] [Module ℚ E'']
    {a b c : ℕ} {B : Grand.Variety K E a} {Y : Grand.Variety k E' b} {X : Grand.Variety K E'' c} (T : Sheaf.Same.TotalSpaceStructure B Y X) : Prop :=
  ∃ (j : k →ₒ B.F) (i : Y.F →ₒ X.F) (_ : Consts B.F X.F), T.onB = (UltraPower.diag late).comp j ∧ T.onX = (UltraPower.diag late).comp i ∧
    T.up = Variety.emb B.Lim X.Lim ∧ (∀ a, Variety.emb B.F X.F (Variety.emb K _ a) = Variety.emb K _ a) ∧ (∀ c, IsRatio B.toPads {j c}) ∧
    ∃ (I : Type) (U : Ultrafilter I) (p : I → X.F → B.F), Variety.IsPoints U p ∧ ∀ ω s, p ω (i s) ∈ Set.range j

variable (g) in
structure Fibration (𝓑 : Compositum (fun b => 𝓕 (g b)) φ₁) (𝓧 : Compositum 𝓕 φ₀) (𝓨 : Compositum 𝓕 φ) extends Link g 𝓑 𝓧 where
  emb_eq : 𝓨.emb = 𝓧.emb
  flow_eq : φ.emb = φ₀.emb
  flow (t : ℝ) : 0 < t → ∀ A : F.Sub Unit, σ (φ₁.emb t A) = φ₀.emb t (σ A)
  range {ι : Type} [Finite ι] {X : Ω.Sub ι} : k X ↔ ∃ A, σ A = X
  le : k₀ ≤ k
  of_const {ι : Type} [Finite ι] {A : F.Sub ι} : k₀ (σ A) → k₁ A

namespace Fibration
variable {𝓑 : Compositum (fun b => 𝓕 (g b)) φ₁} {𝓧 : Compositum 𝓕 φ₀} {𝓨 : Compositum 𝓕 φ} (L : Fibration g 𝓑 𝓧 𝓨) {R : ∀ j, (𝓕 j).Ruler}
  (𝓢₁ : 𝓑.smallness.Stable late (𝓑.ruler fun b => R (g b))) (𝓢₀ : 𝓧.smallness.Stable late (𝓧.ruler R)) (𝓢 : 𝓨.smallness.Stable late (𝓨.ruler R))
  {i : J'} {e d : ℕ} (e₁ : 𝓢₁.D = e) (e₀ : 𝓢₀.D = (e + d : ℕ)) (e₂ : 𝓢.D = d) (e0 : 0 < e) (d0 : 0 < d) (full : (𝓕 (g i)).d = e) (base : 𝓧.HasBase (g i) d)
include L e0 d0 full base

theorem exists_tendsto_num : ∃ c > 0, ∀ D Q, IsPolytope D → IsPolytope Q →
    Tendsto (fun t : ℕ => (𝓧.numbers 𝓢₀ e₀).num (((t : ℝ) • Chow.map (expMap 𝓕 g) (of D) + of Q) ^ (e + d)) / t ^ e) atTop
      (𝓝 (c * (𝓨.numbers 𝓢 e₂).num (of Q ^ d) * (𝓑.numbers 𝓢₁ e₁).num (of D ^ e))) := by
  have first := L.isRuzsa 𝓢₁ 𝓢₀ L.flow e₁ e₀
  have second := Link.isRuzsa (g := fun j => j) (𝓑 := 𝓧) (𝓚 := 𝓨) ⟨.id Ω, (L.le ·), fun _ _ _ _ => by rw [L.emb_eq]; rfl⟩ 𝓢₀ 𝓢 (fun _ _ _ => by rw [L.flow_eq]; rfl) e₀ e₂
  rw [show expMap 𝓕 (fun j => j) = .id _ from AddMonoidHom.ext Finset.univ_sum_single] at second
  have a := IsPolytope.sum (s := .univ) fun b _ => isPolytope_lift (𝓕 := fun b => 𝓕 (g b)) (R (g b)).polytope
  have a0 : 0 ≤ ∑ b, lift (𝓕 := fun b => 𝓕 (g b)) b (R (g b)).Q := Finset.sum_nonneg fun _ _ _ => (R _).nonneg _
  have h := IsPolytope.sum (s := .univ) fun j _ => isPolytope_lift (R j).polytope
  have h0 : 0 ≤ ∑ j, lift j (R j).Q := Finset.sum_nonneg fun _ _ _ => (R _).nonneg _
  have big := (div_pos_iff_of_pos_right (by positivity)).1 (𝓑.vol_pos_of_le 𝓢₁ e₁ fun _ => le_rfl)
  refine exists_product_formula first second e0 d0 a a0 big h h0 ((div_pos_iff_of_pos_right (by positivity)).1 (𝓨.vol_pos_of_le 𝓢 e₂ fun _ => le_rfl)) ?_ fun _ _ =>
    Link.num_add_eq (𝓑 := 𝓑) ⟨L.σ, fun h => L.le (L.const h), fun b _ _ A => by rw [L.emb_eq, L.same]⟩ 𝓢 (L.flow_eq ▸ L.flow) e₂ fun A => L.range.2 ⟨A, rfl⟩
  subst full
  obtain ⟨c, c0, lim⟩ := Compositum.exists_leading 𝓢₀ e₀ base (by positivity)
  refine pos_of_mul_pos_right ((div_pos_iff_of_pos_right (show 0 < c * ((𝓕 (g i)).d + d).factorial by positivity)).1 (lt_of_lt_of_le (by simp)
    (le_of_tendsto_of_tendsto (lim 1 one_pos 1 one_pos) ((first.tendsto e0 a a0 big a h a0 h0).div_const _) ((eventually_gt_atTop 0).mono fun t t0 => ?_)))) (by simp)
  have p := (a.nsmul t).comp (expMap 𝓕 g)
  dsimp only
  grw [Compositum.hull_along_mul 𝓢₀ e₀ (by positivity) one_pos (by positivity), min_le_left, Rat.cast_one, one_smul,
    Volume.vol_mono _ ((isPolytope_lift ((R _).polytope.ratCast_smul (by simp))).add h) (p.add h) (add_le_add (fun G => ?_) le_rfl), Volume.vol, Chow.of_add p.toric h.toric,
    Chow.map_of _ (a.nsmul t).toric]
  · exact le_of_eq (by field_simp)
  · rw [Pi.smul_apply, nsmul_eq_mul, Finset.sum_apply]
    exact mul_le_mul (by simp) ((lift_expMap i _ G).ge.trans (Finset.single_le_sum (f := fun b => lift (𝓕 := fun b => 𝓕 (g b)) b (R (g b)).Q _) (fun _ _ => (R _).nonneg _)
      (Finset.mem_univ i))) ((R _).nonneg _) (by simp)

local notation "K" => Op k₀.lin

variable [HasPoints (Op k₁.lin) (Op F)] [HasPoints (Op k₀.lin) (Op Ω)] [HasPoints (Op k.lin) (Op Ω)] [Algebra ℚ (Op F)] [Algebra ℚ (Op Ω)] [Consts (Op k₀.lin) (Op k.lin)]

set_option maxHeartbeats 1000000 in
theorem exists_model_of_base_isFixed (tower : ∀ a, Variety.emb (Op k.lin) (Op Ω) (Variety.emb K _ a) = Variety.emb K _ a)
    (bounded : ∀ X : Sys F, X.Over k₁ ⊤ → 𝓑.smallness.Bounded late fun _ => X) {S : Set (Σ b, Finset (Op (𝓕 (g b)).F))} (count : S.Countable)
    (ratios : ∀ B : 𝓑.Model (𝓑.numbers 𝓢₁ e₁), (∀ N ∈ S, IsRatio B.X.toPads (Variety.emb (Op F) B.X.F '' (𝓑.op N.1 '' N.2))) → ∀ c, IsRatio B.X.toPads {Variety.emb (Op F) _ c})
    (s : Finset (∀ j, (𝓕 j).E)) : ∃ (A : 𝓑.Model (𝓑.numbers 𝓢₁ e₁)) (Y : 𝓨.Model (𝓨.numbers 𝓢 e₂)) (X : 𝓧.Model (𝓧.numbers 𝓢₀ e₀)) (j : Op k₁.lin →ₒ K)
      (B : Grand.Variety K A.E e) (b : BaseChange j A.X.toPads B.toPads) (T : Sheaf.Same.TotalSpaceStructure B Y.X X.X), B.numbers = A.X.numbers ∧
        (∀ ψ ∈ s, ψ ∈ Set.range Y.f ∧ (fun b => ψ (g b)) ∈ Set.range A.f) ∧ X.f.comp T.fibre = Y.f ∧ X.f.comp T.base = (expMap 𝓕 g).comp A.f ∧
        (∀ a, T.onX (Variety.emb (Op Ω) _ a) = UltraPower.diag late (Variety.emb (Op Ω) _ a)) ∧
        (∀ a, T.up (UltraPower.diag late (b.hom (Variety.emb (Op F) _ a))) = UltraPower.diag late (Variety.emb (Op Ω) _ (OpHom.ofFEmb L.σ a))) ∧ IsFixed T := by
  obtain ⟨Q, le, frames⟩ := exists_exponents R s
  obtain ⟨𝔅, memB⟩ := frames g
  obtain ⟨𝔜 : Exponents Q, memY⟩ := frames fun j => j
  have inv (m : ℕ) : 0 < 1 / (m + 1 : ℝ) / 3 := by positivity
  let u n ψ := 𝓧.units (both 𝔅 𝔜) ψ n
  let σ := OpHom.ofFEmb L.σ
  obtain ⟨_, _, _, _, _, _, t₁, scalar, free⟩ := Variety.exists_variables (Op k₁.lin) (Op F) 𝔅.E
  obtain ⟨A, numA, sumA, _, ⟨coversA, -, evenA, shapeA⟩, growthA, narrowA⟩ := 𝓑.exists_variety_on 𝓢₁ e₁ _ e0 𝔅.f 𝔅.polytope 𝔅.nonneg 𝔅.absorbs 𝔅.push
    (𝓑.vol_pos_of_le 𝓢₁ e₁ fun _ => le _) scalar ⟨t₁, free⟩ (count.image fun N => ((0 : 𝔅.E), ·) '' (𝓑.op N.1 '' N.2))
    (good := fun m t => t.Finite ∧ ∀ᶠ n in late, 𝓧.smallness.TinySet (1 / (m + 1)) (coeffs (u n) (Prod.map (AddMonoidHom.inl _ 𝔜.E) σ '' t))) fun m =>
      (exists_tinySet_map 𝓕 g (inv m)).imp fun η => .imp_right fun map s => (𝓧.units_cauchy 𝓢₀ e₀ (by positivity) (both 𝔅 𝔜) s (AddMonoidHom.inl _ 𝔜.E)
        (v := fun ψ => σ ∘ 𝓑.units 𝔅.f (-ψ)) (fun ψ => by
          by_cases z : ψ = 0
          · simpa [z, Compositum.units] using! (𝓧.monos 𝓢₀).one
          · simpa [z, Compositum.units] using L.mono_unit 𝓢₀ (𝔅.f (-ψ))) (inv m)).mono fun _ h N tiny =>
            ⟨s.finite_toSet.image2 _ tiny.finite, h.mono fun n h => by rw [Set.image_image2]; simpa [Set.image2_image_right] using! h.terms (u := u n) (map L.toLink tiny)⟩
  obtain ⟨_, _, _, _, _, _, t₂, scalar, free⟩ := Variety.exists_variables (Op k.lin) (Op Ω) 𝔜.E
  obtain ⟨τ, down⟩ := Variety.exists_lift σ (Variety.emb (Op k.lin) (Op Ω)) fun a =>
    (range_graph_iff L.σ).1 ((SitedFieldEmbedding.range_apply _).2 (L.range.1 ((Volume.const_iff k).2 ⟨a, rfl⟩)))
  obtain ⟨Y, numY, sumY, _, ⟨coversY, -, evenY, shapeY⟩, growthY, -⟩ := 𝓨.exists_variety_on 𝓢 e₂ Q d0 𝔜.f 𝔜.polytope 𝔜.nonneg 𝔜.absorbs 𝔜.push (𝓨.vol_pos_of_le 𝓢 e₂ le)
    scalar ⟨t₂, free⟩ Set.countable_empty (good := fun m t => t.Finite ∧ ∃ b, ∀ (a : J → ℚ) (p : ∀ j, 0 < a j), (∀ j, 1 / (m + 1) ≤ a j) → (∀ i, b ≤ a (g i)) →
      ∀ᶠ n in late, (𝓧.weigh p).smallness.TinySet (1 / (m + 1)) (coeffs (u n) (Prod.map (AddMonoidHom.inr 𝔅.E _) id '' t))) fun m => by
        obtain ⟨ζ, z, up⟩ := 𝓧.exists_tinySet_weigh (t := 1 / (m + 1)) (by positivity) (inv m)
        refine (𝓧.exists_tinySet_down 𝓨 (t := 1 / (m + 1)) L.le L.emb_eq g (fun C δ p => ?_) (by positivity) (inv m)).imp fun η => .imp_right fun map s =>
          (𝓧.units_cauchy 𝓢₀ e₀ (by positivity) (both 𝔅 𝔜) s (AddMonoidHom.inr 𝔅.E _) (v := fun ψ => 𝓧.units 𝔜.f (-ψ))
            (fun ψ => by simpa using 𝓧.mono_units 𝓢₀ 𝔜.f (-ψ)) z).mono fun _ h N tiny => ⟨s.finite_toSet.image2 _ tiny.finite, (map tiny).imp fun b big a p l l' => h.mono fun n h => ?_⟩
        · refine (exists_tinySet_map 𝓕 g p).elim fun η map => ?_
          exact (𝓑.tinySet_of_bounded bounded (C.image τ) map.1).imp fun b h a p l => (map.2 (L.weigh p) (h _ l)).subset (by simp [Set.image_image, ← down, σ, Link.weigh])
        · rw [Set.image_image2, show 𝓨.units 𝔜.f = 𝓧.units 𝔜.f by unfold Compositum.units Compositum.unit Compositum.word Compositum.op; rw [L.emb_eq]]
          exact (up p l h).terms (u := u n) (big p l l')
  obtain ⟨j, same⟩ := Variety.exists_lift (Variety.emb K (Op Ω)) (σ.comp (Variety.emb (Op k₁.lin) _)) fun a =>
    (Volume.const_iff k₀ (x := OpHom.ofFEmb L.σ (Variety.emb (Op k₁.lin) (Op F) a))).1 (by rw [graph_ofFEmb]; exact L.const ((Volume.const_iff k₁).2 ⟨a, rfl⟩))
  obtain ⟨B, numB, ⟨b⟩⟩ := exists_baseChange A j
  let _ : Consts (Op F) B.F := ⟨b.hom.comp (Variety.emb _ _)⟩
  have ground (a : K) : Variety.emb (Op F) B.F (τ (Variety.emb K _ a)) = Variety.emb K _ a := by
    have eq := (down _).trans (tower a)
    obtain ⟨c, e⟩ := (Volume.const_iff k₁).1 (L.of_const (graph_ofFEmb L.σ _ ▸ (Volume.const_iff k₀).2 ⟨a, eq.symm⟩))
    rw [← e] at eq ⊢
    exact ((congrArg b.hom (coversA.adjoins.tower c)).trans (b.const c)).trans (congrArg _ ((Variety.emb K (Op Ω)).injective ((same c).trans eq)))
  obtain ⟨G, _, _, ι, ⟨_, I, U, p, points, values⟩, const, hulls, free⟩ := exists_total (F := Op Ω) τ (x := Y.x) (y := B.x) coversY.adjoins.free
    (by simpa only [b.x] using IsFree.map coversA.adjoins.free A.commute_x b.hom) Y.commute_x B.commute_x
  let _ : Consts K G := ⟨(Variety.emb B.F G).comp (Variety.emb _ _)⟩
  let _ : Consts (Op Ω) G := ⟨ι.comp (Variety.emb _ _)⟩
  have : HasPoints K G := hasPoints_trans (F := B.F) fun _ => rfl
  have above (c) : Variety.emb (Op Ω) G (Variety.emb (Op k.lin) _ c) = Variety.emb B.F G (Variety.emb (Op F) _ (τ c)) := (congrArg ι (coversY.adjoins.tower c)).trans (const c)
  have t₀ (a : K) : Variety.emb (Op Ω) G (Variety.emb K _ a) = Variety.emb K G a := by rw [← tower, above, ground]; rfl
  choose Q' eq using fun j => (Q j).exists_eq ((Q j).polytope.ratCast_smul (q := 1 + Finset.card {b | g b = j}) (by positivity)) (le_smul_of_one_le_left (Q j).nonneg (by simp))
  have push (r w : ℚ) j (G : Val _) : part 𝔅 𝔜 r w j (G.comp (both 𝔅 𝔜)) =
      ((r + w * Finset.card {b | g b = j}) / (1 + Finset.card {b | g b = j}) : ℚ) * lift j (Q' j).Q G := by
    simp only [Exponents.push_part, eq, lift, Pi.smul_apply, smul_eq_mul]; push_cast; field_simp
  have push' j (G : Val _) : part 𝔅 𝔜 1 1 j (G.comp (both 𝔅 𝔜)) = lift j (Q' j).Q G := by rw [push, one_mul, div_self (by positivity)]; simp
  choose tA shapeA using fun m => ((shapeA m).mono fun _ => exists_comm.1).choice
  choose tY shapeY using fun m => ((shapeY m).mono fun _ => exists_comm.1).choice
  have poly := 𝔅.isPolytope_part 𝔜 zero_le_one zero_le_one
  have nonneg := 𝔅.part_nonneg 𝔜 zero_le_one zero_le_one
  obtain ⟨X, numX, sumX, _, ⟨coversX, ⟨h, onto, units, old⟩, even, -⟩, growthX, narrow⟩ := 𝓧.exists_variety_on 𝓢₀ e₀ Q' (by positivity) (both 𝔅 𝔜) poly nonneg
    (𝔅.absorbs_part 𝔜) push' (𝓧.vol_pos_of_le 𝓢₀ e₀ fun j => (le j).trans (eq j ▸ le_smul_of_one_le_left (Q j).nonneg (by simp)))
    (x := ⟨fun p => Variety.emb B.F G (B.x p.1) * ι (Y.x p.2), by simp, fun p q => by
      simpa [AddChar.map_add_eq_mul] using (Apart.of_fixed fun g => by rw [← map_smul, B.smul_x] : Variety.emb B.F G (B.x q.1) ⫫ ι (Y.x p.2)).commute.mul_mul_mul_comm ..⟩)
    (fun g p => by simp only [AddChar.coe_mk, smul_mul', ← map_smul, B.smul_x, Y.smul_x]) ⟨t₀, free⟩
    ((Set.countable_range fun p : ℕ × ℕ => Prod.map (AddMonoidHom.inl _ 𝔜.E) σ '' tA p.1 p.2).union
      (Set.countable_range fun p : ℕ × ℕ => Prod.map (AddMonoidHom.inr 𝔅.E _) id '' tY p.1 p.2)) (good := fun _ _ => True) fun _ => ⟨1, by simp⟩
  obtain ⟨p', dense, agree⟩ := exists_isPoints points h onto
  let hB := h.comp (Variety.emb B.F G)
  have unitB ψ : hB (B.x ψ) = X.x (ψ, 0) := by rw [← units]; exact congrArg h (by simp)
  have unitY ψ : h.comp ι (Y.x ψ) = X.x (0, ψ) := by rw [← units]; exact congrArg h (by simp)
  have constB (a : K) : hB (Variety.emb K _ a) = Variety.emb K _ a := by rw [← coversX.adjoins.tower, ← old, t₀]; rfl
  have oldB (a) : hB.comp b.hom (Variety.emb (Op F) _ a) = Variety.emb (Op Ω) _ (σ a) := by
    obtain ⟨c, e⟩ := (Volume.const_iff k (x := σ a)).1 (L.range.2 ⟨_, (graph_ofFEmb ..).symm⟩)
    rw [← old, ← e, above, σ.injective ((down c).trans e)]; rfl
  let A' : 𝓑.Model _ := ⟨_, _, A, numA, coversA, _, 𝔅.polytope, 𝔅.nonneg, sumA, fun j => ⟨_, (Q _).polytope, (Q _).big, 𝔅.push j⟩, fun n => growthA n _, evenA⟩
  have split (r w : ℚ) : ∑ j, part 𝔅 𝔜 r w j = Sheaf.Same.lift (.inr ..) (.inl ..) ((r : ℝ) • Y.H) ((w : ℝ) • B.H) := by
    rw [sumY, b.H, sumA]; exact funext (𝔅.sum_part 𝔜 r w)
  have ratio c := ratios A' (fun N m => isRatio_of_narrow A (Set.toFinite _) fun δ p => by
      obtain ⟨ζ, z, thin⟩ := narrowA δ p
      obtain ⟨t, tiny⟩ := 𝓑.eventually_tinySet N.1 N.2 z
      have t0 : 0 < max t 1 := by positivity
      refine ⟨_, t0, ?_⟩
      simpa [Set.image_image, term] using thin _ ⟨N, m, rfl⟩ (Set.toFinite _) _ (fun _ => t0) (.of_forall (𝓑.tinySet_zero 𝔅.f (tiny _ (le_max_left ..)))) _
        (A.polytope.ratCast_smul t0.le) (by simp [sumA, 𝔅.push, weighted, Finset.mul_sum]) ⟨_, t0, by rw [sumA]⟩) (τ c)
  obtain ⟨c, c0, lim⟩ := L.exists_tendsto_num 𝓢₁ 𝓢₀ 𝓢 e₁ e₀ e₂ e0 d0 full base
  refine ⟨A', ⟨_, _, Y, numY, coversY, _, 𝔜.polytope, 𝔜.nonneg, sumY, fun j => ⟨_, (Q j).polytope, (Q j).big, 𝔜.push j⟩, fun n => growthY n _, evenY⟩,
    ⟨_, _, X, numX, coversX, _, poly, nonneg, sumX, fun j => ⟨_, (Q' j).polytope, (Q' j).big, push' j⟩, fun n => growthX n _, even⟩, j, B, b,
    { onB := (UltraPower.diag late).comp ((Variety.emb (Op F) B.F).comp τ), onX := (UltraPower.diag late).comp (h.comp ι), up := UltraPower.map late hB
      up_onB := fun c => (UltraPower.map_diag ..).trans (congrArg (UltraPower.diag late <| h ·) (const c).symm)
      const := fun a => (UltraPower.map_diag ..).trans (.trans (congrArg _ ((congrArg hB (ground a)).trans (constB a))) (UltraPower.map_diag ..).symm)
      disjoint := fun f l => (hulls _ f _ l).ge.trans (by simpa only [Set.image_image] using! excess_le_lim («K» := B.F) (f.image ι) l h onto)
      fibre := .inr .., base := .inl .., unit_fibre := fun ψ => congrArg (UltraPower.diag late) (unitY ψ)
      unit_base := fun ψ => (UltraPower.map_diag ..).trans (congrArg _ (unitB ψ))
      absorbs := ⟨1, one_pos, by simp [sumX, split]; rfl⟩, up_mem := fun _ m => ?_, ratio := fun c ε p => ?_, narrow := fun {t ε} t0 p => ?_
      c := c * d.factorial * e.factorial / (e + d).factorial, pos := by positivity, vol := fun {a D} p q => ?_ },
    numB, fun ψ m => ⟨memY ψ m, memB ψ m⟩, AddMonoidHom.coprod_comp_inr .., AddMonoidHom.coprod_comp_inl .., fun a => congrArg (UltraPower.diag late) (old a),
    fun a => (UltraPower.map_diag ..).trans (congrArg _ (oldB a)), _, _, ⟨hB⟩, rfl, rfl, rfl, constB, fun c => (ratio c).baseChange b, I, U,
    p', dense, fun ω s => (values ω s).imp fun _ e => e.trans (agree ω (ι s)).symm⟩
  · have unitA ψ : hB.comp b.hom (A.x ψ) = X.x (AddMonoidHom.inl _ 𝔜.E ψ) := (congrArg hB (b.x ψ)).trans (unitB ψ)
    refine X.𝒜_mono (fun G => (zero_add _).ge) (map_mem B.axioms X.axioms hB constB (fun D => ?_) m)
    simp only [b.pad, Set.image_image]
    refine tendsto_image_pad _ unitA (tendsto_of_isNarrow (fun n => (A.finite_base n).image _) fun t t0 δ p => ?_) D
    obtain ⟨ζ, z, thin⟩ := narrow δ p
    obtain ⟨η, q, up⟩ := 𝓧.exists_tinySet_weigh t0 z
    obtain ⟨m, lt⟩ := exists_nat_one_div_lt q
    exact (shapeA m).mono fun n ⟨_, ⟨fin, tiny⟩, sub⟩ => (thin _ (.inl ⟨(m, n), rfl⟩) (fin.image _) (fun _ => t) (fun _ => t0)
      (tiny.mono fun _ h => up _ (fun _ => le_rfl) (h.mono lt.le)) _ (X.polytope.ratCast_smul t0.le) (by simp [sumX, push', weighted, Finset.mul_sum])
        ⟨t, t0, by rw [sumX]⟩).image _ unitA oldB sub
  · obtain ⟨D, q, σ, a, unit, y, small, all⟩ := (ratio c).exists_sections A.axioms (Set.toFinite _) p
    obtain ⟨β, m, ⟨w, e⟩, -⟩ := all _ rfl
    refine ⟨D, q, _, b.mem A.axioms a, unit.map _, _, b.mem A.axioms m, le_trans (le_of_eq ?_) ((rank_mul_le_left y w).trans small)⟩
    rw [← e, ← (UltraPower.map late b.hom).rank_map (_ - β), map_sub, map_mul, UltraPower.map_diag]; rfl
  · obtain ⟨δ, q, fraction⟩ := exists_precision («K» := K) (E := 𝔅.E × 𝔜.E) p
    obtain ⟨ζ, z, thin⟩ := narrow δ q
    obtain ⟨m, lt⟩ := exists_nat_one_div_lt (lt_min z (half_pos t0))
    refine (shapeY m).mono fun n ⟨_, ⟨fin, w₀, tiny⟩, sub⟩ => ?_
    obtain ⟨r, r0, hr⟩ : ∃ r : ℚ, 0 < r ∧ 1 / (m + 1) = r := ⟨_, by positivity, rfl⟩
    obtain ⟨w, l, l'⟩ := ((eventually_ge_atTop r).and (eventually_ge_atTop (2 * w₀))).exists
    have w0 := r0.trans_le l
    have P := IsPolytope.sum (s := .univ) fun j _ => 𝔅.isPolytope_part 𝔜 r0.le w0.le j
    have above : (r : ℝ) • ∑ j, part 𝔅 𝔜 1 1 j ≤ ∑ j, part 𝔅 𝔜 r w j := fun G => by
      simp only [Pi.smul_apply, smul_eq_mul, 𝔅.sum_part, Rat.cast_one, one_mul, mul_add]
      have := 𝔅.sum_nonneg (G.comp (.inl ..)); gcongr
    obtain ⟨σ, a, unit, y, small, all⟩ := fraction X.axioms even P (Finset.sum_nonneg fun j _ => 𝔅.part_nonneg 𝔜 r0.le w0.le j) (vol_pos_of_smul_le X r0 (sumX ▸ above))
      ((Y.finite_base n).image _) <| (thin _ (.inr ⟨(m, n), rfl⟩) (fin.image _) (fun j => (r + w * Finset.card {b | g b = j}) / (1 + Finset.card {b | g b = j})) (fun _ => by positivity)
        ((tiny _ _ (fun j => by rw [hr, le_div_iff₀ (by positivity), mul_one_add]; gcongr) fun i => (le_div_iff₀ (by positivity)).2 (by
          have : (1 : ℚ) ≤ Finset.card {b | g b = g i} := mod_cast Finset.card_pos.2 ⟨i, by simp⟩
          nlinarith)).mono fun _ h => h.mono (lt.le.trans (min_le_left ..))) _ P (by simp only [weighted, Finset.sum_apply, push]; simp) ⟨r, r0, above⟩).image (h.comp ι) unitY old sub
    have wide := X.𝒜_mono (a := ∑ j, part 𝔅 𝔜 r w j + ∑ j, part 𝔅 𝔜 r w j) (b := Sheaf.Same.lift (.inr ..) (.inl ..) (t • Y.H) (((2 * w : ℚ) : ℝ) • B.H)) fun G => by
      have : (r : ℝ) ≤ t / 2 := by rw [← hr]; push_cast; exact lt.le.trans (min_le_right ..)
      simp only [split, Sheaf.Same.lift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; nlinarith [Y.H_nonneg (G.comp (.inr ..))]
    exact ⟨_, B.polytope.ratCast_smul (by positivity), σ, wide a, unit, y, small, fun s m => (all _ ⟨s, m, rfl⟩).imp fun _ ⟨a, d, c⟩ => ⟨wide a, by rwa [c.eq] at d⟩⟩
  convert (lim _ _ (q.comp 𝔅.f) (p.comp 𝔜.f)).div_const (e + d).factorial using 2 with N
  · have q' := (q.natCast_smul N).comp (.inl _ 𝔜.E)
    have p' := p.comp (.inr 𝔅.E _)
    refine (congrArg (· / _) (X.vol_eq (p'.add q'))).trans ?_
    rw [div_right_comm, numX, Numbers.comap_num, Chow.of_add p'.toric q'.toric, ← Chow.map_of _ p.toric, ← Chow.map_of _ (q.natCast_smul N).toric, ← Chow.map_of _ p.toric,
      ← Chow.map_of _ q.toric, Chow.of_natCast_smul q.toric, add_comm (Chow.map _ (of a))]
    simp only [map_pow, map_add, map_smul, ← AlgHom.comp_apply, ← Chow.map_comp, AddMonoidHom.coprod_comp_inl, AddMonoidHom.coprod_comp_inr]
  · rw [Y.vol_eq p, B.vol_eq q, numY, numB, numA]
    simp only [Numbers.comap_num, map_pow, Chow.map_of _ p.toric, Chow.map_of _ q.toric]; field_simp

end Fibration
end FormsAsCovers.Powers
