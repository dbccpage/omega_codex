import Gln.GaussianModel.Arakelov.Currents.CycleModels.SheafRanks
import Gln.GaussianModel.Arakelov.Eigenspaces.OperatorDescent
import Gln.GaussianModel.Cohomology.Rank.Matrix

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Filter Topology QuaternionForms MulOpposite Matrix
open GaussianCohomology (mrank linearMapRealRank)
open Arakelov.Transfer (size sizes gap)
open Arakelov.Eigen (im)
open Arakelov.Locus (Embeds)
open Fintype (card)
open scoped Kronecker ENNReal
variable {E M ι κ : Type} [VField E] [Algebra GaussianVarieties.Qbar ℂ] [Fintype ι] [Fintype κ] {s t ε δ : ℝ}

theorem le_v_times {x y : E} {c : ℝ} (h : s ≤ v x) (k : t ≤ v y) (l : c ≤ s + t := by linarith) : c ≤ v (x * y) := (EReal.coe_le_coe l).trans ((add_le_add h k).trans (VField.isValuation.mul ..))

section
variable [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] {X Y Z : Submodule (𝒪 E)ᵐᵒᵖ M}

theorem len_level (h : Saturated Y) (l : mulϖ t X ≤ Z) : Len X Z ≤ Len (X ⊓ Y) Z + .ofReal t * Rk X Y := by
  refine (Len.triangle _ (X ⊓ (mulϖ t X ⊔ Y)) _).trans ((add_comm ..).trans_le (add_le_add ?_ ?_))
  · rw [inf_comm, sup_inf_assoc_of_le _ (mulϖ_le ..), inf_comm]; exact (Len.mono_left (sup_le_sup_right l _)).trans (by simp)
  · exact le_trans (b := Len X (mulϖ t X ⊔ Y)) (by simp) (Len.le_of_fg fun W le g => by grw [← le, h.Len_level g])

theorem len_near (h : Saturated (⊥ : Submodule (𝒪 E)ᵐᵒᵖ M)) (l : mulϖ t X ≤ Y) (Z) : Len X Z ≤ Len Y Z + .ofReal t * Rk X ⊥ := by
  grw [Len.triangle X Y Z, len_level h l]; simp [add_comm]

theorem le_closure (k : mulϖ t X ≤ Y) : X ≤ Rk.closure Y := fun _ m => have ⟨c, l, u, _⟩ := mem_mulϖ.1 (mulϖ t X).zero_mem
  Saturated.mem_of_smul_mem (Rk.closed_closure Y) (a := c) (GaussianFoundations.Laurent.isUnit_iff_rank.1 u) (Rk.le_closure Y (k (smul_mem_mulϖ l m)))

theorem len_close {X' Y' : Submodule (𝒪 E)ᵐᵒᵖ M} (h : Saturated (⊥ : Submodule (𝒪 E)ᵐᵒᵖ M)) (a : mulϖ t X ≤ X') (b : mulϖ t Y' ≤ Y) (x : X ≤ Rk.closure Z) (y : Y' ≤ Rk.closure Z) :
    Len X Y ≤ Len X' Y' + .ofReal t * (2 * Rk Z ⊥) := by
  have := Rk.triangle (Rk.closure Z) Z ⊥
  grw [len_near h a, Len.triangle X' Y' Y, len_near h b, Rk.mono_left x, Rk.mono_left y, this]; simp [two_mul, mul_add, add_assoc]

theorem tendsto_index (h : Embeds E Z) (l : X ≤ Z) (k : mulϖ t X ≤ Y) : Tendsto (fun s => Len X (mulϖ s Z ⊔ X ⊓ Y)) atTop (𝓝 (Len X Y)) := by
  replace k := le_inf (mulϖ_le t X) k
  rw [show Len X Y = Len X (X ⊓ Y) by simp]
  have le : X ⊓ Y ≤ X := inf_le_left
  generalize X ⊓ Y = Y at k le
  have eq {X} (l : X ≤ Z) : ∃ X', X = .map Z.subtype X' := ⟨_, (Submodule.map_comap_eq_self (by simpa)).symm⟩
  obtain ⟨⟨X, rfl⟩, Y, rfl⟩ := And.intro (eq l) (eq (le.trans l))
  simp only [← map_mulϖ, Submodule.map_le_map_iff_of_injective Z.injective_subtype] at k le
  conv => enter [1, s, 3, 1, 2]; rw [← Z.map_subtype_top]
  simp only [← map_mulϖ, ← Submodule.map_sup, Len.map_eq Z.injective_subtype]
  suffices Tendsto (fun s => Len (X ⊓ mulϖ s ⊤) Y) atTop (𝓝 0) from (tsub_zero (Len X Y) ▸ ENNReal.Tendsto.sub (tendsto_const_nhds (x := Len X Y)) this (by simp)).squeeze tendsto_const_nhds
    (fun s => tsub_le_iff_right.2 ((Len.triangle _ (X ⊓ (mulϖ s ⊤ ⊔ Y)) _).trans (add_le_add (by simp) (by simp [← inf_sup_assoc_of_le _ le])))) fun _ => Len.anti_right le_sup_right
  refine ENNReal.tendsto_nhds_zero.2 fun ε p => ?_
  obtain ⟨δ, pos, small⟩ := ENNReal.exists_pos_mul_lt (a := .ofReal t) (by simp) p.ne'
  have z : Rk (Rk.closure Y) Y = 0 := by simp
  have sat := le_closure k
  filter_upwards [h.share_le (z.trans_lt pos)] with s l
  grw [Len_le_mul_share ((mulϖ_mono le_rfl inf_le_left).trans k), ← small, ← l, mul_comm]; gcongr
  exact (inf_le_inf_right _ sat).trans (by simp [Saturated.inf_mulϖ (Rk.closed_closure Y)])

end

def ball (A : Set ι) (t : ℝ) : Submodule (𝒪 E)ᵐᵒᵖ (ι → Eᵐᵒᵖ) where
  carrier := {x | ∀ i ∈ A, t ≤ v (x i).unop}
  zero_mem' := by simp
  add_mem' h k i m := le_v_add (h i m) (k i m)
  smul_mem' c _ h i m := le_v_times (t := 0) (h i m) c.unop.2

theorem ball_anti {A B : Set ι} (h : A ⊆ B) (l : s ≤ t) : ball (E := E) B t ≤ ball A s := fun _ k i m => (EReal.coe_le_coe l).trans (k i (h m))
theorem mulϖ_ball {A : Set ι} {X c} (h : X ≤ ball (E := E) A t) (l : c ≤ t + s := by linarith) : mulϖ s X ≤ ball A c :=
  Submodule.span_le.2 fun _ ⟨_, k, _, m, e⟩ => e ▸ fun i n => le_v_times (h m i n) k l

abbrev whole (Y : Submodule Eᵐᵒᵖ (ι → Eᵐᵒᵖ)) (A : Set ι := .univ) := Y.restrictScalars (𝒪 E)ᵐᵒᵖ ⊓ ball A 0
def level (Y : Submodule Eᵐᵒᵖ (ι → Eᵐᵒᵖ)) (A : Set ι) (t : ℝ) := Len (whole Y) (ball A t)

variable {Y Z W : Submodule Eᵐᵒᵖ (ι → Eᵐᵒᵖ)} {A : Set ι}

theorem saturated_zero : Saturated (A := E) (⊥ : Submodule Eᵐᵒᵖ (ι → Eᵐᵒᵖ)) :=
  (saturated_bot_pi (A := E) (ι := ι)).of_injective _ (LinearEquiv.piCongrRight fun _ => (opLinearEquiv Eᵐᵒᵖ (M := E)).symm).injective

theorem rk_size (Y : Submodule Eᵐᵒᵖ (ι → Eᵐᵒᵖ)) : Rk (Y.restrictScalars (𝒪 E)ᵐᵒᵖ) ⊥ = .ofReal (size Y) := by
  rw [Current.rk_lattice Y saturated_zero, Current.rank_eq_mlen Y saturated_zero]; exact (ENNReal.ofReal_toReal GaussianCohomology.FinDim.ne_top).symm

theorem rk_sub (Y Z : Submodule Eᵐᵒᵖ (ι → Eᵐᵒᵖ)) : Rk (Y.restrictScalars (𝒪 E)ᵐᵒᵖ) (Z.restrictScalars _) = .ofReal (size (Y ⊔ Z) - size Z) := by
  rw [ENNReal.ofReal_sub _ GaussianCohomology.realModuleDim_nonneg, ← rk_size, Submodule.restrictScalars_sup, ← Rk.add_of_le le_sup_right bot_le, rk_size]; simp

theorem rk_card (X : Submodule (𝒪 E)ᵐᵒᵖ (ι → Eᵐᵒᵖ)) : Rk X ⊥ ≤ card ι := (Rk.mono_left le_top).trans ((rk_size ⊤).trans_le (by simp))

theorem embeds_ball : Embeds E (ball (E := E) (ι := ι) .univ 0) :=
  ⟨ι, inferInstance, ⟨⟨fun x i => .mk _ (x.2 i trivial), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ e => Subtype.ext (funext fun i => unop_injective congr(($e i : E)))⟩

theorem saturated_rows (h : Y.FG) : Saturated (Y.restrictScalars (𝒪 E)ᵐᵒᵖ) := by
  let e := LinearEquiv.piCongrRight fun _ : ι => (opLinearEquiv Eᵐᵒᵖ (M := E)).symm
  exact saturated_restrictScalars (Submodule.comap_map_eq_of_injective (f := e.toLinearMap) e.injective Y ▸ (saturated_iff_fg.2 (h.map e.toLinearMap)).comap _)

theorem level_ne_top : level Y A t ≠ ∞ := ne_top_of_le_ne_top (b := .ofReal t * card ι) (by finiteness) <| by
  grw [level, len_near (t := t) (saturated_rows Submodule.fg_bot) ((mulϖ_ball (c := t) inf_le_right).trans (ball_anti A.subset_univ le_rfl)), rk_card]; simp

theorem level_le (f : Module.End Eᵐᵒᵖ (ι → Eᵐᵒᵖ)) (h : ∀ x ∈ W, f x ∈ Z ∧ (x ∈ ball .univ ε → f x ∈ ball .univ 0) ∧ (f x ∈ ball A t → x ∈ ball A (t - ε))) (l : size (Y ⊔ W) - size W < δ) :
    level Y A t ≤ level Z A t + 2 * (.ofReal ε * card ι) + .ofReal t * .ofReal δ := by
  obtain ⟨V, le, g, l⟩ : ∃ V ≤ W, V.FG ∧ size (Y ⊔ W) - size V < δ := by
    by_contra! n
    have := Rk.le_of_fg (X := W) (Y := ⊥) (r := .ofReal (size (Y ⊔ W) - δ)) fun V l g => by
      rw [← Current.rk_lattice V saturated_zero, rk_size]; gcongr; linarith [n V l g]
    rw [← Current.rk_lattice W saturated_zero, rk_size, ENNReal.ofReal_le_ofReal_iff (by simpa using n ⊥ bot_le Submodule.fg_bot)] at this; linarith
  refine (len_level (t := t) (saturated_rows g) ((mulϖ_ball (c := t) inf_le_right).trans (ball_anti A.subset_univ le_rfl))).trans (add_le_add ?_ ?_); swap
  · grw [Rk.mono_left inf_le_left, rk_sub, ← l, sizes.mono (sup_le_sup_left le Y)]
  have sat := saturated_rows (E := E) (ι := ι) Submodule.fg_bot
  refine (len_near (t := ε) sat le_rfl _).trans ?_
  have mem (x) (m : x ∈ mulϖ ε (whole Y ⊓ V.restrictScalars _)) := (h x (le (mulϖ_le _ _ m).2)).imp_right (And.imp_left (· (mulϖ_ball (inf_le_left.trans inf_le_right) (by simp) m)))
  generalize mulϖ ε (whole Y ⊓ V.restrictScalars _) = X at mem
  grw [Len.triangle X (X ⊓ (ball A t).comap (f.restrictScalars _)), len_near (t := ε) (X := X ⊓ _) sat (mulϖ_ball (c := t) fun x m => (mem x m.1).2.2 m.2), rk_card, rk_card, Len.self, zero_add, two_mul, add_assoc]
  gcongr
  exact le_trans (b := Len (X.map (f.restrictScalars _)) (ball A t)) (by simp [Len.map_left]) (Len.mono_left (Submodule.map_le_iff_le_comap.2 fun x m => ⟨(mem x m).1, (mem x m).2.1⟩))

theorem level_copies [DecidableEq ι] [DecidableEq κ] {ν : Type} [Fintype ν] [DecidableEq ν] (y : Matrix (ι × ν) (ι × ν) Eᵐᵒᵖ) :
    level (im ((y ⊗ₖ (1 : Matrix κ κ _)).reindex (.prodAssoc ..) (.prodAssoc ..))) (Prod.fst ⁻¹' A) t = card κ * level (im y) (Prod.fst ⁻¹' A) t := by
  let e : (ι × ν × κ → Eᵐᵒᵖ) ≃ₗ[(𝒪 E)ᵐᵒᵖ] κ → ι × ν → Eᵐᵒᵖ := ⟨⟨⟨fun x k p => x (p.1, p.2, k), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun x p => x p.2.2 (p.1, p.2.1), fun _ => rfl, fun _ => rfl⟩
  have k (x) : e (x ᵥ* (y ⊗ₖ (1 : Matrix κ κ _)).reindex (.prodAssoc ..) (.prodAssoc ..)) = (e x · ᵥ* y) := by funext _ _; simp [e, vecMul, dotProduct, Fintype.sum_prod_type, one_apply]
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, level, level, ← Len.pi, ← Len.map_eq (f := e.symm.toLinearMap) e.symm.injective]
  congr 1 <;> ext x <;> rw [Submodule.mem_map_equiv, e.symm_symm]; swap; simp [ball, e]; grind
  simp only [Submodule.mem_pi, Submodule.mem_inf, Set.mem_univ, forall_const, forall_and]
  refine .and ?_ (by simp [ball, e]; grind)
  simp only [Submodule.restrictScalars_mem, LinearMap.mem_range, vecMulLinear_apply, ← e.injective.eq_iff, k, Classical.skolem, e.surjective.exists (p := fun f => ∀ c, f c ᵥ* y = _)]
  exact exists_congr fun _ => funext_iff

theorem one_kronecker_mul [DecidableEq κ] (X Y : Matrix ι ι Eᵐᵒᵖ) : (1 : Matrix κ κ _) ⊗ₖ X * 1 ⊗ₖ Y = 1 ⊗ₖ (X * Y) := by
  ext p q; by_cases h : p.1 = q.1 <;> simp [mul_apply, Fintype.sum_prod_type, one_apply, h]

def Near (ε : ℝ) (X : Matrix ι ι Eᵐᵒᵖ) : Prop := ∃ Y : Matrix ι ι Eᵐᵒᵖ, (∀ p q, (-ε : ℝ) ≤ v (Y p q).unop) ∧ mrank (X - Y) ≤ ε

namespace Near
variable {X X' : Matrix ι ι Eᵐᵒᵖ}

theorem of_le (p : 0 ≤ ε) (h : ∀ p q, (-ε : ℝ) ≤ v (X p q).unop) : Near ε X := ⟨X, h, by simpa⟩
theorem mono (h : Near ε X) (l : ε ≤ δ) : Near δ X := h.imp fun _ h => ⟨fun p q => le_trans (by simpa) (h.1 p q), h.2.trans l⟩
theorem mul : Near ε X → Near δ X' → Near (ε + δ) (X * X')
  | ⟨Y, a, b⟩, ⟨Y', c, d⟩ => ⟨Y * Y', fun _ _ => by rw [mul_apply, Finset.unop_sum]; exact le_v_sum fun _ _ => le_v_times (c ..) (a ..), by
    grw [← sub_add_sub_cancel _ (Y * X'), ← sub_mul, ← mul_sub, GaussianCohomology.mrank_add_le, GaussianCohomology.mrank_mul_le_left (_ - _), GaussianCohomology.mrank_mul_le_right, b, d]⟩

theorem exists_space (h : Near ε X) [DecidableEq κ] : ∃ Z : Matrix (κ × ι) (κ × ι) Eᵐᵒᵖ, mrank Z ≤ card κ * ε ∧
    ∀ x A t, x ᵥ* Z = 0 → x ∈ ball (Prod.fst ⁻¹' A) t → x ᵥ* (1 : Matrix κ κ _) ⊗ₖ X ∈ ball (Prod.fst ⁻¹' A) (t - ε) := by
  classical
  obtain ⟨Y, a, b⟩ := h
  refine ⟨1 ⊗ₖ (X - Y), ?_, fun x A t z m i n => ?_⟩
  · let I (k : κ) := submatrix (1 : Matrix (κ × ι) (κ × ι) Eᵐᵒᵖ) id (Prod.mk k)
    rw [show (1 : Matrix κ κ _) ⊗ₖ (X - Y) = ∑ k, I k * (X - Y) * (I k)ᵀ by ext; simp [I, Matrix.sum_apply, mul_apply, one_apply, Prod.ext_iff, ite_and]]
    refine (Finset.le_sum_of_subadditive (fun A : Matrix (κ × ι) (κ × ι) Eᵐᵒᵖ => mrank A) (by simp) (fun A B => GaussianCohomology.mrank_add_le A B) ..).trans ?_
    grw [GaussianCohomology.mrank_mul_le_left, GaussianCohomology.mrank_mul_le_right, b]; simp
  rw [← sub_add_cancel X Y, kronecker_add, vecMul_add, z, zero_add, show (x ᵥ* (1 : Matrix κ κ _) ⊗ₖ Y) i = ∑ k, x (i.1, k) * Y k i.2 by simp [vecMul, dotProduct, Fintype.sum_prod_type, one_apply], Finset.unop_sum]
  exact le_v_sum fun _ _ => le_v_times (a ..) (m _ n)

theorem level_le [DecidableEq ι] [DecidableEq κ] (h : Near ε X) (k : Near ε X') (one : X * X' = 1) {Y Z} (l : gap size (.map ((1 : Matrix κ κ _) ⊗ₖ X).vecMulLinear Y) Z < δ) (A t) :
    level Y (Prod.fst ⁻¹' A) t ≤ level Z (Prod.fst ⁻¹' A) t + 2 * (.ofReal ε * card (κ × ι)) + .ofReal t * .ofReal (δ + 2 * (card κ * ε)) := by
  obtain ⟨⟨a, x, p⟩, b, y, q⟩ := And.intro (h.exists_space (κ := κ)) (k.exists_space (κ := κ))
  refine Arch.level_le (W := Z.comap ((1 : Matrix κ κ _) ⊗ₖ X).vecMulLinear ⊓ (Eigen.ker a ⊓ Eigen.ker (1 ⊗ₖ X * b))) _ (fun x m => ⟨m.1, fun i => by simpa using p x .univ ε m.2.1 i,
    fun i => by simpa [one_kronecker_mul, one] using q _ A t ((vecMul_vecMul ..).trans m.2.2) i⟩) ?_
  have le (a : Matrix (κ × ι) (κ × ι) Eᵐᵒᵖ) (W) : size W ≤ size (W ⊓ Eigen.ker a) + mrank a :=
    (GaussianCohomology.realModuleDim_inf_ker_add_map a.vecMulLinear W).ge.trans (add_le_add le_rfl (sizes.mono LinearMap.map_le_range))
  have e := congrArg ENNReal.toReal (Rk.map_left (((1 : Matrix κ κ _) ⊗ₖ X).vecMulLinear.restrictScalars (𝒪 E)ᵐᵒᵖ) (Y.restrictScalars _) (Z.restrictScalars _))
  erw [rk_sub (Y.map _) Z, rk_sub Y (Z.comap _)] at e
  rw [ENNReal.toReal_ofReal (sub_nonneg.2 (sizes.mono le_sup_right)), ENNReal.toReal_ofReal (sub_nonneg.2 (sizes.mono le_sup_right))] at e
  generalize Z.comap ((1 : Matrix κ κ _) ⊗ₖ X).vecMulLinear = V, Y.map ((1 : Matrix κ κ _) ⊗ₖ X).vecMulLinear = U at e l
  have := le (1 ⊗ₖ X * b) (Y ⊓ V ⊓ Eigen.ker a); have := le a (Y ⊓ V); simp only [inf_assoc, gap] at *
  linarith [GaussianCohomology.mrank_mul_le_right ((1 : Matrix κ κ _) ⊗ₖ X) b, GaussianCohomology.realModuleDim_sup_add_inf Y V, GaussianCohomology.realModuleDim_sup_add_inf Y (V ⊓ (Eigen.ker a ⊓ Eigen.ker (1 ⊗ₖ X * b))), sizes.mono (le_sup_left (a := U) (b := Z))]

end Near
end Arakelov.Arch
