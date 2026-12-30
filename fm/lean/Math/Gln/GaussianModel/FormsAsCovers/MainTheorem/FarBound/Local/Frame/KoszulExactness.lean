import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.WordRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Graded.Action

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Diagonal Diagonal.Seeds

variable {K Ψ C F U V ι : Type} [OpField K] [OpField Ψ] [OpField C] [OpField F] [Consts K Ψ] [Consts C F] [AddCommGroup U] [Module Ψᵐᵒᵖ U] [Module F U] [SMulCommClass F Ψᵐᵒᵖ U]
  [Fintype V] [Fintype ι] {u v w : V}

theorem Lattices.Basis.exact {B : Degrees K Ψ} {sec : V → V → AddSubgroup F} {Λ : Lattices C U B sec} (b : Λ.Basis) {f g : ι → ι → F} (mf : ∀ i j, f i j ∈ sec u v)
    (mg : ∀ i j, g i j ∈ sec v w) (h : ∀ ξ : ι → U, (∀ j, ξ j ∈ Λ.gen v) → (∀ i, ∑ j, moveHom b.J (g i j) • ξ j = 0) →
      ∃ η : ι → U, (∀ j, η j ∈ Λ.gen u) ∧ ∀ i, ∑ j, moveHom b.J (f i j) • η j = ξ i) (c : ι → Ψ) (zero : ∀ i, ∑ j, b.act v w (g i j) * c j = 0) :
    ∃ a : ι → Ψ, ∀ i, ∑ j, b.act u v (f i j) * a j = b.act v v 1 * c i := by
  classical
  choose η m e using fun k => h (fun j => b.vec (c j) (v, k)) (fun j => let ⟨_, m, e⟩ := b.vec_mem (c j) (v, k); e ▸ Λ.smul_gen (Λ.const_mem v _) m) fun i => by
    simpa [b.vec_act (mg i _), entry_apply] using congr(b.vec $(zero i) (w, k))
  choose a k using fun j => b.exists_vec (ξ := fun p => if p.1 = u then emb C F b.e • η p.2 j else 0) fun p => by
    split_ifs with e
    exacts [⟨_, e ▸ m p.2 j, rfl⟩, zero_mem _]
  have comm (s : F) (ξ : U) : moveHom b.J s • emb C F b.e • ξ = emb C F b.e • moveHom b.J s • ξ := by
    simp only [smul_smul, (commute_of_lies (lies_move b.J (Nominal.lies s)) ((emb C F).lies_iff.2 (b.off.mono (by simp)))).eq, moveHom_apply]
  refine ⟨a, fun i => b.vec_injective (funext fun p => ?_)⟩
  simp only [map_sum, Finset.sum_apply, b.vec_row, b.vec_act (mf i _), entry_apply, k, ite_true]
  split_ifs
  · obtain ⟨ξ, -, h : emb C F b.e • ξ = _⟩ := b.vec_mem (c i) (v, p.2)
    simp only [comm, ← Finset.smul_sum, e]
    rw [← h, smul_smul, ← map_mul, b.idem, one_smul]
  · simp

variable {P P₀ : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {B : Fibration X} {B₀ : Fibration X₀} {ℓ : BaseLink B₀ B}

theorem coef_eq {σ : Type} [Fintype σ] [LinearOrder σ] (x : σ → Subring.center F) (S T) : (RamanujanBound.Koszul.coef x S T).1 = Regular.koszul (x · |>.1) S T := by
  simp [RamanujanBound.Koszul.coef, Regular.koszul, Finset.sum_filter, apply_ite Subtype.val, eq_comm]

namespace Descent

open Regular (koszulHomologyLength₂ matrix koszul)
open Submodule (subset_span)

variable {S : Pairing X} {Λ : Degrees K Ψ} (δ : Descent S Λ) {A L : P → ℝ} {σ : Type} [Fintype σ] [LinearOrder σ] {x : σ → X.self.Fn}

abbrev gen (D : P → ℝ) : Submodule Ψᵐᵒᵖ δ.U := Rk.closure (.span _ (δ.lat D))

variable (cL : IsConvex L) (central : ∀ i, x i ∈ Subring.center _) (mem : ∀ i, x i ∈ secs X L)
include cL central mem

theorem exact (cA : IsConvex A) (h : koszulHomologyLength₂ Rk ((Module.toModuleEnd S.Φᵐᵒᵖ S.U).comp S.x.toRingHom) x (fun n => S.gen (A + n • L)) = 0) :
    letI N := Submodule.pi .univ fun T : Finset σ => δ.gen (T.card • L + A)
    N ⊓ (matrix (left Ψ δ.U) (koszul x)).ker ≤ N.map (matrix (left Ψ δ.U) (koszul x)) := by
  simp only [add_comm A] at h
  have cv (n : ℕ) : IsConvex (n • L + A) := Divisors.add_mem (Nat.cast_smul_eq_nsmul ℝ n L ▸ Divisors.smul_mem n.cast_nonneg cL) cA
  let M := δ.lattices cv
  obtain ⟨e, -, u, -⟩ := Hall.exists_units (Finset σ) X.self.C Set.countable_empty
  replace u := u.map (emb X.self.C X.self.Fn).toRingHom
  have a := Regular.koszulHomologyLength_add_eq_sum Rk (left Ψ δ.U) (N := M.gen) u central (fun _ _ k _ => M.smul_gen (M.const_mem k _))
    fun i k _ => M.smul_gen (sections_mono₂ (le_of_eq (by module)) (mem i))
  have b := Regular.koszulHomologyLength_add_eq_sum Rk ((Module.toModuleEnd S.Φᵐᵒᵖ S.U).comp S.x.toRingHom) (N := fun n => S.gen (n • L + A)) u central
    (fun i j _ v m => Pairing.gen_mono (zero_add _).le (Pairing.map_gen (emb_mem_sections_zero (e i j)) _ ⟨v, m, rfl⟩))
    fun i _ v m => Pairing.gen_mono (le_of_eq (by module)) (Pairing.map_gen (mem i) _ ⟨v, m, rfl⟩)
  have fin := b.trans_ne (ENNReal.sum_ne_top.2 fun T _ => δ.finite (cv _))
  rw [h] at b fin
  rw [Finset.sum_congr rfl fun T _ => show Rk (M.gen (Finset.card T)) ⊥ = _ from (Rk.closure_left ..).trans (δ.Rk_lat (cv _)), ← b] at a
  have sat : Saturated (⊥ : Submodule Ψᵐᵒᵖ (Finset σ → δ.U)) := LinearMap.iInf_ker_proj (R := Ψᵐᵒᵖ) (φ := fun _ : Finset σ => δ.U) ▸ .iInf fun _ => δ.saturated_bot.comap _
  refine (sat.sup_of_field ((Submodule.fg_pi fun T : Finset σ => M.fg T.card).map (matrix (left Ψ δ.U) (koszul x))) ?_).trans (sup_bot_eq _).le
  rw [sup_bot_eq]
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_right (ENNReal.add_ne_top.1 fin).2 (le_of_le_of_eq (add_le_add le_rfl (mul_le_mul' le_rfl ?_)) a))
  let f (T) := Regular.column (fun i j => (emb X.self.C X.self.Fn).toRingHom (e i j)) x T
  refine le_trans ?_ ((δ.Rk_le (⋃ T, left Ψ δ.U (f T) '' δ.lat (T.card • L + A))).trans (Rk.mono_left (Submodule.span_le.2 (Set.iUnion_subset fun T =>
    Set.image_subset_iff.2 fun ξ m => Submodule.mem_iSup_of_mem T ⟨ξ, Rk.le_closure _ (subset_span m), rfl⟩))))
  exact (Rk.closure_left ..).le.trans' (Rk.mono_left (iSup_le fun T => Rk.le_closure_iff.2 (Pairing.Rk_map_gen fun ξ m =>
    subset_span (Set.mem_iUnion_of_mem T ⟨ξ, AddSubgroup.subset_closure m, rfl⟩))))

theorem exact_row (cA : IsConvex A) (h : ∀ k : ℕ, koszulHomologyLength₂ Rk ((Module.toModuleEnd S.Φᵐᵒᵖ S.U).comp S.x.toRingHom) x (fun n => S.gen (A + k • L + n • L)) = 0) {D}
    (e : D + L = A + Fintype.card σ • L) (ξ : Finset σ → δ.U) (m : ∀ T, ξ T ∈ δ.gen (D + L)) (zero : matrix (left Ψ δ.U) (koszul x) ξ = 0) :
    ∃ η, (∀ T, η T ∈ δ.gen D) ∧ matrix (left Ψ δ.U) (koszul x) η = ξ := by
  have card {T : Finset σ} {i} (m : i ∈ T) := Finset.card_erase_add_one m
  have deg {k} (l : k ≤ Fintype.card σ) : k • L + (A + (Fintype.card σ - k) • L) = D + L := by rw [e, add_left_comm, ← add_smul, Nat.add_sub_cancel' l]
  choose η k eq using fun k : ℕ => SetLike.le_def.1 (δ.exact cL central mem (Divisors.add_mem cA (Nat.cast_smul_eq_nsmul ℝ _ L ▸ Divisors.smul_mem (Nat.cast_nonneg _) cL)) (h (Fintype.card σ - k)))
    (x := fun T => if T.card = k then ξ T else 0) ⟨fun T _ => by
      dsimp only; split_ifs with e
      exacts [by rw [← e, deg T.card_le_univ]; exact m T, zero_mem _], funext fun T => by
      have := congrFun zero T
      rw [Regular.matrix_koszul] at this ⊢
      by_cases e : T.card = k + 1
      exacts [.trans (Finset.sum_congr rfl fun i m => by simp [m, e]) this, Finset.sum_eq_zero fun i m => by simp [show (T.erase i).card ≠ k by have := card m; omega]]⟩
  refine ⟨fun T => if T.card < Fintype.card σ then η (T.card + 1) T else 0, fun T => ?_, funext fun T => ?_⟩
  · dsimp only; split_ifs with l
    · exact add_right_cancel (b := L) (.trans (by module) (deg (k := T.card + 1) l) : T.card • L + (A + (Fintype.card σ - (T.card + 1)) • L) + L = D + L) ▸ k _ T trivial
    exact zero_mem _
  refine .trans ?_ ((congrFun (eq T.card) T).trans (by simp))
  rw [Regular.matrix_koszul, Regular.matrix_koszul]
  exact Finset.sum_congr rfl fun i m => by simp only [Nat.lt_iff_add_one_le, card m, T.card_le_univ, ite_true]

end Descent

theorem isExactAt_frame [Serves K Ψ] {Z : B.Seed} {S : B.Square} {Λ : Degrees K Ψ} {δ : Descent (ℓ.under (Z.pairing S)) Λ} (h : Regular.IsRegular Z S ℓ.old) {deg : V → P₀ → ℝ} {A D L x}
    {c : ∀ v, IsConvex (deg v + D)} (b : (δ.lattices c).Basis) (chart : X₀.self.all.IsChart L x) (z : 0 ≤ L) (cA : IsConvex A) (zA : 0 ≤ A) (high : deg v + D = A + (d₀ + 1) • L)
    (ev : deg v = deg u + L) (ew : deg w = deg v + L) : Line.IsExactAt b.frame (⟨_, PartialClassEmbedding.fn_central <| x ·⟩) u v w := by
  obtain ⟨cL, mem⟩ : IsConvex L ∧ ∀ i, X₀.self.fn (x i) ∈ secs X₀ L := by obtain ⟨_, x, near, k, rfl⟩ := chart; exact ⟨near.1, fun i => fn_mem_secs_of_near near fun n => (k n).mem i⟩
  have coef (U T) : (RamanujanBound.Koszul.coef (⟨_, PartialClassEmbedding.fn_central <| x ·⟩ : _ → Subring.center X₀.self.Fn) U T).1 ∈ secs X₀ L :=
    by rw [coef_eq]; exact sum_mem fun i _ => zsmul_mem (mem i) _
  have fix (s : Subring.center X₀.self.Fn) : moveHom b.J s.1 = s := smul_center s.2 _
  have e : deg u + D + L = deg v + D := by rw [ev, add_right_comm]
  refine b.exact (by simpa only [ev, add_sub_cancel_left] using coef) (by simpa only [ew, add_sub_cancel_left] using coef) fun ξ m zero => ?_
  simp only [fix] at zero ⊢
  simp only [coef_eq] at zero ⊢
  exact (δ.exact_row cL (PartialClassEmbedding.fn_central <| x ·) mem cA (fun k => h chart (Divisors.add_mem cA (Nat.cast_smul_eq_nsmul ℝ k L ▸ Divisors.smul_mem k.cast_nonneg cL)) z
    (add_nonneg zA (nsmul_nonneg z k))) (e.trans (by rwa [Fintype.card_fin])) ξ (e ▸ m) (funext (by simpa [Regular.matrix] using zero))).imp
      fun η h => ⟨h.1, by simpa [Regular.matrix] using congrFun h.2⟩

end FormsAsCovers.Summit.Far
