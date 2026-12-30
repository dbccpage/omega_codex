import Gln.GaussianModel.Arakelov.InfinitePlaces.PowerLatticeDescent

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Matrix Filter GaussianVarieties Setting Ground MulOpposite
open QuaternionForms (VField v 𝒪 Len mulϖ)
open Arakelov.Transfer (Spare sliced spread widen Ruler)
open Arakelov.Eigen (ops IsSub Scene wide Mats)
open Fintype (card)
open scoped GaussianCohomology
variable [Ground] [Plain] [Current.Divisible τ] [Algebra Qbar ℂ] {E ν σ J I I' α : Type} [VField E] [Fintype ν] [DecidableEq ν] [Nonempty ν] [Fintype σ] [DecidableEq σ] [Fintype J]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] [Fintype α] {𝔓 : Current.Infinite τ germs E} {𝕊 : PlaceSymmetryFamily 𝔓 J} {b : J → ℕ} (𝔉 : Fall 𝕊.emb ν fun j => Spare ⊕ σ → Fin (b j))

variable (E ν σ) in
abbrev Row (b : ℕ) := ν × (σ → Fin b) → Eᵐᵒᵖ

def split (b) : (I × ν × (Spare ⊕ σ → Fin b) → Eᵐᵒᵖ) ≃ₗ[(𝒪 E)ᵐᵒᵖ] (Spare → Fin b) → I → Row E ν σ b :=
  ⟨⟨⟨fun x c i => sliced Eᵐᵒᵖ b (x ⟨i, ·⟩) c, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun x p => (sliced Eᵐᵒᵖ b).symm (x · p.1) p.2, fun _ => by simp, fun _ => by simp⟩

def copies {b} (X : Submodule (𝒪 E)ᵐᵒᵖ (I → Row E ν σ b)) := (Submodule.pi .univ fun _ => X).comap (split b).toLinearMap
@[simp] theorem mem_copies {b} {X : Submodule (𝒪 E)ᵐᵒᵖ (I → Row E ν σ b)} {x} : x ∈ copies X ↔ ∀ c, split b x c ∈ X := by simp [copies]

def Fall.Down (X : ∀ j, Submodule (𝒪 E)ᵐᵒᵖ (I → Row E ν σ (b j))) : Prop := Shadow 𝔉.ℱ (copies <| X ·)
def Fall.Acts (x : ∀ j, Module.End (𝒪 E)ᵐᵒᵖ (Row E ν σ (b j))) : Prop := ∃ y ∈ ops 𝔉.ℱ, ∀ j v c, sliced Eᵐᵒᵖ _ (v ᵥ* y j) c = x j (sliced Eᵐᵒᵖ _ v c)

def combine {M : Type} [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] (x : I → I' → Module.End (𝒪 E)ᵐᵒᵖ M) : (I → M) →ₗ[(𝒪 E)ᵐᵒᵖ] I' → M := .pi fun b => ∑ a, x a b ∘ₗ .proj a
omit [DecidableEq I] [Fintype I'] [DecidableEq I'] in
@[simp] theorem combine_apply {M : Type} [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] (x : I → I' → Module.End (𝒪 E)ᵐᵒᵖ M) (v b) : combine x v b = ∑ a, x a b (v a) := by simp [combine]

namespace Fall
variable {𝔉} {x y : ∀ j, Module.End (𝒪 E)ᵐᵒᵖ (Row E ν σ (b j))} {X Y : ∀ j, Submodule (𝒪 E)ᵐᵒᵖ (I → Row E ν σ (b j))}

theorem Acts.zero : 𝔉.Acts 0 := ⟨0, by simp⟩
theorem Acts.one : 𝔉.Acts 1 := ⟨1, by simp⟩
theorem Acts.add : 𝔉.Acts x → 𝔉.Acts y → 𝔉.Acts (x + y) | ⟨_, m, a⟩, ⟨_, n, b⟩ => ⟨_, add_mem m n, by simp [vecMul_add, a, b]⟩
theorem Acts.mul : 𝔉.Acts x → 𝔉.Acts y → 𝔉.Acts (x * y) | ⟨_, m, a⟩, ⟨_, n, b⟩ => ⟨_, mul_mem n m, fun _ _ _ => by rw [Pi.mul_apply, ← vecMul_vecMul, a, b]; rfl⟩

theorem exists_maps {x : I → I' → _} (h : ∀ a b, 𝔉.Acts (x a b)) : ∃ f, Maps 𝔉.ℱ f ∧ ∀ j v c, split _ (f j v) c = combine (x · · j) (split _ v c) := by
  choose y m e using h
  refine ⟨_, ⟨of fun a b => ⟨_, m a b⟩, fun _ => rfl⟩, fun j v c => funext fun k => ?_⟩
  refine .trans ?_ ((Finset.sum_congr rfl fun a _ => e a k j (v ⟨a, ·⟩) c).trans (combine_apply (x · · j) ..).symm)
  ext1; rw [Finset.sum_apply]; exact Fintype.sum_prod_type _

namespace Down

theorem of_eq (h : 𝔉.Down X) (e : ∀ j, X j = Y j) : 𝔉.Down Y := funext e ▸ h

theorem map {x : I → I' → _} (h : 𝔉.Down X) (k : ∀ a b, 𝔉.Acts (x a b)) : 𝔉.Down fun j => (X j).map (combine (x · · j)) := have ⟨_, m, e⟩ := exists_maps k
  (Shadow.map m h).of_eq fun j => Submodule.ext fun v => by
    simp only [Submodule.mem_map, mem_copies, Classical.skolem, forall_and]
    rw [(split _).surjective.exists]; simp only [← e, ← funext_iff, (split _).injective.eq_iff]; rfl

theorem iInf {x : α → I → I' → _} {X : α → _} (h : ∀ c, 𝔉.Down (I := I') (X c)) (k : ∀ c a b, 𝔉.Acts (x c a b)) : 𝔉.Down fun j => ⨅ c, (X c j).comap (combine (x c · · j)) := by
  choose f m e using (exists_maps <| k ·)
  exact (Shadow.iInf h m).of_eq fun _ => by ext; simp [e, forall_comm (α := α)]

theorem iSup {X : α → _} (h : ∀ c, 𝔉.Down (I := I) (X c)) : 𝔉.Down fun j => ⨆ c, X c j := (Shadow.iSup h).of_eq fun j =>
  le_antisymm (iSup_le fun c _ m p t => Submodule.mem_iSup_of_mem c (m p t)) fun v m => by
    choose y e using fun c => (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) (X · j) _).1 (by simpa using mem_copies.1 m c)
    convert Submodule.sum_mem_iSup (p := (copies <| X · j)) (f := fun a => (split _).symm (y · a)) (by simp)
    exact (split _).injective (funext (by simp [e]))

theorem len_eq {β : ℕ+} (width : ∀ j, b j = β * 𝕊.q j) (h : 𝔉.Down X) (h' : 𝔉.Down Y) {t} (l : ∀ j, (∀ x ∈ X j, ∀ i, x i ∈ ball .univ 0) ∧ mulϖ t (X j) ≤ Y j) (j k) :
    𝕊.q k ^ (card σ + 1) * Len (X j) (Y j) = 𝕊.q j ^ (card σ + 1) * Len (X k) (Y k) := by
  have int (j) : copies (X j) ≤ ball .univ 0 := fun x m p _ => ((l j).1 _ (m (p.2.2 ∘ .inl) trivial) p.1 (p.2.1, p.2.2 ∘ .inr) trivial).trans_eq
    (congrArg (fun c => v (x (p.1, p.2.1, c)).unop) (Sum.elim_comp_inl_inr _))
  have deep (j) : mulϖ t (copies (X j)) ≤ copies (Y j) := Submodule.span_le.2 fun _ ⟨_, c, _, m, e⟩ => e ▸ fun p t => (l j).2 (QuaternionForms.smul_mem_mulϖ c (m p t))
  have e := Shadow.len_eq (t := t) j k h h' fun j => ⟨int j, deep j⟩
  simp only [copies, Submodule.comap_equiv_eq_map_symm, fun b => Len.map_eq (split (E := E) (ν := ν) (σ := σ) (I := I) b).symm.injective, Len.pi, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, width] at e
  refine (ENNReal.mul_right_inj (a := (β ^ (2 * card Spare + card σ) * (𝕊.q j * 𝕊.q k) ^ card Spare : ℕ)) (by simp) (ENNReal.natCast_ne_top _)).1 ?_
  convert e using 1 <;> push_cast <;> ring

end Down

theorem down_of {Y : ∀ j, Submodule Eᵐᵒᵖ (Row E ν σ (b j))} (h : IsSub 𝔉.ℱ fun j => widen (Y j)) (A : Prop) : 𝔉.Down fun j => (whole (Y j) {_p | A}).comap (.proj ()) := by
  have : Has 𝔉.ℱ fun j => (widen (Y j)).map (LinearEquiv.funCongrLeft _ _ (.punitProd _) : _ ≃ₗ[Eᵐᵒᵖ] Unit × _ → _).toLinearMap := fun ε p => (h ε p).mono fun r ⟨y, h⟩ => ⟨of fun _ _ => y, fun j => by
    grw [show LinearMap.range (block ..) = (Eigen.im (r j y)).map (LinearEquiv.funCongrLeft _ _ (.punitProd _) : _ ≃ₗ[Eᵐᵒᵖ] Unit × _ → _).toLinearMap by
      rw [block, Eigen.im, range_vecMulLinear, range_vecMulLinear, Submodule.map_span, ← Set.range_comp]; exact congrArg _ ((Equiv.punitProd _).symm.surjective.range_comp _).symm, Eigen.gap_map, h j]; simp⟩
  refine (Shadow.of this {_p | A}).of_eq fun j => Submodule.ext fun x => .trans (.and ((Submodule.mem_map_equiv _).trans (by simp [widen]; rfl)) ?_) (mem_copies.trans forall_and).symm
  exact ⟨fun h _ _ => h (_, _), fun h p a => (h (p.2.2 ∘ .inl) (p.2.1, p.2.2 ∘ .inr) a).trans_eq (congrArg (fun c => v (x (p.1, p.2.1, c)).unop) (Sum.elim_comp_inl_inr _))⟩

theorem acts_of {A : ∀ j, Matrix (ν × (σ → Fin (b j))) _ Eᵐᵒᵖ} (h : (spread <| A ·) ∈ ops 𝔉.ℱ) : 𝔉.Acts fun j => (A j).vecMulLinear.restrictScalars _ := ⟨_, h, fun _ => Transfer.sliced_spread _⟩

end Fall

variable {U : Ruler} {𝔖 : Scene J (Spare ⊕ σ) U}

theorem place_spread {b} (ι : Transfer.Link τ U b) (l : Spare ⊕ σ ↪ GaussianFoundations.Site) (K : ∀ i, Matrix (ν × (σ → Fin (U.w (ι i)))) _ Qbar) :
    Place.mat l (ι.place _ ν) (ι.place _ ν) (spread <| K ·) = spread (Place.mat (.trans .inr l) (ι.place σ ν) (ι.place σ ν) K) := by
  ext k k'
  rw [spread, submatrix_apply, kroneckerMap_apply, Transfer.mat_exact (ι.place _ ν) ι.equiv (by simp), Transfer.mat_exact (ι.place σ ν) ι.equiv (by simp), one_apply]
  split_ifs with e
  · rw [one_mul, Arakelov.Legs.ofMatrix_apply, Arakelov.Legs.ofMatrix_apply]
    refine Arakelov.Legs.mk_congr fun i => ?_
    rw [← Rows.shift_shift]; congr 1; ext p q
    rw [Rows.shift, Rows.Lens.hom_apply]
    refine (ite_zero_mul ..).trans (@if_congr _ _ _ _ (_) _ _ _ _ ?_ (one_mul _) rfl)
    replace e (s) : k.2 (.inl s) = k'.2 (.inl s) := congr($e s)
    simp [funext_iff, Transfer.spareSplitEquiv, Transfer.Link.equiv, e]
    exact fun _ _ => Sum.inr_injective.extend_apply ..
  · rw [zero_mul, ← (Arakelov.Legs.ofMatrix l).map_zero]
    congr 1; ext i p q
    exact mul_eq_zero_of_left (one_apply_ne fun h => e (funext fun s => congrArg Prod.fst ((ι.split i).symm.injective (congrFun h s)))) _

theorem PlaceSymmetryFamily.mat_wide (A : Mats σ ν U) (j) :
    𝕊.mat 𝔖 (wide A) j = spread ((twist 𝔓.real.legs (𝕊.gal j)).mat (.trans .inr 𝔖.legs) ((𝔖.link j).place σ ν) ((𝔖.link j).place σ ν) (A <| 𝔖.link j ·)) := by
  ext1; simp only [PlaceSymmetryFamily.mat, Action.mat, Eigen.wide_apply, place_spread]; simp [spread, one_apply, apply_ite (Action.op _)]

theorem adm_narrow {b} (ι : Transfer.Link τ U b) {K : ∀ i, Matrix (ν × (σ → Fin (U.w (ι i)))) _ Qbar} (h : Entries RankTwoForms.Planes.Adm (spread <| K ·)) : Entries RankTwoForms.Planes.Adm K :=
  h.mono fun i p q => have z : Fin (U.w (ι i)) := ⟨0, ι.eq i ▸ Nat.mul_pos ι.pos (τ.N_pos i)⟩
    .inr ⟨(Transfer.spareSplitEquiv _).symm (fun _ => z, p), (Transfer.spareSplitEquiv _).symm (fun _ => z, q), by simp [spread]⟩

theorem PlaceSymmetryFamily.sub_widen (Y : ∀ u, Submodule Qbar (ν × (σ → Fin (U.w u)) → Qbar)) (j) :
    𝕊.sub 𝔖 (widen <| Y ·) j = widen (value 𝔓 (𝕊.num j) (.trans .inr 𝔖.legs) ((𝔖.link j).place σ ν) (Y <| 𝔖.link j ·)) := by
  let e (i) := proj (𝕊.num j) (Y (𝔖.link j i))
  have eq : 𝔓.mat 𝔖.legs ((𝔖.link j).place _ ν) ((𝔖.link j).place _ ν) (fun i => (spread (e i)).map (𝕊.num j)) =
      spread (𝔓.mat (.trans .inr 𝔖.legs) ((𝔖.link j).place σ ν) ((𝔖.link j).place σ ν) (e · |>.map (𝕊.num j))) := by
    have t (i) : (spread (e i))ᵀ = spread (e i)ᵀ := by simp [spread, ← kroneckerMap_transpose]
    ext p q; simp only [Current.Infinite.mat, Action.mat, map_apply, transpose_apply, ← transpose_map, t, mat_map, place_spread (𝔖.link j)]
    simp only [spread, submatrix_apply, kroneckerMap_apply, map_apply, transpose_apply, mat_map, one_apply, eq_comm (a := (Transfer.spareSplitEquiv _ q).1)]; split_ifs <;> simp
  have le : widen (value 𝔓 (𝕊.num j) (.trans .inr 𝔖.legs) ((𝔖.link j).place σ ν) (Y <| 𝔖.link j ·)) ≤ 𝕊.sub 𝔖 (widen <| Y ·) j := by
    have mod : Entries Current.Moderate fun i => (spread (e i)).map (𝕊.num j) := (moderate_proj (𝕊.num j) (Y <| 𝔖.link j ·)).mono fun _ _ _ => by
      simp only [spread, map_apply, submatrix_apply, kroneckerMap_apply, one_apply]; split_ifs; exacts [.inr ⟨_, _, by rw [one_mul]⟩, .inl (by simp)]
    have := range_le_value 𝔓 𝔖.legs ((𝔖.link j).place _ ν) ((𝔖.link j).place _ ν) mod
    rw [eq] at this; simpa only [Transfer.range_spread, e, im_proj, PlaceSymmetryFamily.sub, value.eq_1 _ _ (.trans _ _)] using this
  have fg : (widen (value 𝔓 (𝕊.num j) (.trans .inr 𝔖.legs) ((𝔖.link j).place σ ν) (Y <| 𝔖.link j ·))).FG := by rw [value, ← Transfer.range_spread]; exact Submodule.fg_range _
  exact (eq_of_size fg le (by rw [PlaceSymmetryFamily.sub, size_value, Transfer.size_widen, size_value, (𝔖.link j).share_widen])).symm

end Arakelov.Arch
