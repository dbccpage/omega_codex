import Gln.GaussianModel.Arakelov.Transfer.SubspaceLattices
import Gln.GaussianModel.Varieties.Transfer.GermAction

noncomputable section
namespace Arakelov.Transfer
open GaussianCohomology Matrix Filter Topology GaussianVarieties
open GaussianVarieties.Transfer (Term Formula subst Definable apply_eq)
open Fintype (card)

namespace Discrete
open scoped Classical
scoped instance instNormQbar_gaussianModel : Norm Qbar := ⟨(if · = 0 then 0 else 1)⟩
theorem norm_def (x : Qbar) : ‖x‖ = if x = 0 then 0 else 1 := rfl
scoped instance instNeumannQbar_gaussianModel : Neumann Qbar where
  norm_one := by simp [norm_def]
  eq_zero := by simp [norm_def]
  add_le x y := by simp only [norm_def]; split_ifs <;> simp_all
  mul_le_left x y := by simp only [norm_def]; split_ifs <;> simp_all
  mul_le_right x y := by simp only [norm_def]; split_ifs <;> simp_all
  add _ _ h _ := by obtain rfl | rfl := mul_eq_zero.1 h <;> simp [norm_def]
  regular x := ⟨x⁻¹, by simp⟩
  prime _ _ := ⟨1, by simp [*]⟩
  complete x h := ⟨x 1, (tendsto_add_atTop_iff_nat 1).1 <| tendsto_const_nhds.congr fun n => by
    suffices x (n + 1) = x 1 by simp [this, norm_def]
    refine n.rec rfl fun n e => .trans (by_contra fun ne => (h (n + 1)).not_gt ?_) e
    simpa [norm_def, sub_eq_zero, ne] using pow_lt_one₀ (a := (2⁻¹ : ℝ)) (by simp) (by norm_num) n.succ_ne_zero⟩

theorem dim_eq {E : Type} [AddCommGroup E] [Module Qbar E] (Y : Submodule Qbar E) [Module.Finite Qbar Y] : dim Y = rdim Qbar Y := by
  simp [realModuleDim_congr (Module.finBasis Qbar Y).equivFun, dim]
theorem mrank_eq {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ Qbar) : mrank A = A.rank := GaussianVarieties.Transfer.mrank_scalar (.id _) A
end Discrete

variable {𝔽 M N G J α β γ κ : Type} [Ring 𝔽] [AddCommGroup M] [Module 𝔽 M] [AddCommGroup N] [Module 𝔽 N]
  [Fintype J] [Fintype α] [Fintype β] [Fintype γ] [Fintype κ] [DecidableEq κ]

def solve (T : Submodule 𝔽 M) (Y : J → Submodule 𝔽 M) (f : J → α → Module.End 𝔽 M) : Submodule 𝔽 (α → M) := (.pi .univ fun _ => T) ⊓ ⨅ j, (Y j).comap (∑ p, f j p ∘ₗ .proj p)

variable {T T' : Submodule 𝔽 M} {Y Y' : J → Submodule 𝔽 M} {f : J → α → Module.End 𝔽 M}

theorem mem_solve {x} : x ∈ solve T Y f ↔ (∀ p, x p ∈ T) ∧ ∀ j, ∑ p, f j p (x p) ∈ Y j := by simp [solve]

variable [Norm 𝔽] [Neumann 𝔽]

abbrev size (Y : Submodule 𝔽 M) : ℝ := rdim 𝔽 Y

theorem size_map {φ : M →ₗ[𝔽] N} (inj : ∀ x ∈ T, φ x = 0 → x = 0) : size (T.map φ) = size T :=
  LinearMap.range_domRestrict T φ ▸ linearMapRealRank_of_injective ((injective_iff_map_eq_zero _).2 fun x e => Subtype.ext (inj x x.2 e))

theorem size_solve_map (φ : M →ₗ[𝔽] N) {f' : J → α → Module.End 𝔽 N} (inj : ∀ x ∈ T, φ x = 0 → x = 0) (comm : ∀ j p, ∀ x ∈ T, f j p x ∈ T ∧ f' j p (φ x) = φ (f j p x)) :
    size (solve (T.map φ) (fun j => (T ⊓ Y j).map φ) f') = size (solve T Y f) := by
  rw [← size_map (T := solve T Y f) (φ := φ.compLeft α) fun x m e => funext fun p => inj _ ((mem_solve.1 m).1 p) congr($e p)]
  have key {x : α → M} (m : ∀ p, x p ∈ T) (j) : ∑ p, f' j p (φ (x p)) ∈ (T ⊓ Y j).map φ ↔ ∑ p, f j p (x p) ∈ Y j := by
    have s := T.sum_mem (t := .univ) fun p _ => (comm j p _ (m p)).1
    simp only [(comm j _ _ (m _)).2, ← map_sum]
    exact ⟨fun ⟨y, h, e⟩ => sub_eq_zero.1 (inj _ (T.sub_mem h.1 s) (by rw [map_sub, e, sub_self])) ▸ h.2, fun h => ⟨_, ⟨s, h⟩, rfl⟩⟩
  refine congrArg size (le_antisymm (fun y m => ?_) (Submodule.map_le_iff_le_comap.2 fun x m => ?_)) <;> rw [mem_solve] at m
  · choose x h e using m.1
    obtain rfl := funext e
    exact ⟨x, mem_solve.2 ⟨h, fun j => (key h j).1 (m.2 j)⟩, rfl⟩
  · exact mem_solve.2 ⟨fun p => ⟨_, m.1 p, rfl⟩, fun j => (key m.1 j).2 (m.2 j)⟩

variable [FinDim 𝔽 M] [FinDim 𝔽 N]

theorem sizes : Dimension (size (𝔽 := 𝔽) (M := M)) := ⟨fun _ _ => realModuleDim_mono, (realModuleDim_sup_add_inf · ·)⟩

theorem size_pi (β) [Fintype β] : size (.pi .univ fun _ : β => T) = card β * size T := by simp [size, rdim_pi_univ_eq_sum]

theorem size_solve_pi : size (solve (.pi .univ fun _ : β => T) (fun j => .pi .univ fun _ => Y j) fun j p => (f j p).compLeft β) = card β * size (solve T Y f) := by
  let φ : (α → β → M) →ₗ[𝔽] β → α → M := ⟨⟨Function.swap, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  rw [← size_pi, ← size_map (T := solve ..) (φ := φ) fun x _ e => congrArg Function.swap e]
  refine congrArg size (Submodule.ext fun x => ⟨?_, fun h => ⟨Function.swap x, ?_, rfl⟩⟩)
  · rintro ⟨x, h, rfl⟩; simp_all [mem_solve, φ, Function.swap]
  · simp_all [mem_solve, Function.swap]

theorem size_comap (φ : N →ₗ[𝔽] M) : size (T.comap φ) = size φ.ker + size (φ.range ⊓ T) := by
  rw [size, ← realModuleDim_inf_ker_add_map φ, inf_eq_right.2 (LinearMap.ker_le_comap _), Submodule.map_comap_eq]

theorem gap_comap (φ : N →ₗ[𝔽] M) : gap size (T.comap φ) (T'.comap φ) ≤ gap size T T' := by
  have a := sizes.inf φ.range T φ.range T'
  have b := sizes.add (T.comap φ) (T'.comap φ)
  have c := sizes.add (φ.range ⊓ T) (φ.range ⊓ T')
  rw [gap_self, gap] at a; rw [← Submodule.comap_inf] at b; rw [← inf_inf_distrib_left] at c
  rw [gap]; simp only [size_comap] at b ⊢; linarith

theorem gap_iInf : gap size (⨅ j, Y j) (⨅ j, Y' j) ≤ ∑ j, gap size (Y j) (Y' j) := by
  simp only [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset J) using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => grw [Finset.inf_cons, Finset.inf_cons, Finset.sum_cons, sizes.inf, ih]

theorem abs_solve_sub {ε} (a : gap size T T' ≤ ε) (b : ∀ j, gap size (Y j) (Y' j) ≤ ε) : |size (solve T Y f) - size (solve T' Y' f)| ≤ (card α + card J) * ε := by
  grw [sizes.abs_le, solve, solve, sizes.inf, ← Submodule.iInf_comap_proj, ← Submodule.iInf_comap_proj, gap_iInf, gap_iInf,
    Finset.sum_le_sum fun _ _ => (gap_comap _).trans a, Finset.sum_le_sum fun j _ => (gap_comap _).trans (b j)]
  simp [add_mul]

def frank (X : G → Matrix κ κ 𝔽) (A : Formula G α β) : ℝ := mrank (comp _ _ _ _ _ (subst X A))

theorem frank_eq (X : G → Matrix κ κ 𝔽) (A : Formula G α β) : frank X A = size (GaussianVarieties.Transfer.apply (X · |>.vecMulLinear) A).range := by
  rw [frank, mrank, linearMapRealRank, ← size, ← size_map (φ := (LinearEquiv.curry 𝔽 𝔽 β κ).toLinearMap) fun _ _ => (LinearEquiv.map_eq_zero_iff _).1, ← LinearMap.range_comp,
    ← (LinearEquiv.curry 𝔽 𝔽 α κ).range_comp]
  congr 2; refine LinearMap.ext fun x => funext₂ fun b c => ?_
  simp only [LinearMap.comp_apply, apply_eq, Finset.sum_apply]
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun a _ => ?_)
  change (Function.curry x a ᵥ* (A a b).elim X Int.cast) c = _
  cases A a b <;> simp [Int.cast_comm]

theorem size_formula (X : G → Matrix κ κ 𝔽) {A : Formula G α γ} {B : Formula G β γ} {Y : Submodule 𝔽 (α → κ → 𝔽)}
    (h : ∀ v, v ∈ Y ↔ ∃ y, GaussianVarieties.Transfer.apply (X · |>.vecMulLinear) B y = GaussianVarieties.Transfer.apply (X · |>.vecMulLinear) A v) :
    size Y = card α * card κ - (frank X (fromRows A B) - frank X B) := by
  rw [frank_eq, frank_eq]
  generalize (X · |>.vecMulLinear) = x at *
  obtain rfl : Y = (GaussianVarieties.Transfer.apply x B).range.comap (GaussianVarieties.Transfer.apply x A) := Submodule.ext h
  have : (GaussianVarieties.Transfer.apply x (fromRows A B)).range = (GaussianVarieties.Transfer.apply x A).range ⊔ (GaussianVarieties.Transfer.apply x B).range := by
    ext; simp [Submodule.mem_sup, GaussianVarieties.Transfer.exists_sum_pi]; simp [funext_iff, apply_eq]
  have k := realDim_ker_add_lrank (GaussianVarieties.Transfer.apply x A)
  rw [this, size_comap]; simp [linearMapRealRank] at k; linarith [sizes.add (GaussianVarieties.Transfer.apply x A).range (GaussianVarieties.Transfer.apply x B).range]

variable (α) in
theorem exists_formulas (t : Option J → Term G) : ∃ (β γ : Type) (_ : Fintype β) (_ : Fintype γ) (A : Formula (G ⊕ J × α) (α ⊕ β) γ) (B : Formula (G ⊕ J × α) β γ),
    ∀ {𝔽 κ : Type} [Ring 𝔽] [Norm 𝔽] [Neumann 𝔽] [Fintype κ] [DecidableEq κ] (X : G → Matrix κ κ 𝔽) (f : J → α → 𝔽),
      size (solve ((t none).eval (X · |>.vecMulLinear)) (fun j => (t (some j)).eval (X · |>.vecMulLinear)) fun j p => (LinearMap.mulRight 𝔽 (f j p)).compLeft κ) =
        card α * card κ - (frank (Sum.elim X fun s => f s.1 s.2 • 1) A - frank (Sum.elim X fun s => f s.1 s.2 • 1) B) := by
  obtain ⟨β, γ, _, _, A, B, h⟩ := (Definable.all fun p : α => Definable.term ((t none).map (Sum.inl (β := J × α))) p).and
    ((Definable.all fun j : J => Definable.term ((t (some j)).map Sum.inl) j).comap (of fun p j => .inl (.inr (j, p))))
  refine ⟨β, γ, _, _, fromRows A B, B, fun X f => size_formula _ fun v => .trans ?_ (h ..)⟩
  simp only [mem_solve, Term.eval_map, apply_eq]
  congr! 4 with j p
  ext; simp [vecMul, dotProduct, one_apply]

section
variable {k : Type} [Field k] [Algebra k 𝔽] {A B : Submodule k (κ → k)}

variable (𝔽) in
def extend (A : Submodule k (κ → k)) : Submodule 𝔽 (κ → 𝔽) := .span 𝔽 ((algebraMap k 𝔽 ∘ ·) '' A)

theorem mem_extend {x} : x ∈ extend 𝔽 A ↔ ∀ φ : 𝔽 →ₗ[k] k, φ ∘ x ∈ A := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨x, h, rfl⟩ := h; intro φ; convert A.smul_mem (φ 1) h; ext; simp [Algebra.algebraMap_eq_smul_one, mul_comm]
    | zero => simp
    | add _ _ _ _ a b => exact fun φ => map_comp_add φ .. ▸ add_mem (a φ) (b φ)
    | smul c _ _ h => exact fun φ => h (φ ∘ₗ .mulLeft k c)
  classical
  let b := Module.Basis.ofVectorSpace k 𝔽
  convert (extend 𝔽 A).sum_smul_mem (t := Finset.univ.biUnion fun c => (b.repr (x c)).support) b fun j _ => Submodule.subset_span ⟨_, h (b.coord j), rfl⟩
  ext c
  refine (b.linearCombination_repr (x c)).symm.trans ((Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun c => (b.repr (x c)).support) (Finset.mem_univ c)) _ (by simp)).trans ?_)
  simp [Algebra.smul_def, Algebra.commutes]

theorem extend_span (s : Set (κ → k)) : extend 𝔽 (.span k s) = .span 𝔽 ((algebraMap k 𝔽 ∘ ·) '' s) :=
  (congrArg (Submodule.span 𝔽 <| SetLike.coe ·) (Submodule.map_span ((Algebra.linearMap k 𝔽).compLeft κ) s)).trans (Submodule.span_span_of_tower ..)
theorem extend_sup : extend 𝔽 (A ⊔ B) = extend 𝔽 A ⊔ extend 𝔽 B := by
  rw [← A.span_eq, ← B.span_eq, ← Submodule.span_union, extend_span, Set.image_union, Submodule.span_union, extend_span, extend_span]
theorem extend_range (X : Matrix α κ k) : extend 𝔽 X.vecMulLinear.range = (X.map (algebraMap k 𝔽)).vecMulLinear.range := by
  rw [range_vecMulLinear, range_vecMulLinear, extend_span, ← Set.range_comp]; rfl

theorem size_extend : size (extend 𝔽 A) = dim A := by
  obtain ⟨n, X, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian A)
  rw [show Submodule.span k (.range X) = _ from (range_vecMulLinear (of X)).symm, extend_range, dim, ← GaussianVarieties.Transfer.rank_rows]; exact GaussianVarieties.Transfer.mrank_scalar ..

theorem gap_extend : gap size (extend 𝔽 A) (extend 𝔽 B) = gap dim A B := by rw [gap, gap, ← extend_sup, size_extend, size_extend, size_extend]

theorem extend_eval (X : G → Matrix κ κ k) (t : Term G) : extend 𝔽 (t.eval (X · |>.vecMulLinear)) = t.eval fun g => ((X g).map (algebraMap k 𝔽)).vecMulLinear := by
  induction t with
  | top => ext; simp [mem_extend]
  | bot => simp [extend]
  | range => exact extend_range _
  | ker g =>
    ext x
    have (φ : 𝔽 →ₗ[k] k) (c) : (φ ∘ x ᵥ* X g) c = φ ((x ᵥ* (X g).map (algebraMap k 𝔽)) c) := by simp [vecMul, dotProduct, ← Algebra.commutes, ← Algebra.smul_def, mul_comm]
    simp only [mem_extend, Term.eval, LinearMap.mem_ker, vecMulLinear_apply, funext_iff, this]
    exact forall_comm.trans (forall_congr' fun _ => Module.forall_dual_apply_eq_zero_iff ..)
  | sup _ _ a b => simp [extend_sup, a, b]
  | inf _ _ a b => ext; simp [← a, ← b, mem_extend, forall_and]
end

end Arakelov.Transfer
