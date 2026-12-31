import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ConstantExtension

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Diagonal Diagonal.Seeds Model
open MulOpposite (op)
open Submodule (span subset_span span_le)

variable {Φ Ψ M M' R N V ι J : Type} [OpField Φ] [OpField Ψ] [AddCommGroup M] [Module Φᵐᵒᵖ M] [AddCommGroup M'] [Module Φᵐᵒᵖ M'] [Ring R] [AddCommGroup N] [Module R N]
  [AddCommGroup V] [Module R V] [Fintype ι] [Fintype J]

namespace Large

theorem exists_dual (sat : Saturated (⊥ : Submodule Φᵐᵒᵖ M)) (w : J → M) : ∃ (n : ℕ) (u : Fin n → M) (π : Fin n → M →ₗ[Φᵐᵒᵖ] Φ), ∀ l, w l = ∑ k, op (π k (w l)) • u k := by
  classical
  let f := Free.comb (C := Φ) w
  obtain ⟨p, idem, img⟩ : ∃ p : Matrix J J Φ, p * p = p ∧ f.ker = Mx.img p := Mx.saturated_iff_img.1 (sat.comap f)
  have this (i : J) := Global.Charts.exists_through (X := ⊤) f (.proj i ∘ₗ Mx.lin (1 - p)) fun x _ z => by obtain ⟨x, rfl⟩ := img.le z; simp [sub_mul, idem]
  choose π h using this
  refine ⟨_, w ∘ (Fintype.equivFin J).symm, π ∘ (Fintype.equivFin J).symm, fun l => .trans ?_ (Equiv.sum_comp _ fun k => op (π k (w l)) • w k).symm⟩
  have entry (i) : π i (w l) = (1 - p) i l := by simpa [f, Pi.single_apply] using h i (Pi.single l 1) trivial
  have zero : ∑ i, op (p i l) • w i = 0 := by simpa [f] using img.ge ⟨Pi.single l 1, rfl⟩
  simp [entry, sub_smul, zero, Matrix.one_apply, apply_ite op]

def Reflects (j : Φ →+* Ψ) (w : ι → J → M) (c : ι → Ψ) (v : J → M) : Prop := ∀ ⦃n : ℕ⦄ (u : Fin n → M) (x : ι → Fin n → J → Φ),
  (∀ i l, w i l = ∑ k, op (x i k l) • u k) → (mat Ψᵐᵒᵖ Ψ (.of fun k l => ∑ i, j (x i k l) * c i)).ker ≤ span Ψᵐᵒᵖ (j.compLeft J '' (Free.comb (C := Φ) v).ker)

namespace Reflects

variable {j j' : Φ →+* Ψ} {w : ι → J → M} {c : ι → Ψ} {v : J → M}

theorem comap (α : Φ →+* Φ) (onto : Function.Surjective α) (τ : M →+ M') (inj : Function.Injective τ) (smul : ∀ a u, τ (op a • u) = op (α a) • τ u)
    (same : ∀ a, j' (α a) = j a) (h : Reflects j' (τ <| w · ·) c (τ <| v ·)) : Reflects j w c v := fun n u x eq ψ m => by
  refine Submodule.span_mono (image_subset_iff.2 (onto.comp_left.forall.2 fun a k => ?_)) (h (τ <| u ·) (α <| x · · ·) (by simp [eq, smul]) (by simpa only [same] using m))
  exact ⟨a, inj (by simpa [smul] using k), funext fun _ => (same _).symm⟩

variable (h : Reflects j w c v)
include h

theorem Rk_le {n : ℕ} (u : Fin n → M) (x : ι → Fin n → J → Φ) (eq : ∀ i l, w i l = ∑ k, op (x i k l) • u k) :
    Rk (span Φᵐᵒᵖ (range v)) ⊥ ≤ Rk (mat Ψᵐᵒᵖ Ψ (.of fun k l => ∑ i, j (x i k l) * c i)).range ⊥ := by
  classical
  set T := mat Ψᵐᵒᵖ Ψ (.of fun k l => ∑ i, j (x i k l) * c i)
  let f := Free.comb (C := Φ) v
  have : Rk T.ker ⊥ ≤ Rk f.ker ⊥ := (Rk.mono_left (h u x eq)).trans ((Rk_image_le j (j.compLeft J).toAddMonoidHom (fun _ _ => funext fun _ => map_mul j ..)
    (f.ker : Set (J → Φ)) (Y := ⊥) (Y' := ⊥) (by simp)).trans_eq (by rw [Submodule.span_eq]))
  have a : Rk f.range ⊥ + Rk f.ker ⊥ = Fintype.card J := by simpa using Rk.map_add_ker f ⊤
  have b : Rk T.range ⊥ + Rk T.ker ⊥ = Fintype.card J := by simpa using Rk.map_add_ker T ⊤
  exact (Rk.mono_left (span_le.2 (range_subset_iff.2 fun l => show _ ∈ f.range from ⟨Pi.single l 1, by simp [f, Pi.single_apply, apply_ite]⟩))).trans
    (ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (by simp) (le_add_self.trans a.le)) (by grw [a, ← b, this]))

theorem injects (sat : Saturated (⊥ : Submodule Φᵐᵒᵖ M)) {ρ : Ψ →+* Module.End R N} {mul : M →+ N →ₗ[R] V} (balanced : ∀ φ u ξ, mul (op φ • u) ξ = mul u (ρ (j φ) ξ))
    (exact : ∀ ψ : M →ₗ[Φᵐᵒᵖ] Φ, ∃ val : V →ₗ[R] N, ∀ u ξ, val (mul u ξ) = ρ (j (ψ u)) ξ) {ξ : J → N} (zero : ∑ l, ∑ i, mul (w i l) (ρ (c i) (ξ l)) = 0) :
    ∑ l, mul (v l) (ξ l) = 0 := by
  classical
  obtain ⟨n, u, π, eq⟩ := exists_dual sat w.uncurry
  replace h := h u (fun i k l => π k (w i l)) (eq ⟨·, ·⟩)
  set T : Matrix (Fin n) J Ψ := .of fun k l => ∑ i, j (π k (w i l)) * c i
  have null (k) : ∑ l, ρ (T k l) (ξ l) = 0 := let ⟨val, e⟩ := exact (π k); by simpa [T, e] using congrArg val zero
  clear_value T
  have kills {ψ} (m : ψ ∈ (mat Ψᵐᵒᵖ Ψ T).ker) : ∀ η, ∑ l, mul (v l) (ρ (ψ l) η) = 0 := by
    refine Submodule.span_induction (forall_mem_image.2 fun a k η => ?_) (by simp) (fun _ _ _ _ a b => by simp [Finset.sum_add_distrib, a, b])
      (fun t _ _ a η => by simpa using a (ρ t.unop η)) (h m)
    simpa [balanced] using congr(mul $(LinearMap.mem_ker.1 k) η)
  obtain ⟨L, reg⟩ := Mx.regular T
  replace reg : T * (1 - L * T) = 0 := by simp [Matrix.mul_sub, ← Matrix.mul_assoc, reg]
  refine .trans ?_ (Finset.sum_eq_zero (s := .univ) fun m _ => kills (ψ := fun l => (1 - L * T : Matrix J J Ψ) l m) (funext fun k =>
    (mat_apply ..).trans (congrFun₂ reg k m)) (ξ m))
  refine (Finset.sum_congr rfl fun l _ => .trans (congrArg _ ?_) (map_sum (mul (v l)) ..)).trans Finset.sum_comm
  have : ∑ m, ρ ((L * T) l m) (ξ m) = 0 := by
    simp only [Matrix.mul_apply, map_sum, map_mul, LinearMap.sum_apply, Module.End.mul_apply]
    rw [Finset.sum_comm]; simp only [← map_sum, null, map_zero, Finset.sum_const_zero]
  simp [this, Matrix.one_apply, apply_ite ρ, DFunLike.ite_apply]

end Reflects

end Large

namespace Loom

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (S : Loom X)

local notation "𝚽" => UltraPower X.F tripleUltrafilter

structure IsCombination (Y : X.Over) (j : 𝚽 →ₒ Y.flat.Fn) (s : ι → X.self.Fn) (c : ι → Y.flat.C) : Prop where
  terms (z : ℕ × ℕ × ℕ → X.F) : j (.mk tripleUltrafilter z) = mk₃ (Y.embed <| Y.change.hom <| z ·)
  mem : ∃ D, IsConvex D ∧ ∀ i, s i ∈ X.self.secs D
  unit : IsUnit (∑ i, j (raise (s i)) * emb _ _ (c i))

structure IsPure : Prop where
  closed : Saturated (⊥ : Submodule 𝚽ᵐᵒᵖ S.U)
  out [NeZero d] {ι J : Type} [Fintype ι] [Fintype J] {Y j s} {c : ι → _} {A B : Site ↪ Site} {v : J → S.U} : IsCombination (X := X) Y j s c → Disjoint (range A) (range B) →
    (∀ l, ∃ a, ∃ u ∈ S.gens, S.x (moveHom B a) • u = v l) → Large.Reflects j.toRingHom (fun i l => S.x (moveHom A (s i)) • v l) (fun i => emb _ _ (ev (ev (moveHom A (c i))))) v

namespace IsPure

variable {S} [NeZero d] (h : S.IsPure) {Y : X.Over} {j : UltraPower X.F tripleUltrafilter →ₒ Y.flat.Fn} {s : ι → X.self.Fn} {c : ι → Y.flat.C} {v : J → S.U}
include h

theorem stays : S.Stays := fun _ _ same _ _ _ _ _ _ _ _ cv mem unit odd _ =>
  (h.out ⟨same, ⟨_, cv, mem⟩, unit⟩ disjoint_halves fun l => (odd l).imp fun _ => And.right).Rk_le

theorem odd (k : IsCombination Y j s c) (m : ∀ l, ∃ a, ∃ u ∈ S.gens, S.x (od (od a)) • u = v l) :
    Large.Reflects j.toRingHom (fun i l => S.x (od (ev (s i))) • v l) (fun i => emb _ _ (ev (ev (od (ev (c i)))))) v := by
  have eq {F : Type} [OpField F] (A) (a : F) : moveHom (.trans A TestsBoundedBy.odd) a = od (moveHom A a) := (move_move' ..).symm
  simpa only [eq] using! h.out k (A := TestsBoundedBy.even.trans TestsBoundedBy.odd) (B := TestsBoundedBy.odd.trans TestsBoundedBy.odd) (v := v) (disjoint_left.2 (by simp)) (by simpa only [eq] using! m)

theorem injects (k : IsCombination Y j s c) (m : ∀ l, ∃ a, ∃ u ∈ S.gens, S.x (od (od a)) • u = v l) {ρ : Y.flat.Fn →+* Module.End R N} {mul : S.U →+ N →ₗ[R] V}
    (balanced : ∀ φ u ξ, mul (op φ • u) ξ = mul u (ρ (j φ) ξ)) (exact : ∀ ψ : S.U →ₗ[𝚽ᵐᵒᵖ] 𝚽, ∃ val : V →ₗ[R] N, ∀ u ξ, val (mul u ξ) = ρ (j (ψ u)) ξ) {ξ : J → N} :
    ∑ l, ∑ i, mul (S.x (od (ev (s i))) • v l) (ρ (emb _ _ (ev (ev (od (ev (c i)))))) (ξ l)) = 0 → ∑ l, mul (v l) (ξ l) = 0 := (h.odd k m).injects h.closed balanced exact

end IsPure

end Loom

end FormsAsCovers.Summit.Far.Halves
