import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.FrobeniusSemilinear.LangFixedVector

noncomputable section

namespace PadicSections
namespace G

section
variable {k W : Type} [Field k] [IsAlgClosed k] [AddCommGroup W] [Module k W]

open Polynomial in
theorem exists_pow_sub_self_eq (q : ℕ) (hq : 2 ≤ q) (a : k) : ∃ c : k, c ^ q - c = a := by
  have hlt : (X + C a : k[X]).degree < (X ^ q : k[X]).degree := by
    rw [degree_X_add_C, degree_X_pow]
    exact_mod_cast (by omega : 1 < q)
  have hdeg : (X ^ q - X - C a : k[X]).degree = q := by
    rw [sub_sub, degree_sub_eq_left_of_degree_lt hlt, degree_X_pow]
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (X ^ q - X - C a : k[X])
    (by rw [hdeg]; exact_mod_cast (by omega : q ≠ 0))
  refine ⟨c, ?_⟩
  simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at hc
  exact sub_eq_zero.mp hc

theorem span_fixedPoints_frobeniusSemilinear_eq_top (p s : ℕ) [CharP k p] (hp : p.Prime) (hs : 1 ≤ s) [FiniteDimensional k W]
    (T : W ≃+ W) (hT : ∀ (c : k) (v : W), T (c • v) = c ^ (p ^ s) • T v) :
    Submodule.span k {v : W | T v = v} = ⊤ := by
  have : ExpChar k p := ExpChar.prime hp
  have hq2 : 2 ≤ p ^ s := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  set U := Submodule.span k {v : W | T v = v} with hU
  have hTU : ∀ v ∈ U, T v ∈ U := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      have hx' : T x = x := hx
      rw [hx']; exact Submodule.subset_span hx
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
    | smul c x _ hx => rw [hT]; exact U.smul_mem _ hx
  have hTU' : ∀ v ∈ U, T.symm v ∈ U := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      have hx' : T x = x := hx
      have : T.symm x = x := T.symm_apply_eq.2 hx'.symm
      rw [this]; exact Submodule.subset_span hx
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
    | smul c x _ hx =>
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (by omega : 0 < p ^ s)
      have : T.symm (c • x) = d • T.symm x := by
        rw [T.symm_apply_eq, hT, T.apply_symm_apply, hd]
      rw [this]; exact U.smul_mem _ hx
  by_contra hne
  have : Nontrivial (W ⧸ U) := Submodule.Quotient.nontrivial_iff.2 hne
  let LT : W →ₛₗ[iterateFrobenius k p s] W :=
    { toFun := T
      map_add' := T.map_add
      map_smul' := fun c v => by rw [hT, iterateFrobenius_def] }
  let TQ := Submodule.mapQ U U LT (fun v hv => hTU v hv)
  have hTQ : ∀ v : W, TQ (Submodule.Quotient.mk v) = Submodule.Quotient.mk (T v) := fun v => rfl
  have hinj : Function.Injective TQ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U x
    rw [hTQ, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    have := hTU' _ hx
    rwa [T.symm_apply_apply] at this
  have hsurj : Function.Surjective TQ := by
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U x
    exact ⟨Submodule.Quotient.mk (T.symm v), by rw [hTQ, T.apply_symm_apply]⟩
  let TQe : (W ⧸ U) ≃+ (W ⧸ U) := AddEquiv.ofBijective TQ.toAddMonoidHom ⟨hinj, hsurj⟩
  have hTQe : ∀ (c : k) (x : W ⧸ U), TQe (c • x) = c ^ (p ^ s) • TQe x := by
    intro c x
    show TQ (c • x) = c ^ (p ^ s) • TQ x
    rw [LinearMap.map_smulₛₗ, iterateFrobenius_def]
  obtain ⟨x, hx0, hx⟩ := PadicSections.G.a0_holds k (W ⧸ U) p s hp hs TQe hTQe
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U x
  have hvU : v ∉ U := fun h => hx0 ((Submodule.Quotient.mk_eq_zero U).2 h)
  have hx' : TQ (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := hx
  rw [hTQ, Submodule.Quotient.eq] at hx'
  obtain ⟨n, f, g, hsum⟩ := (Submodule.mem_span_set').1 hx'
  choose c hc using fun i => exists_pow_sub_self_eq (p ^ s) hq2 (f i)
  set w := v - ∑ i, c i • (g i : W) with hw
  have hTg : ∀ i, T (g i : W) = g i := fun i => (g i).2
  have h2 : ∑ i, f i • (g i : W) = ∑ i, (c i) ^ (p ^ s) • (g i : W) - ∑ i, c i • (g i : W) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hc i, sub_smul]
  have hTw : T w = w := by
    have e1 : T w = T v - ∑ i, (c i) ^ (p ^ s) • (g i : W) := by
      rw [hw, map_sub, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hT, hTg]
    rw [e1, hw]
    have e2 : T v = v + ∑ i, f i • (g i : W) := by rw [hsum]; abel
    rw [e2, h2]
    abel
  have hwU : w ∈ U := Submodule.subset_span hTw
  have hsU : ∑ i, c i • (g i : W) ∈ U :=
    U.sum_mem fun i _ => U.smul_mem _ (Submodule.subset_span (g i).2)
  apply hvU
  have : v = w + ∑ i, c i • (g i : W) := by rw [hw]; abel
  rw [this]
  exact U.add_mem hwU hsU

end

end G
end PadicSections

end
