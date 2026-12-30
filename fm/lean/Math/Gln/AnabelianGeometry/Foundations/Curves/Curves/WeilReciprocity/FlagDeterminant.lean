import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Defs

universe u

namespace PadicSections
namespace K

section Hyp

variable {K E : Type u} [Field K] [AddCommGroup E] [Module K E]

theorem mkFinCons_repr_of_mem {n : ℕ} {N : Submodule K E} (y : E) (b : Module.Basis (Fin n) K N)
    (hli : ∀ (c : K), ∀ x ∈ N, c • y + x = 0 → c = 0) (hsp : ∀ z : E, ∃ c : K, z + c • y ∈ N)
    (x : N) : (Module.Basis.mkFinCons y b hli hsp).repr (x : E) = Finsupp.cons 0 (b.repr x) := by
  apply (Module.Basis.mkFinCons y b hli hsp).repr.symm.injective
  rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_succ, Finsupp.cons_zero, zero_smul, zero_add]
  simp only [Finsupp.cons_succ, Module.Basis.coe_mkFinCons, Fin.cons_succ, Function.comp_apply]
  have h := congrArg (fun z : N => (z : E)) (b.sum_repr x)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  exact h.symm

theorem det_eq_mul_det_restrict_of_codim_one [FiniteDimensional K E] (U : E →ₗ[K] E) (N : Submodule K E)
    (hN : ∀ x ∈ N, U x ∈ N) (c : K) (hc : ∀ x, U x - c • x ∈ N)
    (hd : Module.finrank K N + 1 = Module.finrank K E) :
    LinearMap.det U = c * LinearMap.det (U.restrict hN) := by
  classical
  obtain ⟨y, hy⟩ : ∃ y : E, y ∉ N := by
    by_contra h
    push Not at h
    have hNt : N = ⊤ := eq_top_iff.2 fun x _ => h x
    have h2 : Module.finrank K N = Module.finrank K E := by rw [hNt, finrank_top]
    omega
  have hli : ∀ (a : K), ∀ x ∈ N, a • y + x = 0 → a = 0 := by
    intro a x hx h
    by_contra ha
    apply hy
    have e : y = a⁻¹ • (-x) := by
      rw [← eq_neg_iff_add_eq_zero.2 h, smul_smul, inv_mul_cancel₀ ha, one_smul]
    rw [e]
    exact N.smul_mem _ (N.neg_mem hx)
  have hq : Module.finrank K (E ⧸ N) = 1 := by
    have := Submodule.finrank_quotient_add_finrank N
    omega
  have hy' : Submodule.Quotient.mk (p := N) y ≠ 0 := by
    rwa [Ne, Submodule.Quotient.mk_eq_zero]
  have hsp : ∀ z : E, ∃ a : K, z + a • y ∈ N := by
    intro z
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hy').1 hq (Submodule.Quotient.mk (-z))
    refine ⟨a, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at ha
    have e : z + a • y = a • y - -z := by abel
    rw [e]
    exact ha
  let b : Module.Basis (Fin (Module.finrank K N)) K N := Module.finBasis K N
  let B := Module.Basis.mkFinCons y b hli hsp
  have hrep := mkFinCons_repr_of_mem y b hli hsp
  rw [← LinearMap.det_toMatrix B, ← LinearMap.det_toMatrix b, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ]
  have h0j : ∀ j : Fin (Module.finrank K N), LinearMap.toMatrix B B U 0 j.succ = 0 := by
    intro j
    rw [LinearMap.toMatrix_apply, Module.Basis.coe_mkFinCons, Fin.cons_succ, Function.comp_apply]
    rw [show U (b j : E) = ((⟨U (b j), hN _ (b j).2⟩ : N) : E) from rfl, hrep, Finsupp.cons_zero]
  have hy0 : B.repr y = Finsupp.single 0 1 := by
    rw [← B.repr_self 0]
    congr 1
    rw [Module.Basis.coe_mkFinCons, Fin.cons_zero]
  have h00 : LinearMap.toMatrix B B U 0 0 = c := by
    rw [LinearMap.toMatrix_apply, Module.Basis.coe_mkFinCons, Fin.cons_zero]
    have e : U y = c • y + ((⟨U y - c • y, hc y⟩ : N) : E) := by simp
    rw [e, map_add, hrep, map_smul, hy0]
    simp
  have hsub : (LinearMap.toMatrix B B U).submatrix Fin.succ (Fin.succAbove 0) =
      LinearMap.toMatrix b b (U.restrict hN) := by
    ext i j
    rw [Matrix.submatrix_apply, Fin.succAbove_zero, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply, Module.Basis.coe_mkFinCons, Fin.cons_succ, Function.comp_apply,
      show U (b j : E) = ((⟨U (b j), hN _ (b j).2⟩ : N) : E) from rfl, hrep, Finsupp.cons_succ]
    rfl
  simp only [h0j, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, h00, hsub,
    Fin.val_zero, pow_zero, one_mul]

end Hyp

section Flag

theorem det_restrict_of_eq_top {K E : Type u} [Field K] [AddCommGroup E] [Module K E]
    (U : E →ₗ[K] E) (p : Submodule K E) (hp : p = ⊤) (h : ∀ x ∈ p, U x ∈ p) :
    LinearMap.det (U.restrict h) = LinearMap.det U := by
  let e : p ≃ₗ[K] E := LinearEquiv.ofTop p hp
  rw [← LinearMap.det_conj (U.restrict h) e]
  congr 1

theorem det_restrict_restrict {K E : Type u} [Field K] [AddCommGroup E] [Module K E]
    (U : E →ₗ[K] E) (p q : Submodule K E) (hpq : p ≤ q) (hq : ∀ x ∈ q, U x ∈ q)
    (hp : ∀ x ∈ p, U x ∈ p)
    (hp' : ∀ x ∈ p.comap q.subtype, U.restrict hq x ∈ p.comap q.subtype) :
    LinearMap.det ((U.restrict hq).restrict hp') = LinearMap.det (U.restrict hp) := by
  let e : p.comap q.subtype ≃ₗ[K] p := Submodule.comapSubtypeEquivOfLe hpq
  rw [← LinearMap.det_conj ((U.restrict hq).restrict hp') e]
  congr 1

theorem det_along_codim_one_flag : FlagPreservingDeterminant.{u} := by
  intro k V W _ _ _ _ _ _ _ n Vs Ws c T T' hV0 hW0 hmono hdim hdimn hmaps hstep hinj hTn hT'n
  classical
  have hVd' : ∀ j ≤ n, Module.finrank k (Vs (n - j)) = Module.finrank k (Vs n) + j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := (hdim (n - (j + 1)) (by omega)).1
      have h2 : n - (j + 1) + 1 = n - j := by omega
      rw [h2] at h1
      rw [h1, ih (by omega)]
      ring
  have hWd' : ∀ j ≤ n, Module.finrank k (Ws (n - j)) = Module.finrank k (Ws n) + j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := (hdim (n - (j + 1)) (by omega)).2
      have h2 : n - (j + 1) + 1 = n - j := by omega
      rw [h2] at h1
      rw [h1, ih (by omega)]
      ring
  have hVWi : ∀ i ≤ n, Module.finrank k (Vs i) = Module.finrank k (Ws i) := by
    intro i hi
    have h1 := hVd' (n - i) (by omega)
    have h2 := hWd' (n - i) (by omega)
    rw [Nat.sub_sub_self hi] at h1 h2
    rw [h1, h2, hdimn]
  have hdesc : ∀ j ≤ n, ∀ x, T' x = 0 → x ∈ Vs j := by
    intro j hj x hx
    induction j with
    | zero => rw [hV0]; exact Submodule.mem_top
    | succ j ih => exact hinj j (by omega) x (ih (by omega)) (by rw [hx]; exact zero_mem _)
  have hinjT : Function.Injective T' :=
    (injective_iff_map_eq_zero T').2 fun x hx => hT'n x (hdesc n le_rfl x hx) hx
  have hVW : Module.finrank k V = Module.finrank k W := by
    have h := hVWi 0 (Nat.zero_le n)
    rwa [hV0, hW0, finrank_top, finrank_top] at h
  let e : V ≃ₗ[k] W := LinearMap.linearEquivOfInjective T' hinjT hVW
  have he : ∀ x, e x = T' x := fun x => rfl
  refine ⟨e, LinearMap.ext he, ?_⟩
  have heT : ∀ x, e.symm (T' x) = x := fun x => by rw [← he, LinearEquiv.symm_apply_apply]
  have himg : ∀ i ≤ n, ∀ y ∈ Ws i, e.symm y ∈ Vs i := by
    intro i hi y hy
    have hle : (Vs i).map e.toLinearMap ≤ Ws i := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hmaps i hi x hx).2
    have hfr : Module.finrank k ((Vs i).map e.toLinearMap) = Module.finrank k (Ws i) := by
      rw [LinearEquiv.finrank_map_eq, hVWi i hi]
    have heq := Submodule.eq_of_le_of_finrank_eq hle hfr
    rw [← heq] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact hx
  set U : V →ₗ[k] V := e.symm.toLinearMap ∘ₗ T with hU
  have hUi : ∀ i ≤ n, ∀ x ∈ Vs i, U x ∈ Vs i := fun i hi x hx =>
    himg i hi _ (hmaps i hi x hx).1
  have hUs : ∀ i < n, ∀ x ∈ Vs i, U x - c i • x ∈ Vs (i + 1) := by
    intro i hi x hx
    have h : U x - c i • x = e.symm (T x - c i • T' x) := by
      rw [map_sub, map_smul, heT]
      rfl
    rw [h]
    exact himg (i + 1) (by omega) _ (hstep i hi x hx)
  have hUn : ∀ x ∈ Vs n, U x = x := by
    intro x hx
    show e.symm (T x) = x
    rw [hTn x hx, heT]
  have key : ∀ j ≤ n, ∀ i (hi : i + j = n),
      LinearMap.det (U.restrict (hUi i (by omega))) = ∏ m ∈ Finset.Ico i n, c m := by
    intro j hj
    induction j with
    | zero =>
      intro i hi
      obtain rfl : i = n := by omega
      have hid : U.restrict (hUi i (by omega)) = LinearMap.id := by
        ext x
        simp [LinearMap.restrict_apply, hUn x x.2]
      rw [hid, LinearMap.det_id, Finset.Ico_self, Finset.prod_empty]
    | succ j ih =>
      intro i hi
      have hin : i < n := by omega
      set N : Submodule k (Vs i) := (Vs (i + 1)).comap (Vs i).subtype with hN
      have hNi : ∀ x ∈ N, U.restrict (hUi i (by omega)) x ∈ N := by
        intro x hx
        simp only [hN, Submodule.mem_comap, Submodule.subtype_apply, LinearMap.restrict_apply] at hx ⊢
        exact hUi (i + 1) (by omega) _ hx
      have hci : ∀ x, U.restrict (hUi i (by omega)) x - c i • x ∈ N := by
        intro x
        simp only [hN, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
          Submodule.coe_smul, LinearMap.restrict_apply]
        exact hUs i hin x x.2
      have hle : Vs (i + 1) ≤ Vs i := (hmono i hin).1
      have hdN : Module.finrank k N + 1 = Module.finrank k (Vs i) := by
        rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq, (hdim i hin).1]
      rw [det_eq_mul_det_restrict_of_codim_one _ N hNi (c i) hci hdN,
        det_restrict_restrict U (Vs (i + 1)) (Vs i) hle _ (hUi (i + 1) (by omega)) hNi,
        ih (by omega) (i + 1) (by omega), Finset.prod_eq_prod_Ico_succ_bot hin]
  have h0 := key n le_rfl 0 (by omega)
  rw [det_restrict_of_eq_top U (Vs 0) hV0, ← Finset.range_eq_Ico] at h0
  exact h0

end Flag

end K
end PadicSections
