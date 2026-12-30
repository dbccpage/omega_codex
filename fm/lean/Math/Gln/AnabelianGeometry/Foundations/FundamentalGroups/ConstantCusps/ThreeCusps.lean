import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.Hyperbolicity

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace HR

open B Polynomial IsDedekindDomain RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree RatFuncGenusZero RatFuncLinearPrimes

theorem withZero_le_exp_neg_one_of_lt_one {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1) := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_le
  rw [← WithZero.exp_log hx] at h ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  rw [WithZero.exp_le_exp]; omega

theorem valuation_lt_one_iff_of_ringEquiv {L L' : Type} [Field L] [Field L'] (ψ : L ≃+* L') (V : ValuationSubring L)
    (V' : ValuationSubring L') (h : ∀ x, x ∈ V ↔ ψ x ∈ V') (x : L) :
    V.valuation x < 1 ↔ V'.valuation (ψ x) < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : ψ x ≠ 0 := by simpa using hx
  have h1 : V.valuation x < 1 ↔ x⁻¹ ∉ V := by
    rw [← ValuationSubring.valuation_le_one_iff, not_le, map_inv₀,
      one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx))]
  have h2 : V'.valuation (ψ x) < 1 ↔ (ψ x)⁻¹ ∉ V' := by
    rw [← ValuationSubring.valuation_le_one_iff, not_le, map_inv₀,
      one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx'))]
  rw [h1, h2, h, map_inv₀]

variable {k : Type} [Field k]

theorem mem_projLinePlace_iff_valuation_le_one (o : Option (HeightOneSpectrum k[X])) (x : RatFunc k) :
    x ∈ (pl o).1 ↔ wv o x ≤ 1 := by
  rw [← ValuationSubring.valuation_le_one_iff]
  exact (pl_valuation_isEquiv_wv o).le_one_iff_le_one

theorem exists_ringEquiv_map_points_of_places {n : ℕ} (hn : 3 ≤ n) (a a' : Fin n → Option k) (ha : PtNorm a) (ha' : PtNorm a')
    (ψ : RatFunc k ≃+* RatFunc k)
    (hc1 : ∀ c : k, ∃ c' : k, ψ (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) c')
    (hc2 : ∀ c' : k, ∃ c : k, ψ (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) c')
    (hpl : ∀ i x, x ∈ (pl (pointToPlace (a i))).1 ↔ ψ x ∈ (pl (pointToPlace (a' i))).1) :
    ∃ si : k ≃+* k, ∀ i, a' i = Option.map si (a i) := by
  set C := algebraMap k (RatFunc k) with hC
  have hCi : Function.Injective C := C.injective
  choose f hf using hc1
  have add_pow_frobenius : ∀ x y, f (x + y) = f x + f y := fun x y => hCi (by rw [← hf, map_add, map_add, hf, hf, map_add])
  have fmul : ∀ x y, f (x * y) = f x * f y := fun x y => hCi (by rw [← hf, map_mul, map_mul, hf, hf, map_mul])
  have fone : f 1 = 1 := hCi (by rw [← hf]; simp)
  have fzero : f 0 = 0 := hCi (by rw [← hf]; simp)
  let fr : k →+* k := { toFun := f, map_one' := fone, map_mul' := fmul, map_zero' := fzero, map_add' := add_pow_frobenius }
  have fbij : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun c' => ?_⟩
    · apply hCi; apply ψ.injective; rw [hf, hf, hxy]
    · obtain ⟨c, hc⟩ := hc2 c'
      exact ⟨c, hCi (by rw [← hf, hc])⟩
  let si : k ≃+* k := RingEquiv.ofBijective fr fbij
  have hsi : ∀ c, ψ (C c) = C (si c) := fun c => hf c
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have ha0 : a i0 = some 0 := (ha.2 i0).1 rfl
  have ha1 : a i1 = some 1 := (ha.2 i1).2.1 rfl
  have ha2 : a i2 = none := (ha.2 i2).2.2 rfl
  have ha0' : a' i0 = some 0 := (ha'.2 i0).1 rfl
  have ha1' : a' i1 = some 1 := (ha'.2 i1).2.1 rfl
  have ha2' : a' i2 = none := (ha'.2 i2).2.2 rfl
  have hinf : ∀ x, x ∈ (pl none).1 ↔ ψ x ∈ (pl none).1 := by
    intro x; have := hpl i2 x; rwa [ha2, ha2'] at this
  set y := ψ RatFunc.X with hy
  have hfin : ∀ u : HeightOneSpectrum k[X], y ∈ (pl (some u)).1 := by
    intro u
    let W : ValuationSubring (RatFunc k) := (pl (some u)).1.comap ψ.toRingHom
    have hW : ∀ x, x ∈ W ↔ ψ x ∈ (pl (some u)).1 := fun x => Iff.rfl
    have hWc : ∀ c : k, algebraMap k (RatFunc k) c ∈ W := fun c => by
      rw [hW, hsi]; exact (pl (some u)).2.1 _
    have hWt : W ≠ ⊤ := by
      intro htop
      apply (pl (some u)).2.2
      ext z
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have : ψ.symm z ∈ W := by rw [htop]; trivial
      rwa [hW, RingEquiv.apply_symm_apply] at this
    obtain ⟨o, ho⟩ := pl_surjective₃ (⟨W, hWc, hWt⟩ : HPlace k (RatFunc k))
    have hWo : ∀ x, x ∈ W ↔ x ∈ (pl o).1 := fun x => by rw [← ho]
    cases o with
    | none =>
      exfalso
      have heq : (pl (some u)).1 = (pl none).1 := by
        ext z
        have h1 := hW (ψ.symm z)
        rw [RingEquiv.apply_symm_apply] at h1
        rw [← h1, hWo, hinf, RingEquiv.apply_symm_apply]
      have := projectiveLinePlace_inj (Subtype.ext heq)
      exact absurd this (by simp)
    | some u0 =>
      have hX : RatFunc.X ∈ W := by
        rw [hWo, mem_projLinePlace_iff_valuation_le_one, ← RatFunc.algebraMap_X]; exact wv_some_polynomial_le_one u0 _
      exact (hW _).1 hX
  have hfin' : ∀ u, wv (some u) y ≤ 1 := fun u => (mem_projLinePlace_iff_valuation_le_one _ y).1 (hfin u)
  have hXinf : wv none (RatFunc.X : RatFunc k) = WithZero.exp 1 := by
    have := wv_none_X_sub_C (k := k) 0
    simpa using this
  have hX0 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hinfy : wv none y ≤ WithZero.exp 1 := by
    set z := ψ.symm (RatFunc.X : RatFunc k)⁻¹ with hz
    have hz1 : (pl none).1.valuation z < 1 := by
      rw [valuation_lt_one_iff_of_ringEquiv ψ _ _ hinf, hz, RingEquiv.apply_symm_apply, projLinePlace_valuation_lt_one_iff, map_inv₀, hXinf,
        ← WithZero.exp_neg]
      exact e1_lt
    have hz2 : wv none z ≤ WithZero.exp (-1) := withZero_le_exp_neg_one_of_lt_one ((projLinePlace_valuation_lt_one_iff none z).1 hz1)
    have hz3 : z * RatFunc.X ∈ (pl none).1 := by
      rw [mem_projLinePlace_iff_valuation_le_one, map_mul, hXinf]
      calc wv none z * WithZero.exp 1 ≤ WithZero.exp (-1) * WithZero.exp 1 := mul_le_mul' hz2 le_rfl
        _ = 1 := by rw [← WithZero.exp_add]; simp
    have hz4 := (hinf _).1 hz3
    rw [map_mul, hz, RingEquiv.apply_symm_apply, mem_projLinePlace_iff_valuation_le_one, map_mul, map_inv₀, hXinf] at hz4
    calc wv none y = WithZero.exp 1 * ((WithZero.exp 1)⁻¹ * wv none y) := by
          rw [mul_inv_cancel_left₀ (by simp)]
      _ ≤ WithZero.exp 1 * 1 := mul_le_mul' le_rfl hz4
      _ = WithZero.exp 1 := mul_one _
  set D : HDiv k (RatFunc k) := Finsupp.single (pl none) 1 with hD
  have hne : ∀ u : HeightOneSpectrum k[X], pl none ≠ pl (some u) := fun u h => by
    have := projectiveLinePlace_inj h; simp at this
  have hInL : InL D y := (inL_iff D y).2 fun o => by
    cases o with
    | none => rw [hD, Finsupp.single_eq_same]; exact hinfy
    | some u => rw [hD, Finsupp.single_eq_of_ne (hne u).symm, WithZero.exp_zero]; exact hfin' u
  have hym : y ∈ phi D '' (degreeLT k (D.deg + 1).toNat) := by rw [← set_eq]; exact hInL
  have hsymm : plE.symm (pl none) = (none : Option (HeightOneSpectrum k[X])) := by
    rw [← plE_apply, Equiv.symm_apply_apply]
  have hhh : hh D = 1 := by
    simp [hh, hD, Finsupp.support_single, hsymm, gq]
  have hdeg : D.deg = 1 := by
    simp [HDiv.deg, hD, Finsupp.sum_single_index, deg_none]
  obtain ⟨q, hq, hqy⟩ := hym
  rw [hdeg, phi_apply, hhh, inv_one, mul_one] at *
  have hq1 : q.natDegree ≤ 1 := by
    rw [SetLike.mem_coe, mem_degreeLT] at hq
    by_cases hq0 : q = 0
    · rw [hq0]; simp
    · have := (Polynomial.natDegree_lt_iff_degree_lt hq0).2 (by exact_mod_cast hq)
      exact Nat.le_of_lt_succ this
  have hqe := Polynomial.eq_X_add_C_of_natDegree_le_one hq1
  set α := q.coeff 1
  set β := q.coeff 0
  have hyab : y = C α * RatFunc.X + C β := by
    rw [← hqy, hqe, map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      hC, RatFunc.algebraMap_eq_C]
  have hV0 : ∀ x, x ∈ (pl (pointToPlace (some (0 : k)))).1 ↔ ψ x ∈ (pl (pointToPlace (some (0 : k)))).1 := by
    intro x; have := hpl i0 x; rwa [ha0, ha0'] at this
  have hV1 : ∀ x, x ∈ (pl (pointToPlace (some (1 : k)))).1 ↔ ψ x ∈ (pl (pointToPlace (some (1 : k)))).1 := by
    intro x; have := hpl i1 x; rwa [ha1, ha1'] at this
  have hov : ∀ c : k, (pl (pointToPlace (some c))).1.valuation (RatFunc.X - C c) < 1 :=
    fun c => (overPt_iff_eq_pointToPlace (some c) _).2 rfl
  have hcV : ∀ (o : Option (HeightOneSpectrum k[X])) (c : k), (pl o).1.valuation (C c) ≤ 1 :=
    fun o c => (ValuationSubring.valuation_le_one_iff _ _).2 ((pl o).2.1 c)
  have hcne : ∀ (o : Option (HeightOneSpectrum k[X])) (c : k), (pl o).1.valuation (C c) < 1 → c = 0 := by
    intro o c h
    by_contra hc
    rw [projLinePlace_valuation_lt_one_iff, wv_algebraMap_const_eq_one o c hc] at h
    exact lt_irrefl _ h
  have hβ : β = 0 := by
    set V := (pl (pointToPlace (some (0 : k)))).1
    have h1 : V.valuation y < 1 := by
      have := (valuation_lt_one_iff_of_ringEquiv ψ V V hV0 RatFunc.X).1 (by simpa using hov 0)
      exact this
    have h2 : V.valuation (C α * RatFunc.X) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hcV _ α)) (by simpa using hov 0)
    apply hcne (pointToPlace (some (0 : k))) β
    have : C β = y - C α * RatFunc.X := by rw [hyab]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  have hα : α = 1 := by
    set V := (pl (pointToPlace (some (1 : k)))).1
    have h1 : V.valuation (y - C 1) < 1 := by
      have := (valuation_lt_one_iff_of_ringEquiv ψ V V hV1 (RatFunc.X - C 1)).1 (hov 1)
      rwa [map_sub, hsi, map_one] at this
    have h2 : V.valuation (C α * (RatFunc.X - C 1)) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hcV _ α)) (hov 1)
    have h3 := hcne (pointToPlace (some (1 : k))) (α - 1) (by
      have : C (α - 1) = (y - C 1) - C α * (RatFunc.X - C 1) := by
        rw [hyab, hβ, map_sub, map_zero, map_one]; ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2))
    exact sub_eq_zero.1 h3
  have hyX : y = RatFunc.X := by rw [hyab, hα, hβ, map_one, map_zero, one_mul, add_zero]
  refine ⟨si, fun i => ?_⟩
  have hi := hpl i
  cases hai : a i with
  | none =>
    rw [hai] at hi
    have h1 : RatFunc.X ∉ (pl (pointToPlace (none : Option k))).1 := by
      have := (overPt_iff_eq_pointToPlace (none : Option k) (pointToPlace none)).2 rfl
      rw [← ValuationSubring.valuation_le_one_iff, not_le]; exact this
    have h2 : RatFunc.X ∉ (pl (pointToPlace (a' i))).1 := by rw [← hyX, ← hi]; exact h1
    have h3 : OverPt (none : Option k) (pl (pointToPlace (a' i))) := by
      show 1 < (pl (pointToPlace (a' i))).1.valuation RatFunc.X
      rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact h2
    exact pointToPlace_inj ((overPt_iff_eq_pointToPlace none _).1 h3)
  | some b =>
    rw [hai] at hi
    have h1 := (valuation_lt_one_iff_of_ringEquiv ψ _ _ hi (RatFunc.X - C b)).1 (hov b)
    rw [map_sub, hsi, ← hy, hyX] at h1
    have h3 : OverPt (some (si b)) (pl (pointToPlace (a' i))) := h1
    exact pointToPlace_inj ((overPt_iff_eq_pointToPlace (some (si b)) _).1 h3)

end HR
end G
end PadicSections
