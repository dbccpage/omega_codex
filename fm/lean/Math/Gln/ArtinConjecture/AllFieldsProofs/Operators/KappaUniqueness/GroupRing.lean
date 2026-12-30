import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.PowerSeriesUnits
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Function
namespace KappaUniqueness
open ArtinAllFields.EF.Op ArtinSoluble.L.Loc

variable {p : ℕ} [hp : Fact p.Prime] {Z : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [CompactSpace Z]
  [T2Space Z] [IsCentre p Z] {R : Type} [CommRing R]

theorem conv_eq_zero {H : Type} [CommGroup H] [Fintype H] (X g : H → R) (h : ∀ w, ∑ q, X q * g (q * w) = 0) :
    (∑ q, MonoidAlgebra.single q (X q)) * (∑ q, MonoidAlgebra.single q⁻¹ (g q)) = 0 := by
  rw [Finset.sum_mul_sum]
  simp only [MonoidAlgebra.single_mul_single]
  have e (q : H) : ∑ q' : H, MonoidAlgebra.single (q * q'⁻¹) (X q * g q') = ∑ u : H, MonoidAlgebra.single u (X q * g (q * u⁻¹)) :=
    Fintype.sum_equiv (Equiv.divLeft q) _ _ fun q' => by simp [div_eq_mul_inv]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  calc _ = MonoidAlgebra.lsingle (R := R) (S := R) u (∑ x, X x * g (x * u⁻¹)) :=
        (map_sum (MonoidAlgebra.lsingle (R := R) (S := R) u) (fun x => X x * g (x * u⁻¹)) Finset.univ).symm
    _ = 0 := by rw [h u⁻¹, map_zero]

theorem eq_zero_of_tame (hpn : IsNilpotent (p : R)) (j : Z2 p →+* R) (U : OpenSubgroup Z) [Finite (Z ⧸ U.toSubgroup)]
    (X : Z ⧸ U.toSubgroup → R)
    (h : ∀ θ : Z →* (Z2 p)ˣ, IsLocallyConstant θ → θ ^ (p ^ 2 - 1) = 1 → (∀ u ∈ U, θ u = 1) → ∃ g : Z ⧸ U.toSubgroup → R,
      (∀ w, ∑ᶠ q, X q * g (q * w) = 0) ∧ IsUnit (∑ᶠ q, g q * j ((θ q.out)⁻¹ : (Z2 p)ˣ))) : X = 0 := by
  let _ : Fintype (Z ⧸ U.toSubgroup) := Fintype.ofFinite _
  let x : MonoidAlgebra R (Z ⧸ U.toSubgroup) := ∑ q, MonoidAlgebra.single q (X q)
  let J : Ideal (MonoidAlgebra R (Z ⧸ U.toSubgroup)) := (Submodule.span (MonoidAlgebra R (Z ⧸ U.toSubgroup)) {x}).annihilator
  have mem (y : MonoidAlgebra R (Z ⧸ U.toSubgroup)) : y ∈ J ↔ x * y = 0 := by
    rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm]
  by_cases top : J = ⊤
  · have : x * 1 = 0 := (mem 1).1 (top ▸ Submodule.mem_top)
    rw [mul_one] at this
    funext q
    have := congrArg (fun y : MonoidAlgebra R (Z ⧸ U.toSubgroup) => y.coeff q) this
    simpa [x, Finsupp.single_apply] using this
  exfalso
  obtain ⟨M, hM, hJ⟩ := Ideal.exists_le_maximal J top
  let _ := Ideal.Quotient.field M
  have pM : (p : MonoidAlgebra R (Z ⧸ U.toSubgroup)) ∈ M := by
    obtain ⟨n, hn⟩ := hpn
    refine hM.isPrime.mem_of_pow_mem n ?_
    have : ((p : MonoidAlgebra R (Z ⧸ U.toSubgroup))) = algebraMap R _ (p : R) := by simp
    rw [this, ← map_pow, hn, map_zero]; exact M.zero_mem
  have : CharP (MonoidAlgebra R (Z ⧸ U.toSubgroup) ⧸ M) p := (CharP.charP_iff_prime_eq_zero hp.1).2 (by
    rw [show ((p : ℕ) : MonoidAlgebra R (Z ⧸ U.toSubgroup) ⧸ M) = Ideal.Quotient.mk M (p : MonoidAlgebra R (Z ⧸ U.toSubgroup)) by simp]
    exact Ideal.Quotient.eq_zero_iff_mem.2 pM)
  let χ : Z →* MonoidAlgebra R (Z ⧸ U.toSubgroup) ⧸ M :=
    ((Ideal.Quotient.mk M).toMonoidHom.comp (MonoidAlgebra.of R (Z ⧸ U.toSubgroup))).comp (QuotientGroup.mk' U.toSubgroup)
  have s : IsLocallyConstant χ :=
    (LocalMeasure.smooth_mk U).comp fun q : Z ⧸ U.toSubgroup => Ideal.Quotient.mk M (MonoidAlgebra.of R (Z ⧸ U.toSubgroup) q)
  let ψ : Z2 p →+* MonoidAlgebra R (Z ⧸ U.toSubgroup) ⧸ M := (Ideal.Quotient.mk M).comp ((algebraMap R _).comp j)
  obtain ⟨θ, a, b, e⟩ := LocalMeasure.exists_tame ψ s
  have triv : ∀ u ∈ U, θ u = 1 := by
    intro u hu
    have hχ : χ u = 1 := by
      simp only [χ, MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff u).2 hu, map_one]
    have hψ : ψ (θ u : Z2 p) = 1 := (e u).trans hχ
    have hpow : ((θ u : (Z2 p)ˣ) : Z2 p) ^ (p ^ 2 - 1) = 1 := by
      have := congrArg (fun f : Z →* (Z2 p)ˣ => ((f u : (Z2 p)ˣ) : Z2 p)) b
      simpa using this
    refine Units.ext ?_
    by_contra hx1
    have g := geom_sum_mul ((θ u : (Z2 p)ˣ) : Z2 p) (p ^ 2 - 1)
    rw [hpow, sub_self] at g
    have s0 := (mul_eq_zero.1 g).resolve_right (sub_ne_zero.2 hx1)
    have := congrArg ψ s0
    simp only [map_sum, map_pow, hψ, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, map_zero] at this
    have hc : ((p ^ 2 - 1 : ℕ) : MonoidAlgebra R (Z ⧸ U.toSubgroup) ⧸ M) = -1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.1.pos), Nat.cast_pow, CharP.cast_eq_zero, Nat.cast_one]; ring
    rw [hc] at this
    exact one_ne_zero (neg_eq_zero.1 this)
  obtain ⟨g, hg, u⟩ := h θ a b triv
  rw [finsum_eq_sum_of_fintype] at u
  have hg' (w : Z ⧸ U.toSubgroup) : ∑ q, X q * g (q * w) = 0 := by rw [← finsum_eq_sum_of_fintype]; exact hg w
  have z : Ideal.Quotient.mk M (∑ q, MonoidAlgebra.single q⁻¹ (g q)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (hJ ((mem _).2 (conv_eq_zero X g hg')))
  have : Ideal.Quotient.mk M (∑ q, MonoidAlgebra.single q⁻¹ (g q)) =
      Ideal.Quotient.mk M (algebraMap R _ (∑ q, g q * j ((θ q.out)⁻¹ : (Z2 p)ˣ))) := by
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have eq1 : (MonoidAlgebra.single q⁻¹ (g q) : MonoidAlgebra R (Z ⧸ U.toSubgroup)) =
        algebraMap R _ (g q) * MonoidAlgebra.single q⁻¹ 1 := by
      rw [← Algebra.smul_def, MonoidAlgebra.smul_single', mul_one]
    rw [eq1, map_mul]
    congr 1
    have eq2 : ψ ((θ q.out)⁻¹ : (Z2 p)ˣ) = (χ q.out)⁻¹ := by
      rw [← e]; exact map_units_inv ψ (θ q.out)
    have eq3 : χ q.out = Ideal.Quotient.mk M (MonoidAlgebra.single q 1) := by
      simp only [χ, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.out_eq', MonoidAlgebra.of_apply]; rfl
    change _ = ψ _
    rw [eq2, eq3]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, ← MonoidAlgebra.one_def, map_one]
  rw [z] at this
  exact ((u.map (algebraMap R _)).map (Ideal.Quotient.mk M)).ne_zero this.symm

end KappaUniqueness
