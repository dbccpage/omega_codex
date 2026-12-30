import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.LinesInfinite

namespace PadicSections
namespace G

theorem eq_projectivization_mk_of_rep_eq_smul {k : Type} [Field k] (s : NetPlanePoint k) (w : Fin 3 → k) (hw : w ≠ 0) (c : k)
    (hc : c ≠ 0) (h : s.rep = c • w) : s = Projectivization.mk k w hw :=
  calc s = Projectivization.mk k s.rep s.rep_nonzero := (Projectivization.mk_rep s).symm
    _ = _ := (Projectivization.mk_eq_mk_iff k _ _ _ _).2
        ⟨Units.mk0 c hc, by rw [Units.smul_def, Units.val_mk0, h]⟩

noncomputable def linearFormOfDual {k : Type} [Field k] (l : Module.Dual k (Fin 3 → k)) :
    MvPolynomial (Fin 3) k :=
  ∑ i, MvPolynomial.C (l (fun j => if i = j then 1 else 0)) * MvPolynomial.X i

theorem linearFormOfDual_eval {k : Type} [Field k] (l : Module.Dual k (Fin 3 → k)) (w : Fin 3 → k) :
    MvPolynomial.eval w (linearFormOfDual l) = l w := by
  rw [LinearMap.pi_apply_eq_sum_univ l w, linearFormOfDual, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem linearFormOfDual_irr {k : Type} [Field k] (l : Module.Dual k (Fin 3 → k)) (hl : l ≠ 0) :
    Irreducible (linearFormOfDual l) := by
  have hL0 : linearFormOfDual l ≠ 0 := by
    intro h0
    apply hl
    refine LinearMap.ext fun w => ?_
    rw [← linearFormOfDual_eval, h0, map_zero]
    rfl
  have hhom : (linearFormOfDual l).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
      (MvPolynomial.isHomogeneous_X k i).C_mul _
  apply MvPolynomial.irreducible_of_totalDegree_eq_one (hhom.totalDegree hL0)
  intro x hx
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hL0
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hm (zero_dvd_iff.1 (hx m))
  exact hx0.isUnit

theorem not_linear_dvd_irreducible_homogeneous {k : Type} [Field k] (L D : MvPolynomial (Fin 3) k) (hL : Irreducible L)
    (hD : Irreducible D) (d : ℕ) (hd2 : 2 ≤ d) (hdh : D.IsHomogeneous d) (h1 : L.totalDegree = 1)
    (hdvd : L ∣ D) : False := by
  obtain ⟨Q, hQ⟩ := hdvd
  rcases hD.isUnit_or_isUnit hQ with hu | hu
  · exact hL.not_isUnit hu
  · obtain ⟨Q', hQ'⟩ := hu.exists_right_inv
    have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ'
    have hQ'0 : Q' ≠ 0 := by rintro rfl; simp at hQ'
    have h0 := MvPolynomial.totalDegree_mul_of_isDomain hQ0 hQ'0
    rw [hQ', MvPolynomial.totalDegree_one] at h0
    have h2 := MvPolynomial.totalDegree_mul_of_isDomain hL.ne_zero hQ0
    rw [← hQ, hdh.totalDegree hD.ne_zero, h1] at h2
    omega

theorem not_irreducible_form_vanish_on_ker {k : Type} [Field k] [IsAlgClosed k] (l : Module.Dual k (Fin 3 → k))
    (hl : l ≠ 0) (D : MvPolynomial (Fin 3) k) (hD : Irreducible D) (d : ℕ) (hd2 : 2 ≤ d)
    (hdh : D.IsHomogeneous d) (hz : ∀ w, l w = 0 → MvPolynomial.eval w D = 0) : False := by
  have hLirr := linearFormOfDual_irr l hl
  have hmem : D ∈ MvPolynomial.vanishingIdeal k
      (MvPolynomial.zeroLocus k (Ideal.span {linearFormOfDual l})) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    have hLx := hx (linearFormOfDual l) (Ideal.subset_span rfl)
    change MvPolynomial.eval x _ = 0 at hLx
    show MvPolynomial.eval x D = 0
    rw [linearFormOfDual_eval] at hLx
    exact hz x hLx
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨n, hn⟩ := hmem
  rw [Ideal.mem_span_singleton] at hn
  have hdvd := hLirr.prime.dvd_of_dvd_pow hn
  have hhom : (linearFormOfDual l).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
      (MvPolynomial.isHomogeneous_X k i).C_mul _
  exact not_linear_dvd_irreducible_homogeneous _ D hLirr hD d hd2 hdh (hhom.totalDegree hLirr.ne_zero) hdvd

theorem finite_zeros_irreducible_form_on_line {k : Type} [Field k] [IsAlgClosed k] (l : Module.Dual k (Fin 3 → k))
    (hl : l ≠ 0) (D : MvPolynomial (Fin 3) k) (hD : Irreducible D) (d : ℕ) (hd2 : 2 ≤ d)
    (hdh : D.IsHomogeneous d) (u v : Fin 3 → k)
    (hspan : ∀ w, l w = 0 → ∃ s t : k, w = s • u + t • v) :
    {t : k | MvPolynomial.eval (u + t • v) D = 0}.Finite := by
  by_contra hR
  have hall := eval_line_eq_zero_of_infinite_zeros D u v (Set.not_finite.1 hR)
  have hS := homogeneousEvalSmul_holds k
  apply not_irreducible_form_vanish_on_ker l hl D hD d hd2 hdh
  have hvz : MvPolynomial.eval v D = 0 := by
    have hinf : {s : k | MvPolynomial.eval (v + s • u) D = 0}.Infinite := by
      refine (Set.finite_singleton (0 : k)).infinite_compl.mono ?_
      intro s hs
      have hs0 : s ≠ 0 := hs
      have e : v + s • u = s • (u + s⁻¹ • v) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hs0, one_smul, add_comm]
      show MvPolynomial.eval _ D = 0
      rw [e, hS D d hdh, hall, mul_zero]
    simpa using eval_line_eq_zero_of_infinite_zeros D v u hinf 0
  intro w hw
  obtain ⟨a, b, hab⟩ := hspan w hw
  by_cases ha : a = 0
  · rw [hab, ha, zero_smul, zero_add, hS D d hdh, hvz, mul_zero]
  · have e : w = a • (u + (b / a) • v) := by
      rw [hab, smul_add, smul_smul, mul_div_cancel₀ _ ha]
    rw [e, hS D d hdh, hall, mul_zero]

theorem primeFormLineFinite_holds (k : Type) [Field k] [IsAlgClosed k] : PrimeFormLineFinite k := by
  rintro l D hl hD ⟨d, hd2, hdh⟩
  obtain ⟨u, v, hu, hv, hind, hspan⟩ := exists_basis_pair_ker_linearForm l hl
  have hS := homogeneousEvalSmul_holds k
  have hR := finite_zeros_irreducible_form_on_line l hl D hD d hd2 hdh u v hspan
  have hv0 : v ≠ 0 := by
    intro h
    exact one_ne_zero (hind 0 1 (by simp [h])).2
  refine ((hR.image fun t => Projectivization.mk k (u + t • v) (add_smul_ne_zero_of_independent u v hind t)).insert
    (Projectivization.mk k v hv0)).subset ?_
  rintro s ⟨hsl, hsz⟩
  rw [Set.mem_insert_iff]
  obtain ⟨a, b, hab⟩ := hspan s.rep hsl
  by_cases ha : a = 0
  · refine Or.inl ?_
    have hb : b ≠ 0 := by
      rintro rfl
      apply s.rep_nonzero
      rw [hab, ha]
      simp
    exact eq_projectivization_mk_of_rep_eq_smul s v hv0 b hb (by rw [hab, ha, zero_smul, zero_add])
  · refine Or.inr ?_
    have e : s.rep = a • (u + (b / a) • v) := by
      rw [hab, smul_add, smul_smul, mul_div_cancel₀ _ ha]
    refine ⟨b / a, ?_, (eq_projectivization_mk_of_rep_eq_smul s _ _ a ha e).symm⟩
    have hz : MvPolynomial.eval s.rep D = 0 := hsz
    rw [e, hS D d hdh, mul_eq_zero] at hz
    exact hz.resolve_left (pow_ne_zero _ ha)

end G
end PadicSections
