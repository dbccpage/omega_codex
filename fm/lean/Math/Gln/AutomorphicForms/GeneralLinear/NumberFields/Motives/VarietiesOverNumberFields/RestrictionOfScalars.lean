import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverNumberFields.RestrictionSmoothness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverNumberFields.Steps

open NumberField Filter MvPolynomial

namespace GeneralLinearForms.Link.W
open Res

theorem Res.exists_gen (K : Type) [Field K] [NumberField K] : ∃ (θ : 𝓞 K) (N : ℤ) (f : Polynomial ℤ), N ≠ 0 ∧ Gen θ N f ∧
    Gen (θ : K) (1 : ℚ) (f.map (Int.castRingHom ℚ)) ∧ (f.map (Int.castRingHom ℚ)).Separable := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨⟨n, n0⟩, hn⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) α (Algebra.IsIntegral.isIntegral (R := ℚ) α)
  let θ : 𝓞 K := ⟨_, hn⟩
  have n1 : (n : ℚ) ≠ 0 := by simpa using nonZeroDivisors.ne_zero n0
  have t : Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
    rw [eq_top_iff, ← IntermediateField.adjoin_eq_top_iff.1 hα, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact ((eq_inv_smul_iff₀ n1).2 (Int.cast_smul_eq_zsmul ℚ n α) : α = _ • (θ : K)) ▸ Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℚ (θ : K)) (n : ℚ)⁻¹
  let B := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (θ : K)) t
  have hB : B.gen = θ := PowerBasis.ofAdjoinEqTop_gen ..
  have i : IsIntegral ℤ B.gen := hB ▸ θ.isIntegral_coe
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.discr_isIntegral (R := ℤ) ℚ fun j => show IsIntegral ℤ (B.basis j) by simpa using i.pow j)
  have g {R A : Type} [CommRing R] [Nontrivial R] [CommRing A] [Algebra R A] {θ a : A} (i : IsIntegral R θ) (h : a ∈ Algebra.adjoin R {θ}) :
      ∃ q : Polynomial R, q.natDegree ≤ (minpoly R θ).natDegree ∧ Polynomial.aeval θ q = a := by
    obtain ⟨q, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval R θ ▸ h
    exact ⟨_, Polynomial.natDegree_modByMonic_le q (minpoly.monic i), minpoly.aeval_modByMonic_minpoly ..⟩
  have m : (minpoly ℤ θ).map (Int.castRingHom ℚ) = minpoly ℚ (θ : K) := (minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral).symm
  refine ⟨θ, N, minpoly ℤ θ, ?_, ⟨minpoly.monic θ.isIntegral, minpoly.isIntegrallyClosed_dvd_iff θ.isIntegral, fun a => ?_⟩,
    m ▸ ⟨minpoly.monic (Algebra.IsIntegral.isIntegral _), fun q => minpoly.dvd_iff.symm, fun a => g (Algebra.IsIntegral.isIntegral _) (by simp [t])⟩,
    m ▸ Algebra.IsSeparable.isSeparable ℚ _⟩
  · rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ B.basis (by simpa using hN.symm)
  · obtain ⟨q, d, hq⟩ := g i (Algebra.discr_mul_isIntegral_mem_adjoin ℚ i a.isIntegral_coe)
    rw [hB] at d hq
    refine ⟨q, RingOfIntegers.minpoly_coe θ ▸ d, RingOfIntegers.coe_injective ?_⟩
    rw [← Polynomial.aeval_algebraMap_apply, hq, ← hN]
    simp [Algebra.smul_def]

variable {ι σ K : Type} [DecidableEq ι] [Field K] [NumberField K] {e : ι ⊕ ι ≃ σ} {θ : 𝓞 K} {N : ℤ} {f : Polynomial ℤ}
  {S : Set (MvPolynomial ι (𝓞 K))} {S' : Set (MvPolynomial σ ℤ)}

theorem Res.Cut.rat (c : Cut e θ N f S S') :
    Cut e (θ : K) (N : ℚ) (f.map (Int.castRingHom ℚ)) (map (algebraMap (𝓞 K) K) '' S) (map (Int.castRingHom ℚ) '' S') := by
  have d : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree := Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) f
  have k (g) : sub e ℚ (θ : K) (map (Int.castRingHom ℚ) g) = map (algebraMap (𝓞 K) K) (sub e ℤ θ g) :=
    RingHom.congr_fun (f := (sub e ℚ (θ : K)).toRingHom.comp (map (Int.castRingHom ℚ))) (g := (MvPolynomial.map (algebraMap (𝓞 K) K)).comp (sub e ℤ θ).toRingHom)
      (ringHom_ext' (RingHom.ext_int ..) (Res.all e (by simp) (by simp))) g
  refine ⟨?_, ?_, fun i j => ⟨_, c.plane i j, by by_cases h : j = i <;> simp [Res.plane, hom, d, h]⟩, ?_⟩
  · rintro _ ⟨g, h, rfl⟩
    exact (c.homogeneous g h).imp fun _ h => h.map _
  · rintro _ ⟨g, h, rfl⟩
    rw [k, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ (c.mem g h)
  · rintro i _ ⟨a, h, rfl⟩
    obtain ⟨g, m, hg⟩ := c.lift i a h
    exact ⟨_, ⟨g, m, rfl⟩, by simp [k, hg, d]⟩

theorem Res.Cut.count (c : Cut e θ N f S S') (G : Gen θ N f) (hS : ∀ a ∈ S, ∃ n, a.IsHomogeneous n) (E : Type) [Field E] (u : algebraMap ℤ E N ≠ 0) :
    (pointsOver K S E).ncard = {x : Projectivization E (σ → E) | ∀ g ∈ S', aeval x.rep g = 0}.ncard := by
  have n {x : ι → E} (t) (h : x ≠ 0) : pt e x t ≠ 0 := fun c => h (funext fun i => by simpa using congrFun c (e (.inl i)))
  have v {τ A : Type} [CommRing A] {a : MvPolynomial τ A} (h : ∃ n, a.IsHomogeneous n) (φ : A →+* E) {x : τ → E} (x0) (z : eval₂ φ x a = 0) :
      eval₂ φ (Projectivization.mk E x x0).rep a = 0 := by
    obtain ⟨w, hw⟩ := Projectivization.exists_smul_eq_mk_rep E x x0
    rw [← hw, Units.smul_def, eval_smul h.choose_spec, z, mul_zero]
  refine Set.ncard_congr (fun y _ => .mk E (pt e y.2.rep (y.1 θ)) (n _ y.2.rep_nonzero)) (fun y h g hg => ?_) ?_ fun z h => ?_
  · exact v (c.homogeneous g hg) _ _ ((c.iff u y.1.toIntAlgHom y.2.rep_nonzero).2 h g hg)
  · rintro ⟨φ, x⟩ ⟨χ, y⟩ - - h
    obtain ⟨w, hw⟩ := (Projectivization.mk_eq_mk_iff' ..).1 h
    have l (i) : w * y.rep i = x.rep i := by simpa using congrFun hw (e (.inl i))
    obtain ⟨i, hi : x.rep i ≠ 0⟩ := Function.ne_iff.1 x.rep_nonzero
    have r : φ θ = χ θ := by simpa [mul_left_comm w, l, hi, eq_comm] using congrFun hw (e (.inr i))
    refine Prod.ext (RingHom.toIntAlgHom_injective (G.ext u.isUnit r)) ?_
    rw [← x.mk_rep, ← y.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' ..).2 ⟨w, funext l⟩
  · obtain ⟨φ, x, x0, hx⟩ := c.point G u z.rep_nonzero h
    refine ⟨(φ, .mk E x x0), fun a ha => v (hS a ha) _ _ ((c.iff u φ x0).1 (hx ▸ h) a ha), ?_⟩
    obtain ⟨w, hw⟩ := Projectivization.exists_smul_eq_mk_rep E x x0
    rw [← z.mk_rep]
    exact (Projectivization.mk_eq_mk_iff ..).2 ⟨w, funext <| Res.all e (by simp [hx, ← hw]) (by simp [hx, ← hw, Units.smul_def, mul_left_comm])⟩

theorem s_res : St_res := by
  intro K _ _ d c S s
  obtain ⟨θ, N, f, N0, G, G', sep⟩ := exists_gen K
  have hS (a) (h : a ∈ S) := (s.homogeneous _ ⟨a, h, rfl⟩).imp fun _ h => h.of_map RingOfIntegers.coe_injective
  obtain ⟨S', cut⟩ := G.cut (finSumFinEquiv.trans (finCongr (show _ = d + (d + c + 1 + c) + 1 by ring))) hS
  refine ⟨_, S', cut.rat.smooth G' (by simpa) sep finSumFinEquiv s, (eventually_gt_atTop N.natAbs).mono fun p l _ E _ _ => (cut.count G hS E fun h => ?_).symm⟩
  exact N0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((CharP.intCast_eq_zero_iff E p N).1 h) l)

end GeneralLinearForms.Link.W
