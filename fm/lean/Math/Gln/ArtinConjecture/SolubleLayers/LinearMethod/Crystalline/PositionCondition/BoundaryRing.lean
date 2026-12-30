import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.GlobalDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Weierstrass

noncomputable section
open Function

namespace ArtinSoluble.L.Crys.PositionCondition

theorem JetBoundaryRing.regular {R B : Type} [CommRing R] [IsNoetherianRing R] [CommRing B] [Algebra R B] [Module.Flat R B] (N : Ideal R) [hN : N.IsPrime]
    (nil : ∀ a ∈ N, IsNilpotent a) (pr : (N.map (algebraMap R B)).IsPrime) {x y : B} (hx : x ∉ N.map (algebraMap R B)) (e : y * x = 0) (J : Ideal R) :
    ∃ s ∉ N, s • y ∈ J.map (algebraMap R B) := by
  induction J using IsNoetherian.induction with | _ J ih => ?_
  obtain rfl | ne := eq_or_ne J ⊤
  · exact ⟨1, hN.one_notMem, by simp [Ideal.map_top]⟩
  have := Ideal.Quotient.nontrivial_iff.2 ne
  obtain ⟨P, h⟩ := associatedPrimes.nonempty R (R ⧸ J)
  obtain ⟨hP, f, inj⟩ := (isAssociatedPrime_iff_exists_injective_linearMap ..).1 h
  have mk (J : Ideal R) (a : R) : a • (1 : R ⧸ J) = Ideal.Quotient.mk J a := (Algebra.algebraMap_eq_smul_one a).symm
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f 1)
  have mem (J : Ideal R) (z : B) : z ∈ J.map (algebraMap R B) ↔ z ⊗ₜ[R] (1 : R ⧸ J) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.symm.trans (map_eq_zero_iff _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B J).injective).symm
  have col (z : B) : z * algebraMap R B a ∈ Ideal.map (algebraMap R B) J ↔ z ∈ P.map (algebraMap R B) := by
    rw [mem, mem, ← map_eq_zero_iff _ (Module.Flat.lTensor_preserves_injective_linearMap (M := B) f inj), mul_comm, ← Algebra.smul_def,
      TensorProduct.smul_tmul, mk, ha, LinearMap.lTensor_tmul]
  obtain ⟨s, hs, m⟩ := ih (Ideal.span {a} ⊔ J) (right_lt_sup.2 (by
    rw [Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, ha, map_eq_zero_iff f inj]; exact one_ne_zero))
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton_sup] at m
  obtain ⟨z, j, hj, m⟩ := m
  obtain ⟨t, ht, h⟩ : ∃ t ∉ N, t • z ∈ P.map (algebraMap R B) := by
    by_cases le : P ≤ N
    · obtain rfl := le.antisymm fun a h => nilradical_le_prime P (nil a h)
      refine ⟨1, hP.one_notMem, (one_smul R z).symm ▸ (pr.mem_or_mem ((col (z * x)).1 ?_)).resolve_right hx⟩
      rw [mul_right_comm, eq_sub_of_add_eq m, sub_mul, smul_mul_assoc, e]
      simpa using Ideal.mul_mem_right x _ hj
    obtain ⟨t, a, b⟩ := Set.not_subset.1 le
    exact ⟨t, b, Algebra.smul_def t z ▸ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ a)⟩
  refine ⟨t * s, hN.mul_notMem ht hs, ?_⟩
  rw [mul_smul, ← m, smul_add, ← smul_mul_assoc]
  exact add_mem ((col _).2 h) (Submodule.smul_of_tower_mem _ t hj)

theorem JetBoundaryRing.nil_map {R B : Type} [CommRing R] [CommRing B] {f : R →+* B} {N : Ideal R} (h : ∀ a ∈ N, IsNilpotent a) {x} (m : x ∈ N.map f) : IsNilpotent x :=
  (Ideal.map_le_iff_le_comap (K := nilradical B)).2 (fun a k => (h a k).map f) m

open Iwasawa in
theorem JetBoundaryRing.coords {p d : ℕ} [Fact p.Prime] {G W Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing W] [IsLocalRing W] [CommRing Λ]
    [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [Algebra W Λ] (e : Module.Basis (Fin d) W Λ) (E : Edge p G) :
    ∃ n, ∀ q, ∀ b ∈ E.I Λ ^ (q * (n + 1)), ∃ u : Fin d → _, (∀ i, u i ∈ E.I W ^ q) ∧ b = ∑ i, e i • mapCoeff G (algebraMap W Λ) (u i) := by
  have := Module.Finite.of_basis e
  obtain ⟨n, h⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := E.I Λ) (J := (E.I W).map (mapCoeff G (algebraMap W Λ))) (by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨h, _⟩ => ?_
    simp only [Edge.I, Ideal.map_le_iff_le_comap, sup_le_iff] at h ⊢
    refine ⟨(IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := W) _ ((IsLocalRing.isMaximal_iff W).2
      ((IsLocalRing.le_maximalIdeal Ideal.IsPrime.ne_top').antisymm fun a m => by simpa [← IsScalarTower.algebraMap_apply] using h.1 m)))).ge, Ideal.span_le.2 ?_⟩
    rintro _ ⟨g, m, rfl⟩
    simpa using h.2 (Ideal.subset_span ⟨g, m, rfl⟩)) (IsNoetherian.noetherian _)
  refine ⟨n, fun q b m => ?_⟩
  rw [pow_mul'] at m
  replace m := Ideal.pow_right_mono ((Ideal.pow_le_pow_right n.le_succ).trans h) q m
  rw [← Ideal.map_pow] at m
  induction m using Submodule.closure_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨u, a, rfl⟩ := a; obtain ⟨v, b, rfl⟩ := b
    exact ⟨u + v, fun i => add_mem (a i) (b i), by simp [Finset.sum_add_distrib]⟩
  | smul_mem b _ m =>
    obtain ⟨a, m, rfl⟩ := m
    obtain ⟨u, rfl⟩ : ∃ u : Fin d → _, ∑ i, e i • mapCoeff G (algebraMap W Λ) (u i) = b :=
      ⟨fun i => (ArtinSoluble.Iwasawa.Kernel.piEquiv W G).symm fun t => e.repr (ArtinSoluble.Iwasawa.Kernel.piEquiv Λ G b t) i, (ArtinSoluble.Iwasawa.Kernel.piEquiv Λ G).injective (funext fun t =>
        .trans (by simp [ArtinSoluble.Iwasawa.Kernel.piEquiv_mapCoeff, Algebra.smul_def (R := W), mul_comm, -Module.Basis.sum_repr]) (e.sum_repr _))⟩
    exact ⟨(u · * a), fun _ => Ideal.mul_mem_left _ _ m, by simp [Finset.sum_mul]⟩

variable {p : ℕ} [Fact p.Prime] {C A ν n : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] [Fintype n] [DecidableEq n] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  (X : Geo S)

theorem JetBoundaryRing.inj : Injective X.ι := by
  have i : Injective X.W.ι := (RingHom.injective_iff_ker_eq_bot _).2 <| by_contra fun h => by
    have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
    simpa [(Fact.out : p.Prime).ne_zero] using (IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime _).isMaximal h)).ge (PComplete.mem_maximalIdeal p _)
  obtain ⟨d, e, f, h⟩ := X.basis
  refine (injective_iff_map_eq_zero _).2 fun a z => e.ext_elem fun k => i ?_
  rw [← e.sum_repr a] at z
  simpa using Fintype.linearIndependent_iff.1 f.linearIndependent (fun k => X.W.ι (e.repr a k))
    (by simpa only [map_sum, Algebra.smul_def, map_mul, X.ι_eq, h] using z) k

theorem JetBoundaryRing.nil (a) (h : a ∈ RingHom.ker X.ι₀) : IsNilpotent a := (IsNilpotent.map_iff (inj X)).1 (IsJet.nil (C := C) _ h)

theorem nilpotent_or (θ : S.E.𝔸 X.Λ) : IsNilpotent θ ∨ θ ∈ nonZeroDivisors _ := by
  obtain ⟨R, _, _, _, _, _, π, _, g, -, i, e⟩ := Edge.exists_image p X.ι₀
  have := i.isDomain
  have pr := RingHom.ker_isPrime (S.E.spec π)
  rw [S.E.ker_spec, ← π.ker_comp_of_injective i, ← e] at pr
  have := RingHom.ker_isPrime X.ι₀
  refine or_iff_not_imp_left.2 fun h => mem_nonZeroDivisors_iff_right.2 fun y z => ?_
  obtain ⟨s, hs, m⟩ := JetBoundaryRing.regular _ (JetBoundaryRing.nil X) pr (mt (JetBoundaryRing.nil_map (JetBoundaryRing.nil X)) h) z ⊥
  have u : IsUnit (X.ι s) := by
    simpa using (IsJet.nil (C := C) (X.ι s - algebraMap C A (X.ι₀ s)) (by simp [Geo.ι₀])).isUnit_add_left_of_commute
      ((Ne.isUnit (a := X.ι₀ s) hs).map (algebraMap C A)) (.all _ _)
  exact Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_injective (JetBoundaryRing.inj X) u.mem_nonZeroDivisors) (by simpa using m)

theorem exists_ev_ne {e : Iwasawa X.Λ S.G} (h : ¬ IsNilpotent e) : ∃ χ : S.X, IsJet.r (C := C) (ev X.ι e χ) ≠ 0 := by
  obtain ⟨R, _, _, _, _, _, π, _, g, s, i, eq⟩ := Edge.exists_image p X.ι₀
  let _ := Laurent.nontrivial ℚ_[p] C
  let r := (IsJet.r (C := C) (A := A)).toLinearMap.toContinuousLinearMap
  have pt : IsPoint g := by
    obtain ⟨M, ρ, a, b, h⟩ := X.point
    refine ⟨‖r‖ * M, ρ, a, b, fun k a m => ?_⟩
    rw [← IsLocalRing.map_maximalIdeal_of_surjective π s, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective π s] at m
    obtain ⟨a, m, rfl⟩ := m
    rw [← g.comp_apply, ← eq, mul_assoc]
    exact r.le_opNorm_of_le (h k a m)
  contrapose! h
  have := pt.eq_zero i (x := Iwasawa.mapCoeff _ π e) (1 : Chars S.G C) fun ξ _ => by
    rw [ev_mapCoeff, ← eq]; exact (X.point.map_ev (IsJet.r (C := C)) r.continuous e _).symm.trans (h _)
  rw [← RingHom.mem_ker, Iwasawa.ker_mapCoeff _ (IsNoetherian.noetherian _), ← π.ker_comp_of_injective i, ← eq] at this
  exact JetBoundaryRing.nil_map (JetBoundaryRing.nil X) this

theorem over_val {θ : S.E.𝔸 X.Λ} (h : θ.IsOver) : S.Over X.W.ι (S.E.val X.ι θ) := by
  obtain ⟨d, e, -⟩ := X.basis
  obtain ⟨c, m, b, hb⟩ := h
  obtain ⟨n, H⟩ := JetBoundaryRing.coords e S.E
  choose u mem eq using fun (j : Fin (n + 1)) q => H q (b (q * (n + 1) + j)) (Ideal.pow_le_pow_right le_self_add (hb.1 _))
  choose x hx using fun (j : Fin (n + 1)) i => Bdry.exists_hasExp (T := S.E.T X.W.Λ) (c * (n + 1)) (c * j + m) (mem j · i)
  refine fun μ => ⟨∑ j, ∑ i, μ (X.ι (e i)) • S.E.val X.W.ι (x j i), sum_mem fun j _ => sum_mem fun i _ =>
    Subalgebra.smul_mem _ (Algebra.subset_adjoin (by exact ⟨x j i, 1, ⟨_, _, _, hx j i⟩, by simp⟩)) _, ?_⟩
  filter_upwards [S.E.eventually_conv X.point c, S.E.eventually_conv X.W.point (c * (n + 1))] with χ c1 c2
  suffices S.E.val X.ι θ χ = ∑ j, ∑ i, S.E.val X.W.ι (x j i) χ • X.ι (e i) by simp [this, mul_comm]
  refine ((((Equiv.prodComm _ _).trans (Nat.divModEquiv (n + 1)).symm).hasSum_iff.2 (c1.hasSum hb)).prod_fiberwise fun j => ?_).unique (hasSum_fintype _)
  refine (hasSum_sum fun i _ => (c2.hasSum (hx j i)).smul_const (X.ι (e i))).congr_fun fun q => ?_
  change (S.E.t χ ^ (c * (q * (n + 1) + j) + m))⁻¹ • X.point.evHom χ (b (q * (n + 1) + j)) = _
  rw [eq, map_sum, Finset.smul_sum, show c * (q * (n + 1) + j) + m = c * (n + 1) * q + (c * j + m) by ring]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def (e i), map_mul, IsPoint.evHom_apply, IsPoint.evHom_apply, ev_algebraMap, ev_mapCoeff,
    show X.ι.comp (algebraMap _ _) = (Algebra.ofId C A).toRingHom.comp X.W.ι from RingHom.ext X.ι_eq,
    ← X.W.point.map_ev (Algebra.ofId C A) (continuous_algebraMap C A), smul_assoc, mul_comm (X.ι _), Algebra.ofId_apply, ← Algebra.smul_def]

end ArtinSoluble.L.Crys.PositionCondition
