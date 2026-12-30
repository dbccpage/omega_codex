import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.SphericalHeckeAlgebra
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
open ArtinGalois.ZCoh
variable {L : NumberFieldOddRank} {M : Type} [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ (GL (Fin L.N) L.K) M)
  {U : Subgroup (FiniteAdelicGL₁₂ L)} {Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL' L w)} {S : Set (RamanujanSelberg.Pl L.K)}
  {w : RamanujanSelberg.Pl L.K}

theorem heckeOperator_comp_of_disjoint_places (hL : Lev L U Uw S) (Z : Set (RamanujanSelberg.Pl L.K))
    (hZ : ∀ m ∈ U, ∃ l ∈ U, (∀ v ∈ Z, at' v l = at' v m) ∧ ∀ v ∉ Z, at' v l = 1)
    (t1 t2 : FiniteAdelicGL₁₂ L) (h1 : ∀ v ∉ Z, at' v t1 = 1) (h2 : ∀ v ∈ Z, at' v t2 = 1) : hop σ hL t2 ≫ hop σ hL t1 = hop σ hL (t1 * t2) := levelFunctionRep_hom_ext fun f g => by
  have m : ∀ g : FiniteAdelicGL₁₂ L, g ∈ U ↔ ∀ v, at' v g ∈ Uw v := mem_U hL.1
  have hinv : ∀ x y : FiniteAdelicGL₁₂ L, (x : FiniteAdelicGL₁₂ L ⧸ U) = (y : FiniteAdelicGL₁₂ L ⧸ U) → f.1 (g * x) = f.1 (g * y) := by
    intro x y hxy
    rw [QuotientGroup.eq] at hxy
    have := f.2 _ hxy (g * x)
    rw [mul_assoc, mul_inv_cancel_left] at this
    exact this.symm
  show ∑ c1 ∈ (orbit_fin hL t1).toFinset, ∑ c2 ∈ (orbit_fin hL t2).toFinset, f.1 (g * c1.out * c2.out) =
    ∑ c ∈ (orbit_fin hL (t1 * t2)).toFinset, f.1 (g * c.out)
  rw [← Finset.sum_product']
  have hout : ∀ (t : FiniteAdelicGL₁₂ L) (c : FiniteAdelicGL₁₂ L ⧸ U), c ∈ MulAction.orbit U (t : FiniteAdelicGL₁₂ L ⧸ U) →
      ∃ u ∈ U, ∃ k ∈ U, c.out = u * t * k := by
    rintro t _ ⟨u, rfl⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (u.1 * t)
    exact ⟨u.1, u.2, k.1, k.2, hk⟩
  refine Finset.sum_bij (fun c _ => ((c.1.out * c.2.out : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U)) ?_ ?_ ?_ ?_
  · rintro ⟨c1, c2⟩ hc
    simp only [Finset.mem_product, Set.Finite.mem_toFinset] at hc ⊢
    obtain ⟨u, hu, k, hk, e⟩ := hout t1 c1 hc.1
    obtain ⟨u', hu', k', hk', e'⟩ := hout t2 c2 hc.2
    have hm : k * u' ∈ U := U.mul_mem hk hu'
    obtain ⟨l, hl, la, lb⟩ := hZ _ hm
    refine ⟨⟨u * ((k * u') * l⁻¹), U.mul_mem hu (U.mul_mem hm (U.inv_mem hl))⟩, ?_⟩
    show ((u * ((k * u') * l⁻¹) * (t1 * t2) : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U) =
      ((c1.out * c2.out : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U)
    have key : c1.out * c2.out = u * ((k * u') * l⁻¹) * (t1 * t2) *
        (l * k') := by
      rw [e, e']
      refine finiteAdelicGL_ext_atPlace fun v => ?_
      by_cases hv : v ∈ Z
      · simp only [map_mul, map_inv, la v hv, h2 v hv]; group
      · simp only [map_mul, map_inv, lb v hv, h1 v hv]; group
    rw [key, QuotientGroup.mk_mul_of_mem _ (U.mul_mem hl hk')]
  · rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb e
    simp only [Finset.mem_product, Set.Finite.mem_toFinset] at ha hb
    rw [QuotientGroup.eq] at e
    obtain ⟨u, hu, k, hk, ea⟩ := hout t1 a1 ha.1
    obtain ⟨u', hu', k', hk', ea'⟩ := hout t2 a2 ha.2
    obtain ⟨v, hv, l, hl, eb⟩ := hout t1 b1 hb.1
    obtain ⟨v', hv', l', hl', eb'⟩ := hout t2 b2 hb.2
    have hd : a1.out⁻¹ * b1.out ∈ U := by
      rw [m]
      intro z
      by_cases hz : z ∈ Z
      · have hA : at' z a2.out ∈ Uw z := by
          rw [ea', map_mul, map_mul, h2 z hz, mul_one]; exact (Uw z).mul_mem ((m _).1 hu' z) ((m _).1 hk' z)
        have hB : at' z b2.out ∈ Uw z := by
          rw [eb', map_mul, map_mul, h2 z hz, mul_one]; exact (Uw z).mul_mem ((m _).1 hv' z) ((m _).1 hl' z)
        have he := (Uw z).mul_mem ((Uw z).mul_mem hA ((m _).1 e z)) ((Uw z).inv_mem hB)
        convert he using 1
        simp only [map_mul, map_inv]; group
      · have hA : at' z a1.out ∈ Uw z := by
          rw [ea, map_mul, map_mul, h1 z hz, mul_one]; exact (Uw z).mul_mem ((m _).1 hu z) ((m _).1 hk z)
        have hB : at' z b1.out ∈ Uw z := by
          rw [eb, map_mul, map_mul, h1 z hz, mul_one]; exact (Uw z).mul_mem ((m _).1 hv z) ((m _).1 hl z)
        rw [map_mul, map_inv]; exact (Uw z).mul_mem ((Uw z).inv_mem hA) hB
    have h' : a1 = b1 := by rw [← QuotientGroup.out_eq' a1, ← QuotientGroup.out_eq' b1, QuotientGroup.eq]; exact hd
    subst h'
    have h'' : a2 = b2 := by
      rw [← QuotientGroup.out_eq' a2, ← QuotientGroup.out_eq' b2, QuotientGroup.eq]
      convert e using 1
      simp only; group
    rw [h'']
  · intro c hc
    simp only [Set.Finite.mem_toFinset] at hc
    obtain ⟨u, rfl⟩ := hc
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (u.1 * t1)
    refine ⟨(((u.1 * t1 : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U), ((k.1⁻¹ * t2 : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U)), ?_, ?_⟩
    · simp only [Finset.mem_product, Set.Finite.mem_toFinset]
      exact ⟨⟨u, rfl⟩, ⟨k⁻¹, rfl⟩⟩
    · obtain ⟨k2, hk2⟩ := QuotientGroup.mk_out_eq_mul U (k.1⁻¹ * t2)
      show _ = ((u.1 * (t1 * t2) : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U)
      simp only [hk, hk2]
      rw [show u.1 * t1 * k.1 * (k.1⁻¹ * t2 * k2.1) = u.1 * (t1 * t2) * k2.1 by group]
      exact QuotientGroup.mk_mul_of_mem _ k2.2
  · rintro ⟨c1, c2⟩ hc
    rw [mul_assoc]
    exact hinv _ _ (Quotient.out_eq' _).symm

theorem heckeOperator_comp_of_disjoint_places₂ (hL : Lev L U Uw S) (w : RamanujanSelberg.Pl L.K) (t1 t2 : FiniteAdelicGL₁₂ L) (h1 : ∀ v, v ≠ w → at' v t1 = 1)
    (h2 : at' w t2 = 1) : hop σ hL t2 ≫ hop σ hL t1 = hop σ hL (t1 * t2) := by
  refine heckeOperator_comp_of_disjoint_places σ hL {w} (fun m hm => ⟨loc w (at' w m), loc_mem hL.1 ((mem_U hL.1 m).1 hm w), ?_, ?_⟩) t1 t2 h1 ?_
  · rintro v rfl; exact at_loc _ _
  · exact fun v hv => at_loc_ne hv _
  · rintro v rfl; exact h2

theorem heckeOperator_comp_of_local (hL : Lev L U Uw S) (w : RamanujanSelberg.Pl L.K) (t1 t2 : FiniteAdelicGL₁₂ L) (h1 : at' w t1 = 1)
    (h2 : ∀ v, v ≠ w → at' v t2 = 1) : hop σ hL t2 ≫ hop σ hL t1 = hop σ hL (t1 * t2) := by
  refine heckeOperator_comp_of_disjoint_places σ hL {w}ᶜ (fun m hm => ⟨m * (loc w (at' w m))⁻¹,
    U.mul_mem hm (U.inv_mem (loc_mem hL.1 ((mem_U hL.1 m).1 hm w))), ?_, ?_⟩) t1 t2 ?_ h2
  · intro v (hv : v ≠ w)
    rw [map_mul, map_inv, at_loc_ne hv, inv_one, mul_one]
  · intro v hv
    obtain rfl : v = w := not_not.1 hv
    rw [map_mul, map_inv, at_loc, mul_inv_cancel]
  · intro v hv
    obtain rfl : v = w := not_not.1 hv
    exact h1

theorem heckeOperator_comm_local_of_trivial_component (hL : Lev L U Uw S) (g : GL' L w) (t : FiniteAdelicGL₁₂ L) (ht : at' w t = 1) :
    hop σ hL t ≫ hop σ hL (loc w g) = hop σ hL (loc w g) ≫ hop σ hL t := by
  rw [heckeOperator_comp_of_disjoint_places₂ σ hL w (loc w g) t (fun v hv => at_loc_ne hv g) ht,
    heckeOperator_comp_of_local σ hL w t (loc w g) ht (fun v hv => at_loc_ne hv g), (loc_comm ht g).eq]

theorem eq_local_diagonal_of_isLoc {j : Fin (L.N + 1)} {ϖ : (w.adicCompletion L.K)ˣ} {t : FiniteAdelicGL₁₂ L} (h : IsLoc L w j ϖ t) :
    t = loc w (RamanujanSelberg.blockScalarDiagonal (j : ℕ) ϖ) := by
  refine finiteAdelicGL_ext_atPlace fun v => ?_
  by_cases hv : v = w
  · subst hv
    rw [at_loc]
    refine Units.ext (Matrix.ext fun a b => (h a b v).trans ?_)
    show _ = Matrix.diagonal _ a b
    rw [Matrix.diagonal_apply]
    simp
  · rw [at_loc_ne hv, isLoc_one h hv]

theorem isLoc_loc (j : Fin (L.N + 1)) (ϖ : (w.adicCompletion L.K)ˣ) : IsLoc L w j ϖ (loc w (RamanujanSelberg.blockScalarDiagonal (j : ℕ) ϖ)) := by
  intro a b v
  rw [comp_eq]
  by_cases hv : v = w
  · subst hv
    rw [at_loc]
    show Matrix.diagonal _ a b = _
    rw [Matrix.diagonal_apply]
    simp
  · rw [at_loc_ne hv]
    simp [hv, Matrix.one_apply]

section eig
variable (hL : Lev L U Uw S) (hw : Uw w = K₀ L w)

include hw in
theorem heckeOperator_doubleCoset (g : GL' L w) {a b : GL' L w} (ha : a ∈ K₀ L w) (hb : b ∈ K₀ L w) :
    hop σ hL (loc w (a * g * b)) = hop σ hL (loc w g) := by
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (v := w) (n := L.N) g
  exact levelFunctionRep_hom_ext fun f y => by rw [heckeOperator_apply_of_isReps σ hL hw g hJ, heckeOperator_apply_of_isReps σ hL hw _ (ArtinGaloisProofs.a12_satake.reps_congr ha hb rfl hJ)]

include hw in
theorem cohomologyMap_heckeOperator_eq_card_smul_ah (g : GL' L w) (i : ℕ) (x : HcV L U σ i) :
    InducedCohomologyMap (hop σ hL (loc w g)) i x = ((orbit_fin hL (loc w g)).toFinset.card : ℂ) • InducedCohomologyMap (ah σ hL g) i x := by
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (v := w) (n := L.N) g
  rw [ah, inducedCohomologyMap_smul, smul_smul, mul_inv_cancel₀, one_smul]
  rw [card_J hL hw g hJ]
  exact_mod_cast ArtinGaloisProofs.a12_satake.card_ne hJ

include hw in
theorem eigen_all {ϖ : (w.adicCompletion L.K)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) (c : ℕ → ℂ) {i : ℕ} {x : HcV L U σ i}
    (hx : ∀ j ≤ L.N, InducedCohomologyMap (hop σ hL (loc w (RamanujanSelberg.blockScalarDiagonal j ϖ))) i x = c j • x) (g : GL' L w) :
    ∃ a : ℂ, InducedCohomologyMap (hop σ hL (loc w g)) i x = a • x := by
  by_cases x0 : x = 0
  · exact ⟨0, by simp [x0]⟩
  let tm : ℕ → GL' L w := fun r => SymplecticTransfer.tμ L.N w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj L.N r))
  have hx' : ∀ r ≤ L.N, InducedCohomologyMap (hop σ hL (loc w (tm r))) i x = c r • x := fun r hr => by
    obtain ⟨k1, k2, J, h1, h2, e, -⟩ := RamanujanSelberg.HeckeCosetSatake.exists_heckeDoubleCoset_reps ϖ hϖ r hr
    rw [← hx r hr, e, heckeOperator_doubleCoset σ hL hw _ (by rwa [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at h1) (by rwa [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at h2)]
  have step : ∀ g t J, DefiniteUnitaryGroup.IsReps (K₀ L w) t J →
      InducedCohomologyMap (ah σ hL g) i (InducedCohomologyMap (hop σ hL (loc w t)) i x) = ∑ h ∈ J, InducedCohomologyMap (ah σ hL (g * h)) i x := fun g t J hJ => by
    rw [← inducedCohomologyMap_comp, heckeOperator_comp_ah_eq_sum σ hL hw g t hJ, inducedCohomologyMap_sum, LinearMap.sum_apply]
  have hc : c L.N ≠ 0 := fun h0 => x0 (by
    have hd : ∀ a : GL' L w, RamanujanSelberg.blockScalarDiagonal L.N ϖ * a = a * RamanujanSelberg.blockScalarDiagonal L.N ϖ := fun a => by
      refine Units.ext (Matrix.ext fun p q => ?_)
      show ((Matrix.diagonal fun z : Fin L.N => if z.val < L.N then (ϖ : w.adicCompletion L.K) else 1) * a.val) p q = (a.val * Matrix.diagonal fun z : Fin L.N => if z.val < L.N then (ϖ : w.adicCompletion L.K) else 1) p q
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      simp [p.isLt, q.isLt, mul_comm]
    have hJ : DefiniteUnitaryGroup.IsReps (K₀ L w) (RamanujanSelberg.blockScalarDiagonal L.N ϖ : GL' L w) {RamanujanSelberg.blockScalarDiagonal L.N ϖ} := by
      refine ⟨fun j hj => ⟨1, one_mem _, 1, one_mem _, by simpa using hj⟩, fun u hu v hv =>
        ⟨RamanujanSelberg.blockScalarDiagonal L.N ϖ, ⟨by simp, ?_⟩, fun j hj => by simpa using hj.1⟩⟩
      rw [show u * RamanujanSelberg.blockScalarDiagonal L.N ϖ * v = RamanujanSelberg.blockScalarDiagonal L.N ϖ * (u * v) by rw [← hd u, mul_assoc], inv_mul_cancel_left]
      exact mul_mem hu hv
    have e := step (RamanujanSelberg.blockScalarDiagonal L.N ϖ)⁻¹ _ _ hJ
    rw [hx L.N le_rfl, h0, zero_smul, map_zero, Finset.sum_singleton, inv_mul_cancel, localHeckeOperator_one σ hL hw, cohomologyMap_id_apply] at e
    exact e.symm)
  let Φ : (HcV L U σ i →ₗ[ℂ] ℂ) → GL' L w → ℂ := fun ψ g => ψ (InducedCohomologyMap (ah σ hL g) i x)
  have hbi : ∀ ψ g, ∀ k ∈ K₀ L w, Φ ψ (g * k) = Φ ψ g ∧ Φ ψ (k * g) = Φ ψ g := fun ψ g k hk => by
    constructor
    · show ψ _ = ψ _
      rw [← ah_doubleCoset σ hL hw g (one_mem _) hk, one_mul]
    · show ψ _ = ψ _
      rw [← ah_doubleCoset σ hL hw g hk (one_mem _), mul_one]
  have hav : ∀ ψ g, ArtinGaloisProofs.a12_satake.avg (Φ ψ) g = Φ ψ g := fun ψ g => by
    show ∫ k : K₀ L w, Φ ψ (k.1 * g) ∂_ = _
    simp [(hbi ψ g _ (Subtype.prop _)).2]
  have hEf : ∀ ψ, ArtinGaloisProofs.a12_satake.IsHeckeEigenfunction₂ c (Φ ψ) := fun ψ => ⟨fun g k hk => (hbi ψ g k hk).1, fun r hr J hJ y => by
    show ∑ h ∈ J, ψ (InducedCohomologyMap (ah σ hL (y * h)) i x) = c r * ψ (InducedCohomologyMap (ah σ hL y) i x)
    rw [← map_sum, ← step y _ J hJ, hx' r hr, map_smul, map_smul, smul_eq_mul]⟩
  obtain ⟨ψ₀, h₀⟩ := Module.Projective.exists_dual_ne_zero ℂ x0
  have h1 : ∀ ψ, Φ ψ 1 = ψ x := fun ψ => by
    show ψ _ = ψ x
    rw [localHeckeOperator_one σ hL hw, cohomologyMap_id_apply]
  refine ⟨((orbit_fin hL (loc w g)).toFinset.card : ℂ) * (Φ ψ₀ g / ψ₀ x), ?_⟩
  rw [cohomologyMap_heckeOperator_eq_card_smul_ah σ hL hw, ← smul_smul]
  congr 1
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ψ => ?_)
  have := ArtinGaloisProofs.a12_satake.uniq hc (hEf ψ) (hEf ψ₀) g
  rw [hav, hav, h1, h1] at this
  show ψ (InducedCohomologyMap (ah σ hL g) i x - (Φ ψ₀ g / ψ₀ x) • x) = 0
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, div_mul_eq_mul_div, eq_div_iff h₀]
  show Φ ψ g * ψ₀ x = Φ ψ₀ g * ψ x
  linear_combination this

end eig
end ArtinGaloisProofs.HalfIntegralShiftReduction
