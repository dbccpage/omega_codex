import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ExactnessStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
open NumberField Filter Topology
open scoped Classical
set_option linter.style.haveILetI false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open BaseChangeAndInduction.Ai (Zs multiset_map_finset_sum₆ cpow_neg_add_nat)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem unramifiedIn_of_unramified (h : k ≤ K) (hU : Unr k K) (v : AutomorphicTensorProduct.Pl k) : UnrIn h v := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  haveI : IsScalarTower k K Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine (BaseChangeAndInduction.Q.ramification_inertia_unramified_place h v).2 fun q hq => ?_
  obtain ⟨P, hP, rfl, -⟩ := BaseChangeAndInduction.Q.exists_max h hq
  refine (CharactersWithLocalConditions.dict k K P).1.2 ?_
  rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]
  exact hU P hP
theorem sum_inertiaDeg_eq_relfinrank (h : k ≤ K) (hU : UnrIn h v) : ∑ w ∈ ov h v, fd h w = k.relfinrank K := by
  have e : {w | und h w = v} = ↑(ov h v) := by ext w; simp [BaseChangeAndInduction.mem_placesOver₆]
  rw [UnrIn, e, finsum_mem_coe_finset] at hU
  exact hU
theorem relfinrank_pos_of_le (h : k ≤ K) : 0 < k.relfinrank K := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  haveI : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  rw [(CharactersWithLocalConditions.relfinrank_eq h).1, ← BaseChangeAndInduction.Q.finrank_eq h]
  exact Module.finrank_pos (R := k) (M := K)
theorem unramifiedShift_re (v : AutomorphicTensorProduct.Pl k) (f j : ℕ) : (sh v f j).re = 0 := by
  have e : sh v f j = ((2 * Real.pi * j / (f * Real.log (SymplecticTransfer.qv v)) : ℝ) : ℂ) * Complex.I := by
    unfold sh; push_cast; ring
  rw [e, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
theorem unramifiedShift_eq_mul_one (v : AutomorphicTensorProduct.Pl k) (f j : ℕ) : sh v f j = (j : ℂ) * sh v f 1 := by
  unfold sh; push_cast; ring
theorem isPrimitiveRoot_cpow_neg_unramifiedShift (v : AutomorphicTensorProduct.Pl k) {f : ℕ} (hf : 0 < f) : IsPrimitiveRoot ((SymplecticTransfer.qv v : ℂ) ^ (-sh v f 1)) f := by
  have hq := SymplecticTransfer.one_lt_residueCard₇ v
  have hq0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith
  have hl : Real.log (SymplecticTransfer.qv v) ≠ 0 := (Real.log_pos hq).ne'
  have hl' : ((Real.log (SymplecticTransfer.qv v) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl
  have hf' : (f : ℂ) ≠ 0 := by exact_mod_cast hf.ne'
  have e : (SymplecticTransfer.qv v : ℂ) ^ (-sh v f 1) = (Complex.exp (2 * Real.pi * Complex.I / f))⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne'), ← Complex.ofReal_log hq0.le, ← Complex.exp_neg]
    congr 1
    unfold sh
    push_cast
    field_simp
  rw [e]
  exact (Complex.isPrimitiveRoot_exp f hf.ne').inv
def inductionDatumExponents (h : k ≤ K) (b : CF K) (v : AutomorphicTensorProduct.Pl k) : Multiset ℂ := ∑ w ∈ ov h v,
  (Zs (localComponentClass b.f w)).bind fun z => (Finset.range (fd h w)).val.map fun j => z + sh v (fd h w) j
theorem inductionDatum_eq_map_inductionDatumExponents (h : k ≤ K) (b : CF K) (v : AutomorphicTensorProduct.Pl k) : UnramifiedInductionDatum h b v = (inductionDatumExponents h b v).map fun z => ch (nu _ z) := by
  rw [UnramifiedInductionDatum, inductionDatumExponents, multiset_map_finset_sum₆]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Multiset.map_bind]
  refine Multiset.bind_congr fun z _ => ?_
  rw [Multiset.map_map]
  rfl
theorem card_inductionDatumExponents (glob : Glob) (h : k ≤ K) (b : CF K) (v : AutomorphicTensorProduct.Pl k) (hs : ∀ w ∈ ov h v, (b.f.loc w).Sph) :
    (inductionDatumExponents h b v).card = (∑ w ∈ ov h v, fd h w) * b.rk := by
  rw [inductionDatumExponents, Multiset.card_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp [Multiset.card_bind, Ai.card_classUnramifiedExponents glob b w (hs w hw), mul_comm]
theorem eulerPolynomial_shifted_exponent_eq_expand (h : k ≤ K) (w : AutomorphicTensorProduct.Pl K) (z : ℂ) :
    eulerPolynomial₂ ((Finset.range (fd h w)).val.map fun j => (SymplecticTransfer.qv (und h w) : ℂ) ^ (-(z + sh (und h w) (fd h w) j))) =
      Polynomial.expand ℂ (fd h w) (1 - Polynomial.C ((SymplecticTransfer.qv w : ℂ) ^ (-z)) * Polynomial.X) := by
  have f0 := BaseChangeAndInduction.fd_pos h w
  have e1 : eulerPolynomial₂ ((Finset.range (fd h w)).val.map fun j => (SymplecticTransfer.qv (und h w) : ℂ) ^ (-(z + sh (und h w) (fd h w) j))) =
      ∏ j ∈ Finset.range (fd h w), (1 - Polynomial.C ((SymplecticTransfer.qv (und h w) : ℂ) ^ (-z) *
        ((SymplecticTransfer.qv (und h w) : ℂ) ^ (-sh (und h w) (fd h w) 1)) ^ j) * Polynomial.X) := by
    rw [eulerPolynomial₂, Multiset.map_map, Finset.prod_eq_multiset_prod]
    congr 1
    refine Multiset.map_congr rfl fun j _ => ?_
    simp only [Function.comp_apply]
    rw [unramifiedShift_eq_mul_one, cpow_neg_add_nat _ (SymplecticTransfer.residueCard_pos₃ _)]
  rw [e1, Ai.prod_root (isPrimitiveRoot_cpow_neg_unramifiedShift _ f0) f0, map_sub, map_one, map_mul, Polynomial.expand_C, Polynomial.expand_X,
    BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree h w, BaseChangeAndInduction.Ai.cpow_pow_real _ (SymplecticTransfer.residueCard_pos₃ _), ← Complex.cpow_nat_mul]
theorem cDx (I : In) : CDx := by
  intro k K _ _ h hU b S hb hs
  have G := I.glob
  have hsum : ∀ v, ∑ w ∈ ov h v, fd h w = k.relfinrank K := fun v => sum_inertiaDeg_eq_relfinrank h (unramifiedIn_of_unramified h hU v)
  have hsv : ∀ v ∉ S, ∀ w ∈ ov h v, (b.f.loc w).Sph := fun v hv w hw => hs w (by rwa [BaseChangeAndInduction.mem_placesOver₆.1 hw])
  have mem : ∀ v a, a ∈ UnramifiedInductionDatum h b v → ∃ z, a = ch (nu (ptV k v) z) := fun v a ha => by
    rw [inductionDatum_eq_map_inductionDatumExponents] at ha
    obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 ha
    exact ⟨z, rfl⟩
  refine ⟨⟨⟨UnramifiedInductionDatum h b, fun v hv => ⟨fun a ha => ?_, ?_⟩, ?_⟩, fun _ => rfl⟩, relfinrank_pos_of_le h, fun A v hv e hu => ?_⟩
  · obtain ⟨z, rfl⟩ := mem v a ha
    exact ⟨by rw [dim_charClass (nu_cont z)]; norm_num, Ai.GP_ch_of_continuous (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v) (nu_cont z)⟩
  · rw [inductionDatum_eq_map_inductionDatumExponents, Ai.rk_chars _ _ fun z => nu_cont z, card_inductionDatumExponents G h b v (hsv v hv), hsum]
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hae⟩ := G K b.rk b.f (Classical.arbitrary _) b.2
    refine ⟨1 / 2, ?_⟩
    filter_upwards [BaseChangeAndInduction.eventually_iff_forall_placesOver.1 hae] with v hsph a ha
    rw [inductionDatum_eq_map_inductionDatumExponents] at ha
    obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 ha
    refine ⟨z', ?_, rfl⟩
    obtain ⟨w, hw, hz'⟩ := Ai.mem_fsum' hz'
    obtain ⟨z, hz, hz'⟩ := Multiset.mem_bind.1 hz'
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hz'
    rw [Complex.add_re, unramifiedShift_re, add_zero]
    have e := Ai.satake_eq_map_qv_cpow G b w (hsph w hw)
    rw [show satI {b} w = sat (b.f.loc w) by simp [satI]] at e
    have hα : (SymplecticTransfer.qv w : ℂ) ^ (-z) ∈ sat (b.f.loc w) := by rw [e]; exact Multiset.mem_map_of_mem _ hz
    have := ((I.exp K b.rk b.f w b.2 hb).1 (hsph w hw)).1 _ hα
    exact Ai.re_bd (SymplecticTransfer.one_lt_residueCard₇ w) this.1 this.2
  · have hS : SphI A v := hu fun a ha => by
      obtain ⟨z, rfl⟩ := mem v a ha; exact ⟨z, rfl⟩
    refine ⟨hS, ?_⟩
    rw [inductionDatum_eq_map_inductionDatumExponents, Ai.bind_supp_chars] at e
    rw [Ai.satakeParams_eq_of_support_eq_unramified G A v hS _ e, inductionDatumExponents, multiset_map_finset_sum₆, Ai.eulerPoly_sum₂, inducedEulerFactor]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hu' := BaseChangeAndInduction.mem_placesOver₆.1 hw
    subst hu'
    rw [Multiset.map_bind, Ai.eulerPoly_bind₂, Ai.satake_eq_map_qv_cpow G b w (hsv _ hv w hw), eulerPolynomial₂, map_multiset_prod]
    simp only [Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp_apply]
    exact eulerPolynomial_shifted_exponent_eq_expand h w z
end CMBaseChange
