import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.DualTwist.EquivariantFunctions
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Hecke.AdelicOperators
import Gln.ArtinConjecture.AllFields.Lifts.Classicality.Control.Hecke
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.DualTwistP4
open ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc Matrix
open ArtinAllFields.Cx.HeckeOperators (put completionValuationRing evG_put_self evG_put_of_ne IsMax gr)

variable {p N d : ℕ} {E : CharactersWithLocalConditions.Fld} [NumberField E] (X : Side p E) {T : Set (Pl E)} {J : Subgroup (GA E N)}
  {W : Rep.{0} ℂ J} (D : Ext p N d T J W) (v : Pl E)

theorem K_eq : (completionValuationRing v).K N = SymplecticTransfer.IntegralGLSubgroup v (Fin N) := by
  ext g
  rw [HeckeOperators.Dvr.mem_K', SymplecticTransfer.mem_integralGLSubgroup]
  simp only [HeckeOperators.Dvr.IsIntegralMatrix₁₅, HeckeOperators.Dvr.IsIntegralVector₉, HeckeOperators.valuationRing_valuation, SymplecticTransfer.IsIntegralMatrix₃, Valued.toNormedField.norm_le_one_iff]

theorem val_unif_eq (u : (v.adicCompletion E)ˣ) (hu : ‖(u : v.adicCompletion E)‖ = (SymplecticTransfer.qv v)⁻¹) :
    Valued.v (u : v.adicCompletion E) = WithZero.exp (-1 : ℤ) := by
  rw [NumberField.FinitePlace.norm_def] at hu
  refine (WithZeroMulInt.toNNReal_strictMono ?_).injective (NNReal.eq (hu.trans ?_))
  · exact ArithmeticGroupCohomology.HeightQuadraticForm.nrm_gt v
  · rw [WithZero.exp, WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero]
    have e : ∀ h : ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≠ 0,
        WithZero.unzero h = Multiplicative.ofAdd (-1 : ℤ) := fun h => WithZero.unzero_coe h
    rw [e]
    simp [SymplecticTransfer.qv]

theorem dia_mul_tk_mem_K (i : ℕ) : (completionValuationRing v).uniformiserDiagonal₃ N i * UnitaryTraceFormula.tk v N i ∈ (completionValuationRing v).K N := by
  have hπ : Valued.v ((completionValuationRing v).π : v.adicCompletion E) = WithZero.exp (1 : ℤ) := by
    rw [HeckeOperators.valuationRing_uniformizer, map_inv, map_units_inv, val_evalUnits, ← ArtinSoluble.Z.K.Ad.val_eq, valuation_unif]; simp
  have hu := val_unif_eq v (SymplecticTransfer.unif v) (SymplecticTransfer.norm_unif v)
  let e : Fin N → (v.adicCompletion E)ˣ := fun j => if (j : ℕ) < i then (completionValuationRing v).π * SymplecticTransfer.unif v else 1
  have he : ∀ j, Valued.v (e j : v.adicCompletion E) = 1 := fun j => by
    simp only [e]
    split_ifs
    · rw [Units.val_mul, map_mul, hπ, hu]; exact (WithZero.exp_add _ _).symm.trans (by simp)
    · simp
  have h1 : ((completionValuationRing v).uniformiserDiagonal₃ N i * UnitaryTraceFormula.tk v N i).val = diagonal fun j => (e j : v.adicCompletion E) := by
    rw [Units.val_mul, HeckeOperators.Dvr.val_uniformiserDiagonal, UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg]
    ext a b
    obtain rfl | n := eq_or_ne a b
    · simp [e]
      split_ifs <;> simp
    · simp [n]
  have h2 : ((completionValuationRing v).uniformiserDiagonal₃ N i * UnitaryTraceFormula.tk v N i)⁻¹.val = diagonal fun j => ((e j)⁻¹ : (v.adicCompletion E)ˣ).val := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [h1, diagonal_mul_diagonal]
    simp
  rw [HeckeOperators.Dvr.mem_K']
  simp only [HeckeOperators.Dvr.IsIntegralMatrix₁₅, HeckeOperators.Dvr.IsIntegralVector₉, HeckeOperators.valuationRing_valuation]
  rw [h1, h2]
  constructor <;> intro a b <;> by_cases h : b = a
  all_goals first
    | (subst h; simp [he])
    | simp [Matrix.diagonal, Ne.symm h]

theorem dia_mul_tk_comm (i : ℕ) : (completionValuationRing v).uniformiserDiagonal₃ N i * UnitaryTraceFormula.tk v N i = UnitaryTraceFormula.tk v N i * (completionValuationRing v).uniformiserDiagonal₃ N i := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, HeckeOperators.Dvr.val_uniformiserDiagonal, UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg]
  simp [Matrix.diagonal_mul_diagonal, mul_comm]

theorem finite_orbit_integralGL_quotient (z : GL (Fin N) (v.adicCompletion E)) :
    (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (z : GL (Fin N) (v.adicCompletion E) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N))).Finite := by
  rw [ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.integralGL_eq_maxCompact]
  exact ArtinAllFields.Top.InductionDescent₂.finite_orb _

theorem eq_locGL (g : GL (Fin N) (v.adicCompletion E)) : put v g = ArithmeticGroupCohomology.localToAdelicGL v g := by
  refine ga_ext fun w => ?_
  obtain rfl | n := eq_or_ne w v
  · rw [evG_put_self]; exact (ArtinAllFields.Top.InductionDescent₂.cmp_loc g).symm
  · rw [evG_put_of_ne n]; exact (ArtinAllFields.Top.InductionDescent₂.cmp_loc_ne n g).symm

variable {v} (hT : ∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers E) ∈ w.asIdeal)) (hv : v ∉ T)
include hT hv

omit hT in
theorem part_localEmbed_eq_one (g : GL (Fin N) (v.adicCompletion E)) : part T (put v g) = 1 := by
  rw [HeckeOperators.part_singleAt₂, if_neg hv]

omit hT in
include D in
theorem repMatrix_localEmbedding_eq_one (g : GL (Fin N) (v.adicCompletion E)) : D.Φ (put v g) = 1 := by
  rw [← D.hpart, part_localEmbed_eq_one hv, map_one]

theorem localEmbedding_mem_levelSubgroup (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) {g : GL (Fin N) (v.adicCompletion E)} (hg : g ∈ (completionValuationRing v).K N) :
    put v g ∈ StabilisingGroup p T J := by
  refine mem_Hs.2 ⟨part_localEmbed_eq_one hv g ▸ one_mem _, ?_⟩
  obtain ⟨u, hu, e⟩ := (HeckeOperators.isMax (p := p) (S := Tᶜ) hv fun h => hv ((hT v).2 h)).ge g hg
  rw [← e, part_part, Set.inter_self]
  exact part_mem_cong _ hu

omit hT in
theorem localComponent_mem_maximalCompact₂ {h : GA E N} (hh : h ∈ StabilisingGroup p T J) : evG v h ∈ (completionValuationRing v).K N := by
  have := HeckeOperators.mem_one.1 (cong_anti (one_dvd p) (mem_Hs.1 hh).2) v
  simpa [hv] using this

theorem deltaFun_apply_translate (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) (x a : GA E N) (u : Fin d → ℂ) (g : GL (Fin N) (v.adicCompletion E)) :
    (D.dlt x u : GA E N → W) (a * put v g) = if evG v (x⁻¹ * a) * g ∈ (completionValuationRing v).K N then
      (if x⁻¹ * a * put v (evG v (x⁻¹ * a))⁻¹ ∈ StabilisingGroup p T J then D.b.equivFun.symm (D.Φ (x⁻¹ * a)⁻¹ *ᵥ u) else 0) else 0 := by
  have e : x⁻¹ * (a * put v g) = (x⁻¹ * a * put v (evG v (x⁻¹ * a))⁻¹) * put v (evG v (x⁻¹ * a) * g) := by
    simp only [mul_assoc, ← map_mul, inv_mul_cancel_left]
  have hΦ : D.Φ (x⁻¹ * (a * put v g))⁻¹ = D.Φ (x⁻¹ * a)⁻¹ := by
    rw [← mul_assoc, _root_.mul_inv_rev, map_mul, ← map_inv (put v), repMatrix_localEmbedding_eq_one D hv, one_mul]
  rw [D.cosetDelta_apply, hΦ]
  by_cases h : evG v (x⁻¹ * a) * g ∈ (completionValuationRing v).K N
  · rw [if_pos h, e, Subgroup.mul_mem_cancel_right _ (localEmbedding_mem_levelSubgroup hT hv hJ h)]
  · rw [if_neg h, if_neg fun m => h (by simpa [mul_assoc] using localComponent_mem_maximalCompact₂ (J := J) hv m)]

theorem cosetDelta_mul_localEmbedding_apply (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) (x a : GA E N) (u : Fin d → ℂ) (z : GL (Fin N) (v.adicCompletion E)) :
    (D.dlt (x * put v z) u : GA E N → W) a = if z⁻¹ * evG v (x⁻¹ * a) ∈ (completionValuationRing v).K N then
      (if x⁻¹ * a * put v (evG v (x⁻¹ * a))⁻¹ ∈ StabilisingGroup p T J then D.b.equivFun.symm (D.Φ (x⁻¹ * a)⁻¹ *ᵥ u) else 0) else 0 := by
  have e : (x * put v z)⁻¹ * a = put v (z⁻¹ * evG v (x⁻¹ * a)) * (x⁻¹ * a * put v (evG v (x⁻¹ * a))⁻¹) := by
    rw [← HeckeOperators.mul_singleAt_comm (by simp)]
    rw [_root_.mul_inv_rev, ← map_inv (put v), mul_assoc (put v z⁻¹), map_mul, ← mul_assoc, mul_assoc (x⁻¹ * a), ← map_mul,
      ← map_mul]
    rw [show (evG v (x⁻¹ * a))⁻¹ * (z⁻¹ * evG v (x⁻¹ * a)) = (evG v (x⁻¹ * a))⁻¹ * z⁻¹ * evG v (x⁻¹ * a) from (mul_assoc _ _ _).symm]
    refine HeckeOperators.ext_at v ?_ fun w n => ?_
    · simp [mul_assoc]
    · simp [evG_put_of_ne n]
  have hΦ : D.Φ ((x * put v z)⁻¹ * a)⁻¹ = D.Φ (x⁻¹ * a)⁻¹ := by
    simp only [_root_.mul_inv_rev, inv_inv, map_mul, repMatrix_localEmbedding_eq_one D hv, mul_one]
  rw [D.cosetDelta_apply, hΦ]
  by_cases h : z⁻¹ * evG v (x⁻¹ * a) ∈ (completionValuationRing v).K N
  · rw [if_pos h, e, Subgroup.mul_mem_cancel_left _ (localEmbedding_mem_levelSubgroup hT hv hJ h)]
  · rw [if_neg h, if_neg fun m => h (by simpa [mul_assoc] using localComponent_mem_maximalCompact₂ (J := J) hv m)]

theorem spherical_cosetDelta (x : GA E N) (u : Fin d → ℂ) : HeckeOperators.Sph v (D.dlt x u : GA E N → W) := fun k hk a => by
  rw [deltaFun_apply_translate D hT hv D.hJ, Subgroup.mul_mem_cancel_right _ hk]
  conv_rhs => rw [← mul_one a, ← map_one (put v (N := N) (K := E)), deltaFun_apply_translate D hT hv D.hJ, mul_one]

omit hT hv in
theorem orbit_iff {i : ℕ} (le : i ≤ N) (c : GL (Fin N) (v.adicCompletion E)) :
    (∃ Z ∈ gr (completionValuationRing v).k N i, c * HeckeOperators.Dvr.rep Z ∈ (completionValuationRing v).K N) ↔
      (c : _ ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) ∈ MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) ((UnitaryTraceFormula.tk v N i : GL (Fin N) (v.adicCompletion E)) : _ ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) := by
  have hd := dia_mul_tk_mem_K (N := N) v i
  rw [← K_eq v]
  constructor
  · rintro ⟨Z, hZ, hc⟩
    obtain ⟨a, ha, e⟩ := HeckeOperators.Dvr.rep_eq hZ
    rw [e] at hc
    refine ⟨⟨_, mul_mem hc (one_mem _)⟩, QuotientGroup.eq.2 ?_⟩
    show (c * (a * (completionValuationRing v).uniformiserDiagonal₃ N i) * 1 * UnitaryTraceFormula.tk v N i)⁻¹ * c ∈ _
    convert inv_mem (mul_mem ha hd) using 1
    group
  · rintro ⟨⟨k, hk⟩, e⟩
    have hm : (k * UnitaryTraceFormula.tk v N i)⁻¹ * c ∈ (completionValuationRing v).K N := QuotientGroup.eq.1 e
    obtain ⟨Z, hZ, hr⟩ := HeckeOperators.Dvr.rep_surj le (inv_mem hm)
    refine ⟨Z, hZ, ?_⟩
    rw [dia_mul_tk_comm] at hd
    convert mul_mem (mul_mem hk hd) (inv_mem hr) using 1
    group

theorem heckeT_cosetDelta_eq_sum {i : ℕ} (le : i ≤ N) (x a : GA E N) (u : Fin d → ℂ) :
    heckeT v i (D.dlt x u : GA E N → W) a =
      ∑ h ∈ (finite_orbit_integralGL_quotient v (UnitaryTraceFormula.tk v N i)).toFinset, (D.dlt (x * put v h.out) u : GA E N → W) a := by
  rw [(spherical_cosetDelta D hT hv x u).heckeT]
  simp only [deltaFun_apply_translate D hT hv D.hJ, cosetDelta_mul_localEmbedding_apply D hT hv D.hJ]
  generalize (if x⁻¹ * a * put v (evG v (x⁻¹ * a))⁻¹ ∈ StabilisingGroup p T J then D.b.equivFun.symm (D.Φ (x⁻¹ * a)⁻¹ *ᵥ u) else 0) = A
  generalize evG v (x⁻¹ * a) = c
  by_cases h : (c : _ ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) ∈ MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin N))
      ((UnitaryTraceFormula.tk v N i : GL (Fin N) (v.adicCompletion E)) : _ ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N))
  · obtain ⟨Z, hZ, hc⟩ := (orbit_iff le c).2 h
    have inj : ∀ Z', c * HeckeOperators.Dvr.rep Z' ∈ (completionValuationRing v).K N → Z' = Z := fun Z' hc' => HeckeOperators.Dvr.rep_inj (by
      convert mul_mem (inv_mem hc') hc using 1
      group)
    have inj' : ∀ q : GL (Fin N) (v.adicCompletion E) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N), q.out⁻¹ * c ∈ (completionValuationRing v).K N → q = c := fun q m => by
      rw [K_eq] at m
      exact (Quotient.out_eq q).symm.trans (QuotientGroup.eq.2 m)
    have self : (c : GL (Fin N) (v.adicCompletion E) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N)).out⁻¹ * c ∈ (completionValuationRing v).K N := by
      rw [K_eq]
      obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) c
      rw [e, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact inv_mem k.2
    rw [Finset.sum_eq_single_of_mem Z hZ fun Z' _ n => if_neg fun hc' => n (inj Z' hc'), if_pos hc]
    refine Eq.symm ?_
    refine (Finset.sum_eq_single_of_mem _ ((Set.Finite.mem_toFinset _).2 h) fun q _ n => if_neg fun m => n (inj' q m)).trans ?_
    exact if_pos self
  · rw [Finset.sum_eq_zero fun Z hZ => if_neg fun hc => h ((orbit_iff le c).1 ⟨Z, hZ, hc⟩),
      Finset.sum_eq_zero fun q hq => if_neg fun m => h ?_]
    rw [K_eq] at m
    rw [← QuotientGroup.eq.2 m, show ((q.out : GL (Fin N) (v.adicCompletion E)) : _ ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) = q from Quotient.out_eq q]
    exact (Set.Finite.mem_toFinset _).1 hq

theorem nat_mul_localEmbedding (g : GA E N) (z : GL (Fin N) (v.adicCompletion E)) : X.nat (g * put v z) = X.nat g * put v z := by
  rw [map_mul]
  congr 1
  have hP : v ∉ X.P := fun h => hv ((hT v).2 (by obtain ⟨_, _, -, -, e⟩ := X.quad; exact (e.le h).1))
  refine ga_ext fun w => ?_
  obtain rfl | n := eq_or_ne w v
  · simp [hP]
  · by_cases h : w ∈ X.P <;> simp [h, evG_put_of_ne n]

theorem twistedContragredient_localEmbedding_eq_one (z : GL (Fin N) (v.adicCompletion E)) : D.TwistedContragredientOfDatum X (put v z) = 1 := by
  show (D.Φ (X.nat (put v z))⁻¹)ᵀ = 1
  rw [← one_mul (put v z), nat_mul_localEmbedding X hT hv, map_one X.nat, one_mul, ← map_inv (put v), repMatrix_localEmbedding_eq_one D hv, transpose_one]

theorem toFn_hecke {i : ℕ} (le : i ≤ N) (r : ℤ) (c c' : Module.Dual ℂ (compactIndMaximalTame p E N T J W))
    (g' : compactIndMaximalTame p E N T J W →ₗ[ℂ] compactIndMaximalTame p E N T J W) (hc : c' = c.comp g')
    (hg : ∀ f : compactIndMaximalTame p E N T J W, (g' f : GA E N → W) = r • heckeT v i (f : GA E N → W)) (g : GA E N) :
    (D.toFn X c').1 g = (r : ℂ) • ∑ h ∈ (finite_orbit_integralGL_quotient v (UnitaryTraceFormula.tk v N i)).toFinset,
      (D.toFn X c).1 (g * ArithmeticGroupCohomology.localToAdelicGL v h.out) := by
  have e : D.val c' (X.nat g) = (r : ℂ) • ∑ h ∈ (finite_orbit_integralGL_quotient v (UnitaryTraceFormula.tk v N i)).toFinset,
      D.val c (X.nat (g * ArithmeticGroupCohomology.localToAdelicGL v h.out)) := by
    funext a
    show c' (D.dlt _ _) = _
    rw [hc, LinearMap.comp_apply, show g' (D.dlt (X.nat g) (Pi.single a 1)) =
      (r : ℂ) • ∑ h ∈ (finite_orbit_integralGL_quotient v (UnitaryTraceFormula.tk v N i)).toFinset, D.dlt (X.nat g * put v h.out) (Pi.single a 1) from
        Subtype.ext (funext fun y => by
          rw [hg, Pi.smul_apply, heckeT_cosetDelta_eq_sum D hT hv le, Int.cast_smul_eq_zsmul, Submodule.coe_smul_of_tower, Pi.smul_apply,
            Submodule.coe_sum, Finset.sum_apply]),
      map_smul, map_sum, Pi.smul_apply, Finset.sum_apply]
    refine congrArg _ (Finset.sum_congr rfl fun h _ => ?_)
    show c (D.dlt (X.nat g * put v h.out) _) = c (D.dlt (X.nat (g * ArithmeticGroupCohomology.localToAdelicGL v h.out)) _)
    rw [← eq_locGL, nat_mul_localEmbedding X hT hv]
  show D.TwistedContragredientOfDatum X g *ᵥ D.val c' (X.nat g) = _
  rw [e, mulVec_smul, mulVec_sum]
  refine congrArg _ (Finset.sum_congr rfl fun h _ => ?_)
  show _ = D.TwistedContragredientOfDatum X (g * ArithmeticGroupCohomology.localToAdelicGL v h.out) *ᵥ _
  rw [← eq_locGL, map_mul (D.TwistedContragredientOfDatum X), twistedContragredient_localEmbedding_eq_one X D hT hv, mul_one]

end ArtinAllFieldsProofs.EfAuto.DualTwistP4
