import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Twisting
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.HeckeCharacterWeights₂
open AutomorphicRepresentationsGL
open NumberField.Units NumberField.Units.dirichletUnitTheorem
variable {K : Type} [Field K] [NumberField K]
theorem unit_char (h : (𝓞 K)ˣ →* ℂˣ) (hn : ∀ u, ‖(h u : ℂ)‖ = 1) (ht : ∀ u ∈ torsion K, h u = 1) :
    ∃ t : InfinitePlace K → ℝ, ∀ u, (h u : ℂ) = Complex.exp
      ((∑ w, t w * ((w.mult : ℝ) * Real.log (w (u : K))) : ℝ) * Complex.I) := by
  let b := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  let θ : Fin (rank K) → ℝ := fun i => Complex.arg (h (fundSystem K i))
  have hθ : ∀ i, (h (fundSystem K i) : ℂ) = Complex.exp (θ i * Complex.I) := fun i => by
    have := Complex.norm_mul_exp_arg_mul_I (h (fundSystem K i) : ℂ)
    rw [hn] at this
    simpa using this.symm
  let l : Module.Dual ℝ (logSpace K) := ∑ i, θ i • b.coord i
  let t : InfinitePlace K → ℝ := fun w => if e : w = w₀ then 0 else l (Pi.single ⟨w, e⟩ 1)
  refine ⟨t, fun u => ?_⟩
  have hu : logEmbedding K (Additive.ofMul u) ∈ unitLattice K := ⟨_, trivial, rfl⟩
  let r := (basisUnitLattice K).repr ⟨_, hu⟩
  have e1 : ∑ w, t w * ((w.mult : ℝ) * Real.log (w (u : K))) = l (logEmbedding K (Additive.ofMul u)) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, LinearMap.pi_apply_eq_sum_univ l (logEmbedding K (Additive.ofMul u))]
    simp only [t, dite_true, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [dif_neg w.2, logEmbedding_component, mul_comm,
      show (fun j => if w = j then (1 : ℝ) else 0) = Pi.single w 1 from funext fun j => by simp [Pi.single_apply, eq_comm]]
    simp
  have e2 : l (logEmbedding K (Additive.ofMul u)) = ∑ i, θ i * (r i : ℝ) := by
    simp only [l, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (basisUnitLattice K).ofZLatticeBasis_repr_apply ℝ (unitLattice K) ⟨_, hu⟩ i]
  have e3 : u * (∏ i, fundSystem K i ^ r i)⁻¹ ∈ torsion K := by
    refine logEmbedding_eq_zero_iff.1 ?_
    have s := (basisUnitLattice K).sum_repr ⟨_, hu⟩
    have s' : ∑ i, r i • ((basisUnitLattice K i : unitLattice K) : logSpace K) = logEmbedding K (Additive.ofMul u) := by
      have := congrArg (unitLattice K).subtype s
      rw [map_sum] at this
      exact this
    rw [ofMul_mul, map_add, ofMul_inv, map_neg, ofMul_prod, map_sum, ← sub_eq_add_neg, sub_eq_zero]
    refine s'.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [ofMul_zpow, map_zsmul, logEmbedding_fundSystem]
  have e4 : h u = ∏ i, h (fundSystem K i) ^ r i := by
    have := ht _ e3
    rw [map_mul, map_inv, map_prod, mul_inv_eq_one] at this
    simpa using this
  rw [e1, e2, e4, Units.coe_prod, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val, hθ, ← Complex.exp_int_mul]
  congr 1; push_cast; ring
end RankinSelbergTheory.HeckeCharacterWeights₂
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.HeckeCharacterWeights₂
open AutomorphicRepresentationsGL
open NumberField.Units NumberField.Units.dirichletUnitTheorem
variable {K : Type} [Field K] [NumberField K]
def cc (k : CP K → ℤ) (u : CP K → ℂ) : IdeleGroup₃ K →* ℂˣ :=
  MonoidHom.mk' (fun x => ∏ w, Units.map (Loc.complexCharHom (k w) (u w)) (x.1.2 w)) fun x y => by
    simp [Finset.prod_mul_distrib]
theorem cc_val (k : CP K → ℤ) (u : CP K → ℂ) (x : IdeleGroup₃ K) : (cc k u x : ℂ) = ∏ w, chC (k w) (u w) (x.1.2 w : ℂ) := by
  show ((∏ w, Units.map (Loc.complexCharHom (k w) (u w)) (x.1.2 w) : ℂˣ) : ℂ) = _
  rw [Units.coe_prod]; rfl
theorem cc_cont (k : CP K → ℤ) (u : CP K → ℂ) : Continuous (cc (K := K) k u) := by
  refine Units.isEmbedding_val₀.continuous_iff.2 ?_
  have : (Units.val ∘ cc (K := K) k u) = fun x => ∏ w, chC (k w) (u w) (x.1.2 w : ℂ) := funext fun x => cc_val k u x
  rw [this]
  refine continuous_finsetProd _ fun w _ => ?_
  exact (Loc.contDiffOn_complexCharHom (k w) (u w)).continuousOn.comp_continuous
    (Units.continuous_val.comp ((continuous_apply w).comp continuous_fst.snd)) fun x => Units.ne_zero _
theorem norm_complexCharacter_imaginary_eq_one (k : ℤ) (t : ℝ) {z : ℂ} (h : z ≠ 0) : ‖chC k (t * Complex.I) z‖ = 1 := by
  have a : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
  rw [Loc.complexChar_eq_zpow_mul_exp _ _ h, norm_mul, norm_zpow, a, one_zpow, one_mul, Complex.norm_exp]
  simp
theorem cc_norm (k : CP K → ℤ) (t : CP K → ℝ) (x : IdeleGroup₃ K) : ‖(cc k (fun w => t w * Complex.I) x : ℂ)‖ = 1 := by
  rw [cc_val, norm_prod]
  exact Finset.prod_eq_one fun w _ => norm_complexCharacter_imaginary_eq_one _ _ (Units.ne_zero _)
theorem norm_complexPlacesCharacter_zero_eq_one (k : CP K → ℤ) (x : IdeleGroup₃ K) : ‖(cc k 0 x : ℂ)‖ = 1 := by
  have := cc_norm k 0 x
  rwa [show (fun w => (((0 : CP K → ℝ) w : ℝ) : ℂ) * Complex.I) = (0 : CP K → ℂ) from funext fun w => by simp] at this
theorem complexCharacter_natMul_eq_pow (N : ℕ) (l : ℤ) {z : ℂ} (h : z ≠ 0) : chC (N * l) 0 z = chC l 0 z ^ N := by
  rw [Loc.complexChar_eq_zpow_mul_exp _ _ h, Loc.complexChar_eq_zpow_mul_exp _ _ h]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  rw [mul_comm, zpow_mul, zpow_natCast]
variable (K) in
def integerUnitsToIdeles : (𝓞 K)ˣ →* IdeleGroup₃ K := (principalIdele₂ K).comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)
theorem norm_integerUnitsToIdeles_complex (u : (𝓞 K)ˣ) (w : CP K) : ‖((integerUnitsToIdeles K u).1.2 w : ℂ)‖ = w.1 (u : K) :=
  InfinitePlace.norm_embedding_eq w.1 _
theorem exists_char [IsTotallyComplex K] : ∃ N : ℕ, 0 < N ∧ ∀ l₀ : CP K → ℤ, ∃ (χ : Hecke K) (t : CP K → ℝ),
    χ.cusp.Unitary ∧ ∀ w (z : ℂˣ), (χ.co w z : ℂ) = chC (N * l₀ w) (t w * Complex.I) z := by
  refine ⟨Nat.card (torsion K), Nat.card_pos, fun l₀ => ?_⟩
  let N := Nat.card (torsion K)
  let k : CP K → ℤ := fun w => N * l₀ w
  let h : (𝓞 K)ˣ →* ℂˣ := ((cc k 0).comp (integerUnitsToIdeles K))⁻¹
  have hv : ∀ u, (h u : ℂ) = (cc k 0 (integerUnitsToIdeles K u) : ℂ)⁻¹ := fun u => by
    show ((cc k 0 (integerUnitsToIdeles K u))⁻¹ : ℂˣ).val = _
    rw [Units.val_inv_eq_inv_val]
  have hn : ∀ u, ‖(h u : ℂ)‖ = 1 := fun u => by rw [hv, norm_inv, norm_complexPlacesCharacter_zero_eq_one, inv_one]
  have ht : ∀ u ∈ torsion K, h u = 1 := fun u hu => by
    have e : integerUnitsToIdeles K u ^ N = 1 := by
      rw [← map_pow]
      have : (⟨u, hu⟩ : torsion K) ^ N = 1 := pow_card_eq_one'
      rw [show u ^ N = 1 from congrArg Subtype.val this, map_one]
    have e1 : cc k 0 (integerUnitsToIdeles K u) = cc l₀ 0 (integerUnitsToIdeles K u) ^ N := Units.ext (by
      rw [Units.val_pow_eq_pow_val, cc_val, cc_val, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun w _ => complexCharacter_natMul_eq_pow _ _ (Units.ne_zero _))
    show (cc k 0 (integerUnitsToIdeles K u))⁻¹ = 1
    rw [e1, ← map_pow, e, map_one, inv_one]
  obtain ⟨t, ht'⟩ := unit_char h hn ht
  let tc : CP K → ℝ := fun w => t w.1
  let c : IdeleGroup₃ K →* ℂˣ := cc k fun w => tc w * Complex.I
  have E : ∀ u, ∏ w, chC 0 (tc w * Complex.I) ((integerUnitsToIdeles K u).1.2 w : ℂ) = (h u : ℂ) := fun u => by
    rw [ht' u, ← Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun w => IsTotallyComplex.isComplex w))
      (fun w : CP K => t w.1 * ((w.1.mult : ℝ) * Real.log (w.1 (u : K)))) _ fun w => rfl]
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [Loc.complexChar_eq_zpow_mul_exp _ _ (Units.ne_zero _), norm_integerUnitsToIdeles_complex, InfinitePlace.mult_isComplex w]
    simp only [zpow_zero, one_mul]
    congr 1; push_cast; ring
  have cu : ∀ u, c (integerUnitsToIdeles K u) = 1 := fun u => Units.ext (by
    have : (c (integerUnitsToIdeles K u) : ℂ) = (cc k 0 (integerUnitsToIdeles K u) : ℂ) * h u := by
      rw [← E, cc_val, cc_val, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Loc.chC_mul _ _ _ _ (Units.ne_zero _)]
      simp [tc, k]
    rw [this, hv, mul_inv_cancel₀ (Units.ne_zero _)]; rfl)
  obtain ⟨χ, c1, c2, c3⟩ := extend_char (A := IdeleGroup₃ K) ((IntegralFiniteAdeleUnits K).comap (MonoidHom.snd _ _)) (principalIdele₂ K).range
    (isOpen_integralFiniteAdeleUnits.preimage continuous_snd) (c.comp (Subgroup.subtype _))
    ((cc_cont _ _).comp continuous_subtype_val) fun u ⟨a, ha⟩ => by
      have hu : (principalIdele₂ K a).2 ∈ IntegralFiniteAdeleUnits K := by rw [ha]; exact u.2
      obtain ⟨p, hp⟩ := LocalHarmonicAnalysis.Red.int_of (x := a.val) hu.1
      obtain ⟨q, hq⟩ := LocalHarmonicAnalysis.Red.int_of (x := a⁻¹.val) hu.2
      have e : p * q = 1 := RingOfIntegers.ext (by simp [hp, hq])
      have e' : integerUnitsToIdeles K (Units.mkOfMulEqOne p q e) = u.1 := by
        rw [← ha]
        exact congrArg (principalIdele₂ K) (Units.ext hp)
      show c u.1 = 1
      rw [← e', cu]
  have c4 : ∀ x : IdeleGroup₃ K, x.2 = 1 → χ x = c x := fun x hx => c3 ⟨x, show x.2 ∈ IntegralFiniteAdeleUnits K from hx ▸ one_mem _⟩
  refine ⟨⟨χ, c1, fun a => c2 _ ⟨a, rfl⟩⟩, tc, Hecke.unitary_of _ ?_, fun w z => ?_⟩
  · show ‖(χ (aI 1) : ℂ)‖ = 1
    rw [c4 _ rfl]
    exact cc_norm k tc _
  · show (χ ((1, Pi.mulSingle w z), 1) : ℂ) = _
    rw [c4 _ rfl, cc_val]
    refine (Finset.prod_eq_single w (fun w' _ e => ?_) (by simp)).trans ?_
    · simp [Pi.mulSingle_eq_of_ne e, chC]
    · simp [k, N]
end RankinSelbergTheory.HeckeCharacterWeights₂
end
end
