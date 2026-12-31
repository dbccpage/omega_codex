import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.MatrixIntegrality
import Gln.Functoriality.SmallRank.PadicGroups.Characters.LinearIndependence
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open UnitaryTraceFormula.UltrametricIntegralMatrices (gB nu)
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N a b : ℕ}
instance instB : BorelSpace (GLv (Fin N) w) := ⟨rfl⟩
instance instLocalGroupGL : SimpleTraceFormula.LG (GLv (Fin N) w) := SimpleTraceFormula.gl_borel
instance unimodular_haar_GL : SimpleTraceFormula.IsTwoSidedHaarMeasure (SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N : Set (GLv (Fin N) w))) := SimpleTraceFormula.isTwoSidedHaarMeasure_generalLinear _
theorem characterTrace_smul_add {ρ : Rp (GLv (Fin N) w)} (ha : SymplecticTransfer.Admis ρ.π) {f f' : GLv (Fin N) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (hf' : IsLocallyConstantCompactSupport₂ f') (c : ℂ) :
    trK ρ (c • f + f') = c * trK ρ f + trK ρ f' := SimpleTraceFormula.SmoothConvolutionOperator.tr_lin SimpleTraceFormula.lGrp_GLv ha hf hf' c
theorem characterTrace_zero (ρ : Rp (GLv (Fin N) w)) (ha : SymplecticTransfer.Admis ρ.π) : trK ρ (0 : GLv (Fin N) w → ℂ) = 0 := by
  have := characterTrace_smul_add ha (SimpleTraceFormula.SmoothConvolutionOperator.isLocallyConstantCompactSupport_zero (G := GLv (Fin N) w)) SimpleTraceFormula.SmoothConvolutionOperator.isLocallyConstantCompactSupport_zero 1
  simpa using this
theorem characterTrace_smul {ρ : Rp (GLv (Fin N) w)} (ha : SymplecticTransfer.Admis ρ.π) {f : GLv (Fin N) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (c : ℂ) :
    trK ρ (c • f) = c * trK ρ f := by
  have := characterTrace_smul_add ha hf SimpleTraceFormula.SmoothConvolutionOperator.isLocallyConstantCompactSupport_zero c
  rwa [add_zero, characterTrace_zero ρ ha, add_zero] at this
theorem ind_eq (J : Subgroup (GLv (Fin N) w)) : (fun g => if g ∈ J then (1 : ℂ) else 0) = doubleCosetIndicator₄ J 1 := by
  funext g
  have : (∃ a ∈ J, ∃ b ∈ J, g = a * 1 * b) ↔ g ∈ J :=
    ⟨fun ⟨a, ha, b, hb, e⟩ => by rw [e, mul_one]; exact mul_mem ha hb, fun h => ⟨g, h, 1, one_mem _, by simp⟩⟩
  simp only [doubleCosetIndicator₄]; exact if_congr this.symm rfl rfl
theorem characterTrace_indicator_nonneg {ρ : Rp (GLv (Fin N) w)} (ha : SymplecticTransfer.Admis ρ.π) {J : Subgroup (GLv (Fin N) w)} (ho : IsOpen (J : Set (GLv (Fin N) w)))
    (hc : IsCompact (J : Set (GLv (Fin N) w))) : ∃ r : ℝ, 0 ≤ r ∧ trK ρ (fun g => if g ∈ J then 1 else 0) = r ∧
      (AutomorphicRepresentationsGL.Fixes ρ J → 0 < r) := by
  refine ⟨(SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N : Set (GLv (Fin N) w))).real J * Module.finrank ℂ (SymplecticTransfer.LB.fx ρ.π J),
    by positivity, ?_, ?_⟩
  · rw [ind_eq, trK, SimpleTraceFormula.SmoothConvolutionOperator.trR_dcf_eq_measureReal_mul_finrank ha ho hc]; push_cast; rfl
  · rintro ⟨y, h0, hy⟩
    have := SymplecticTransfer.LB.fd_adm ha ho
    have h1 : 0 < Module.finrank ℂ (SymplecticTransfer.LB.fx ρ.π J) := by
      refine Module.finrank_pos_iff.2 ?_ 
      exact ⟨⟨⟨y, hy⟩, 0, fun e => h0 (congrArg Subtype.val e)⟩⟩
    have h2 := SimpleTraceFormula.SmoothConvolutionOperator.vol_ne (μ := SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N : Set (GLv (Fin N) w))) ho hc
    have h3 : 0 < (SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N : Set (GLv (Fin N) w))).real J :=
      lt_of_le_of_ne measureReal_nonneg (fun e => h2 (by exact_mod_cast e.symm))
    exact mul_pos h3 (by exact_mod_cast h1)
theorem principalCongruenceSubgroup_mem_iff_and_conj_mem (hO : LocalOrbitalIntegralBasics) (N m : ℕ) : IsOpen (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) ∧ IsCompact (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) ∧
    (∀ g, g ∈ PrincipalCongruenceSubgroup₆ w N m ↔ g ∈ Kw w N ∧ ∀ i j, ‖(g.val - 1) i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m) ∧
    ∀ k ∈ Kw w N, ∀ g ∈ PrincipalCongruenceSubgroup₆ w N m, k * g * k⁻¹ ∈ PrincipalCongruenceSubgroup₆ w N m := by
  obtain ⟨-, -, h3, -, -, h6, -⟩ := hO E w N
  obtain ⟨o, -, c, d⟩ := h6 m
  exact ⟨o, h3.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ o) (fun g hg => ((c g).1 hg).1), c, d⟩
theorem lcc_indicator_Km (hO : LocalOrbitalIntegralBasics) (N m : ℕ) : IsLocallyConstantCompactSupport₂ (fun g : GLv (Fin N) w => if g ∈ PrincipalCongruenceSubgroup₆ w N m then (1 : ℂ) else 0) := by
  obtain ⟨o, c, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N m
  rw [ind_eq]; exact SimpleTraceFormula.SmoothConvolutionOperator.doubleCoset_locConstCompact o c
theorem conjInvariant_congruenceIndicator₂ (hO : LocalOrbitalIntegralBasics) (N m : ℕ) : IsCompactConjugationInvariant (fun g : GLv (Fin N) w => if g ∈ PrincipalCongruenceSubgroup₆ w N m then (1 : ℂ) else 0) := by
  refine ⟨lcc_indicator_Km hO N m, fun k hk x => ?_⟩
  obtain ⟨-, -, -, d⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N m
  have : k * x * k⁻¹ ∈ PrincipalCongruenceSubgroup₆ w N m ↔ x ∈ PrincipalCongruenceSubgroup₆ w N m := ⟨fun h => by
    have := d _ (inv_mem hk) _ h
    simpa [mul_assoc] using this, fun h => d k hk x h⟩
  simp [this]
theorem biInv_congruenceIndicator (N m : ℕ) : BiInv (PrincipalCongruenceSubgroup₆ w N m) (fun g : GLv (Fin N) w => if g ∈ PrincipalCongruenceSubgroup₆ w N m then (1 : ℂ) else 0) := fun k hk x => by
  simp [Subgroup.mul_mem_cancel_left _ hk, Subgroup.mul_mem_cancel_right _ hk]
theorem mem_Km_of_gB_mem_Km (hO : LocalOrbitalIntegralBasics) {m : ℕ} {x : GLv (Fin a) w} {y : GLv (Fin b) w} {n : Matrix (Fin a) (Fin b) (Fv E w)}
    (h : gB x y n ∈ PrincipalCongruenceSubgroup₆ w (a + b) m) : x ∈ PrincipalCongruenceSubgroup₆ w a m ∧ y ∈ PrincipalCongruenceSubgroup₆ w b m := by
  obtain ⟨-, -, c, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO (a + b) m
  obtain ⟨-, -, ca, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO a m
  obtain ⟨-, -, cb, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO b m
  obtain ⟨h1, h2⟩ := (c _).1 h
  obtain ⟨k1, k2, -⟩ := UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangularGL_mem_maximalCompact_iff₂.1 h1
  refine ⟨(ca _).2 ⟨k1, fun i j => ?_⟩, (cb _).2 ⟨k2, fun i j => ?_⟩⟩
  · have := h2 (Fin.castAdd b i) (Fin.castAdd b j)
    rw [Matrix.sub_apply, UnitaryTraceFormula.UltrametricIntegralMatrices.val_blockTriangularGL₂, UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangular_castAdd_castAdd₄] at this
    simpa [Matrix.sub_apply, Matrix.one_apply] using this
  · have := h2 (Fin.natAdd a i) (Fin.natAdd a j)
    rw [Matrix.sub_apply, UnitaryTraceFormula.UltrametricIntegralMatrices.val_blockTriangularGL₂, UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangular_natAdd_natAdd₄] at this
    simpa [Matrix.sub_apply, Matrix.one_apply] using this
theorem flat_one (hO : LocalOrbitalIntegralBasics) (m : ℕ) : ∃ c : ℝ, 0 < c ∧
    flat (fun g : GLv (Fin (a + b)) w => if g ∈ PrincipalCongruenceSubgroup₆ w (a + b) m then (1 : ℂ) else 0) 1 1 = c := by
  set B : Set (UnitaryTraceFormula.UltrametricIntegralMatrices.LocalMatrixSpace₂ w a b) := {n | gB (1 : GLv (Fin a) w) (1 : GLv (Fin b) w) (Matrix.of n) ∈ PrincipalCongruenceSubgroup₆ w (a + b) m} with hB
  obtain ⟨o, -, c, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO (a + b) m
  have hBo : IsOpen B := o.preimage (UnitaryTraceFormula.UltrametricIntegralMatrices.continuous_gB continuous_const continuous_const (by exact continuous_id))
  have h0 : (0 : UnitaryTraceFormula.UltrametricIntegralMatrices.LocalMatrixSpace₂ w a b) ∈ B := by
    have : gB (1 : GLv (Fin a) w) (1 : GLv (Fin b) w) (Matrix.of 0) = 1 := by
      ext1; rw [UnitaryTraceFormula.UltrametricIntegralMatrices.val_blockTriangularGL₂]; exact UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangular_one_one_zero
    show gB (1 : GLv (Fin a) w) (1 : GLv (Fin b) w) (Matrix.of 0) ∈ PrincipalCongruenceSubgroup₆ w (a + b) m
    rw [this]; exact one_mem _
  have hsub : B ⊆ {n | ‖n‖ ≤ 1} := fun n hn => by
    obtain ⟨-, -, h⟩ := UnitaryTraceFormula.UltrametricIntegralMatrices.blockTriangularGL_mem_maximalCompact_iff₂.1 ((c _).1 hn).1
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => h i j
  have hfin : nu w a b B ≠ ⊤ := ne_top_of_le_ne_top (by rw [UnitaryTraceFormula.UltrametricIntegralMatrices.nu_spec.2]; exact ENNReal.one_ne_top) (measure_mono hsub)
  have hpos : 0 < nu w a b B := hBo.measure_pos _ ⟨0, h0⟩
  refine ⟨(nu w a b).real B, ENNReal.toReal_pos hpos.ne' hfin, ?_⟩
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.flat_eq]
  have : (fun n : UnitaryTraceFormula.UltrametricIntegralMatrices.LocalMatrixSpace₂ w a b => if gB (1 : GLv (Fin a) w) (1 : GLv (Fin b) w) (Matrix.of n) ∈ PrincipalCongruenceSubgroup₆ w (a + b) m then (1 : ℂ) else 0) =
      B.indicator (fun _ => 1) := by
    funext n; simp [hB, Set.indicator]
  rw [this, integral_indicator_const _ hBo.measurableSet]
  simp
end
end UnitaryTraceFormula.IndicatorTracePositivity
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open SimpleTraceFormula.SmoothConvolutionOperator (IsLocallyConstantCompactSupport.lin IsLocallyConstantCompactSupport.left IsLocallyConstantCompactSupport.right isLocallyConstantCompactSupport_zero)
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
theorem lcc_comp_conj {f : GLv (Fin N) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (g : GLv (Fin N) w) : IsLocallyConstantCompactSupport₂ fun x => f (g⁻¹ * x * g) := by
  have := IsLocallyConstantCompactSupport.right (IsLocallyConstantCompactSupport.left hf g) g⁻¹
  simpa [mul_assoc] using this
theorem locallyConstantCompact_sum₂ {α : Type} (s : Finset α) {F : α → GLv (Fin N) w → ℂ} (h : ∀ q ∈ s, IsLocallyConstantCompactSupport₂ (F q)) : IsLocallyConstantCompactSupport₂ (∑ q ∈ s, F q) := by
  induction s using Finset.induction_on with
  | empty => simpa using isLocallyConstantCompactSupport_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have := IsLocallyConstantCompactSupport.lin (h a (by simp)) (ih fun q hq => h q (by simp [hq])) 1
    simpa using this
theorem characterTrace_sum {ρ : Rp (GLv (Fin N) w)} (ad : SymplecticTransfer.Admis ρ.π) {α : Type} (s : Finset α) {F : α → GLv (Fin N) w → ℂ}
    (h : ∀ q ∈ s, IsLocallyConstantCompactSupport₂ (F q)) : trK ρ (∑ q ∈ s, F q) = ∑ q ∈ s, trK ρ (F q) := by
  induction s using Finset.induction_on with
  | empty => simpa using characterTrace_zero ρ ad
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih fun q hq => h q (by simp [hq])]
    have := characterTrace_smul_add ad (h a (by simp)) (locallyConstantCompact_sum₂ s fun q hq => h q (by simp [hq])) 1
    simpa using this
theorem pi_gi (ρ : Rp (GLv (Fin N) w)) (g : GLv (Fin N) w) (y : ρ.Y) : ρ.π g (ρ.π g⁻¹ y) = y := by
  rw [← Module.End.mul_apply, ← map_mul]; simp
theorem rep_inv_apply_apply (ρ : Rp (GLv (Fin N) w)) (g : GLv (Fin N) w) (y : ρ.Y) : ρ.π g⁻¹ (ρ.π g y) = y := by
  rw [← Module.End.mul_apply, ← map_mul]; simp
theorem characterTrace_conj {ρ : Rp (GLv (Fin N) w)} (hs : SymplecticTransfer.Smooth ρ.π) {f : GLv (Fin N) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (g : GLv (Fin N) w) :
    trK ρ (fun x => f (g⁻¹ * x * g)) = trK ρ f := by
  have e1 := SimpleTraceFormula.SmoothConvolutionOperator.op_left (μ := SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N : Set (GLv (Fin N) w))) hs hf g
  have e2 := SimpleTraceFormula.SmoothConvolutionOperator.op_right (μ := SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N : Set (GLv (Fin N) w))) hs (IsLocallyConstantCompactSupport.left hf g) g⁻¹
  have e3 : (fun x => f (g⁻¹ * x * g)) = fun x => (fun x => f (g⁻¹ * x)) (x * g⁻¹⁻¹) := by
    funext x; simp [mul_assoc]
  rw [trK, trK, SimpleTraceFormula.trR, SimpleTraceFormula.trR, e3, e2, e1]
  refine SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_conj (LinearEquiv.ofLinearMap (ρ.π g⁻¹) (ρ.π g) (LinearMap.ext fun y => rep_inv_apply_apply ρ g y) (LinearMap.ext fun y => pi_gi ρ g y)) fun x => ?_
  show ρ.π g⁻¹ ((ρ.π g * SimpleTraceFormula.opR _ ρ f * ρ.π g⁻¹) x) = SimpleTraceFormula.opR _ ρ f (ρ.π g⁻¹ x)
  simp only [Module.End.mul_apply, rep_inv_apply_apply]
abbrev CompactCosetSpace (J : Subgroup (GLv (Fin N) w)) : Type := (Kw w N) ⧸ J.subgroupOf (Kw w N)
def compactCosetRepresentative {J : Subgroup (GLv (Fin N) w)} (q : CompactCosetSpace J) : GLv (Fin N) w := (Quotient.out q : Kw w N).1
def avg (J : Subgroup (GLv (Fin N) w)) (f : GLv (Fin N) w → ℂ) (x : GLv (Fin N) w) : ℂ :=
  ((Nat.card (CompactCosetSpace J) : ℂ))⁻¹ * ∑ᶠ q : CompactCosetSpace J, f ((compactCosetRepresentative q)⁻¹ * x * compactCosetRepresentative q)
theorem finite_KQ_of_isOpen (hO : LocalOrbitalIntegralBasics) {J : Subgroup (GLv (Fin N) w)} (ho : IsOpen (J : Set (GLv (Fin N) w))) : Finite (CompactCosetSpace J) := by
  obtain ⟨-, -, h3, -⟩ := hO E w N
  have : CompactSpace (Kw w N) := isCompact_iff_compactSpace.1 h3
  exact Subgroup.quotient_finite_of_isOpen _ (ho.preimage continuous_subtype_val)
variable {J : Subgroup (GLv (Fin N) w)} {f : GLv (Fin N) w → ℂ}
theorem avg_eq [Fintype (CompactCosetSpace J)] : avg J f = ((Nat.card (CompactCosetSpace J) : ℂ))⁻¹ • ∑ q : CompactCosetSpace J, fun x => f ((compactCosetRepresentative q)⁻¹ * x * compactCosetRepresentative q) := by
  funext x
  simp only [avg, finsum_eq_sum_of_fintype, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
theorem lcc_avg_of_isOpen (hO : LocalOrbitalIntegralBasics) (ho : IsOpen (J : Set (GLv (Fin N) w))) (hf : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ (avg J f) := by
  have := finite_KQ_of_isOpen hO ho
  letI := Fintype.ofFinite (CompactCosetSpace J)
  rw [avg_eq]
  have := IsLocallyConstantCompactSupport.lin (locallyConstantCompact_sum₂ (Finset.univ : Finset (CompactCosetSpace J)) (F := fun q x => f ((compactCosetRepresentative q)⁻¹ * x * compactCosetRepresentative q))
    fun q _ => lcc_comp_conj hf _) isLocallyConstantCompactSupport_zero ((Nat.card (CompactCosetSpace J) : ℂ))⁻¹
  simpa using this
theorem apply_conj_oq_mk_eq (hb : ∀ j ∈ J, ∀ x, f (j⁻¹ * x * j) = f x) (κ : Kw w N) (x) :
    f ((compactCosetRepresentative (κ : CompactCosetSpace J))⁻¹ * x * compactCosetRepresentative (κ : CompactCosetSpace J)) = f ((κ : GLv (Fin N) w)⁻¹ * x * κ) := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf (Kw w N)) κ
  have e' : compactCosetRepresentative (κ : CompactCosetSpace J) = (κ : GLv (Fin N) w) * ((h : Kw w N) : GLv (Fin N) w) := by
    simp only [compactCosetRepresentative]; rw [e]; rfl
  have hj : ((h : Kw w N) : GLv (Fin N) w) ∈ J := h.2
  rw [e', ← hb _ hj ((κ : GLv (Fin N) w)⁻¹ * x * κ)]
  congr 1
  simp [mul_assoc]
theorem conjInvariant_avg (hO : LocalOrbitalIntegralBasics) (ho : IsOpen (J : Set (GLv (Fin N) w))) (hf : IsLocallyConstantCompactSupport₂ f) (hb : ∀ j ∈ J, ∀ x, f (j⁻¹ * x * j) = f x) :
    IsCompactConjugationInvariant (avg J f) := by
  refine ⟨lcc_avg_of_isOpen hO ho hf, fun k hk x => ?_⟩
  simp only [avg]
  congr 1
  have := finsum_comp_equiv (f := fun q : CompactCosetSpace J => f ((compactCosetRepresentative q)⁻¹ * x * compactCosetRepresentative q)) (MulAction.toPerm (⟨k, hk⟩⁻¹ : Kw w N) : Equiv.Perm (CompactCosetSpace J))
  rw [← this]
  refine finsum_congr fun q => ?_
  obtain ⟨κ, rfl⟩ := QuotientGroup.mk_surjective q
  have e2 : (MulAction.toPerm (⟨k, hk⟩⁻¹ : Kw w N) : Equiv.Perm (CompactCosetSpace J)) (κ : CompactCosetSpace J) = (((⟨k, hk⟩⁻¹ * κ : Kw w N)) : CompactCosetSpace J) := rfl
  rw [e2, apply_conj_oq_mk_eq hb, apply_conj_oq_mk_eq hb]
  congr 1
  simp [mul_assoc]
theorem characterTrace_avg (hO : LocalOrbitalIntegralBasics) (ho : IsOpen (J : Set (GLv (Fin N) w))) (hf : IsLocallyConstantCompactSupport₂ f) {ρ : Rp (GLv (Fin N) w)} (ad : SymplecticTransfer.Admis ρ.π) :
    trK ρ (avg J f) = trK ρ f := by
  have := finite_KQ_of_isOpen hO ho
  letI := Fintype.ofFinite (CompactCosetSpace J)
  have l : IsLocallyConstantCompactSupport₂ (∑ q : CompactCosetSpace J, fun x => f ((compactCosetRepresentative q)⁻¹ * x * compactCosetRepresentative q)) := locallyConstantCompact_sum₂ _ fun q _ => lcc_comp_conj hf _
  rw [avg_eq, characterTrace_smul ad l, characterTrace_sum ad _ fun q _ => lcc_comp_conj hf _]
  simp only [characterTrace_conj ad.1 hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
theorem avg_bi {L : Subgroup (GLv (Fin N) w)} (hn : ∀ k ∈ Kw w N, ∀ g ∈ L, k * g * k⁻¹ ∈ L) (hf : BiInv L f) : BiInv L (avg J f) := fun l hl x => by
  have hq : ∀ q : CompactCosetSpace J, compactCosetRepresentative q ∈ Kw w N := fun q => (Quotient.out q : Kw w N).2
  constructor
  · simp only [avg]
    congr 1
    refine finsum_congr fun q => ?_
    rw [show (compactCosetRepresentative q)⁻¹ * (l * x) * compactCosetRepresentative q = ((compactCosetRepresentative q)⁻¹ * l * (compactCosetRepresentative q)⁻¹⁻¹) * ((compactCosetRepresentative q)⁻¹ * x * compactCosetRepresentative q) by group]
    exact (hf _ (hn _ (inv_mem (hq q)) _ hl) _).1
  · simp only [avg]
    congr 1
    refine finsum_congr fun q => ?_
    rw [show (compactCosetRepresentative q)⁻¹ * (x * l) * compactCosetRepresentative q = ((compactCosetRepresentative q)⁻¹ * x * compactCosetRepresentative q) * ((compactCosetRepresentative q)⁻¹ * l * (compactCosetRepresentative q)⁻¹⁻¹) by group]
    exact (hf _ (hn _ (inv_mem (hq q)) _ hl) _).2
theorem avg_reg (hO : LocalOrbitalIntegralBasics) (ho : IsOpen (J : Set (GLv (Fin N) w))) (hf : SupportedOnRegularSemisimple f) : SupportedOnRegularSemisimple (avg J f) := fun x hx => by
  have := finite_KQ_of_isOpen hO ho
  letI := Fintype.ofFinite (CompactCosetSpace J)
  have : ∃ q : CompactCosetSpace J, f ((compactCosetRepresentative q)⁻¹ * x * compactCosetRepresentative q) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx (by simp [avg, hc])
  obtain ⟨q, hq⟩ := this
  have := hf _ hq
  have e : ((compactCosetRepresentative q)⁻¹ * x * compactCosetRepresentative q).val.charpoly = x.val.charpoly := by
    have := Matrix.charpoly_units_conj (compactCosetRepresentative q)⁻¹ x.val
    simpa using this
  rwa [e] at this
theorem ex_avg (hO : LocalOrbitalIntegralBasics) (hf : IsLocallyConstantCompactSupport₂ f) : ∃ f', IsCompactConjugationInvariant f' ∧ ∀ ρ : Rp (GLv (Fin N) w), SymplecticTransfer.Admis ρ.π → trK ρ f' = trK ρ f := by
  obtain ⟨-, -, -, -, -, h6, h7, -⟩ := hO E w N
  obtain ⟨m, hm⟩ := h7 f hf
  refine ⟨avg (PrincipalCongruenceSubgroup₆ w N m) f, conjInvariant_avg hO (h6 m).1 hf fun j hj x => ?_, fun ρ ad => characterTrace_avg hO (h6 m).1 hf ad⟩
  rw [(hm j hj _).2, (hm _ (inv_mem hj) _).1]
end
section one
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
def repIsoSetoid {ι : Type} (σ : ι → Rp (GLv (Fin N) w)) : Setoid ι where
  r i j := AutomorphicRepresentationsGL.IsIsomorphicRep (σ i) (σ j)
  iseqv := ⟨fun i => ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩, fun ⟨e, h⟩ => ⟨e.symm, fun g y => e.injective (by simp [h])⟩,
    fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e.trans e', fun g y => by simp [h, h']⟩⟩
theorem one_place (hO : LocalOrbitalIntegralBasics) {ι : Type} [Fintype ι] (c : ι → ℂ) (σ : ι → Rp (GLv (Fin N) w)) (g : ∀ i, (σ i).Good)
    (h : ∀ f, IsCompactConjugationInvariant f → ∑ i, c i * trK (σ i) f = 0) (i₀ : ι) : ∑ i with AutomorphicRepresentationsGL.IsIsomorphicRep (σ i) (σ i₀), c i = 0 := by
  have ad := fun i => SimpleTraceFormula.adm_gl (g i)
  let Q := Quotient (repIsoSetoid σ)
  let r : Q → Rp (GLv (Fin N) w) := fun q => σ q.out
  let C : Q → ℂ := fun q => ∑ i with (Quotient.mk (repIsoSetoid σ) i) = q, c i
  have hr : ∀ (i) (f : GLv (Fin N) w → ℂ), IsLocallyConstantCompactSupport₂ f → trK (σ i) f = trK (r (Quotient.mk (repIsoSetoid σ) i)) f := fun i f hf =>
    SimpleTraceFormula.SmoothConvolutionOperator.tr_iso (ad i).1 (Setoid.symm' (repIsoSetoid σ) (Quotient.mk_out (s := repIsoSetoid σ) i)) hf
  have key : ∀ f, IsLocallyConstantCompactSupport₂ f → ∑ q, C q * SimpleTraceFormula.trR (SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N : Set (GLv (Fin N) w))) (r q) f = 0 := fun f hf => by
    obtain ⟨f', c', e⟩ := ex_avg hO hf
    have := h f' c'
    simp only [e _ (ad _)] at this
    rw [← this, ← Finset.sum_fiberwise (s := Finset.univ) (g := fun i => Quotient.mk (repIsoSetoid σ) i)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : Quotient.mk (repIsoSetoid σ) i = q := (Finset.mem_filter.1 hi).2
    rw [hr i f hf, this]; rfl
  have := SimpleTraceFormula.ind _ (SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (Kw w N : Set (GLv (Fin N) w))) SimpleTraceFormula.lGrp_GLv Q r C (fun q => ⟨g _, ad _⟩) (fun k k' e => by
    have : Quotient.mk (repIsoSetoid σ) (Quotient.out k) = Quotient.mk (repIsoSetoid σ) (Quotient.out k') := Quotient.sound e
    simpa using this) key
  have e : C (Quotient.mk (repIsoSetoid σ) i₀) = 0 := congrFun this (Quotient.mk (repIsoSetoid σ) i₀)
  refine Eq.trans ?_ e
  refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩
end one
section many
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
theorem many (hO : LocalOrbitalIntegralBasics) (S : Finset (Pl E)) : ∀ {ι : Type} [Fintype ι] (z : ι → ℂ) (σ : ι → ∀ w : Pl E, Rp (GLv (Fin N) w)),
    (∀ i, ∀ w ∈ S, (σ i w).Good) → (∀ f : ∀ w : Pl E, GLv (Fin N) w → ℂ, (∀ w, IsCompactConjugationInvariant (f w)) → ∑ i, z i * ∏ w ∈ S, trK (σ i w) (f w) = 0) →
    ∀ i₀, ∑ i with ∀ w ∈ S, AutomorphicRepresentationsGL.IsIsomorphicRep (σ i w) (σ i₀ w), z i = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ z σ _ h i₀
    have c0 : ∀ w : Pl E, IsCompactConjugationInvariant (0 : GLv (Fin N) w → ℂ) := fun w => ⟨isLocallyConstantCompactSupport_zero, fun _ _ _ => rfl⟩
    simpa using h (fun w => 0) c0
  | insert u S hu ih =>
    intro ι _ z σ g h i₀
    have step := ih (fun i => if AutomorphicRepresentationsGL.IsIsomorphicRep (σ i u) (σ i₀ u) then z i else 0) σ (fun i w hw => g i w (by simp [hw])) (fun f cf => by
      have := one_place hO (fun i => z i * ∏ w ∈ S, trK (σ i w) (f w)) (fun i => σ i u) (fun i => g i u (by simp)) (fun φ cφ => by
        have := h (Function.update f u φ) (fun w => by
          by_cases e : w = u
          · subst e; simpa using cφ
          · simpa [Function.update_of_ne e] using cf w)
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e : ∏ w ∈ S, trK (σ i w) (Function.update f u φ w) = ∏ w ∈ S, trK (σ i w) (f w) :=
          Finset.prod_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hu)]
        rw [Finset.prod_insert hu, Function.update_self, e]
        ring) i₀
      refine Eq.trans ?_ this
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp) i₀
    rw [Finset.sum_filter] at step
    refine Eq.trans ?_ step
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.forall_mem_insert]
    by_cases a : AutomorphicRepresentationsGL.IsIsomorphicRep (σ i u) (σ i₀ u) <;> by_cases b : ∀ w ∈ S, AutomorphicRepresentationsGL.IsIsomorphicRep (σ i w) (σ i₀ w) <;> simp [a, b]
end many
end UnitaryTraceFormula.IndicatorTracePositivity
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open UnitaryTraceFormula.UltrametricIntegralMatrices (gB nu)
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.IndicatorTracePositivity
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
theorem leviTransfer_one_one (μ : AutomorphicRepresentationsGL.Hecke E) (f : GLv (Fin (a + b)) w → ℂ) : leviTransfer μ f 1 1 = flat f 1 1 := by
  simp [leviTransfer]
theorem trf_indicator_Km_eq_mul_indicator (hO : LocalOrbitalIntegralBasics) (hT : TestFunctionTransfer) (μ : AutomorphicRepresentationsGL.Hecke E) : ∃ m₀, ∀ m ≥ m₀, ∃ c : ℝ, 0 < c ∧ ∀ x y,
    leviTransfer μ (fun g : GLv (Fin (a + b)) w => if g ∈ PrincipalCongruenceSubgroup₆ w (a + b) m then (1 : ℂ) else 0) x y =
      c * (if x ∈ PrincipalCongruenceSubgroup₆ w a m then 1 else 0) * (if y ∈ PrincipalCongruenceSubgroup₆ w b m then 1 else 0) := by
  obtain ⟨m₀, h⟩ := (hT hO E w a b μ).2.1
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨h1, h2⟩ := h m hm _ (conjInvariant_congruenceIndicator₂ hO _ m) (biInv_congruenceIndicator _ m)
  obtain ⟨c, c0, hc⟩ := flat_one (w := w) (a := a) (b := b) hO m
  refine ⟨c, c0, fun x y => ?_⟩
  by_cases hx : x ∈ PrincipalCongruenceSubgroup₆ w a m
  · by_cases hy : y ∈ PrincipalCongruenceSubgroup₆ w b m
    · have e1 := (h1 y x hx 1).1
      have e2 := (h2 1 y hy 1).1
      simp only [mul_one] at e1 e2
      rw [e1, e2, leviTransfer_one_one, hc]
      simp [hx, hy]
    · have : flat (fun g : GLv (Fin (a + b)) w => if g ∈ PrincipalCongruenceSubgroup₆ w (a + b) m then (1 : ℂ) else 0) x y = 0 := by
        by_contra h0
        obtain ⟨n, hn⟩ := UnitaryTraceFormula.UltrametricIntegralMatrices.flat_supp h0
        exact hy (mem_Km_of_gB_mem_Km hO (of_not_not fun z => hn (if_neg z))).2
      simp [leviTransfer, this, hy]
  · have : flat (fun g : GLv (Fin (a + b)) w => if g ∈ PrincipalCongruenceSubgroup₆ w (a + b) m then (1 : ℂ) else 0) x y = 0 := by
      by_contra h0
      obtain ⟨n, hn⟩ := UnitaryTraceFormula.UltrametricIntegralMatrices.flat_supp h0
      exact hx (mem_Km_of_gB_mem_Km hO (of_not_not fun z => hn (if_neg z))).1
    simp [leviTransfer, this, hx]
theorem pos_tr (hO : LocalOrbitalIntegralBasics) (hT : TestFunctionTransfer) (μ : AutomorphicRepresentationsGL.Hecke E) : ∃ m₀, ∀ m ≥ m₀, ∀ (ρ : Rp (GLv (Fin a) w)) (ρ' : Rp (GLv (Fin b) w)),
    ρ.Good → ρ'.Good → ∃ r : ℝ, 0 ≤ r ∧
    trK ρ (fun x => trK ρ' fun y => leviTransfer μ (fun g => if g ∈ PrincipalCongruenceSubgroup₆ w (a + b) m then 1 else 0) x y) = r ∧
    (AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ w a m) → AutomorphicRepresentationsGL.Fixes ρ' (PrincipalCongruenceSubgroup₆ w b m) → 0 < r) := by
  obtain ⟨m₀, h⟩ := trf_indicator_Km_eq_mul_indicator (w := w) (a := a) (b := b) hO hT μ
  refine ⟨m₀, fun m hm ρ ρ' g g' => ?_⟩
  obtain ⟨c, c0, hc⟩ := h m hm
  have ad := SimpleTraceFormula.adm_gl g
  have ad' := SimpleTraceFormula.adm_gl g'
  obtain ⟨o, k, -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO a m
  obtain ⟨o', k', -⟩ := principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO b m
  obtain ⟨r, r0, e, f⟩ := characterTrace_indicator_nonneg ad o k
  obtain ⟨r', r0', e', f'⟩ := characterTrace_indicator_nonneg ad' o' k'
  have i1 : ∀ x, (trK ρ' fun y => leviTransfer μ (fun g => if g ∈ PrincipalCongruenceSubgroup₆ w (a + b) m then 1 else 0) x y) =
      (c * (if x ∈ PrincipalCongruenceSubgroup₆ w a m then 1 else 0)) * r' := fun x => by
    rw [← e', ← characterTrace_smul ad' (lcc_indicator_Km hO b m)]
    congr 1
    funext y
    simp only [hc, Pi.smul_apply, smul_eq_mul]
  have i2 : (fun x => trK ρ' fun y => leviTransfer μ (fun g => if g ∈ PrincipalCongruenceSubgroup₆ w (a + b) m then 1 else 0) x y) =
      ((c * r' : ℝ) : ℂ) • fun x : GLv (Fin a) w => if x ∈ PrincipalCongruenceSubgroup₆ w a m then (1 : ℂ) else 0 := by
    funext x
    rw [i1]
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  refine ⟨c * r' * r, by positivity, ?_, fun u u' => mul_pos (mul_pos c0 (f' u')) (f u)⟩
  rw [i2, characterTrace_smul ad (lcc_indicator_Km hO a m), e]
  push_cast; ring
end
theorem exp_coef (s : Finset ℂ) (c : ℂ → ℂ) (h0 : ∀ z ∈ s, z ≠ 0) (h : ∀ k : ℕ, ∑ z ∈ s, c z * z ^ (k + 1) = 0) :
    ∀ z ∈ s, c z = 0 := by
  intro z₀ hz
  set p : ℂ[X] := X * ∏ z ∈ s.erase z₀, (X - C z) with hp
  have e : ∑ z ∈ s, c z * p.eval z = 0 := by
    have : ∀ z ∈ s, c z * p.eval z = ∑ j ∈ Finset.range p.natDegree, p.coeff (j + 1) * (c z * z ^ (j + 1)) := fun z _ => by
      have q0 : p.coeff 0 = 0 := by simp [hp, coeff_zero_eq_eval_zero]
      rw [eval_eq_sum_range, Finset.sum_range_succ', q0]
      simp only [zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, h, mul_zero]
  rw [Finset.sum_eq_single_of_mem z₀ hz] at e
  · refine (mul_eq_zero.1 e).resolve_right ?_
    simp only [hp, eval_mul, eval_X, eval_prod, eval_sub, eval_C]
    exact mul_ne_zero (h0 _ hz) (Finset.prod_ne_zero_iff.2 fun z hz' => sub_ne_zero.2 (Finset.ne_of_mem_erase hz').symm)
  · intro z hz' hne
    have : p.eval z = 0 := by
      simp only [hp, eval_mul, eval_X, eval_prod, eval_sub, eval_C]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hz'⟩) (sub_self _))
    rw [this, mul_zero]
theorem exp_pos {ι : Type} (s : Finset ι) (r : ι → ℝ) (Z : ι → Multiset ℂ) (h : ∀ i ∈ s, 0 ≤ r i ∧ 0 ∉ Z i)
    (h' : ∀ k : ℕ, ∑ i ∈ s, (r i : ℂ) * ((Z i).map (· ^ (k + 1))).sum = 0) : ∀ i ∈ s, r i = 0 ∨ Z i = 0 := by
  set D : Finset ℂ := s.biUnion fun i => (Z i).toFinset with hD
  set c : ℂ → ℝ := fun z => ∑ i ∈ s, r i * (Z i).count z with hc
  have e1 : ∀ (i) (k : ℕ), i ∈ s → ((Z i).map (· ^ (k + 1))).sum = ∑ z ∈ D, ((Z i).count z : ℂ) * z ^ (k + 1) := fun i k hi => by
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    refine Finset.sum_subset (Finset.subset_biUnion_of_mem (fun i => (Z i).toFinset) hi) fun z _ hz => ?_
    rw [Multiset.count_eq_zero_of_notMem (by simpa using hz)]; simp
  have e2 : ∀ z ∈ D, ((c z : ℝ) : ℂ) = 0 := by
    refine exp_coef D _ ?_ fun k => ?_
    · intro z hz e
      obtain ⟨i, hi, hz'⟩ := Finset.mem_biUnion.1 hz
      exact (h i hi).2 (by simpa [e] using hz')
    · have := h' k
      rw [Finset.sum_congr rfl fun i hi => by rw [e1 i k hi], ] at this
      simp only [Finset.mul_sum] at this
      rw [Finset.sum_comm] at this
      rw [← this]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [hc]; push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
  intro i hi
  by_contra hn
  push Not at hn
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hn.2
  have hzD : z ∈ D := Finset.mem_biUnion.2 ⟨i, hi, by simpa using hz⟩
  have e3 : c z = 0 := by exact_mod_cast e2 z hzD
  have e4 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (h j hj).1 (Nat.cast_nonneg _)).1 e3 i hi
  rcases mul_eq_zero.1 e4 with e | e
  · exact hn.1 e
  · exact (Multiset.count_pos.2 hz).ne' (by exact_mod_cast e)
end UnitaryTraceFormula.IndicatorTracePositivity
end
end
