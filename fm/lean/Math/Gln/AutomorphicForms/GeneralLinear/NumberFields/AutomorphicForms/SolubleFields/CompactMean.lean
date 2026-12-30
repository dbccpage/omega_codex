import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology
noncomputable section
namespace GeneralLinearForms.OneLevel.Span
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS
open GeneralLinearForms.Proofs₂.LevelAveraging (tw near_of)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem lvl (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (X : Subgroup (G k m)) (hX : IsCompact (X : Set (G k m))) (M M₀ : (Ad k)ˣ)
    (hfin : ∀ x ∈ X, glInfiniteComponent x = 1 ∧ ∀ v, ‖pv v M₀.val‖ = 1 → gv v x ∈ KO v m) :
    ∃ (K : Subgroup (G k m)) (S : Finset (Pl k)), K ≤ X ∧ K.relIndex X ≠ 0 ∧
      (∀ y ∈ K, Near Set.univ 0 M y ∧ Near Set.univ 0 M₀ y) ∧ ∀ v ∉ S, ‖pv v M.val‖ = 1 ∧ ‖pv v M₀.val‖ = 1 := by
  have hf : {v : Pl k | ¬ (‖pv v M.val‖ = 1 ∧ ‖pv v M₀.val‖ = 1)}.Finite :=
    (GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation.norm_unit_ae Bs M).and (GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation.norm_unit_ae Bs M₀)
  set S := hf.toFinset
  have hS : ∀ v ∉ S, ‖pv v M.val‖ = 1 ∧ ‖pv v M₀.val‖ = 1 := fun v hv => by
    by_contra h
    exact hv (hf.mem_toFinset.2 h)
  have hne : ∀ (N : (Ad k)ˣ) (v : Pl k), pv v N.val ≠ 0 := fun N v => (N.isUnit.map (pv v)).ne_zero
  let L : ∀ v : Pl k, Subgroup (GL (Fin m) (v.adicCompletion k)) := fun v => KlS Bs C v (pv v M.val) ⊓ KlS Bs C v (pv v M₀.val)
  refine ⟨(⨅ v : S, (L v.1).comap (gv v.1)) ⊓ X, S, inf_le_right, ?_, fun y hy => ?_, hS⟩
  · rw [Subgroup.inf_relIndex_right]
    refine Subgroup.relIndex_iInf_ne_zero fun v => ?_
    have : CompactSpace X := isCompact_iff_compactSpace.1 hX
    have o : IsOpen ((((L v.1).comap (gv v.1)).subgroupOf X : Subgroup X) : Set X) :=
      (((isOpen_congruenceSubgroup₄ Bs C v.1 (hne M v.1)).inter (isOpen_congruenceSubgroup₄ Bs C v.1 (hne M₀ v.1))).preimage (C.cont.2.2 v.1)).preimage continuous_subtype_val
    have := Subgroup.quotient_finite_of_isOpen _ o
    exact (Subgroup.finiteIndex_of_finite_quotient (H := ((L v.1).comap (gv v.1)).subgroupOf X)).index_ne_zero
  · obtain ⟨h1, h2⟩ := hfin y hy.2
    have h3 : ∀ v ∈ S, gv v y ∈ L v := fun v hv => (Subgroup.mem_iInf.1 hy.1) ⟨v, hv⟩
    have h4 : ∀ v, gv v y ∈ KO v m := fun v => if hv : v ∈ S then (h3 v hv).1.1 else h2 v (hS v hv).2
    exact ⟨near_of Bs C S M (fun v hv => (hS v hv).1) y h1 h4 fun v hv => (h3 v hv).1.2,
      near_of Bs C S M₀ (fun v hv => (hS v hv).2) y h1 h4 fun v hv => (h3 v hv).2.2⟩

theorem cut (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hS : ∀ v ∉ S, ‖pv v M.val‖ = 1) (x : G k m) (h1 : glInfiniteComponent x = 1)
    (h2 : ∀ v ∉ S, gv v x ∈ KO v m) : ∃ z : G k m, Near Set.univ 0 M z ∧ IsTrivialOffPlaces S (x * z) := by
  have hko : ∀ v : Pl k, (if v ∈ S then 1 else (gv v x)⁻¹) ∈ KO v m := fun v => by
    split_ifs with hv
    · exact one_mem _
    · exact inv_mem (h2 v hv)
  obtain ⟨z, z1, z2⟩ := C.ex 1 (fun v => if v ∈ S then 1 else (gv v x)⁻¹) (Eventually.of_forall hko)
  refine ⟨z, near_of Bs C S M hS z z1 (fun v => by rw [z2]; exact hko v) fun v hv a b => by rw [z2, ite_eq_left hv]; simp,
    by rw [map_mul, h1, z1, one_mul], fun v hv => ?_⟩
  rw [map_mul, z2, ite_eq_right fun h => hv (Finset.mem_coe.2 h), mul_inv_cancel]

theorem mean [AdeleTopologyProperties k] (f : Form k) (D : G k f.n → ℂ) (X : Subgroup (G k f.n)) (χ : G k f.n → ℂ) (M₀ : (Ad k)ˣ) (φ : G k f.n → ℂ) (a b : ℝ)
    (hX : IsCompact (X : Set (G k f.n))) (hfin : ∀ x ∈ X, glInfiniteComponent x = 1 ∧ ∀ v, ‖pv v M₀.val‖ = 1 → gv v x ∈ KO v f.n)
    (hlev : ∀ y, Near Set.univ 0 M₀ y → y ∈ X ∧ χ y = 1) (hm : ∀ x ∈ X, ‖χ x‖ = 1 ∧ lnd x = 0 ∧ ∀ y ∈ X, χ (x * y) = χ x * χ y)
    (hD : Continuous D) (hQ : IsInvariantRationalUnipotentFromRow f.n D) (hLI : IntegrableOnDetBands D) (hE : Ety X χ D) (hc : InCuspidalClass f φ) (hbd : bd (fun h => D h * φ h) a b ≠ 0) :
    ∃ φ', InCuspidalClass f φ' ∧ Lev Set.univ M₀ φ' ∧ Ety X (fun x => (χ x)⁻¹) φ' ∧ bd (fun h => D h * φ' h) a b ≠ 0 := by
  have hB := s_converseTheoremPreliminaries_St_base
  have Bs := hB.bas k
  have C := hB.cmp k f.n
  have hO := hB.om k f.n
  obtain ⟨hφ, -, M, -, hLev⟩ := id hc
  obtain ⟨K, S, hKX, hrel, hK, hS⟩ := lvl Bs C X hX M M₀ hfin
  obtain ⟨ι, _, hne, ρ, hρ, htw⟩ := tw X K hrel χ (fun x hx => (hm x hx).2.2) hKX (fun y hy => (hlev y (hK y hy).2).2)
    (fun x hx h => by have := (hm x hx).1; rw [h, norm_zero] at this; exact zero_ne_one this) φ
    (fun y hy g => hLev y g (hK y hy).1)
  have hEt : Ety X (fun x => (χ x)⁻¹) (fun g => ∑ i, χ (ρ i) * φ (g * ρ i)) := fun x hx g => htw x hx g
  have hl : ∀ i, lnd (ρ i) = 0 := fun i => (hm _ (hρ i)).2.1
  have hb : bd (fun h => D h * ∑ i, χ (ρ i) * φ (h * ρ i)) a b = (Fintype.card ι : ℂ) * bd (fun h => D h * φ h) a b := by
    unfold bd
    have e : ∀ h, D h * ∑ i, χ (ρ i) * φ (h * ρ i) = ∑ i, χ (ρ i) * (D h * φ (h * ρ i)) := fun h => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun i _ => (GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.itg _ D φ (hLI a b) hφ (ρ i)).const_mul (χ (ρ i))]
    have e2 : ∀ i, ∫ h in {h | lnd h ∈ Set.Icc a b}, χ (ρ i) * (D h * φ (h * ρ i)) ∂qm k f.n f.n
        = ∫ h in {h | lnd h ∈ Set.Icc a b}, D h * φ h ∂qm k f.n f.n := fun i => by
      rw [integral_const_mul]
      exact GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.one hB.right hB.trans hO a b D φ hD hQ hφ (ρ i) (hl i) (χ (ρ i)) (hE (ρ i) (hρ i))
    simp only [e2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hb0 : bd (fun h => D h * ∑ i, χ (ρ i) * φ (h * ρ i)) a b ≠ 0 := by
    rw [hb]; exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hbd
  refine ⟨fun g => ∑ i, χ (ρ i) * φ (g * ρ i), s_LocalZetaFunction_classClosedUnderSpan k f φ _ S hc ?_ fun h => hb0 ?_, fun y g hy => ?_, hEt, hb0⟩
  · have e : (fun g => ∑ i, χ (ρ i) * φ (g * ρ i)) = ∑ i, χ (ρ i) • (fun g => φ (g * ρ i)) := by
      funext g; simp [Finset.sum_apply]
    rw [e]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    obtain ⟨z, z1, z3⟩ := cut Bs C S M (fun v hv => (hS v hv).1) (ρ i) (hfin _ (hρ i)).1 fun v hv => (hfin _ (hρ i)).2 v (hS v hv).2
    exact ⟨ρ i * z, z3, funext fun g => by rw [← mul_assoc, hLev z _ z1]⟩
  · have : ∀ g, ∑ i, χ (ρ i) * φ (g * ρ i) = 0 := fun g => congrFun h g
    simp [bd, this]
  · simpa [(hlev y hy).2] using hEt y (hlev y hy).1 g

end GeneralLinearForms.OneLevel.Span
