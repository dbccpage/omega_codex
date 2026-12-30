import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.CocompactLatticeData
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDescent.ProductComponents
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.ProductAtInfinity
section
open scoped NumberField TensorProduct Matrix Topology Classical ENNReal NNReal
open NumberField MeasureTheory Filter Set
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.AnisotropicLatticeDatum
section abs
theorem exists_fundamentalDomain_subset_closed {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [MeasurableSpace U]
    [BorelSpace U] [SecondCountableTopology U] (Γ' : Subgroup U) [Countable Γ'] [DiscreteTopology Γ'] {Q : Set U}
    (hQ : IsClosed Q) (hc : ∀ x, ∃ γ : Γ', γ.1 * x ∈ Q) :
    ∃ E : Set U, E ⊆ Q ∧ MeasurableSet E ∧ ∀ μ : Measure U, IsFundamentalDomain Γ' E μ := by
  classical
  obtain ⟨O, hO, e⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set Γ'))
  have o1 : (1 : U) ∈ O := show (1 : Γ') ∈ Subtype.val ⁻¹' O from e ▸ rfl
  obtain ⟨V1, v1, v2⟩ := exists_nhds_split_inv (hO.mem_nhds o1)
  obtain ⟨W, hW, Wo, W1⟩ := mem_nhds_iff.1 v1
  obtain ⟨s, s2, s3⟩ := TopologicalSpace.countable_cover_nhds (f := fun x : U => (· * x⁻¹) ⁻¹' W)
    fun x => ((Wo.preimage (continuous_mul_const _)).mem_nhds (by simpa using W1))
  have sn : s.Nonempty := by
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (s3 ▸ mem_univ (1 : U))
    exact ⟨x, hx⟩
  obtain ⟨x, rfl⟩ := s2.exists_eq_range sn
  let V : ℕ → Set U := fun k => (· * (x k)⁻¹) ⁻¹' W ∩ Q
  let T : ℕ → Set U := fun k => ⋃ γ : Γ', (γ.1 * ·) ⁻¹' V k
  have Vm : ∀ k, MeasurableSet (V k) := fun k =>
    (Wo.preimage (continuous_mul_const _)).measurableSet.inter hQ.measurableSet
  have Tm : ∀ k, MeasurableSet (T k) := fun k =>
    MeasurableSet.iUnion fun γ => (continuous_const_mul γ.1).measurable (Vm k)
  have Ti : ∀ k (γ : Γ') u, γ.1 * u ∈ T k ↔ u ∈ T k := fun k γ u => by
    simp only [T, mem_iUnion, mem_preimage]
    exact ⟨fun ⟨a, ha⟩ => ⟨a * γ, by simpa [mul_assoc] using ha⟩,
      fun ⟨a, ha⟩ => ⟨a * γ⁻¹, by simpa [mul_assoc] using ha⟩⟩
  let E : Set U := ⋃ k, V k \ ⋃ j, ⋃ _ : j < k, T j
  have Em : MeasurableSet E := MeasurableSet.iUnion fun k => (Vm k).diff
    (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => Tm j)
  refine ⟨E, fun y hy => ?_, Em, fun μ => IsFundamentalDomain.mk' Em.nullMeasurableSet fun u => ?_⟩
  · obtain ⟨k, h1, -⟩ := mem_iUnion.1 hy
    exact h1.2
  have ex : ∃ k, u ∈ T k := by
    obtain ⟨γ₀, h₀⟩ := hc u
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := mem_iUnion₂.1 (s3 ▸ mem_univ (γ₀.1 * u))
    exact ⟨k, mem_iUnion.2 ⟨γ₀, hk, h₀⟩⟩
  have key : ∀ γ : Γ', γ • u ∈ E → γ.1 * u ∈ V (Nat.find ex) := fun γ hγ => by
    obtain ⟨k, h1, h2⟩ := mem_iUnion.1 hγ
    have : Nat.find ex = k := (Nat.find_eq_iff ex).2 ⟨mem_iUnion.2 ⟨γ, h1⟩, fun j hj hh =>
      h2 (mem_iUnion₂.2 ⟨j, hj, (Ti j γ u).2 hh⟩)⟩
    rw [this]; exact h1
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 (Nat.find_spec ex)
  refine ⟨γ, mem_iUnion.2 ⟨_, hγ, fun hh => ?_⟩, fun γ' h' => ?_⟩
  · obtain ⟨j, hj, hh⟩ := mem_iUnion₂.1 hh
    exact Nat.find_min ex hj ((Ti j γ u).1 hh)
  · have := v2 _ (hW (key γ' h').1) _ (hW hγ.1)
    have : γ' / γ ∈ Subtype.val ⁻¹' O := by simpa [div_eq_mul_inv, mul_assoc] using this
    rw [e] at this
    exact div_eq_one.1 this
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
theorem disc_of (Γ : Subgroup H) (h : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) : DiscreteTopology Γ := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : H)
  have F : ((K ∩ Γ) \ {1} : Set H).Finite := (h K hK).subset Set.sdiff_subset
  have h1 : ((K ∩ Γ) \ {1} : Set H)ᶜ ∩ K ∈ 𝓝 (1 : H) :=
    inter_mem (F.isClosed.isOpen_compl.mem_nhds (by simp)) hK1
  obtain ⟨W, hW, Wo, W1⟩ := mem_nhds_iff.1 h1
  apply discreteTopology_of_isOpen_singleton_one
  refine isOpen_induced_iff.2 ⟨W, Wo, ?_⟩
  ext ⟨x, hx⟩
  constructor
  · intro m
    have m' : x ∈ W := m
    have := hW m'
    by_contra n
    exact this.1 ⟨⟨this.2, hx⟩, fun e => n (Subtype.ext e)⟩
  · intro m
    have : (⟨x, hx⟩ : Γ) = 1 := m
    have e : x = 1 := congrArg Subtype.val this
    subst e
    exact W1
theorem cnt_of (Γ : Subgroup H) (h : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) : Countable Γ := by
  have e : (Γ : Set H) = ⋃ n, compactCovering H n ∩ Γ := by
    rw [← Set.iUnion_inter, iUnion_compactCovering, univ_inter]
  have : (Γ : Set H).Countable := by
    rw [e]
    exact countable_iUnion fun n => (h _ (isCompact_compactCovering H n)).countable
  exact this.to_subtype
theorem isMulRightInvariant_of_finite_covolume (Γ : Subgroup H) [Countable Γ] {D : Set H} (hD : ∀ μ : Measure H, IsFundamentalDomain Γ D μ)
    (Dm : MeasurableSet D) (μ : Measure H) [μ.IsHaarMeasure] (hf : μ D ≠ ⊤) : μ.IsMulRightInvariant := ⟨fun h => by
  have mf : Measurable (· * h : H → H) := measurable_mul_const h
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, μ.map (· * h) = c • μ := ⟨_, Measure.isMulLeftInvariant_eq_smul _ μ⟩
  have f1 : IsFundamentalDomain Γ ((· * h) ⁻¹' D) μ :=
    (hD (μ.map (· * h))).preimage_of_equiv ⟨mf, le_rfl.absolutelyContinuous⟩ Function.bijective_id
      fun g x => mul_assoc _ _ _
  have f2 := f1.measure_eq (hD μ)
  have hn : μ D ≠ 0 := (hD μ).measure_ne_zero (NeZero.ne μ)
  have e : (μ.map (· * h)) D = μ D := by rw [Measure.map_apply mf Dm, f2]
  rw [hc, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at e
  have c1 : ((c : ℝ≥0∞)) = 1 := (ENNReal.mul_left_inj hn hf).1 (e.trans (one_mul _).symm)
  rw [hc, show c = 1 from by exact_mod_cast c1, one_smul]⟩
end abs
end UnitaryTraceFormula.AnisotropicLatticeDatum
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ENNReal NNReal Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.AnisotropicLatticeDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
theorem gl_mem (i : A.I) (b : UnitarySubgroupOfUnits 𝔅) : ((A.gl i).comp (UnitarySubgroupOfUnits 𝔅).subtype) b ∈ UnitaryWhittaker.UC (A.S i) := by
  have SS := UnitaryBaseChange.RegularElementLinearAlgebra.S_sq A i
  have h : star b.1 * b.1 = 1 := b.2
  have e := congrArg (fun u : 𝔅ˣ => A.ψ i u.val) h
  simp only [Units.val_mul, map_mul, Units.coe_star, A.adj, Units.val_one, map_one] at e
  have e' : A.S i * (A.ψ i b.1.val)ᴴ * A.S i * A.ψ i b.1.val = 1 := e
  have e2 := mul_eq_one_comm.1 e'
  show A.ψ i b.1.val * A.S i * (A.ψ i b.1.val)ᴴ = A.S i
  calc _ = (A.ψ i b.1.val * (A.S i * (A.ψ i b.1.val)ᴴ * A.S i)) * A.S i := by
        simp only [Matrix.mul_assoc, SS, Matrix.mul_one]
    _ = A.S i := by rw [e2, Matrix.one_mul]
def gl1 (i : A.I) : UnitarySubgroupOfUnits 𝔅 →* UnitaryWhittaker.UC (A.S i) := ((A.gl i).comp (UnitarySubgroupOfUnits 𝔅).subtype).codRestrict _ (gl_mem A i)
def gam : UnitarySubgroupOfUnits 𝔅 →* A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 := (MonoidHom.pi (gl1 A)).prod rationalUnitaryInclusion
theorem mem_gam (x : A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) : x ∈ (gam A).range ↔
    ∃ b : UnitarySubgroupOfUnits 𝔅, (∀ i, (x.1 i).1 = A.gl i b.1) ∧ x.2 = rationalUnitaryInclusion b := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, fun i => rfl, rfl⟩
  · rintro ⟨b, h1, h2⟩
    exact ⟨b, Prod.ext (funext fun i => Subtype.ext (h1 i).symm) h2.symm⟩
variable {A}
theorem gam_disc (hS : SoftAt A) [LG A.ArchimedeanUnitaryProduct] [LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)] (Q : Set (A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) (hQ : IsCompact Q) :
    (Q ∩ (gam A).range).Finite := by
  have c1 : Continuous fun x : A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => ((x.2 : FiniteAdelicUnits₃ E 𝔅)).val :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_snd)
  have key : ∀ p : A.I × Fin N × Fin N, ∃ c : ℝ, ∀ x ∈ Q, ‖(x.1 p.1).1.val p.2.1 p.2.2‖ ≤ c := fun p => by
    have c2 : Continuous fun x : A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => (x.1 p.1).1.val p.2.1 p.2.2 :=
      (Units.continuous_val.comp (continuous_subtype_val.comp ((continuous_apply p.1).comp continuous_fst))).matrix_elem _ _
    exact hQ.exists_bound_of_continuousOn c2.continuousOn
  choose c hc using key
  obtain ⟨C, hC⟩ := Finite.exists_le c
  have F := hS.2.2.2.2.2.2.2.2.2 _ C (hQ.image c1)
  have inj : Function.Injective fun b : UnitarySubgroupOfUnits 𝔅 => b.1.val := fun a b h => Subtype.ext (Units.ext h)
  have T : {b : UnitarySubgroupOfUnits 𝔅 | gam A b ∈ Q}.Finite := (F.preimage inj.injOn).subset fun b hb =>
    ⟨⟨gam A b, hb, rfl⟩, fun i a a' => (hc (i, a, a') _ hb).trans (hC _)⟩
  refine (T.image (gam A)).subset ?_
  rintro _ ⟨h, b, rfl⟩
  exact ⟨b, h, rfl⟩
theorem exG (hS : SoftAt A) [LG A.ArchimedeanUnitaryProduct] [LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)] (Q : Set (A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) (hQ : IsCompact Q)
    (hc : ∀ x : A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅, ∃ (b : UnitarySubgroupOfUnits 𝔅) (y : A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), y ∈ Q ∧
      (∀ i, (x.1 i).1 = A.gl i b.1 * (y.1 i).1) ∧ x.2 = rationalUnitaryInclusion b * y.2) :
    ∃ g : Glob A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), (∀ x, x ∈ g.Γ ↔ ∃ b : UnitarySubgroupOfUnits 𝔅, (∀ i, ((g.e x).1 i).1 = A.gl i b.1) ∧ (g.e x).2 = rationalUnitaryInclusion b) ∧
      (∀ x, g.θ x = x) ∧ g.𝒩 = ∅ ∧ ∃ Q', IsCompact Q' ∧ g.D ⊆ Q' := by
  haveI := ConjSelfDualComponents.locallyCompactGroup_prod (G := A.ArchimedeanUnitaryProduct) (Gf := UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)
  have dc : ∀ Q : Set (A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), IsCompact Q → (Q ∩ (gam A).range).Finite := gam_disc hS
  haveI := cnt_of _ dc
  haveI := disc_of _ dc
  have cov : ∀ x, ∃ γ : (gam A).range, γ.1 * x ∈ Q := fun x => by
    obtain ⟨b, y, hy, h1, h2⟩ := hc x
    have e : x = gam A b * y := Prod.ext (funext fun i => Subtype.ext (h1 i)) h2
    refine ⟨⟨(gam A b)⁻¹, inv_mem ⟨b, rfl⟩⟩, ?_⟩
    show (gam A b)⁻¹ * x ∈ Q
    rw [e, inv_mul_cancel_left]
    exact hy
  obtain ⟨D, sQ, Dm, hD⟩ := exists_fundamentalDomain_subset_closed _ hQ.isClosed cov
  let μ0 : Measure (A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) := Measure.haar
  have := isMulRightInvariant_of_finite_covolume _ hD Dm μ0 ((measure_mono sQ).trans_lt hQ.measure_lt_top).ne
  haveI := LatticeDatumSpectrum.unimodularHaar_of_isMulRightInvariant μ0
  obtain ⟨μG, μf, hG, hf, -⟩ := LatticeDatumSpectrum.split_meas (ContinuousMulEquiv.refl _) μ0
  exact ⟨ConjSelfDualComponents.mkG (gam A).range μG μf (ContinuousMulEquiv.refl _) D Q hQ sQ hD dc (ContinuousMulEquiv.refl _)
    (fun _ => rfl) (fun γ h => h), fun x => mem_gam A x, fun _ => rfl, rfl, Q, hQ, sQ⟩
end UnitaryTraceFormula.AnisotropicLatticeDatum
namespace UnitaryTraceFormula
open AnisotropicLatticeDatum
theorem compA {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N) [LG A.ArchimedeanUnitaryProduct] (X : SymplecticTransfer.URep A.ArchimedeanUnitaryProduct) (j : A.I) :
    ∃ Y : SymplecticTransfer.URep (UnitaryWhittaker.UC (A.S j)), IsIrreducibleUnitaryRep Y ∧
      (⨆ T ∈ BoundedIntertwiners Y ((ur X).comp (MonoidHom.mulSingle (fun i => UnitaryWhittaker.UC (A.S i)) j)
        (continuous_mulSingle (A := fun i => UnitaryWhittaker.UC (A.S i)) j)) (MonoidHom.id _),
        LinearMap.range T.toLinearMap).topologicalClosure = ⊤ := by
  have hI : ∀ i, UnitaryWhittaker.IsHermitianInvolution (A.S i) := fun i => ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ (by
    ext a; simp), UnitaryBaseChange.RegularElementLinearAlgebra.S_sq A i⟩
  let M := HarishChandraAdmissibility.IwasawaMatrixGroup.pi fun i => UnitaryWhittaker.unitaryGroupIwasawaData (hI i)
  obtain ⟨V, h⟩ := AutomorphicTensorProduct.UnitaryProductComponents.ex_irr (G := fun i => UnitaryWhittaker.UC (A.S i)) (adm_of M) M.cpt X j
  exact ⟨h.irreducibleSubrep, LatticeDatumSpectrum.unitaryRep_irreducible _, AutomorphicTensorProduct.UnitaryProductComponents.iso_of (G := fun i => UnitaryWhittaker.UC (A.S i)) X j h⟩
end UnitaryTraceFormula
end
end
section
open scoped Matrix Topology Matrix.Norms.Operator
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.AnisotropicLatticeDatum
open UnitaryBaseChange LocalHarmonicAnalysis BaseChangeAndInduction SP UnitaryBaseChange.ArchimedeanProductCochain
theorem prodD (hK : KugaInequality) (hI : IsotypicCasimirEigenvalue) (hCS : UnitaryFactorCohomology.CasimirScalarOnIrreducible) {N : ℕ} (hS : UnitarySymmetricSpaceOneFactor N) {I : Type} [Fintype I]
    [dec : DecidableEq I] (k : I → ℕ) (hV : ∀ i, UnitaryFactorCohomology.V2 N (k i)) (sg : I → Fin N → ℤˣ)
    {d : I → ℕ} (ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ) (a : I → Fin N → ℤ) (hw : ∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (a i) (ξ i))
    (hAP : ∀ i, IsArithmeticProgressionArrangement (k i) fun t => -((a i t : ℂ) + AutomorphicRepresentationsGL.rhoB N t)) :
    ∃ (ι κ δ : Type) (_ : Fintype ι) (_ : LinearOrder ι) (_ : Fintype κ) (_ : DecidableEq κ) (_ : Fintype δ)
      (_ : DecidableEq δ) (S : Sym (∀ i, UnitaryWhittaker.UC (sgM (sg i))) (I → Matrix (Fin N) (Fin N) ℂ) ι κ) (w : S.CoefficientSystem δ) (D : ℕ),
      UnitarySymmetricSpaceAlgebraic sg ξ S w ∧ (∀ x i, S.r x i = (x i).1.val) ∧
      D = ∑ i, Fintype.card {p : Fin N × Fin N // sg i p.1 ≠ sg i p.2} / 2 ∧
      ∀ (X : SymplecticTransfer.URep (∀ i, UnitaryWhittaker.UC (sgM (sg i)))) (Y : ∀ i, SymplecticTransfer.URep (UnitaryWhittaker.UC (sgM (sg i)))),
        (∀ j, Iso (Y j) ((ur X).comp (MonoidHom.mulSingle (fun i => UnitaryWhittaker.UC (sgM (sg i))) j)
          (continuous_mulSingle (A := fun i => UnitaryWhittaker.UC (sgM (sg i))) j))) →
        ∀ c, IsHarmonicCochain₂ w (ur X) c → ∀ p, p.1.card ≠ D → c p = 0 := by
  letI lo : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  obtain rfl : dec = lo.toDecidableEq := Subsingleton.elim _ _
  choose ι κ f1 f2 f3 f4 S w sb B C hC hθ hs hell htr hI1 using fun i => hS (sg i) (d i) (ξ i) (a i) (hw i)
  letI : ∀ i, MeasurableSpace (UnitaryWhittaker.UC (sgM (sg i))) := fun i => borel _
  haveI : ∀ i, BorelSpace (UnitaryWhittaker.UC (sgM (sg i))) := fun i => ⟨rfl⟩
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Sym.pi S 1 (Or.inl rfl) hs, Sym.CoefficientSystem.pi S 1 (Or.inl rfl) hs w, ∑ i, Fintype.card (ι i) / 2,
    ⟨fun x => ?_, fun x => funext fun i => hθ i (x i), rfl, fun x hx h => ?_, fun x => ?_, ?_⟩,
    fun x i => (hC i).r_eq (x i), Finset.sum_congr rfl fun i _ => ?_, fun X Y hY c hc p hp => ?_⟩
  · rw [Sym.pi_mem_K]; exact forall_congr' fun i => (hC i).K_iff (x i)
  · exact Sym.pi_ell S 1 _ hs x fun i => hell i _ ((Sym.pi_mem_K S 1 _ hs).1 hx i) (h i)
  · rw [Sym.CoefficientSystem.pi_trace]; exact Finset.prod_congr rfl fun i _ => by rw [hI1, one_mul, htr]
  · rw [Sym.CoefficientSystem.pi_I]; exact pm_eq_one_of_forall_eq_one _ hI1
  · rw [(B i).card]
    exact congrArg (· / 2) (Fintype.card_congr (Equiv.subtypeEquivRight fun p => not_congr ((hC i).sg_eq p.1 p.2)))
  · choose c0 hc0 using fun i => hCS N (sg i) _ _ (S i) (hC i).r_eq (hC i).K_iff (Y i)
    exact deg S 1 _ hs w (ur X) hK c0 (fun i => hI _ _ _ _ (S i) (Y i) _ _ (hc0 i) (hY i))
      (fun i e => hV i _ _ _ _ _ _ (S i) (w i) (B i) (C i) (hC i) (hAP i) (Y i) _ (e ▸ hc0 i) (hY i)) c hc p hp
theorem card_sign_ne_pairs_eq_two_mul {b : ℕ} (s : Fin (b + 1) → ℤˣ) {f : Finset (Fin (b + 1))} (hf : ∀ a, a ∈ f ↔ s a = 1) (hp : f.card = 1) :
    Fintype.card {p : Fin (b + 1) × Fin (b + 1) // s p.1 ≠ s p.2} = 2 * b := by
  classical
  obtain ⟨a₀, h₀⟩ := Finset.card_eq_one.1 hp
  have m : ∀ a, s a = 1 ↔ a = a₀ := fun a => by rw [← hf, h₀, Finset.mem_singleton]
  have n1 : (-1 : ℤˣ) ≠ 1 := by decide
  have e : ∀ p : Fin (b + 1) × Fin (b + 1), s p.1 ≠ s p.2 ↔
      p ∈ (({a₀} : Finset _) ×ˢ ({a₀} : Finset _)ᶜ ∪ ({a₀} : Finset _)ᶜ ×ˢ ({a₀} : Finset _)) := fun ⟨x, y⟩ => by
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_compl]
    rw [← m x, ← m y]
    rcases Int.units_eq_one_or (s x) with h | h <;> rcases Int.units_eq_one_or (s y) with h' | h' <;>
      simp [h, h', n1, n1.symm]
  have dj : Disjoint (({a₀} : Finset _) ×ˢ ({a₀} : Finset _)ᶜ) (({a₀} : Finset _)ᶜ ×ˢ ({a₀} : Finset (Fin (b + 1)))) :=
    Finset.disjoint_left.2 fun ⟨x, y⟩ h h' => by
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_compl] at h h'
      exact h'.1 h.1
  rw [Fintype.card_congr (Equiv.subtypeEquivRight e), Fintype.card_coe, Finset.card_union_of_disjoint dj,
    Finset.card_product, Finset.card_product, Finset.card_compl]
  simp
  omega
end UnitaryTraceFormula.AnisotropicLatticeDatum
end
end
