import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Recurrences.Existence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.ClassClosureUnderAction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.RecurrenceExistence

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem uni_cont (i : ℕ) : Continuous fun x : Blk n i → Ad k => (uni x : G k n) := by
  have hb : Continuous fun x : Blk n i → Ad k => (blk x : Matrix (Fin n) (Fin n) (Ad k)) := by
    refine continuous_matrix fun a b => ?_
    simp only [blk, of_apply]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  rw [Units.continuous_iff]
  exact ⟨continuous_const.add hb, continuous_const.sub hb⟩

theorem comm_off (C : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {y : G k n} (hy : IsTrivialOffPlaces S y) {v : Pl k} (hv : v ∉ S) (x : GL (Fin n) (v.adicCompletion k)) : y * finitePlaceEmbedding v x = finitePlaceEmbedding v x * y := by
  refine C.ext _ _ (by rw [map_mul, map_mul, (C.jF v x).1, one_mul, mul_one]) fun w => ?_
  rw [map_mul, map_mul]
  by_cases h : w = v
  · subst h; rw [hy.2 w (fun e => hv (Finset.mem_coe.1 e)), one_mul, mul_one]
  · rw [(C.jF v x).2.2 w h, one_mul, mul_one]

theorem orbit_fin (cos : SymmetricFunctions.St_cos) (v : Pl k) (i : ℕ) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hi : i ≤ n) :
    (MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n)).Finite := by
  obtain ⟨U, -, hU⟩ := cos k v n i ϖ hϖ hi
  rw [← hU.image_eq]
  refine Set.Finite.image _ ((Finset.univ.biUnion fun I : Finset (Fin n) => (U I).image fun u => (I, u)).finite_toSet.subset fun x hx => ?_)
  simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  exact ⟨x.1, Finset.mem_univ _, x.2, hx.2, rfl⟩

theorem lvl_univ (C : AdelicGLComponentProperties k n) (M₀ : (Ad k)ˣ) (ν : G k n →₀ ℂ) (hν : ∀ y ∈ ν.support, glInfiniteComponent y = 1) : ∃ M, IsModulus₂ Set.univ M ∧ ∀ F : G k n → ℂ, Lev Set.univ M₀ F → Lev Set.univ M (act ν F) := by
  have hN := C.opn 1 M₀ one_pos
  have hU : (⋂ y ∈ ν.support, {κ : G k n | y⁻¹ * κ * y ∈ {z : G k n | Near Set.univ 1 M₀ z}}) ∈ 𝓝 (1 : G k n) := by
    refine (Filter.biInter_finset_mem ν.support).2 fun y _ => ?_
    have c : Continuous fun κ : G k n => y⁻¹ * κ * y := (continuous_const.mul continuous_id).mul continuous_const
    exact c.continuousAt.preimage_mem_nhds (by simpa using hN)
  obtain ⟨ε₁, M, hε, hM, h⟩ := C.nhd' _ hU
  refine ⟨M, hM, fun F hF κ g hκ => ?_⟩
  unfold act
  refine Finsupp.sum_congr fun y hy => ?_
  have m : Near Set.univ 1 M₀ (y⁻¹ * κ * y) := Set.mem_iInter₂.1 (h κ ⟨hκ.1.trans hε.le, hκ.2⟩) y hy
  have z : Near Set.univ 0 M₀ (y⁻¹ * κ * y) := by
    refine ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, m.2.2⟩
    rw [map_mul, map_mul, infinitePart_eq_one_of_near_zero hκ, mul_one, map_inv, inv_mul_cancel]; simp
  have := hF _ (g * y) z
  rw [← this]
  congr 2
  group

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → SymmetricFunctions.St_cos → ClassFiniteTranslateCombination := by
  intro _ hc havg _ _ _ cusp _ _ _ cos k _ _ _ _ f φ S μ hCl hμ h0
  have C := hc k f.n
  obtain ⟨hcf, hsame, M₀, hM₀, hL₀⟩ := id hCl
  obtain ⟨φb, rfl⟩ := exists_boundedContinuous_of_class hCl
  have cu := (cusp k f.n _).1 hcf
  have eb : act μ ⇑φb = ⇑(GroupAlgebraOperator₂ μ φb) := (coe_Tb_eq_act μ φb).symm
  have sat : ∀ v ∉ S, ∀ a, Sat v ⇑φb a → Sat v (act μ ⇑φb) a := fun v hv a ha => by
    refine ⟨ha.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
    · unfold act
      exact Finsupp.sum_congr fun y hy => by rw [mul_assoc, ← comm_off C (hμ y hy) hv, ← mul_assoc, ha.2.1 κ hκ]
    · have fin := orbit_fin cos v i ϖ hϖ hi
      have e : ∀ F : G k f.n → ℂ, ∀ g, hecke v (blockScalarDiagonal i ϖ) F g = ∑ h ∈ fin.toFinset, F (g * finitePlaceEmbedding v h.out) := fun F g => finsum_mem_eq_finite_toFinset_sum _ fin
      rw [e]
      unfold act Finsupp.sum
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have := ha.2.2 ϖ hϖ i hi (g * y)
      rw [e] at this
      rw [← Finset.mul_sum, Finset.sum_congr rfl fun h _ => by rw [mul_assoc, ← comm_off C (hμ y hy) hv, ← mul_assoc], this]
      ring
  have cf : IsCuspForm (act μ ⇑φb) := by
    refine (cusp k f.n _).2 (by rw [eb]; exact (GroupAlgebraOperator₂ μ φb).continuous) ⟨fun γ g hγ => ?_, fun i hi hn g => ?_⟩ (fun z => ?_) ⟨‖GroupAlgebraOperator₂ μ φb‖, fun g => by rw [eb]; exact (GroupAlgebraOperator₂ μ φb).norm_coe_le_norm g⟩ h0
    · unfold act
      exact Finsupp.sum_congr fun y _ => by rw [mul_assoc, cu.1 γ _ hγ]
    · have A := havg k (Blk f.n i)
      have ic : ∀ y, IntegrableOn (fun x : Blk f.n i → Ad k => μ y * φb (uni x * g * y)) (Set.univ.pi fun _ => D0 k) (muP k (Blk f.n i)) := fun y =>
        A.int _ (continuous_const.mul (φb.continuous.comp (((uni_cont i).mul continuous_const).mul continuous_const)))
      unfold RankinSelbergDefinitions.avg act Finsupp.sum
      rw [integral_finset_sum _ fun y _ => ic y]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [integral_const_mul]
      have := cu.2 i hi hn (g * y)
      unfold RankinSelbergDefinitions.avg at this
      simp only [← mul_assoc] at this
      rw [this, mul_zero]
    · obtain ⟨c, hc'⟩ := hcf.cen z
      refine ⟨c, fun g => ?_⟩
      unfold act
      rw [Finsupp.mul_sum]
      exact Finsupp.sum_congr fun y _ => by rw [mul_assoc, hc']; ring
  obtain ⟨M, hM, hL⟩ := lvl_univ C M₀ μ fun y hy => (hμ y hy).1
  refine ⟨cf, ?_, M, hM, hL _ hL₀⟩
  have : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  filter_upwards [hsame, this] with v ⟨a, h1, h2⟩ hv
  exact ⟨a, h1, sat v hv a h2⟩

end GeneralLinearForms.Proofs₂.ClassClosureUnderAction
