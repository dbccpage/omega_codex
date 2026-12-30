import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisImplications
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FactorPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IsobaricFromComparison
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B}

theorem tau_le_one {A : Fld} [NumberField A] {v : RamanujanSelberg.Pl A} {τ : A →+* Ql B.p} (h : Ind τ v) {y : A}
    (hy : v.valuation A y ≤ 1) : ‖τ y‖ ≤ 1 := by
  obtain ⟨a, ⟨d, hd⟩, he⟩ := v.exists_primeCompl_mul_eq_of_integer y hy
  have hi : ∀ z : 𝓞 A, ‖τ z‖ ≤ 1 := fun z => ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.norm_int (z.isIntegral_coe.map τ.toIntAlgHom)
  have h1 : ‖τ (d : A)‖ = 1 := le_antisymm (hi d) (not_lt.1 fun hlt => hd ((h d).2 hlt))
  have h2 : τ y * τ (d : A) = τ (a : A) := by rw [← map_mul]; exact congrArg τ he
  calc ‖τ y‖ = ‖τ y * τ (d : A)‖ := by rw [norm_mul, h1, mul_one]
    _ ≤ 1 := by rw [h2]; exact hi a

theorem unif_lt_one {A : Fld} [NumberField A] {v : RamanujanSelberg.Pl A} {τ : A →+* Ql B.p} (h : Ind τ v) :
    ∃ π : A, π ≠ 0 ∧ ‖τ π‖ < 1 := by
  obtain ⟨r, hr0, hr⟩ : ∃ r : 𝓞 A, r ≠ 0 ∧ r ∈ v.asIdeal := by
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    exact ⟨r, hr0, hr⟩
  exact ⟨r, by exact_mod_cast hr0, (h r).1 hr⟩

theorem exists_emb {v : RamanujanSelberg.Pl D.F} {τ : D.F →+* Ql B.p} (h : Ind τ v) : ∃ σ : Emb v, σ.res = τ := by
  let i : D.F →+* v.adicCompletion D.F := algebraMap D.F _
  let b := Module.finBasis ℚ D.F
  let E : IntermediateField ℚ_[B.p] (Ql B.p) := IntermediateField.adjoin ℚ_[B.p] (Set.range fun j => τ (b j))
  haveI : FiniteDimensional ℚ_[B.p] E := by
    haveI : Finite (Set.range fun j => τ (b j)) := Set.finite_range _
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hE : ∀ x, τ x ∈ E := fun x => by
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun j _ => ?_
    rw [Rat.smul_def, map_mul, map_ratCast]
    exact mul_mem (SubfieldClass.ratCast_mem E _) (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
  let τE : D.F →+* E := τ.codRestrict E hE
  haveI : CompleteSpace E := FiniteDimensional.complete ℚ_[B.p] E
  letI : UniformSpace D.F := UniformSpace.comap i inferInstance
  have ue : IsUniformInducing i := ⟨rfl⟩
  haveI : IsUniformAddGroup D.F := ue.isUniformAddGroup i.toAddMonoidHom
  have dr : DenseRange i := HeightOneSpectrum.denseRange_algebraMap (K := D.F) v
  have hf : UniformContinuous τE := by
    refine uniformContinuous_of_continuousAt_zero τE.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨π, hπ0, hπ⟩ := unif_lt_one h
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hπ
    have hne : i (π ^ k) ≠ 0 := (map_ne_zero i).2 (pow_ne_zero _ hπ0)
    have hU : (fun y => i (π ^ k) * y) '' {y : v.adicCompletion D.F | Valued.v y ≤ 1} ∈ 𝓝 (i 0) :=
      ((Homeomorph.mulLeft₀ _ hne).isOpenMap _ (Valued.isOpen_valuationSubring (v.adicCompletion D.F))).mem_nhds
        ⟨0, by simp, by simp⟩
    rw [ue.isInducing.nhds_eq_comap]
    filter_upwards [preimage_mem_comap hU] with x hx
    obtain ⟨y, hy, hxy⟩ := hx
    have ey : y = i (x / π ^ k) := by
      rw [map_div₀, eq_div_iff hne, mul_comm]; exact hxy
    have hv : v.valuation D.F (x / π ^ k) ≤ 1 := by
      rw [ey] at hy
      exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _).symm.trans_le hy
    rw [dist_zero_right]
    show ‖τ x‖ < ε
    calc ‖τ x‖ = ‖τ π‖ ^ k * ‖τ (x / π ^ k)‖ := by
          rw [← norm_pow, ← norm_mul, ← map_pow, ← map_mul, mul_div_cancel₀ _ (pow_ne_zero _ hπ0)]
      _ ≤ ‖τ π‖ ^ k * 1 := mul_le_mul_of_nonneg_left (tau_le_one h hv) (pow_nonneg (norm_nonneg _) _)
      _ < ε := by rwa [mul_one]
  refine ⟨⟨E.val.toRingHom.comp (IsDenseInducing.extendRingHom ue dr hf),
    continuous_subtype_val.comp (uniformContinuous_uniformly_extend ue dr hf).continuous⟩, RingHom.ext fun x => ?_⟩
  show (((ue.isDenseInducing dr).extend (⇑τE) (i x) : E) : Ql B.p) = τ x
  rw [(ue.isDenseInducing dr).extend_eq hf.continuous]
  rfl

theorem res_inj {v : RamanujanSelberg.Pl D.F} : Function.Injective (Emb.res (D := D) (v := v)) := by
  intro σ σ' h
  exact Subtype.ext (RingHom.ext (congrFun ((HeightOneSpectrum.denseRange_algebraMap (K := D.F) v).equalizer σ.2 σ'.2
    (congrArg DFunLike.coe h))))

theorem m_eq_zero (χ : Arith D) (hμ : IsOfFinOrder χ.μ) (τ : D.F →+* Ql B.p) : χ.m τ = 0 := by
  by_cases hP : ∃ v ∈ D.P, Ind τ v
  swap
  · exact χ.m0 τ fun v hv hi => hP ⟨v, hv, hi⟩
  obtain ⟨v, hv, hi⟩ := hP
  obtain ⟨σ0, rfl⟩ := exists_emb hi
  haveI : Finite (Emb (D := D) v) := Finite.of_injective _ res_inj
  haveI := Fintype.ofFinite (Emb (D := D) v)
  set M : ℕ := Ideal.absNorm v.asIdeal + 1
  have hM : 1 < M := Nat.succ_lt_succ (Nat.pos_of_ne_zero fun e => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e))
  have hMv : (M : 𝓞 D.F) ∉ v.asIdeal := fun hm => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
    have := sub_mem hm (Ideal.absNorm_mem v.asIdeal)
    simpa [M] using this))
  have hu : IsUnit (M : v.adicCompletionIntegers D.F) := by
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have e : ((M : v.adicCompletionIntegers D.F) : v.adicCompletion D.F) = algebraMap D.F _ ((M : 𝓞 D.F) : D.F) := by
      simp
    rw [e]
    exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _).trans
      ((HeightOneSpectrum.valuation_of_algebraMap v (M : 𝓞 D.F)).trans
        (v.intValuation_eq_one_iff.2 hMv))
  obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
  obtain ⟨l, hl, hl1⟩ := isOfFinOrder_iff_pow_eq_one.1 (χ.fχ ⟨v, hv⟩)
  set x := hu.unit
  have e := congrArg (fun z => z ^ (k * l)) (χ.eq ⟨v, hv⟩ x)
  simp only [mul_pow] at e
  have e1 : (χ.μ (atv ⟨v, hv⟩ x)) ^ (k * l) = 1 := by
    rw [pow_mul, ← MonoidHom.pow_apply, hk1]; simp
  have e2 : (χ.χ ⟨v, hv⟩ x : Ql B.p) ^ (k * l) = 1 := by
    rw [mul_comm k, pow_mul, ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hl1]; simp
  rw [e2, one_mul, ← Units.val_pow_eq_pow_val, e1, Units.val_one, finprod_eq_prod_of_fintype] at e
  have e3 : ∀ σ : Emb (D := D) v, σ.1 ((x : v.adicCompletionIntegers D.F) : v.adicCompletion D.F) = (M : Ql B.p) := by
    intro σ; simp [x]
  simp only [e3, _root_.zpow_neg, zpow_natCast, Finset.prod_inv_distrib, inv_pow] at e
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, eq_comm, inv_eq_one] at e
  have e4 : M ^ ((∑ σ : Emb (D := D) v, χ.m σ.res) * (k * l)) = 1 := by exact_mod_cast e
  rw [Nat.pow_eq_one] at e4
  rcases e4 with h | h
  · omega
  · rcases mul_eq_zero.1 h with h | h
    · exact Finset.sum_eq_zero_iff.1 h σ0 (Finset.mem_univ _)
    · exact absurd h (Nat.mul_pos hk hl).ne'

end ArtinGaloisProofs.IsobaricFromComparison
