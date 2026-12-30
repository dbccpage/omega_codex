import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Complex Matrix
open scoped NumberField Cardinal

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n} {p : ℕ} [Fact p.Prime]

theorem cardinalMk_le_pow_aleph0_of_denseRange {D Y : Type} [TopologicalSpace Y] [FrechetUrysohnSpace Y]
    [T2Space Y] {f : D → Y} (hf : DenseRange f) : Cardinal.mk Y ≤ Cardinal.mk D ^ Cardinal.aleph0 := by
  rw [← Cardinal.mk_nat, Cardinal.power_def]
  have h : ∀ y : Y, ∃ u : ℕ → D, Filter.Tendsto (f ∘ u) Filter.atTop (nhds y) := by
    intro y
    obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 (hf y)
    choose u hu using hv
    exact ⟨u, by rwa [show f ∘ u = v from funext hu]⟩
  choose u hu using h
  refine Cardinal.mk_le_of_injective (f := u) fun x y hxy => ?_
  have hy := hu y
  rw [← hxy] at hy
  exact tendsto_nhds_unique (hu x) hy

theorem cardinalMk_padicComplex (p : ℕ) [Fact p.Prime] :
    Cardinal.mk ℂ_[p] = Cardinal.continuum := by
  apply le_antisymm
  · have hQp : Cardinal.mk ℚ_[p] ≤ Cardinal.continuum := by
      have := cardinalMk_le_pow_aleph0_of_denseRange (Padic.denseRange_ratCast (p := p))
      rwa [Cardinal.mkRat, Cardinal.aleph0_power_aleph0] at this
    have hA : Cardinal.mk (PadicAlgCl p) ≤ Cardinal.continuum := by
      refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans ?_
      exact max_le hQp Cardinal.aleph0_le_continuum
    have := cardinalMk_le_pow_aleph0_of_denseRange (Y := ℂ_[p])
      (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p))
    refine this.trans ?_
    calc Cardinal.mk (PadicAlgCl p) ^ Cardinal.aleph0
        ≤ Cardinal.continuum ^ Cardinal.aleph0 := Cardinal.power_le_power_right hA
      _ = Cardinal.continuum := Cardinal.continuum_power_aleph0
  · exact continuum_le_cardinal_of_nontriviallyNormedField ℂ_[p]

theorem exists_iso (e : Qb →+* PadicAlgCl p) :
    ∃ κ : ℂ ≃+* ℂ_[p], ∀ x : Qb, κ x = (e x : PadicAlgCl p) := by
  letI : Algebra Qb ℂ_[p] := ((algebraMap (PadicAlgCl p) ℂ_[p]).comp e).toAlgebra
  haveI : FaithfulSMul Qb ℂ_[p] :=
    (faithfulSMul_iff_algebraMap_injective Qb ℂ_[p]).2 (RingHom.injective _)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis Qb ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis Qb ℂ_[p]
  have hQb : Cardinal.mk Qb ≤ Cardinal.aleph0 := by
    have := Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qb
    rwa [Cardinal.mkRat, max_self] at this
  have hC : Cardinal.mk ℂ_[p] = Cardinal.continuum := cardinalMk_padicComplex p
  have h1 : Cardinal.mk ℂ = Cardinal.mk s :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hQb
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
  have h2 : Cardinal.mk ℂ_[p] = Cardinal.mk t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hQb
      (by rw [hC]; exact Cardinal.aleph0_lt_continuum)
  obtain ⟨eq⟩ : Nonempty (s ≃ t) := Cardinal.eq.1 (by rw [← h1, ← h2, Cardinal.mk_complex, hC])
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let A := Algebra.adjoin Qb (Set.range ((↑) : s → ℂ))
  let B := Algebra.adjoin Qb (Set.range ((↑) : t → ℂ_[p]))
  let f : A ≃ₐ[Qb] B := hs.1.aevalEquiv.symm.trans
    ((AlgEquiv.ofAlgHom (MvPolynomial.rename eq) (MvPolynomial.rename eq.symm)
      (by ext; simp) (by ext; simp)).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ_[p] f.toRingEquiv, fun x => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ_[p] f.toRingEquiv (algebraMap Qb A x)
  have e1 : (x : ℂ) = algebraMap A ℂ (algebraMap Qb A x) := IsScalarTower.algebraMap_apply Qb A ℂ x
  have e2 : algebraMap B ℂ_[p] (algebraMap Qb B x) = ((e x : PadicAlgCl p) : ℂ_[p]) :=
    (IsScalarTower.algebraMap_apply Qb B ℂ_[p] x).symm
  rw [e1, h, ← e2]
  exact congrArg (algebraMap B ℂ_[p]) (f.commutes x)

theorem norm_padicGalois_apply (s : Gp p) (x : PadicAlgCl p) : ‖s x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv s x).symm

noncomputable def padicGaloisRingHom (s : Gp p) : PadicAlgCl p →+* PadicAlgCl p :=
  s.toRingEquiv.toRingHom

theorem continuous_padicGaloisRingHom (s : Gp p) : Continuous (padicGaloisRingHom s) :=
  (AddMonoidHomClass.isometry_of_norm (padicGaloisRingHom s) (fun x => norm_padicGalois_apply s x)).continuous

noncomputable def padicComplexGaloisExtend (s : Gp p) : ℂ_[p] →+* ℂ_[p] :=
  UniformSpace.Completion.mapRingHom (padicGaloisRingHom s) (continuous_padicGaloisRingHom s)

theorem padicComplexGaloisExtend_coe (s : Gp p) (a : PadicAlgCl p) :
    padicComplexGaloisExtend s (a : ℂ_[p]) = ((s a : PadicAlgCl p) : ℂ_[p]) :=
  UniformSpace.Completion.mapRingHom_coe (continuous_padicGaloisRingHom s) a

theorem continuous_padicComplexGaloisExtend (s : Gp p) : Continuous (padicComplexGaloisExtend s) := by
  unfold padicComplexGaloisExtend
  rw [UniformSpace.Completion.coe_mapRingHom]
  exact UniformSpace.Completion.continuous_map

theorem padicComplexGaloisExtend_mul (s t : Gp p) (x : ℂ_[p]) :
    padicComplexGaloisExtend (s * t) x = padicComplexGaloisExtend s (padicComplexGaloisExtend t x) := by
  have := UniformSpace.Completion.ext (f := fun x : ℂ_[p] => padicComplexGaloisExtend (s * t) x)
    (g := fun x => padicComplexGaloisExtend s (padicComplexGaloisExtend t x)) (continuous_padicComplexGaloisExtend _)
    ((continuous_padicComplexGaloisExtend s).comp (continuous_padicComplexGaloisExtend t))
    (fun a => by simp only [padicComplexGaloisExtend_coe, AlgEquiv.mul_apply])
  exact congrFun this x

theorem padicComplexGaloisExtend_one (x : ℂ_[p]) : padicComplexGaloisExtend (1 : Gp p) x = x := by
  have := UniformSpace.Completion.ext (f := fun x : ℂ_[p] => padicComplexGaloisExtend (1 : Gp p) x)
    (g := fun x => x) (continuous_padicComplexGaloisExtend _) continuous_id
    (fun a => by simp only [padicComplexGaloisExtend_coe, AlgEquiv.one_apply])
  exact congrFun this x

theorem norm_padicComplexGaloisExtend (s : Gp p) (x : ℂ_[p]) : ‖padicComplexGaloisExtend s x‖ = ‖x‖ := by
  refine UniformSpace.Completion.induction_on (p := fun x : ℂ_[p] => ‖padicComplexGaloisExtend s x‖ = ‖x‖) x
    (isClosed_eq (continuous_padicComplexGaloisExtend s).norm continuous_norm) fun a => ?_
  simp only [padicComplexGaloisExtend_coe, PadicComplex.norm_extends, norm_padicGalois_apply]

theorem exists_hat (p : ℕ) [Fact p.Prime] : ∃ h : Gp p →* (ℂ_[p] ≃+* ℂ_[p]), IsHat h := by
  let E : Gp p → (ℂ_[p] ≃+* ℂ_[p]) := fun s =>
    RingEquiv.ofRingHom (padicComplexGaloisExtend s) (padicComplexGaloisExtend s⁻¹)
      (RingHom.ext fun x => by
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [← padicComplexGaloisExtend_mul, mul_inv_cancel, padicComplexGaloisExtend_one])
      (RingHom.ext fun x => by
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [← padicComplexGaloisExtend_mul, inv_mul_cancel, padicComplexGaloisExtend_one])
  refine ⟨{ toFun := E, map_one' := ?_, map_mul' := ?_ }, ?_, ?_⟩
  · ext x
    exact padicComplexGaloisExtend_one x
  · intro s t
    ext x
    exact padicComplexGaloisExtend_mul s t x
  · intro s x
    exact norm_padicComplexGaloisExtend s x
  · intro s a
    exact padicComplexGaloisExtend_coe s a

theorem finiteIndex_padic_galois_stabilizer (y : PadicAlgCl p) : (MulAction.stabilizer (Gp p) y).FiniteIndex := by
  have hint : IsIntegral ℚ_[p] y := Algebra.IsIntegral.isIntegral y
  have hfin : (MulAction.orbit (Gp p) y).Finite := by
    refine (Polynomial.rootSet_finite (minpoly ℚ_[p] y) (PadicAlgCl p)).subset ?_
    rintro _ ⟨s, rfl⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    show Polynomial.aeval (s y) (minpoly ℚ_[p] y) = 0
    rw [show s y = (s : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) y from rfl,
      Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  refine ⟨?_⟩
  rw [MulAction.index_stabilizer]
  exact ((Set.ncard_pos hfin).2 ⟨y, MulAction.mem_orbit_self y⟩).ne'

theorem finiteIndex_fix (e : Qb →+* PadicAlgCl p) (F : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ F] : ∃ Γ : Subgroup (Gp p), Γ.FiniteIndex ∧
      ∀ s, s ∈ Γ ↔ ∀ x : Qb, (x : ℂ) ∈ F → s (e x) = e x := by
  have hle : F ≤ Qb := le_algebraicClosure ℚ ℂ F
  let φ : F →+* PadicAlgCl p := e.comp (IntermediateField.inclusion hle).toRingHom
  let b := Module.finBasis ℚ F
  let Γ : Subgroup (Gp p) :=
    { carrier := {s | ∀ x : Qb, (x : ℂ) ∈ F → s (e x) = e x}
      mul_mem' := fun {a c} ha hc x hx => by
        simp only [Set.mem_setOf_eq] at ha hc
        rw [AlgEquiv.mul_apply, hc x hx, ha x hx]
      one_mem' := fun x _ => rfl
      inv_mem' := fun {a} ha x hx => by
        simp only [Set.mem_setOf_eq] at ha
        show a.symm (e x) = e x
        exact (a.symm_apply_eq).2 (ha x hx).symm }
  refine ⟨Γ, ?_, fun s => Iff.rfl⟩
  haveI : (⨅ i, MulAction.stabilizer (Gp p) (φ (b i))).FiniteIndex :=
    Subgroup.finiteIndex_iInf (fun i => finiteIndex_padic_galois_stabilizer _)
  refine Subgroup.finiteIndex_of_le (H := ⨅ i, MulAction.stabilizer (Gp p) (φ (b i))) ?_
  intro s hs x hx
  have hs' : ∀ i, s (φ (b i)) = φ (b i) := fun i =>
    (MulAction.mem_stabilizer_iff.1 (Subgroup.mem_iInf.1 hs i) : s • φ (b i) = φ (b i))
  have hx' : e x = φ ⟨x, hx⟩ := rfl
  rw [hx', ← b.sum_repr ⟨x, hx⟩, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_rat_smul φ, map_rat_smul s, hs' i]

end MumfordTateTateForms
