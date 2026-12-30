import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.LocalElements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.PadicCurves.PadicEmbeddingValuation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.PadicCurves.FixedFields

noncomputable section
namespace ProPGrothendieck.TowerLocalElements
open ProPGrothendieck.Birational₂

theorem continuous_of_isOpen_point_stabilizers {G F L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field F] [Field L] [Algebra F L] (ρ : G →* L ≃ₐ[F] L)
    (h : ∀ x, IsOpen {g | ρ g x = x}) : Continuous ρ := by
  refine continuous_of_continuousAt_one ρ ?_
  unfold ContinuousAt
  rw [map_one]
  intro A hA
  obtain ⟨E, fd, sub⟩ := (krullTopology_mem_nhds_one_iff F L A).1 hA
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule F E).FG)
  have o : IsOpen (⋂ s ∈ S, {g | ρ g (s : L) = s}) := isOpen_biInter_finset fun s _ => h s
  refine Filter.mem_map.2 (Filter.mem_of_superset (o.mem_nhds (show (1 : G) ∈ _ by simp)) fun g hg => sub ?_)
  have e : (ρ g).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap := LinearMap.ext_on hS fun s m => by
    simpa using Set.mem_iInter₂.1 hg s m
  exact (IntermediateField.mem_fixingSubgroup_iff E (ρ g)).2 fun x hx => DFunLike.congr_fun e ⟨x, hx⟩

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosure ℚ k]

theorem exists_padicAlgCl_embedding_of_valuationSubring (W : ValuationSubring k) (h : W.valuation (p : k) < 1) : ∃ j : k →+* PadicAlgCl p, ∀ x, x ∈ W ↔ ‖j x‖ ≤ 1 := by
  have pp : p.Prime := Fact.out
  have al : Algebra.IsAlgebraic ℚ k := IsAlgClosure.isAlgebraic
  have np : (p : k)⁻¹ ∉ W := ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ W p).1 h).resolve_left (Nat.cast_ne_zero.2 pp.ne_zero)
  obtain ⟨q, hq, j, e, -⟩ := FinitelyGeneratedFields.dl FinitelyGeneratedFields.cj k W fun t => np (t ▸ trivial)
  let c : k →+* algebraicClosure ℚ k := (RingHom.id k).codRestrict (algebraicClosure ℚ k) fun x => mem_algebraicClosure_iff.2 (al.isAlgebraic x)
  have u : ¬ ‖j (c (p : k)⁻¹)‖ ≤ 1 := fun o => np ((e _).1 o)
  rw [map_inv₀, map_inv₀, map_natCast, map_natCast, norm_inv, ← map_natCast (algebraMap ℚ_[q] _), norm_algebraMap'] at u
  have v : ‖((p : ℤ) : ℤ_[q])‖ < 1 := by
    rw [PadicInt.norm_def]
    push_cast
    exact not_le.1 fun o => u (inv_le_one_of_one_le₀ o)
  obtain rfl : q = p := (Nat.prime_dvd_prime_iff_eq hq.out pp).1 (Int.natCast_dvd_natCast.1 (PadicInt.norm_int_lt_one_iff_dvd _ |>.1 v))
  exact ⟨j.comp c, fun x => (e (c x)).symm⟩

theorem padicAlgCl_norm_algEquiv₂ (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (z : PadicAlgCl p) : ‖σ z‖ = ‖z‖ := (spectralNorm_eq_of_equiv σ z).symm

omit [IsAlgClosure ℚ k] in
theorem isLocalAtPlace_iff_norm_le_one (j : k →+* PadicAlgCl p) (g : k ≃ₐ[ℚ] k) : IsLocalAtPlace₂ j g ↔ ∀ x, ‖j (g x)‖ ≤ 1 ↔ ‖j x‖ ≤ 1 := by
  refine ⟨fun ⟨σ, e⟩ x => by rw [e, padicAlgCl_norm_algEquiv₂], fun H => ?_⟩
  obtain ⟨σ, e⟩ := et_ext j (j.comp (g : k →+* k)) fun x o => (H x).2 o
  exact ⟨σ, fun x => (e x).symm⟩

theorem exists_apply_eq_of_isAlgebraic₂ (j : k →+* PadicAlgCl p) (z : PadicAlgCl p) (h : IsAlgebraic ℚ z) : ∃ y, j y = z := by
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  have r : z ∈ ((minpoly ℚ z).map (algebraMap ℚ (PadicAlgCl p))).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero h.isIntegral)), Polynomial.IsRoot, Polynomial.eval_map_algebraMap, minpoly.aeval]
  have e : (minpoly ℚ z).map (algebraMap ℚ (PadicAlgCl p)) = ((minpoly ℚ z).map (algebraMap ℚ k)).map j := by
    rw [Polynomial.map_map]; congr 1; exact Subsingleton.elim _ _
  rw [e, (IsAlgClosed.splits _).roots_map j] at r
  obtain ⟨y, -, w⟩ := Multiset.mem_map.1 r
  exact ⟨y, w⟩
theorem exists_continuous_injective_decomposition_hom (j : k →+* PadicAlgCl p) : ∃ ρ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →* k ≃ₐ[ℚ] k,
    Continuous ρ ∧ Function.Injective ρ ∧ ∀ σ x, j (ρ σ x) = σ (j x) := by
  have al : Algebra.IsAlgebraic ℚ k := IsAlgClosure.isAlgebraic
  have sa : ∀ (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) x, IsAlgebraic ℚ (σ (j x)) := fun σ x =>
    (al.isAlgebraic x).algHom ((σ : PadicAlgCl p →+* PadicAlgCl p).comp j).toRatAlgHom
  choose f hf using fun σ x => exists_apply_eq_of_isAlgebraic₂ j (σ (j x)) (sa σ x)
  let ρ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →* k ≃ₐ[ℚ] k := MonoidHom.mk' (fun σ =>
    { toFun := f σ
      invFun := f σ⁻¹
      left_inv := fun x => j.injective (by rw [hf, hf, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
      right_inv := fun x => j.injective (by rw [hf, hf, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
      map_mul' := fun x y => j.injective (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_add' := fun x y => j.injective (by rw [hf, map_add, map_add, map_add, hf, hf])
      commutes' := fun r => j.injective (by rw [hf, eq_ratCast, map_ratCast, map_ratCast]) })
    fun σ τ => AlgEquiv.ext fun x => j.injective (by
      show j (f (σ * τ) x) = j (f σ (f τ x))
      rw [hf, hf, hf, AlgEquiv.mul_apply])
  have hρ : ∀ σ x, j (ρ σ x) = σ (j x) := hf
  refine ⟨ρ, continuous_of_isOpen_point_stabilizers ρ fun x => ?_, (injective_iff_map_eq_one ρ).2 fun σ h => eq_one_of_fixes_algebraic σ fun z hz => ?_, hρ⟩
  · have : {σ | ρ σ x = x} = (MulAction.stabilizer (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (j x) : Set _) :=
      Set.ext fun σ => ⟨fun h => (hρ σ x).symm.trans (congrArg j h), fun h => j.injective ((hρ σ x).trans h)⟩
    rw [this]
    exact stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (j x)
  · obtain ⟨y, rfl⟩ := exists_apply_eq_of_isAlgebraic₂ j z ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).1 hz)
    rw [← hρ, h, AlgEquiv.one_apply]

theorem placesAndEmbeddings_holds : PlacesAndEmbeddings₂ := fun _ _ _ _ _ _ _ => ⟨exists_padicAlgCl_embedding_of_valuationSubring, fun j => ⟨isLocalAtPlace_iff_norm_le_one j, exists_continuous_injective_decomposition_hom j⟩⟩

theorem exists_place_over_three_algebraicClosure : IsAlgClosure ℚ (AlgebraicClosure ℚ) ∧ ∃ W : ValuationSubring (AlgebraicClosure ℚ), W.valuation ((3 : ℕ) : AlgebraicClosure ℚ) < 1 := by
  have c : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := c.isAlgebraic
  let j : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl 3 := IsAlgClosed.lift
  exact ⟨c, etV (j : AlgebraicClosure ℚ →+* PadicAlgCl 3), (et_val _).1⟩
end ProPGrothendieck.TowerLocalElements
