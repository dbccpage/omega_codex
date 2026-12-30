import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.PartSteps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Reduction
open Matrix Family Motives Polynomial Filter Topology

variable {p : ℕ} [Fact p.Prime]

private theorem localGalois_le_global : localGalois p ≤ globalGalois (PadicAlgCl p) :=
  le_iInf fun c => le_principal_iff.2 <|
    (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) c).mem_nhds (one_mem _)

theorem exists_isometry (σ : Gal(PadicAlgCl p/ℚ_[p])) :
    ∃ τ : ℂ_[p] ≃+* ℂ_[p], (∀ z, ‖τ z‖ = ‖z‖) ∧ ∀ c : PadicAlgCl p, τ c = (σ c : PadicAlgCl p) := by
  have norm (σ : Gal(PadicAlgCl p/ℚ_[p])) (c : PadicAlgCl p) : ‖σ c‖ = ‖c‖ :=
    (spectralNorm_eq_of_equiv σ c).symm
  have iso (σ : Gal(PadicAlgCl p/ℚ_[p])) : Isometry σ := AddMonoidHomClass.isometry_of_norm σ (norm σ)
  refine ⟨UniformSpace.Completion.mapRingEquiv σ.toRingEquiv (iso σ).continuous
    (iso σ.symm).continuous, fun z => ?_, UniformSpace.Completion.map_coe (iso σ).uniformContinuous⟩
  exact Isometry.norm_map_of_map_zero (iso σ).completion_map (map_zero
    (UniformSpace.Completion.mapRingEquiv σ.toRingEquiv (iso σ).continuous (iso σ.symm).continuous)) z

theorem mem_fieldRange_of_isAlgebraic {k : Type} [Field k] [IsAlgClosed k] (j : k →+* ℂ) {S : Set ℂ}
    (hS : S ⊆ j.fieldRange) {z : ℂ} (hz : IsAlgebraic (IntermediateField.adjoin ℚ S) z) :
    z ∈ j.fieldRange := by
  have le : ∀ x ∈ IntermediateField.adjoin ℚ S, x ∈ j.fieldRange :=
    IntermediateField.adjoin_le_subfield ℚ S (K := j.fieldRange)
      (by rintro _ ⟨q, rfl⟩; exact ⟨q, by simp⟩) hS
  obtain ⟨P, hP, root⟩ := hz
  obtain ⟨Q, hQ⟩ := (mem_lifts _).1 <| (lifts_iff_coeff_lifts (f := j) (P.map (algebraMap _ ℂ))).2
    fun n => by rw [coeff_map]; exact le _ (P.coeff n).2
  refine (IsAlgClosed.splits Q).mem_range_of_isRoot ?_ (i := j) ?_
  · rintro rfl
    exact hP (by simpa using hQ.symm)
  · rwa [hQ, IsRoot, eval_map_algebraMap]

theorem eq_zero_of_orthogonal {E : Type} [Field E] {d : ℕ} {φ : Matrix (Fin d) (Fin d) E} {P : E[X]}
    (sep : P.Separable) (kills : aeval φ P = 0) {θ : E} (root : P.IsRoot θ) {w : Fin d → E}
    (hw : w ᵥ* φ = θ • w) (h : ∀ x, φ *ᵥ x = θ • x → w ⬝ᵥ x = 0) : w = 0 := by
  obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 root
  obtain ⟨u, v, one⟩ := sep.isCoprime
  have lin : aeval φ (X - C θ) = φ - θ • 1 := by simp [Algebra.algebraMap_eq_smul_one]
  have left : w ᵥ* aeval φ (X - C θ) = 0 := by rw [lin, vecMul_sub, hw, vecMul_smul, vecMul_one, sub_self]
  have right : w ᵥ* aeval φ Q = 0 := dotProduct_eq_zero _ fun x => by
    rw [← dotProduct_mulVec]
    refine h _ (sub_eq_zero.1 ?_)
    have := congrArg (· *ᵥ x) kills
    simpa only [map_mul, ← mulVec_mulVec, lin, sub_mulVec, smul_mulVec, one_mulVec, zero_mulVec]
      using this
  rw [← vecMul_one w, ← map_one (aeval (R := E) φ), ← one, mul_comm u, mul_comm v]
  simp only [map_add, map_mul, vecMul_add, ← vecMul_vecMul, left, right, zero_vecMul, add_zero]

theorem eq_zero_of_span_eq_top {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    (rank : 1 < Module.finrank E V) {s : Set (Module.End E V)} (hs : Submodule.span E s = ⊤)
    {f : Module.Dual E V} (h : ∀ u ∈ s, ∀ v, f (u v) = f v) : f = 0 := by
  have : FiniteDimensional E V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨v, hv, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (f.ker_ne_bot_of_finrank_lt (by simpa using rank))
  have all : f ∘ₗ LinearMap.applyₗ (R := E) (M₂ := V) v = 0 :=
    LinearMap.ext_on hs fun u hu => (h u hu v).trans hv
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one E ne
  ext x
  simpa [hl] using LinearMap.congr_fun all (l.smulRight x)

theorem partsHaveGoodReduction_of (criterion : GoodReductionCriterion) (torsion : TorsionIsAlgebraic) :
    PartsHaveGoodReduction := by
  intro p _ ι j S V _ _ R A odd hj rank spans
  set P := minpoly ℚ (A.φ.map (Int.cast : ℤ → ℚ)) with hP
  have kills : aeval (A.φ.map (Int.cast : ℤ → PadicAlgCl p))
      (P.map (algebraMap ℚ (PadicAlgCl p))) = 0 := by
    rw [aeval_map_algebraMap, show A.φ.map (Int.cast : ℤ → PadicAlgCl p) =
      (Algebra.ofId ℚ (PadicAlgCl p)).mapMatrix (A.φ.map Int.cast) by ext; simp,
      aeval_algHom_apply, hP, minpoly.aeval, map_zero]
  have root : (P.map (algebraMap ℚ (PadicAlgCl p))).IsRoot A.eigenvalue := by
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := PadicAlgCl p) (by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have ne : A.incl v ≠ 0 := (map_ne_zero_iff _ A.injective).2 hv
    have := Module.End.aeval_apply_of_hasEigenvector (p := P.map (algebraMap ℚ (PadicAlgCl p)))
      (f := toLinAlgEquiv' (A.φ.map Int.cast))
      ⟨Module.End.mem_eigenspace_iff.2 ((A.mem_range _).1 ⟨v, rfl⟩), ne⟩
    rw [aeval_algHom_apply, kills, map_zero] at this
    exact (smul_eq_zero_iff_left ne).1 this.symm
  refine criterion p A.g _ A.Ω A.φ P (PadicAlgCl p) A.eigenvalue odd A.isPeriodMatrix A.isHom
    A.irreducible (minpoly.aeval _ _) (by rwa [← eval_map_algebraMap]) fun a w hw fixed => ?_
  obtain ⟨T, algebraic, trivial⟩ := torsion p A.g a A.Ω odd A.isPeriodMatrix
  have mem (z : ℂ) (hz : z ∈ T) : z ∈ j.fieldRange := by
    refine mem_fieldRange_of_isAlgebraic j ?_ (algebraic z hz)
    rintro x (hx | ⟨β, β', rfl⟩) <;>
      refine mem_fieldRange_of_isAlgebraic j (Set.image_subset_range j S) ?_
    · exact .of_pow (n := 32) (by norm_num) (by rw [Set.mem_ofPred.1 hx]; exact isAlgebraic_one)
    · exact A.isDefinedOver β β'
  have near : ∀ᶠ σ in globalGalois (PadicAlgCl p), ∀ z ∈ T, ∃ c, j c = z ∧ σ c = c :=
    (eventually_all_finset T).2 fun z hz => (mem z hz).elim fun c hc =>
      mem_iInf_of_mem c (mem_principal.2 fun σ hσ => ⟨c, hc, hσ⟩)
  have fixes : ∀ᶠ σ in localGalois p, ∀ v, w ⬝ᵥ A.incl (R σ v) = w ⬝ᵥ A.incl v := by
    refine eventually_map.2 <| (eventually_map.1 <|
      (near.and A.equivariant).filter_mono localGalois_le_global).mono ?_
    rintro σ ⟨hT, hσ⟩ v
    obtain ⟨τ, norm, extension⟩ := exists_isometry σ
    have above (c) : ((ι.trans τ).trans ι.symm) (j c) = j (σ.toRingEquiv c) :=
      ι.injective (by simp [hj, extension])
    obtain ⟨γ, hγ, acts⟩ := hσ _ above
    rw [acts, dotProduct_mulVec]
    refine congrArg (· ⬝ᵥ _) (fixed γ ⟨trivial _ γ (fun z hz => ?_) hγ, _, by simp [norm], hγ⟩)
    obtain ⟨c, rfl, hc⟩ := hT z hz
    rw [above, hc]
  have zero := eq_zero_of_span_eq_top rank (spans _ fixes)
    (f := dotProductBilin (PadicAlgCl p) (PadicAlgCl p) w ∘ₗ A.incl) (by rintro _ ⟨σ, hσ, rfl⟩; exact hσ)
  refine eq_zero_of_orthogonal A.irreducible.separable.map kills root hw fun x hx => ?_
  obtain ⟨v, rfl⟩ := (A.mem_range x).2 hx
  exact LinearMap.congr_fun zero v

end MainClauses.AnabelianReciprocity.ProP.Reduction
