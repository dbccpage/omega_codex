import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistsAndDuals.RankOneCompatibility
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.LocalLanglandsHypotheses
set_option autoImplicit false
open NumberField Matrix Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompatibilityUnderTwist

theorem complexCharacter_inv_of_ne_zero (l : ℤ) (u z : ℂ) (hz : z ≠ 0) : ArchimedeanLanglandsParameter.complexQuasiCharacter l u z⁻¹ = ArchimedeanLanglandsParameter.complexQuasiCharacter (-l) (-u) z := by
  have hn : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz
  have hn' : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : z⁻¹ / ((‖z⁻¹‖ : ℝ) : ℂ) = (z / ((‖z‖ : ℝ) : ℂ))⁻¹ := by
    rw [norm_inv]; push_cast; field_simp
  have harg : ((‖z‖ : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hn.le]; exact Real.pi_pos.ne
  simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter]
  rw [e1, _root_.inv_zpow', norm_inv]
  congr 1
  push_cast
  rw [Complex.inv_cpow _ _ harg, ← Complex.cpow_neg]
  ring_nf

theorem val_inv_coe (x : (Quaternion ℝ)ˣ) (z : ℂ) (h : x.val = (z : Quaternion ℝ)) :
    (x⁻¹).val = ((z⁻¹ : ℂ) : Quaternion ℝ) := by
  rw [Units.val_inv_eq_inv_val, h]
  exact (map_inv₀ (Quaternion.ofComplex : ℂ →ₐ[ℝ] Quaternion ℝ) z).symm

theorem unit_ne {x : (Quaternion ℝ)ˣ} {z : ℂ} (h : x.val = (z : Quaternion ℝ)) : z ≠ 0 := fun e => by
  have := x.ne_zero
  rw [h, e] at this
  exact this (map_zero (Quaternion.ofComplex : ℂ →ₐ[ℝ] Quaternion ℝ))

theorem cls_dual {F : Type} [Field F] {τ : F →+* ℂ} {n : ℕ} (ρ : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ))
    (c : (Quaternion ℝ)ˣ → ℂ) (h : ArchimedeanWeilGroup.Cls ρ c) : ArchimedeanWeilGroup.Cls ρ.dual (fun x => c x⁻¹) := by
  obtain ⟨⟨ι, hι, b, l, u, hb⟩, htr⟩ := h
  refine ⟨⟨ι, hι, b.dualBasis, fun a => -l a, fun a => -u a, fun x z a hx => ?_⟩, fun x => ?_⟩
  · apply b.ext
    intro c'
    rw [Representation.dual_apply]
    simp only [Module.Dual.transpose_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    have hx' : (x⁻¹ : ArchimedeanLanglandsParameter.W τ).1.val = ((z⁻¹ : ℂ) : Quaternion ℝ) := by
      rw [Subgroup.coe_inv]; exact val_inv_coe _ _ hx
    rw [hb x⁻¹ z⁻¹ c' hx', map_smul, Module.Basis.dualBasis_apply_self]
    split_ifs with h
    · subst h; rw [complexCharacter_inv_of_ne_zero _ _ _ (unit_ne hx)]
    · simp
  · rw [Representation.dual_apply, LinearMap.trace_transpose', htr]
    rfl
theorem inComplex_inv_quaternion {x : (Quaternion ℝ)ˣ} (hx : ArchimedeanWeilGroup.InC x) : ArchimedeanWeilGroup.InC x⁻¹ := by
  obtain ⟨z, rfl, -⟩ := ArchimedeanWeilGroup.WeilGroupStructure.exists_eq_complexUnitToQuat_of_inC hx
  rw [← map_inv]; exact ArchimedeanWeilGroup.WeilGroupStructure.inC_complexUnitToQuat _

theorem traceComplex_map_neg (φ : ArchimedeanWeilGroup.ComplexParameter₄) (x : (Quaternion ℝ)ˣ) (hx : ArchimedeanWeilGroup.InC x) :
    ArchimedeanWeilGroup.trC (φ.map fun a => (-a.1, -a.2)) x = ArchimedeanWeilGroup.trC φ x⁻¹ := by
  obtain ⟨z, rfl, hz⟩ := ArchimedeanWeilGroup.WeilGroupStructure.exists_eq_complexUnitToQuat_of_inC hx
  have e2 : (⟨((ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat z)⁻¹).val.re, ((ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat z)⁻¹).val.imI⟩ : ℂ) = (z : ℂ)⁻¹ := by
    rw [← map_inv, ← Units.val_inv_eq_inv_val]
    show (⟨(((z⁻¹ : ℂˣ) : ℂ) : Quaternion ℝ).re, (((z⁻¹ : ℂˣ) : ℂ) : Quaternion ℝ).imI⟩ : ℂ) = _
    generalize ((z⁻¹ : ℂˣ) : ℂ) = w
    apply Complex.ext <;> simp
  simp only [ArchimedeanWeilGroup.trC, Multiset.map_map, Function.comp_def]
  rw [e2, ← hz]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [complexCharacter_inv_of_ne_zero _ _ _ z.ne_zero]

theorem resRC_map_dual (φ : ArchimedeanWeilGroup.RealParameter₃) :
    AutomorphicRepresentationsGL.restrictRealParameterToComplex (φ.map fun a => (SymmetricPowerDeduction.RI.dual a.1, -a.2)) = (AutomorphicRepresentationsGL.restrictRealParameterToComplex φ).map fun a => (-a.1, -a.2) := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a φ ih =>
    have d : (a ::ₘ φ).map (fun a => (SymmetricPowerDeduction.RI.dual a.1, -a.2)) = (SymmetricPowerDeduction.RI.dual a.1, -a.2) ::ₘ
        φ.map (fun a => (SymmetricPowerDeduction.RI.dual a.1, -a.2)) := Multiset.map_cons _ _ _
    have e : ∀ (ψ : ArchimedeanWeilGroup.RealParameter₃) b, AutomorphicRepresentationsGL.restrictRealParameterToComplex (b ::ₘ ψ) = AutomorphicRepresentationsGL.restrictRealParameterToComplex {b} + AutomorphicRepresentationsGL.restrictRealParameterToComplex ψ := fun ψ b => by
      simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex, Multiset.cons_bind]
    rw [d, e, e _ a, ih, Multiset.map_add]
    congr 1
    obtain ⟨⟨c, t⟩ | ⟨c, t⟩, x⟩ := a
    · simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex, SymmetricPowerDeduction.RI.dual]; ring
    · simp only [AutomorphicRepresentationsGL.restrictRealParameterToComplex, SymmetricPowerDeduction.RI.dual]
      simp [Multiset.insert_eq_cons]
      rw [add_comm (-(↑t * I) : ℂ)]
      exact Multiset.cons_swap _ _ 0

theorem resRC_dual (φ : ArchimedeanWeilGroup.RealParameter₃) :
    AutomorphicRepresentationsGL.restrictRealParameterToComplex (SymmetricPowerDeduction.Loc.dualP (l := WeilDeligneTheory.locR) φ) = (AutomorphicRepresentationsGL.restrictRealParameterToComplex φ).map fun a => (-a.1, -a.2) := resRC_map_dual φ

theorem norm_cpow_inv (r : ℝ) (hr : 0 < r) (w : ℂ) : ((r⁻¹ : ℝ) : ℂ) ^ w = ((r : ℝ) : ℂ) ^ (-w) := by
  have harg : ((r : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_pos.ne
  push_cast
  rw [Complex.inv_cpow _ _ harg, Complex.cpow_neg]

theorem traceReal_map_dual (φ : ArchimedeanWeilGroup.RealParameter₃) (x : (Quaternion ℝ)ˣ) :
    ArchimedeanWeilGroup.trR (φ.map fun a => (SymmetricPowerDeduction.RI.dual a.1, -a.2)) x = ArchimedeanWeilGroup.trR φ x⁻¹ := by
  by_cases hx : ArchimedeanWeilGroup.InC x
  · simp only [ArchimedeanWeilGroup.trR]
    rw [if_pos hx, if_pos (inComplex_inv_quaternion hx), resRC_map_dual, traceComplex_map_neg _ _ hx]
  · have hx' : ¬ ArchimedeanWeilGroup.InC x⁻¹ := fun h => hx (by simpa using inComplex_inv_quaternion h)
    simp only [ArchimedeanWeilGroup.trR]
    rw [if_neg hx, if_neg hx']
    have hn : (0 : ℝ) < ‖x.val‖ := norm_pos_iff.2 x.ne_zero
    have hni : ‖(x⁻¹).val‖ = ‖x.val‖⁻¹ := by rw [Units.val_inv_eq_inv_val, norm_inv]
    rw [Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    obtain ⟨⟨e, c⟩ | ⟨k, c⟩, t⟩ := a
    · simp only [Function.comp_apply, SymmetricPowerDeduction.RI.dual, Sum.map_inl, Sum.elim_inl, hni]
      rw [norm_cpow_inv _ hn]
      congr 1; push_cast; ring_nf
    · simp [SymmetricPowerDeduction.RI.dual]

theorem traceReal_dualP (φ : ArchimedeanWeilGroup.RealParameter₃) (x : (Quaternion ℝ)ˣ) :
    ArchimedeanWeilGroup.trR (SymmetricPowerDeduction.Loc.dualP (l := WeilDeligneTheory.locR) φ) x = ArchimedeanWeilGroup.trR φ x⁻¹ := traceReal_map_dual φ x

theorem isReal_comp {k K : Type} [Field k] [Field K] (σ : k ≃+* K) (τ : K →+* ℂ) :
    ComplexEmbedding.IsReal (τ.comp σ.toRingHom) ↔ ComplexEmbedding.IsReal τ := by
  constructor
  · intro h
    ext y
    have := congrArg (fun f : k →+* ℂ => f (σ.symm y)) h
    simpa [ComplexEmbedding.conjugate_coe_eq] using this
  · intro h
    ext y
    have := congrArg (fun f : K →+* ℂ => f (σ y)) h
    simpa [ComplexEmbedding.conjugate_coe_eq] using this

theorem infPar_dual (hW : ArchimedeanWeilGroup.W4a) {k : CharactersWithLocalConditions.Fld} [NumberField k] {K : Type} [Field K] (σ : k ≃+* K)
    (τ : K →+* ℂ) {n : ℕ} (a b : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) (φ φd : TotallyRealAndCMFunctoriality.Fam k)
    (h : AutomorphicRepComparison.InfPar (τ.comp σ.toRingHom) a φ) (hb : Nonempty (b.Equiv a.dual))
    (hre : ∀ w, φd.re w = SymmetricPowerDeduction.Loc.dualP (l := WeilDeligneTheory.locR) (φ.re w))
    (hco : ∀ w, φd.co w = (φ.co w).map fun c => (-c.1, -c.2)) :
    AutomorphicRepComparison.InfPar (τ.comp σ.toRingHom) b φd := by
  have tr : ∀ c c' : (Quaternion ℝ)ˣ → ℂ, ArchimedeanWeilGroup.Cls a c → (∀ x ∈ ArchimedeanLanglandsParameter.W τ, c x⁻¹ = c' x) → ArchimedeanWeilGroup.Cls b c' := by
    intro c c' hc he
    have h1 := cls_dual a c hc
    have h2 := ((hW K τ _ a.dual (fun x => c x⁻¹) h1).1 c' he)
    exact ((hW K τ _ a.dual c' h2).2.2.2.2 _ b).1 ⟨hb.some.symm⟩
  refine ⟨fun hr => tr _ _ (h.1 hr) fun x _ => by rw [hre, traceReal_dualP], fun hr => ?_⟩
  refine tr _ _ (h.2 hr) fun x hx => ?_
  have hτ : ¬ ArchimedeanWeilGroup.IsRealEmbedding τ := fun h' => hr (InfinitePlace.isReal_mk_iff.2 ((isReal_comp σ τ).2 h'))
  have hC : ArchimedeanWeilGroup.InC x := ArchimedeanWeilGroup.WeilGroupStructure.inC_of_not_isRealEmbedding hτ ⟨x, hx⟩
  have e : AdmissibleField.In.atEm φd (τ.comp σ.toRingHom) = (AdmissibleField.In.atEm φ (τ.comp σ.toRingHom)).map fun c => (-c.1, -c.2) := by
    simp only [AdmissibleField.In.atEm, dif_neg hr]
    split_ifs
    · exact hco _
    · rw [hco]; simp [AdmissibleField.In.cjC, Multiset.map_map, Function.comp_def]
  rw [e, traceComplex_map_neg _ _ hC]

end ArtinGaloisProofs.CompatibilityUnderTwist
