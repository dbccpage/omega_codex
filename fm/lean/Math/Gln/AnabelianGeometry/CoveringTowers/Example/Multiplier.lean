import Gln.AnabelianGeometry.CoveringTowers.Example.Statement
import Gln.AnabelianGeometry.CoveringTowers.First.Symplectic
import Gln.AnabelianGeometry.CoveringTowers.Forms.Layers.Quotient
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Homology
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Example

open Function Matrix AnabelianReciprocityLaw.Reduction AnabelianReciprocityLaw.Layers.Homology

namespace Multiplier

section Forms

variable {l R F : Type} [Fintype l] [DecidableEq l] [CommRing R] [Field F]

theorem vecMul_J_dotProduct_self (v : l ⊕ l → R) : (v ᵥ* J l R) ⬝ᵥ v = 0 := by
  simp [J, vecMul_fromBlocks, dotProduct, vecMul_neg, mul_comm]

theorem exists_mulVec_eq_smul {T : Matrix l l F} {v w : l → F} {c : F} (hw : w ≠ 0) (hwv : w ⬝ᵥ v = 0)
    (h : T * (1 + vecMulVec v w) = c • ((1 + vecMulVec v w) * T)) : ∃ a : F, T *ᵥ v = a • v := by
  have key (x : l → F) : T *ᵥ x + (w ⬝ᵥ x) • T *ᵥ v = c • (T *ᵥ x + (w ⬝ᵥ T *ᵥ x) • v) := by
    simpa only [smul_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      mulVec_add, mulVec_smul] using congrArg (· *ᵥ x) h
  suffices ∃ a b : F, a ≠ 0 ∧ a • T *ᵥ v = b • v by
    obtain ⟨a, b, ha, h⟩ := this
    exact ⟨a⁻¹ * b, by rw [mul_smul, ← h, inv_smul_smul₀ ha]⟩
  obtain rfl | hc := eq_or_ne 1 c
  · obtain ⟨x, hx⟩ := not_forall.1 (mt (dotProduct_eq_zero w) hw)
    exact ⟨_, w ⬝ᵥ T *ᵥ x, hx, by simpa using key x⟩
  · refine ⟨1 - c, c * (w ⬝ᵥ T *ᵥ v), sub_ne_zero.2 hc, ?_⟩
    have := key v
    rw [hwv] at this
    linear_combination (norm := module) this

theorem exists_eq_smul_one (φ : R →+* F) {T : Matrix (l ⊕ l) (l ⊕ l) F}
    (h : ∀ A ∈ symplecticGroup l R, ∃ c : F, T * A.map φ = c • (A.map φ * T)) : ∃ a : F, T = a • 1 := by
  have key (v : l ⊕ l → R) : ∃ a : F, T *ᵥ (φ ∘ v) = a • φ ∘ v := by
    by_cases hv : φ ∘ v = 0
    · exact ⟨0, by simp [hv]⟩
    obtain ⟨c, hc⟩ := h (1 + vecMulVec v v * J l R) <| by
      simpa [Symplectic.transvection, vecMulVec_mul] using Symplectic.transvection_mem v 1
    have : (1 + vecMulVec v v * J l R).map φ = 1 + vecMulVec (φ ∘ v) ((φ ∘ v) ᵥ* J l F) := by
      rw [← vecMulVec_mul, Matrix.map_add _ φ.map_add, Matrix.map_mul, map_J, Matrix.map_one _ φ.map_zero φ.map_one]
      congr 2
      ext
      simp [vecMulVec_apply]
    refine exists_mulVec_eq_smul (c := c) (fun e => hv ?_) (vecMul_J_dotProduct_self _) (this ▸ hc)
    simpa [J_squared, vecMul_neg] using congrArg (· ᵥ* J l F) e
  have hT : T.IsDiag := fun i j hij => by
    obtain ⟨a, ha⟩ := key (Pi.single j 1)
    simpa [mulVec, dotProduct, Pi.single_apply, hij] using congrFun ha i
  obtain ⟨a, ha⟩ := key 1
  refine ⟨a, ?_⟩
  rw [← hT.diagonal_diag] at ha ⊢
  rw [smul_one_eq_diagonal]
  exact congrArg diagonal (funext fun i => by simpa [mulVec_diagonal] using congrFun ha i)

end Forms

variable {K : Type} [Field K] [NumberField K] {p g : ℕ} [Fact p.Prime] {Y : AnabelianReciprocityLaw.Extension K}

theorem multiplier_eq {G : ProfiniteGrp.{0}} (ρ : FullRepresentation p g G) {χ : G → ℚ_[p]}
    {B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ_[p]} (hB : B ≠ 0)
    (h : ∀ γ, ((ρ.hom γ).map PadicInt.Coe.ringHom)ᵀ * B * (ρ.hom γ).map PadicInt.Coe.ringHom = χ γ • B)
    (γ : G) : ρ.multiplier γ = χ γ := by
  let φ : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  have key (γ : G) (m : ℤ_[p]) (hm : ρ.hom γ * J _ _ * (ρ.hom γ)ᵀ = m • J _ _) :
      φ m • (J _ _ * B * (ρ.hom γ).map φ) = χ γ • ((ρ.hom γ).map φ * (J _ _ * B)) := by
    have := congrArg (·.map φ) hm
    simp only [Matrix.map_mul, map_J, transpose_map, Matrix.map_smul' _ _ _ φ.map_mul] at this
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← this, ← mul_smul_comm, ← mul_smul_comm, ← h]
    simp only [mul_assoc, φ]
  obtain ⟨a, ha⟩ := exists_eq_smul_one φ (T := J _ _ * B) fun A hA => by
    obtain ⟨γ, rfl⟩ := ρ.full A hA
    exact ⟨χ γ, by simpa using key γ 1 (by simpa using SymplecticGroup.mem_iff.1 hA)⟩
  have hu : IsUnit ((ρ.hom γ).map φ) := ((Group.isUnit γ).map ρ.hom).map φ.mapMatrix
  have hT : J (Fin g) ℚ_[p] * B ≠ 0 :=
    mt ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)).mul_right_eq_zero.1 hB
  refine smul_left_injective ℚ_[p] (mt hu.mul_left_eq_zero.1 hT) ((key γ _ (ρ.similitude γ)).trans ?_)
  simp [ha]

theorem exists_injective (hY : Y.HasType g 0) (M : Y.Model K) :
    ∃ T : cohomology M.C p →ₗ[ℚ_[p]] Fin g ⊕ Fin g → ℚ_[p], Injective T := by
  obtain ⟨a, b, c, hP, -⟩ := hY
  choose s hs using fun i => geometricMap_surjective M (Sum.elim a b i)
  refine ⟨LinearMap.funLeft _ _ s ∘ₗ Submodule.subtype _, (injective_iff_map_eq_zero _).2 fun u hu => ?_⟩
  have : T1Space (Multiplicative ℚ_[p]) := inferInstanceAs (T1Space ℚ_[p])
  obtain ⟨f, hc, hf, -⟩ :=
    exists_descent M (.mk' (fun s => Multiplicative.ofAdd (u.1 s)) u.2.2.1) u.2.1 u.2.2.2
  have h (i) : f (Sum.elim a b i) = 1 := hs i ▸ (hf _).trans (congrFun hu i)
  have := f.ker.topologicalClosure_minimal le_rfl (isClosed_singleton.preimage hc)
  rw [AnabelianReciprocityLaw.Layers.Cusps.topologicalClosure_eq_top (H := f.ker) hP (fun i => h (.inl i)) (fun i => h (.inr i))
    fun i => i.elim0] at this
  exact Subtype.ext (funext fun x => (hf x).symm.trans (this trivial))

theorem exists_basis (hY : Y.HasType g 0) (M : Y.Model K)
    (h : Y.Δ →ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p])) (hh : Surjective h) :
    ∃ b : Module.Basis (Fin g ⊕ Fin g) ℚ_[p] (cohomology M.C p),
      ∀ i s, (b i).1 s = (h (geometricMap M s)).toAdd i := by
  let b (i : Fin g ⊕ Fin g) : cohomology M.C p := ⟨fun s => (h (geometricMap M s)).toAdd i,
    continuous_subtype_val.comp ((continuous_apply i).comp (continuous_toAdd.comp
      (h.continuous.comp (continuous_geometricMap M)))), by simp, fun V hV s hs => by
    have : geometricMap M s = 1 := Subtype.ext <| (cuspidal_or_eq_one M hV hs).resolve_left
      fun ⟨I, hI, _⟩ => (Forms.Layers.cuspGroups_eq_empty hY).le hI
    simp [this]⟩
  have hb : LinearIndependent ℚ_[p] b := Fintype.linearIndependent_iff.2 fun c hc i => by
    obtain ⟨s, hs : h (geometricMap M s) = _⟩ :=
      hh.comp (geometricMap_surjective M) (.ofAdd (Pi.single i 1))
    simpa [-Fintype.sum_sum_type, b, hs, Pi.single_apply, apply_ite fun z : ℤ_[p] => (z : ℚ_[p])] using
      congrArg (·.1 s) hc
  obtain ⟨T, hT⟩ := exists_injective (p := p) hY M
  have := FiniteDimensional.of_injective T hT
  refine ⟨.mk hb (hb.span_eq_top_of_card_eq_finrank' (hb.fintype_card_le_finrank.antisymm ?_)).ge,
    fun i s => by rw [Module.Basis.mk_apply]⟩
  simpa using T.finrank_le_finrank_of_injective hT

theorem exists_weilPairing (weil : AnabelianReciprocityLaw.Complements.WeilPairingExists) (hY : Y.HasType g 0) (M : Y.Model K)
    (r : AnabelianReciprocityLaw.GaloisGroup K →ₜ* Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p])
    (h : Y.Δ →ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p])) (hh : Surjective h)
    (hr : ∀ y x, (h (MulAut.conjNormal y x)).toAdd = r (Y.proj y) *ᵥ (h x).toAdd) :
    ∃ B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ_[p], B.det ≠ 0 ∧ ∀ σ,
      ((r σ).map PadicInt.Coe.ringHom)ᵀ * B * (r σ).map PadicInt.Coe.ringHom =
        ((cyclotomicCharacter _ p σ.toRingEquiv : ℤ_[p]) : ℚ_[p]) • B := by
  obtain ⟨b, hb⟩ := exists_basis hY M h hh
  obtain ⟨e⟩ : Nonempty (Fin g ⊕ Fin g ≃ Fin (g + g)) := ⟨finSumFinEquiv⟩
  let r₀ : AnabelianReciprocityLaw.GaloisGroup K →* Matrix (Fin (g + g)) (Fin (g + g)) ℚ_[p] :=
    ⟨⟨fun σ => ((r σ).map PadicInt.Coe.ringHom).submatrix e.symm e.symm, by simp⟩, by simp⟩
  have hc : Continuous r₀ := (r.continuous.matrix_map continuous_subtype_val).matrix_submatrix _ _
  obtain ⟨B, hB, H⟩ := weil K M.C M.θ p _ ⟨r₀.toHomUnits, Units.continuous_iff.2 ⟨hc, hc.comp continuous_inv⟩⟩
    M.θ_algebraMap ⟨b.reindex e, fun s σ hσ x y hy => by
      obtain rfl : σ = Y.proj (M.f s) :=
        AlgEquiv.ext fun z => M.θ.injective ((hσ z).trans (M.proj_apply s z).symm)
      have : geometricMap M y = MulAut.conjNormal (M.f s) (geometricMap M x) :=
        Subtype.ext (by simp [geometricMap, hy])
      ext i
      simp only [Module.Basis.reindex_apply, hb, this, hr]
      exact (PadicInt.Coe.ringHom.map_mulVec _ _ _).trans (e.symm.sum_comp _).symm⟩
  refine ⟨B.submatrix e e, by simpa using hB, fun σ => ?_⟩
  have := congrArg (·.submatrix e e) (show (r₀ σ)ᵀ * B * r₀ σ = _ from H σ)
  simp only [← submatrix_mul_equiv _ _ _ e] at this
  simpa [r₀, submatrix_smul] using this

end Multiplier

theorem multiplierTheorem_of (weil : AnabelianReciprocityLaw.Complements.WeilPairingExists) : MultiplierTheorem := by
  intro K _ _ p g _ Y Φ ρ hg hY hC ⟨f, hf, hπ⟩ ⟨h, hh, hρ⟩ σ
  obtain ⟨M⟩ := (AnabelianReciprocityLaw.curveOverIffModel K K Y).1 ((AnabelianReciprocityLaw.curveIffCurveOver K Y).1 hC)
  obtain ⟨d, hd, hdf⟩ :=
    Forms.Layers.exists_kernel_surjection (π := Y.proj) (π' := Φ.proj.toMonoidHom) f hf hπ
  obtain ⟨B, hB, H⟩ := Multiplier.exists_weilPairing weil hY M ρ.hom (h.comp d) (hh.comp hd) fun y x => by
    have : d (MulAut.conjNormal y x) = MulAut.conjNormal (f y) (d x) := Subtype.ext <| by
      rw [hdf, MulAut.conjNormal_apply, MulAut.conjNormal_apply, hdf, map_mul, map_mul, map_inv]
    exact (congrArg (h · |>.toAdd) this).trans (hπ y ▸ hρ (f y) (d x))
  have : NeZero g := ⟨by omega⟩
  exact Subtype.ext (Multiplier.multiplier_eq ρ (fun e : B = 0 => hB (by simp [e])) H σ)

end MainClauses.AnabelianReciprocity.Tower.Example
