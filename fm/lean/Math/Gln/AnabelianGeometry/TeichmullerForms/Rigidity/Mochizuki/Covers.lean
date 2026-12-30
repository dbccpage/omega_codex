import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Levels
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.KummerCocycle
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Cochains
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Hilbert90

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open Filter Topology

structure Cover (p : ℕ) [Fact p.Prime] (k F E : Type) (P : ProfiniteGrp.{0}) [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Algebra k F] [IsFunctionField k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    [MulSemiringAction P E] where
  t : F
  r : F
  pencil : IsCanonicalPencil k t r
  roots : RootSystem p k
  galois : Gal(E/F) ≃* P
  galois_smul (σ : Gal(E/F)) (y : E) : galois σ • y = σ y
  level : OpenNormalSubgroup P → IntermediateField F E
  mem_level {M y} : y ∈ level M ↔ ∀ γ ∈ M, γ • y = y
  mem_of_smul_eq {M γ} : (∀ y ∈ level M, γ • y = y) → γ ∈ M
  exists_mem_level (y : E) : ∃ M, y ∈ level M
  [isFunctionField : ∀ M, IsFunctionField k (level M)]
  pencil_level (M) : IsCanonicalPencil k (algebraMap F (level M) t) (algebraMap F _ r)
  dualBasis (M) : ∃ (e : Fin (2 * genus k (level M)) → P) (β : _ → P → ℤ_[p]), IsDualBasis M.toSubgroup e β
  kummer {M : OpenNormalSubgroup P} {β} : IsCharacter M.toSubgroup β → ∀ n, ∃ (y : E) (f : level M), y ≠ 0 ∧
    y ^ p ^ n = f ∧ (∀ v : Place k (level M), (p : ℤ) ^ n ∣ v.ord f) ∧ ∀ γ ∈ M, γ • y = roots.pow n (β γ) • y

attribute [instance] Cover.isFunctionField

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} (X : MarkedCurve g P)

theorem exists_eigenfunction (R : RootSystem p Qbar) {M : OpenNormalSubgroup P} {β : P → ℤ_[p]}
    (hβ : IsCharacter M.toSubgroup β) (n : ℕ) : ∃ (y : X.E) (f : X.cover M.toSubgroup), y ≠ 0 ∧ y ^ p ^ n = f ∧
      (∀ v : Place Qbar (X.cover M.toSubgroup), (p : ℤ) ^ n ∣ v.ord f) ∧ ∀ γ ∈ M, γ • y = R.pow n (β γ) • y := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hβ.1.isOpen_inter_preimage M.isOpen (isLocallyConstant_toZModPow n {0})) ⟨M.one_mem, by simp [hβ.map_one]⟩
  have one {γ} (hγ : γ ∈ N) : R.pow n (β γ) = 1 := (R.pow_eq_iff.2 (by simpa using (hN hγ).2)).trans R.pow_zero
  have le : X.cover M.toSubgroup ≤ X.cover N.toSubgroup := fun y hy =>
    MarkedCurve.mem_cover.2 fun γ hγ => MarkedCurve.mem_cover.1 hy γ (hN hγ).1
  obtain ⟨ψ, hψ⟩ := X.exists_galoisEquiv
  let ρ (σ : Gal(X.E/X.cover M.toSubgroup)) := ψ.symm (σ.restrictScalars X.F)
  have hρ (σ y) : ρ σ • y = σ y := by simp [ρ, ← hψ]
  have mem σ : ρ σ ∈ M.toSubgroup := X.mem_of_smul_eq M.toOpenSubgroup fun y hy => (hρ σ y).trans (σ.commutes ⟨y, hy⟩)
  obtain ⟨b, b0, hb⟩ := exists_coboundary (fun σ => R.pow n (β (ρ σ)) • (1 : X.E)) (fun σ τ => by
    rw [show ρ (σ * τ) = ρ σ * ρ τ from map_mul ψ.symm (σ.restrictScalars X.F) (τ.restrictScalars X.F),
      hβ.2 _ (mem σ) _ (mem τ), R.pow_add, ← hρ, smul_comm]
    simp [mul_smul]) <| by
    have : FiniteDimensional X.F (IntermediateField.extendScalars le) :=
      inferInstanceAs (FiniteDimensional X.F (X.cover N.toSubgroup))
    refine (krullTopology_mem_nhds_one_iff ..).2 ⟨.extendScalars le, .right X.F _ _, fun σ hσ => ?_⟩
    simp [one (X.mem_of_smul_eq N.toOpenSubgroup fun y hy => (hρ σ y).trans (hσ ⟨y, hy⟩))]
  have eigen (γ) (hγ : γ ∈ M) : γ • b⁻¹ = R.pow n (β γ) • b⁻¹ := by
    let σ : Gal(X.E/X.cover M.toSubgroup) :=
      .ofRingEquiv (f := (ψ γ).toRingEquiv) fun y => (hψ γ y).trans (MarkedCurve.mem_cover.1 y.2 γ hγ)
    have := hb σ
    rw [← hρ, show ρ σ = γ from ψ.symm_apply_apply γ] at this
    rw [smul_inv'']
    exact inv_eq_of_mul_eq_one_right (by rw [← smul_one_mul _ b⁻¹, ← mul_assoc, this, mul_inv_cancel₀ b0])
  let f : X.cover M.toSubgroup := ⟨b⁻¹ ^ p ^ n, MarkedCurve.mem_cover.2 fun γ hγ => by
    rw [smul_pow', eigen γ hγ, smul_pow, R.pow_pow, one_smul]⟩
  let y : X.cover N.toSubgroup := ⟨b⁻¹, MarkedCurve.mem_cover.2 fun γ hγ => by rw [eigen γ (hN hγ).1, one hγ, one_smul]⟩
  refine ⟨b⁻¹, f, inv_ne_zero b0, rfl, fun v => ?_, eigen⟩
  let φ := (IntermediateField.inclusion le).restrictScalars Qbar
  obtain ⟨w, rfl⟩ := Place.comap_surjective φ v
  obtain ⟨s, hs⟩ := (w.comap (IsScalarTower.toAlgHom Qbar X.F _)).exists_ord_eq_one
  have := (w.ord_map φ (algebraMap X.F _ s)).symm.trans (w.ord_map (IsScalarTower.toAlgHom Qbar X.F _) s)
  rw [hs, X.ramificationIndex_cover N.toOpenSubgroup] at this
  have e := w.ord_map φ f
  rw [Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) this, show φ f = y ^ p ^ n from rfl] at e
  exact ⟨w.ord y, by simpa using e.symm⟩

def Cover.of [RiemannExistence] (hP : IsProSurfaceGroup p g P) {t r : X.F} (h : IsCanonicalPencil Qbar t r) :
    Cover p Qbar X.F X.E P where
  t := t
  r := r
  pencil := h
  roots := (RootSystem.nonempty p Qbar).some
  galois := X.exists_galoisEquiv.choose.toMulEquiv.symm
  galois_smul σ y := (X.exists_galoisEquiv.choose_spec _ y).symm.trans
    (DFunLike.congr_fun (MulEquiv.apply_symm_apply _ σ) y)
  level M := X.cover M.toSubgroup
  mem_level := MarkedCurve.mem_cover
  mem_of_smul_eq := X.mem_of_smul_eq _
  exists_mem_level y := by simpa using X.exists_subset_cover {y}
  pencil_level M := h.map (IsScalarTower.toAlgHom Qbar X.F _) (X.ramificationIndex_cover M.toOpenSubgroup)
  dualBasis := exists_isDualBasis hP X
  kummer := exists_eigenfunction X _

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
