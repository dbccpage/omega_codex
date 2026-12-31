import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Gram.Adjoint
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.BackgroundStatement
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Members

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density
open Function Module Submodule
open scoped Matrix

namespace Gram

variable {p g r : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] {ψ : P →* ℂ_[p]} {t : Character p P} {c : Fin r → P → ℂ_[p]}

theorem exists_character (hψ : IsLocallyConstant ψ) :
    ∃ t : Character p P, ∀ x, ψ x = algebraMap (PadicAlgCl p) ℂ_[p] (t x) := by
  have := ψ.ker.quotient_finite_of_isOpen (hψ.isOpen_fiber 1)
  have algebraic (x) : ∃ z, algebraMap (PadicAlgCl p) ℂ_[p] z = ψ x := by
    refine IsIntegral.mem_range_algebraMap_of_minpoly_splits (R := PadicAlgCl p)
      (.of_pow (Nat.pos_of_ne_zero ψ.ker.index_ne_zero_of_finite) ?_) (IsAlgClosed.splits _)
    rw [← map_pow, ψ.ker.pow_index_mem x]
    exact isIntegral_one
  choose t ht using algebraic
  have injective := (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  exact ⟨MonoidHom.toHomUnits ⟨⟨t, injective (by simp only [ht, map_one])⟩,
    fun x y => injective (by simp only [ht, map_mul])⟩, fun x => (ht x).symm⟩

variable [TotallyDisconnectedSpace P] (hP : IsProSurfaceGroup p g P) (ht : IsOpen (t.ker : Set P))
  (ne : t ≠ 1) (hψ : ∀ x, ψ x = algebraMap (PadicAlgCl p) ℂ_[p] (t x)) (hc : IsCocycleBasis ψ c)
include hP ht ne hψ hc

theorem rank_le : r ≤ 2 * g - 2 := by
  obtain ⟨a, b, h⟩ := hP.exists_presentation
  let d : (Fin r → ℂ_[p]) × ℂ_[p] →ₗ[ℂ_[p]] P → ℂ_[p] :=
    (Fintype.linearCombination _ c).coprod (.toSpanSingleton _ _ fun x => ψ x - 1)
  have basis (f) : _ ↔ ∃! v, f = d v := (hc f).trans (by simp [d, funext_iff, Fintype.linearCombination_apply])
  have hd : Injective d := (injective_iff_map_eq_zero d).2 fun v e =>
    ((basis 0).1 ⟨continuous_const, by simp⟩).unique e.symm d.map_zero.symm
  have cocycle (v) := (basis (d v)).2 ⟨v, rfl, fun _ e => hd e.symm⟩
  let L := (LinearMap.funLeft ℂ_[p] ℂ_[p] a).prod (.funLeft _ _ b) ∘ₗ d
  have injective : Injective L := (injective_iff_map_eq_zero L).2 fun v e => by
    have one : d v 1 = 0 := by simpa using (cocycle v).2 1 1
    exact (map_eq_zero_iff d hd).1 <| funext <| mem_of_generators hP.1 h
      { carrier := {x | d v x = 0}
        one_mem' := one
        mul_mem' := by simp +contextual [(cocycle v).2]
        inv_mem' := fun {x} (hx : d v x = 0) => by simpa [one, hx] using ((cocycle v).2 x⁻¹ x).symm }
      (isClosed_eq (cocycle v).1 continuous_const) (congrFun (congrArg Prod.fst e))
      (congrFun (congrArg Prod.snd e))
  have proper : LinearMap.range L ≠ ⊤ := fun top => foxRelation_ne_zero hP.1 h ht ne <| by
    refine LinearMap.ext fun u => ?_
    let i := Algebra.linearMap (PadicAlgCl p) ℂ_[p]
    obtain ⟨l, hl⟩ := i.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (algebraMap (PadicAlgCl p) ℂ_[p]).injective)
    obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1 top (i ∘ u.1, i ∘ u.2)
    have crossed : IsCrossedHom t fun x => l (d v x) := fun x y => by
      simp only [(cocycle v).2, hψ, ← Algebra.smul_def, map_add, map_smul, smul_eq_mul]
    have fox := (crossed.apply_surfaceWord a b).symm.trans (h.1 ▸ crossed.apply_one)
    refine (congrArg _ (Prod.ext (funext fun j => .symm ?_) (funext fun j => .symm ?_))).trans fox
    exacts [(congrArg (l <| ·.1 j) hv).trans (LinearMap.congr_fun hl _),
      (congrArg (l <| ·.2 j) hv).trans (LinearMap.congr_fun hl _)]
  have : r + 1 < g + g := by simpa [LinearMap.finrank_range_of_inj injective] using finrank_lt proper
  omega

theorem exists_baseChange : r = 2 * g - 2 ∧
    ∃ θ : End (PadicAlgCl p) (Member t) →* Matrix (Fin r) (Fin r) ℂ_[p],
      (∀ T, (θ T).trace = algebraMap _ _ (LinearMap.trace _ _ T)) ∧
      (∀ (z : PadicAlgCl p) T, θ (z • T) = algebraMap _ ℂ_[p] z • θ T) ∧
      ∀ κ a, FixesCharacter t κ → IsCocycleMatrix ψ c κ a → θ (memberAction t κ) = aᵀ := by
  have := hP.finiteDimensional_cohomology ht
  obtain ⟨x, b, hb⟩ := exists_basis (span_memberClass t) (hP.finrank_member ht ne)
  have hx (j) : t (x j) = 1 := by_contra fun n => b.ne_zero j <|
    (hb j).trans (LinearMap.ext fun f => f.2.1.2.1 _ n)
  have combination (j) : ∃ B : Fin r → ℂ_[p], ∀ y, t y = 1 →
      algebraMap _ _ (b.repr (memberClass t y) j) = ∑ i, B i * c i y := by
    obtain ⟨d, hd⟩ := ((bijective_dual_eval (PadicAlgCl p) (cohomology t)).2.comp
      (cohomologyClass_surjective ht ne)) (b.coord j)
    obtain ⟨v, hv, -⟩ := (hc fun y => algebraMap _ _ (d.1 y)).1
      ⟨(continuous_algebraMap _ _).comp d.2.1, fun y z => by rw [d.2.2, map_add, map_mul, hψ]⟩
    refine ⟨v.1, fun y hy => ?_⟩
    rw [← b.coord_apply, ← hd]
    simpa [hψ, hy, cohomologyClass_apply ht d hy] using hv y
  choose rows hB using combination
  let B := Matrix.of rows
  let A := Matrix.of fun i j => c i (x j)
  have left : B * A = 1 := Matrix.ext fun i j => (hB i _ (hx j)).symm.trans <| by
    rw [← hb, b.repr_self_apply, Matrix.one_apply, apply_ite (algebraMap _ _), map_one, map_zero]
    simp only [eq_comm]
  obtain rfl : r = 2 * g - 2 := (rank_le hP ht ne hψ hc).antisymm <| by
    simpa [left] using (Matrix.rank_mul_le_left B A).trans B.rank_le_width
  have right : A * B = 1 := mul_eq_one_comm.1 left
  let R := (Algebra.ofId (PadicAlgCl p) ℂ_[p]).mapMatrix.comp (LinearMap.toMatrixAlgEquiv b).toAlgHom
  have hR (T i j) : R T i j = algebraMap _ _ (b.repr (T (b j)) i) :=
    congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (LinearMap.toMatrixAlgEquiv_apply b T i j)
  refine ⟨rfl, ⟨⟨fun T => A * R T * B, by rw [map_one, mul_one, right]⟩, fun T U => ?_⟩,
    fun T => ?_, fun z T => ?_, fun κ a hκ ha => ?_⟩ <;> dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  · simp only [map_mul, mul_assoc, ← mul_assoc B A, left, one_mul]
  · rw [Matrix.trace_mul_cycle, left, one_mul, LinearMap.trace_eq_matrix_trace _ b]
    exact (AddMonoidHom.map_trace (algebraMap (PadicAlgCl p) ℂ_[p]) _).symm
  · rw [map_smul, algebraMap_smul, mul_smul_comm, smul_mul_assoc]
  suffices R (memberAction t κ) = B * (aᵀ * A) by
    rw [this, ← mul_assoc A, right, one_mul, mul_assoc, right, mul_one]
  ext i j
  rw [hR, hb, memberAction_memberClass hκ, hB _ _ ((hκ.2 _).trans (hx j))]
  choose z hz using ha
  simp [Matrix.mul_apply, hz, hψ, hx, A, B]

end Gram

theorem exists_hasGram {p g : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] (hP : IsProSurfaceGroup p g P)
    (hg : 2 ≤ g) {ψ : P →* ℂ_[p]} (hψ : IsLocallyConstant ψ) (ne : ψ ≠ 1) {N N' : Set (MulAut P)}
    (hN' : ∀ α ∈ N', Continuous α ∧ ∀ y, FixesClass α y)
    (hN : ∀ κ ∈ N, ∃ γ : P, ∃ α ∈ N', κ = MulAut.conj γ * α) (big : SpansAdjoint ψ N) :
    ∃ t : Character p P, IsOpen (t.ker : Set P) ∧ t ≠ 1 ∧ (∀ y, ψ y = 1 → t y = 1) ∧
      HasGram (adjoint (memberTrace t)) ((2 * g - 2) ^ 2 - 1) N' := by
  obtain ⟨t, e⟩ := Gram.exists_character hψ
  have ker : ψ.ker = t.ker := Subgroup.ext fun y => by
    rw [MonoidHom.mem_ker, e, FaithfulSMul.algebraMap_eq_one_iff, Units.val_eq_one, MonoidHom.mem_ker]
  have ht : IsOpen (t.ker : Set P) := ker ▸ hψ.isOpen_fiber 1
  replace ne : t ≠ 1 := fun h => ne (MonoidHom.ext fun y => by simp [e, h])
  have fixes (α) (hα : α ∈ N') : FixesCharacter t α := ⟨(hN' α hα).1, fun y => by
    simpa [mul_inv_eq_one] using Subgroup.topologicalClosure_minimal _
      (Abelianization.commutator_subset_ker t) (t.ker.isClosed_of_isOpen ht) ((hN' α hα).2 y)⟩
  obtain ⟨r, c, hc, big⟩ := big
  obtain ⟨rfl, θ, trace, smul, matrix⟩ := Gram.exists_baseChange hP ht ne e hc
  have : NeZero (2 * g - 2) := ⟨by omega⟩
  obtain ⟨n, hn, det⟩ := Gram.hasGram_adjoint (θ.comp (memberRepresentation t)) (N := {α | α.1 ∈ N'})
    (big := big) <| by
      rintro a ⟨κ, hκ, ha⟩
      obtain ⟨γ, α, hα, rfl⟩ := hN κ hκ
      have := matrix _ a (.mul (.conj γ) (fixes α hα)) ha
      rw [memberAction_mul (.conj γ) (fixes α hα), memberAction_conj, smul_one_mul, smul] at this
      exact ⟨_, ⟨α, fixes α hα⟩, hα, (congrArg Matrix.transpose this).symm⟩
  refine ⟨t, ht, ne, fun y hy => ker.le hy, fun i => n i, hn, ?_⟩
  rw [← map_ne_zero (algebraMap (PadicAlgCl p) ℂ_[p]), RingHom.map_det]
  refine ne_of_eq_of_ne (congrArg _ (Matrix.ext fun i j => ?_)) det
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, adjoint, MonoidHom.comp_apply, trace]
  rw [map_sub, map_one, map_mul]
  rfl

end MainClauses.AnabelianReciprocity.ProP.Density
