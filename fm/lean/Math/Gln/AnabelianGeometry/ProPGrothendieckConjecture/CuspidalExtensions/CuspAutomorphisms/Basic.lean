import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F)

theorem isConj_cusp_mul_of_isConj_one (β : MulAut P) (hβ : Continuous β) (c c' : Multiplicative ℤ_[p] →ₜ* P) (u t : ℤ_[p])
    (h : IsConj (c' (ofAdd u)) (β (c (ofAdd 1)))) : IsConj (c' (ofAdd (u * t))) (β (c (ofAdd t))) := by
  obtain ⟨q, hq⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨q, (map_apply_ofAdd_eq_conj_of_one c c' β.toMonoidHom hβ u q hq.symm t).symm⟩

def lastCuspAutGroup : Subgroup (MulAut P × MulAut F × ℤ_[p]ˣ) where
  carrier := {b | A.IsLastCuspAutomorphism b}
  one_mem' := ⟨continuous_id, fun _ => rfl, fun t => by simp, 1, fun i => IsConj.refl _⟩
  mul_mem' := by
    rintro a b ⟨a1, a2, a3, s, a4⟩ ⟨b1, b2, b3, s', b4⟩
    refine ⟨a1.comp b1, fun q => ?_, fun t => ?_, s * s', fun i => ?_⟩
    · simp [a2, b2]
    · simp [a3, b3, mul_assoc]
    · have h1 := isConj_cusp_mul_of_isConj_one a.1 a1 _ _ _ (b.2.2 : ℤ_[p]) (a4 (s' i))
      have h2 := (a.1.toMonoidHom).map_isConj (b4 i)
      exact h1.trans h2
  inv_mem' := by
    rintro a ⟨a1, a2, a3, s, a4⟩
    refine ⟨Continuous.continuous_symm_of_equiv_compact_to_t2 (f := a.1.toEquiv) a1, fun q => ?_, fun t => ?_, s⁻¹, fun i => ?_⟩
    · apply a.2.1.injective
      rw [← a2]; simp
    · apply a.1.injective
      rw [a3]; simp
    · have h1 := isConj_cusp_mul_of_isConj_one a.1 a1 _ _ _ ((a.2.2⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) (a4 (s⁻¹ i))
      have h2 := ((a.1⁻¹ : MulAut P).toMonoidHom).map_isConj h1
      simpa using h2.symm

theorem map_lastCusp_eq_one (t : ℤ_[p]) : A.φ (A.c t) = 1 := by
  have h1 : A.φ (A.T.c (Fin.last n) (ofAdd 1)) = 1 := by
    have : A.T.c (Fin.last n) (ofAdd 1) ∈ (A.φ.toMonoidHom.ker : Set P) := by
      rw [A.ker]; exact subset_closure (Subgroup.subset_normalClosure rfl)
    exact this
  have := continuous_hom_padicInt_ext_one (A.φ.toMonoidHom.comp (A.T.c (Fin.last n)).toMonoidHom) 1
    (A.φ.continuous_toFun.comp (A.T.c _).continuous_toFun) continuous_const h1
  exact DFunLike.congr_fun this (ofAdd t)

theorem lastCusp_add (s t : ℤ_[p]) : A.c (s + t) = A.c s * A.c t := by simp [FilledCuspSurfaceGroup.c, ofAdd_add]
theorem lastCusp_zero : A.c 0 = 1 := by simp [FilledCuspSurfaceGroup.c]
theorem lastCusp_neg (t : ℤ_[p]) : A.c (-t) = (A.c t)⁻¹ := by simp [FilledCuspSurfaceGroup.c, ofAdd_neg]
theorem continuous_lastCusp : Continuous A.c := (A.T.c _).continuous_toFun.comp continuous_ofAdd

def lastCuspConj (t : ℤ_[p]) : lastCuspAutGroup A := ⟨(MulAut.conj (A.c t), 1, 1), by
  refine ⟨?_, fun q => ?_, fun s => ?_, 1, fun i => ?_⟩
  · change Continuous fun q => A.c t * q * (A.c t)⁻¹
    fun_prop
  · simp [map_lastCusp_eq_one]
  · simp only [MulAut.conj_apply, Units.val_one, one_mul]
    rw [← lastCusp_add, add_comm, lastCusp_add]; simp
  · exact isConj_iff.2 ⟨A.c t, by simp⟩⟩

theorem lastCuspConj_add (s t : ℤ_[p]) : lastCuspConj A (s + t) = lastCuspConj A s * lastCuspConj A t := by
  apply Subtype.ext; simp [lastCuspConj, lastCusp_add]
theorem lastCuspConj_zero : lastCuspConj A 0 = 1 := by
  apply Subtype.ext; simp [lastCuspConj, lastCusp_zero]
theorem mul_lastCuspConj (b : lastCuspAutGroup A) (t : ℤ_[p]) : b * lastCuspConj A t = lastCuspConj A (b.1.2.2 * t) * b := by
  apply Subtype.ext
  refine Prod.ext ?_ ((mul_one b.1.2).trans (one_mul b.1.2).symm)
  ext q
  simp [lastCuspConj, ← b.2.2.2.1 t]

theorem En_lastCuspAutGroup (b : lastCuspAutGroup A) : A.MovesKernelCusps b.1.1.toMonoidHom b.1.2.2 b.1.2.1 :=
  ⟨b.2.1, fun q => ⟨b.1.1 q, b.2.2.1 q, by simp [b.2.2.2.1 1]⟩⟩

theorem En_conj₂ (x : P) : A.MovesKernelCusps (MulAut.conj x).toMonoidHom 1 (A.φ x * ·) := by
  refine ⟨?_, fun q => ⟨x * q, by simp, by simp [mul_assoc]⟩⟩
  change Continuous fun q => x * q * x⁻¹
  fun_prop

theorem continuous_lastCuspAutGroup_induced (b : lastCuspAutGroup A) : Continuous b.1.2.1 := by
  have hq : Topology.IsQuotientMap A.φ := (A.φ.continuous_toFun.isClosedMap).isQuotientMap A.φ.continuous_toFun A.onto
  rw [hq.continuous_iff]
  have : (b.1.2.1 : F → F) ∘ A.φ = A.φ ∘ b.1.1 := funext fun q => (b.2.2.1 q).symm
  rw [this]
  exact A.φ.continuous_toFun.comp b.2.1

variable {A} (Λ : KernelMeasureFiltration A)
def trivialModFiltrationAut (j : ℕ) : Subgroup (lastCuspAutGroup A) where
  carrier := {b | b.1.2 = 1 ∧ ∀ q, b.1.1 q * q⁻¹ ∈ Λ.H j}
  one_mem' := ⟨rfl, fun q => by simp⟩
  mul_mem' := by
    rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
    refine ⟨by simp [a1, b1], fun q => ?_⟩
    have := mul_mem (a2 (b.1.1 q)) (b2 q)
    simpa [mul_assoc] using this
  inv_mem' := by
    rintro a ⟨a1, a2⟩
    refine ⟨by simp [a1], fun q => ?_⟩
    have := inv_mem (a2 (a.1.1⁻¹ q))
    simpa using this

theorem conj_mem_trivialModFiltrationAut (j : ℕ) (σ b : lastCuspAutGroup A) (h : b ∈ trivialModFiltrationAut Λ j) : σ * b * σ⁻¹ ∈ trivialModFiltrationAut Λ j := by
  refine ⟨by simp [h.1], fun q => ?_⟩
  have := (Λ.en _ _ _ (En_lastCuspAutGroup A σ) j _ (h.2 (σ.1.1⁻¹ q))).1
  simpa using this

theorem mem_trivialModFiltrationAut_one_iff (b : lastCuspAutGroup A) : b ∈ trivialModFiltrationAut Λ 1 ↔ b.1.2 = 1 := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun q => ?_⟩⟩
  rw [Λ.one]
  change A.φ _ = 1
  simp [b.2.2.1 q, h]

theorem trivialModFiltrationAut_antitone {i j : ℕ} (h : i ≤ j) : trivialModFiltrationAut Λ j ≤ trivialModFiltrationAut Λ i := fun _ hb =>
  ⟨hb.1, fun q => (antitone_nat_of_succ_le Λ.anti h) (hb.2 q)⟩
end ProPGrothendieck.CuspidalExtension
