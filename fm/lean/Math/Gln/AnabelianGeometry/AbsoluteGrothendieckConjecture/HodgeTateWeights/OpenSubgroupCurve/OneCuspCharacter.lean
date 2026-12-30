import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.PrescribedValues

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductTowers.CP
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem cyc_eq_cyc_conj_of_eq_inf (V : Subgroup F) [Finite (F ⧸ V)] (hV : IsOpen (V : Set F)) (w t : F) (i : subgroupCusps V x) {v s : F}
    (hv : v ∈ V) (hs : s ∈ Cyc (x i.1)) (ht : t = v * subgroupCuspConjugator V x i * s)
    (h : Cyc w = Cyc (t * x i.1 * t⁻¹) ⊓ V) : Cyc w = Cyc (v * subgroupCuspGenerator V x i * v⁻¹) := by
  have e : t * x i.1 * t⁻¹ = v * (subgroupCuspConjugator V x i * x i.1 * (subgroupCuspConjugator V x i)⁻¹) * v⁻¹ := by
    rw [ht]
    have hc := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.comm_of_mem_cyc hs
    calc v * subgroupCuspConjugator V x i * s * x i.1 * (v * subgroupCuspConjugator V x i * s)⁻¹
        = v * subgroupCuspConjugator V x i * (s * x i.1) * s⁻¹ * (subgroupCuspConjugator V x i)⁻¹ * v⁻¹ := by group
      _ = _ := by rw [hc]; group
  rw [h, e]
  ext z
  rw [Subgroup.mem_inf, mem_cyc_conj_iff_conj_mem_cyc v _ z, mem_cyc_conj_iff_conj_mem_cyc v (subgroupCuspGenerator V x i) z, cyc_y x V hV, Subgroup.mem_inf]
  have : z ∈ V ↔ v⁻¹ * z * v ∈ V := by
    constructor
    · intro hz; exact V.mul_mem (V.mul_mem (V.inv_mem hv) hz) hv
    · intro hz
      have := V.mul_mem (V.mul_mem hv hz) (V.inv_mem hv)
      simpa [mul_assoc] using this
  rw [this]

theorem exists_isHom_ne_zero_iff_double_coset (hp : p ≠ 2) (hP : ProP p F) (hFr : IsFreeProP p (⊤ : Subgroup F)) (hM : MarkSys p α β x)
    (V : Subgroup F) (hV : IsOpen (V : Set F)) {c0 c1 : Fin n} (h01 : c0 ≠ c1) (t0 : F) :
    ∃ l : F → ℤ_[p], IsHom p V l ∧ ∀ t ν : F, Cyc ν = Cyc (t * x c0 * t⁻¹) ⊓ V →
      (l ν ≠ 0 ↔ ∃ w ∈ V, ∃ s ∈ Cyc (x c0), t0 = w * t * s) := by
  classical
  have : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  obtain ⟨i0, ⟨hi0, v0, hv0, s0, hs0, ht0⟩, hu0⟩ := existsUnique_subgroupCusp_doubleCoset V x hV c0 t0
  obtain ⟨i1, ⟨hi1, -⟩, -⟩ := existsUnique_subgroupCusp_doubleCoset V x hV c1 1
  obtain ⟨l, hl, hlr⟩ := exists_isHom_subgroupCuspGenerator_eq_of_sum_zero p V hp hP hFr hM hV (deltaDifference p i0 i1) (by convert sum_dd_eq_zero p i0 i1)
  refine ⟨l, hl, fun t ν hν => ?_⟩
  obtain ⟨i, ⟨hi, v, hv, s, hs, ht⟩, -⟩ := existsUnique_subgroupCusp_doubleCoset V x hV c0 t
  have hc : Cyc ν = Cyc (v * subgroupCuspGenerator V x i * v⁻¹) :=
    cyc_eq_cyc_conj_of_eq_inf V hV ν t i hv (by rw [hi]; exact hs) ht (by rw [hi]; exact hν)
  obtain ⟨a, b, hab⟩ := exists_isHom_apply_eq_mul_and_of_cyc_eq_conj p hP V hV (subgroupCuspGenerator_mem x V hV i) hv hc
  obtain ⟨ha, hb⟩ := hab l hl
  have hne : i ≠ i1 := fun h => h01 (by rw [← hi, ← hi1, h])
  have h1 : l ν ≠ 0 ↔ l (subgroupCuspGenerator V x i) ≠ 0 :=
    ⟨fun h h0 => h (by rw [ha, h0, mul_zero]), fun h h0 => h (by rw [hb, h0, mul_zero])⟩
  have h2 : l (subgroupCuspGenerator V x i) ≠ 0 ↔ i = i0 := by
    rw [hlr]
    by_cases h : i = i0
    · simp [deltaDifference, h, h ▸ hne]
    · simp [deltaDifference, h, hne]
  rw [h1, h2]
  constructor
  · rintro rfl
    refine ⟨v0 * v⁻¹, V.mul_mem hv0 (V.inv_mem hv), s⁻¹ * s0, Subgroup.mul_mem _ (Subgroup.inv_mem _ hs) hs0, ?_⟩
    rw [ht0, ht]; group
  · rintro ⟨w, hw, s', hs', e⟩
    refine hu0 i ⟨hi, w * v, V.mul_mem hw hv, s * s', Subgroup.mul_mem _ hs hs', ?_⟩
    rw [e, ht]; group

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
