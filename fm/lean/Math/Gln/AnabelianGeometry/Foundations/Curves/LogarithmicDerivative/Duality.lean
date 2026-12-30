import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.VanishingResidue
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.PairingIndependence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties CharacterProjectionAdditive

theorem classesWithPrescribedPairing_of_residue (hAv : PlaceDivisorSixthStatement) (hCa0 : CartierOperatorStatement) (hDe2 : DerivationStatementTwo) (hRs : ResidueStatement) : ClassesWithPrescribedPairing := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ ι _ u hu hli c hc T
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨Q, hQi, hQp, hQl⟩ := hAv p K k Ω hp hU C hC {Δ.K₀} T
  have hτ : ∀ i, ∃ t ∈ C.FunctionSubfieldOver (k0 K k Ω), B.IsUnif (Q i) t := fun i => (hQp i).1.1
  choose τ hτk hτu using hτ
  let ev : ℕ → C.F → Ω := fun i h => Δ.rs (Q i) ((τ i)⁻¹ * h)
  have hevL : ∀ i (a : Ω) (x y : C.F), ev i (a • x + y) = a * ev i x + ev i y := by
    intro i a x y
    show Δ.rs _ _ = _
    rw [mul_add, mul_smul_comm, residue_smul_add hp hU hC Δ]
  set g := C.g
  have hind : ∀ j : ℕ, ∀ h ∈ Δ.FormsWithBoundedPoles 0, (∀ i < j, ev i h = 0) →
      h ∈ B.LSp (Δ.K₀ - ∑ i ∈ Finset.range j, C.pnt (Q i)) := by
    intro j
    induction j with
    | zero => intro h hh _; simpa [CoordinateDerivation₂.FormsWithBoundedPoles] using hh
    | succ j ih =>
      intro h hh hev
      have h1 := ih h hh (fun i hi => hev i (by omega))
      rw [Finset.sum_range_succ, ← sub_sub]
      refine mem_riemannRochSpace_sub_point_of_residue_eq_zero hCa0 hp hU hC Δ (Q j) (τ j) (hτu j) _ h h1 ?_ hh (hev j (by omega))
      rw [Finsupp.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
      have : ∑ i ∈ Finset.range j, C.pnt (Q i) (Q j) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : Q i ≠ Q j := fun e => by
          have := hQi e; rw [Finset.mem_range] at hi; omega
        simp [Cv.pnt, hne]
      rw [this, sub_zero]
  have hinj : ∀ h ∈ Δ.FormsWithBoundedPoles 0, (∀ i < g, ev i h = 0) → h = 0 := by
    intro h hh hev
    have h1 := hind g h hh hev
    have hl := hQl Δ.K₀ (Finset.mem_singleton_self _) g
    rw [(hRs p K k Ω hp hU C hC Δ).2.2.1, Nat.sub_self] at hl
    have hfd : FiniteDimensional Ω (B.LSp (Δ.K₀ - ∑ i ∈ Finset.range g, C.pnt (Q i))) :=
      ((hC.2.1).1 _).1
    have hb := Submodule.finrank_eq_zero.1 hl
    rw [hb] at h1
    exact (Submodule.mem_bot Ω).1 h1
  have hek : ∀ i l, ev i (u l) ∈ k0 K k Ω := fun i l =>
    residue_mem_of_rationalPoint hCa0 hDe2 p K k Ω hp hU C hC Δ _ (Q i) (hQp i).1 _
      (mul_mem (inv_mem (hτk i)) (hu l).2)
  let Φ : (Fin g → Ω) →ₗ[Ω] (ι → Ω) :=
    { toFun := fun a l => ∑ i : Fin g, a i * ev i (u l)
      map_add' := by intro a b; ext l; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro r a; ext l; simp [Finset.mul_sum, mul_assoc] }
  have hΦ : LinearMap.range Φ = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    let b : ι → Ω := fun l => f (Pi.single l 1)
    have hfb : ∀ y : ι → Ω, f y = ∑ l, y l * b l := by
      intro y
      have ey : y = ∑ l, y l • (Pi.single l (1 : Ω) : ι → Ω) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      calc f y = f (∑ l, y l • (Pi.single l (1 : Ω) : ι → Ω)) := by rw [← ey]
        _ = ∑ l, y l * b l := by rw [map_sum]; simp [b, map_smul]
    have hzero : ∀ i : Fin g, ev i (∑ l, b l • u l) = 0 := by
      intro i
      have h1 : f (Φ (Pi.single i 1)) = 0 := hfle ⟨_, rfl⟩
      rw [hfb] at h1
      have h2 : ∀ l, Φ (Pi.single i 1) l = ev i (u l) := by
        intro l
        show ∑ i' : Fin g, (Pi.single i (1 : Ω) : Fin g → Ω) i' * ev i' (u l) = _
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'; simp [Pi.single_apply, hi']
        · simp
      simp only [h2] at h1
      have h3 : ∀ (s : Finset ι), ev i (∑ l ∈ s, b l • u l) = ∑ l ∈ s, b l * ev i (u l) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          show Δ.rs _ _ = 0
          rw [mul_zero]; exact residue_zero₃ hp hU hC Δ _
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hevL, ihs]
      rw [h3, ← h1]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have hsum : ∑ l, b l • u l = 0 := by
      refine hinj _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hu l).1) fun i hi => ?_
      exact hzero ⟨i, hi⟩
    have hb0 : ∀ l, b l = 0 := (Fintype.linearIndependent_iff.1 hli) b hsum
    apply hf0
    refine LinearMap.ext fun y => ?_
    rw [hfb]
    simp [hb0]
  obtain ⟨a, ha⟩ : c ∈ LinearMap.range Φ := by rw [hΦ]; trivial
  let L0 := ↥(k0 K k Ω)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L0 Ω)
    (LinearMap.ker_eq_bot.2 (algebraMap L0 Ω).injective)
  have hπb : ∀ b : L0, π (b : Ω) = b := fun b => by
    have := LinearMap.congr_fun hπ b
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, LinearMap.id_apply] at this
    exact this
  let a' : Fin g → Ω := fun i => ((π (a i) : L0) : Ω)
  have ha' : ∀ l, ∑ i : Fin g, a' i * ev i (u l) = c l := by
    intro l
    have h1 := congrFun ha l
    change ∑ i : Fin g, a i * ev i (u l) = c l at h1
    have h2 := congrArg π h1
    rw [map_sum, show c l = ((⟨c l, hc l⟩ : L0) : Ω) from rfl, hπb] at h2
    have h3 : ∀ i : Fin g, π (a i * ev i (u l)) = (⟨ev i (u l), hek i l⟩ : L0) * π (a i) := by
      intro i
      rw [show a i * ev i (u l) = (⟨ev i (u l), hek i l⟩ : L0) • a i by
        rw [Algebra.smul_def, mul_comm]; rfl, map_smul, smul_eq_mul]
    simp only [h3] at h2
    have h4 : ((∑ i : Fin g, (⟨ev i (u l), hek i l⟩ : L0) * π (a i) : L0) : Ω) = c l := by
      rw [h2]
    rw [← h4, IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IntermediateField.coe_mul, mul_comm]
  let ξ : C.CurvePlace₂ →₀ C.F := ∑ i : Fin g, Finsupp.single (Q i) (algebraMap Ω C.F (a' i) * (τ i)⁻¹)
  have hξV : ∀ V, ξ V = ∑ i : Fin g, if Q i = V then algebraMap Ω C.F (a' i) * (τ i)⁻¹ else 0 := by
    intro V
    simp only [ξ, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  have hsupp : ∀ V ∈ ξ.support, ∃ i : Fin g, Q i = V := by
    intro V hV
    rw [Finsupp.mem_support_iff, hξV] at hV
    by_contra hc'
    push Not at hc'
    exact hV (Finset.sum_eq_zero fun i _ => if_neg (hc' i))
  refine ⟨ξ, fun V => ⟨?_, fun hV => ?_⟩, fun V hV => ?_, fun l => ?_⟩
  · rw [hξV]
    refine sum_mem fun i _ => ?_
    split_ifs
    · exact mul_mem (Subfield.subset_closure (Or.inr ⟨_, (π (a i)).2, rfl⟩)) (inv_mem (hτk i))
    · exact zero_mem _
  · obtain ⟨i, rfl⟩ := hsupp V (Finsupp.mem_support_iff.2 hV)
    exact (hQp i).1
  · obtain ⟨i, rfl⟩ := hsupp V hV
    exact (hQp i).2
  · rw [← ha' l]
    unfold CoordinateDerivation₂.pr
    rw [show ξ = ∑ i : Fin g, Finsupp.single (Q i) (algebraMap Ω C.F (a' i) * (τ i)⁻¹) from rfl,
      ← Finsupp.sum_finsetSum_index (h := fun V x => Δ.rs V (x * u l))
        (fun V => by simp only [zero_mul]; exact residue_zero₃ hp hU hC Δ V)
        (fun V b₁ b₂ => by simp only [add_mul]; exact (residue_add₂ hp hU hC Δ V _ _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_single_index (by rw [zero_mul]; exact residue_zero₃ hp hU hC Δ _)]
    show _ = a' i * Δ.rs (Q i) ((τ i)⁻¹ * u l)
    have := residue_smul_add hp hU hC Δ (Q i) (a' i) ((τ i)⁻¹ * u l) 0
    rw [add_zero, residue_zero₃ hp hU hC Δ, add_zero, Algebra.smul_def] at this
    rw [← this]; congr 1; ring

end PadicSections.G.Mv
