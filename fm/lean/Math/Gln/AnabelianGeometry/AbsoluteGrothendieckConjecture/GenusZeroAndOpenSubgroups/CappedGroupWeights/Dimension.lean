import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def homKernelSubgroup (W : Subgroup F) (φ : W → ℂ_[p]) (hφ : isContinuousHomToCp p W φ) : Subgroup F where
  carrier := {z | ∃ h : z ∈ W, φ ⟨z, h⟩ = 0}
  one_mem' := ⟨W.one_mem, CuspWeights.cpHom_map_one p hφ⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨W.mul_mem ha hb, ?_⟩
    have := hφ.2 ⟨a, ha⟩ ⟨b, hb⟩
    rw [ha', hb', add_zero] at this
    exact this
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨W.inv_mem ha, ?_⟩
    have := CuspWeights.cpHom_map_inv p hφ ⟨a, ha⟩
    rw [ha', neg_zero] at this
    exact this

theorem isClosed_homKernelSubgroup (W : Subgroup F) (hW : IsClosed (W : Set F)) (φ : W → ℂ_[p])
    (hφ : isContinuousHomToCp p W φ) : IsClosed (homKernelSubgroup p W φ hφ : Set F) := by
  have h1 : IsClosed (φ ⁻¹' {0}) := isClosed_singleton.preimage hφ.1
  have h2 := hW.isClosedEmbedding_subtypeVal.isClosedMap _ h1
  convert h2 using 1
  ext z
  constructor
  · rintro ⟨h, h0⟩
    exact ⟨⟨z, h⟩, h0, rfl⟩
  · rintro ⟨w, h0, rfl⟩
    exact ⟨w.2, h0⟩

theorem isHom_eq_zero_of_mem_cyc (W : Subgroup F) (hW : IsClosed (W : Set F)) (φ : W → ℂ_[p])
    (hφ : isContinuousHomToCp p W φ) (w d : W) (hw : φ w = 0) (hd : (d : F) ∈ Cyc (w : F)) : φ d = 0 := by
  have hle : Cyc (w : F) ≤ homKernelSubgroup p W φ hφ :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ⟨w.2, hw⟩)
      (isClosed_homKernelSubgroup p W hW φ hφ)
  obtain ⟨_, h0⟩ := hle hd
  exact h0

theorem sum_cusps_eq_zero_of_relator_eq_one {G : Type} [Group G] {g n : ℕ} (α β : Fin g → G) (y : Fin n → G)
    (hrel : rel α β y = 1) (φ : G → ℂ_[p]) (hφ : ∀ u v, φ (u * v) = φ u + φ v) :
    ∑ e, φ (y e) = 0 := by
  let ψ : G →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun z => Multiplicative.ofAdd (φ z))
    (fun u v => by rw [hφ, ofAdd_add])
  have h := congrArg ψ hrel
  rw [CuspWeights.map_rel₂, map_one, rel] at h
  have hc : ∀ i, ψ (α i) * ψ (β i) * (ψ (α i))⁻¹ * (ψ (β i))⁻¹ = 1 := fun i => by
    rw [mul_comm (ψ (α i)) (ψ (β i)), mul_inv_cancel_right, mul_inv_cancel]
  simp only [hc, List.prod_ofFn, Finset.prod_const_one, one_mul] at h
  have h2 := congrArg Multiplicative.toAdd h
  rw [toAdd_prod, toAdd_one] at h2
  exact h2

variable {n : ℕ} {x : Fin n → F}

theorem mem_cappedHoms_iff_kills_cusps (W : Subgroup F) (hW : IsClosed (W : Set F)) {n' : ℕ} (y : Fin n' → W)
    (hC : CuspsOf x W y) (φ : ContinuousPadicComplexHoms p W) :
    φ ∈ HCb p x W ↔ ∀ e, (φ : W → ℂ_[p]) (y e) = 0 := by
  constructor
  · intro h e
    obtain ⟨c, t, ht⟩ := hC.1 e
    refine h (y e) ⟨c, t, ?_⟩
    have : (y e : F) ∈ Cyc (y e : F) := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
    rw [ht] at this
    exact this.1
  · rintro h d ⟨c, t, hd⟩
    obtain ⟨e, v, hv, he⟩ := hC.2 c t
    have hd' : (d : F) ∈ Cyc (v * y e * v⁻¹) := by
      rw [← he]
      exact ⟨hd, d.2⟩
    let v' : W := ⟨v, hv⟩
    refine isHom_eq_zero_of_mem_cyc p W hW (φ : W → ℂ_[p]) φ.2 (v' * y e * v'⁻¹) d ?_ hd'
    rw [CuspWeights.cpHom_map_conj p φ.2, h e]

theorem finrank_homs_eq_finrank_cappedHoms_add (W : Subgroup F) (hW : IsClosed (W : Set F)) {g' m : ℕ} (α' β' : Fin g' → W)
    (y : Fin (m + 1) → W) (hM : MarkSys p α' β' y) (hC : CuspsOf x W y)
    [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p W)] :
    Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p W) = Module.finrank ℂ_[p] (HCb p x W) + m := by
  classical
  let L : ContinuousPadicComplexHoms p W →ₗ[ℂ_[p]] (Fin m → ℂ_[p]) :=
    { toFun := fun f e => (f : W → ℂ_[p]) (y e.castSucc)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hker : LinearMap.ker L = HCb p x W := by
    ext φ
    rw [LinearMap.mem_ker, mem_cappedHoms_iff_kills_cusps p W hW y hC]
    constructor
    · intro h
      have h' : ∀ e : Fin m, (φ : W → ℂ_[p]) (y e.castSucc) = 0 := fun e => congrFun h e
      have hs := sum_cusps_eq_zero_of_relator_eq_one p α' β' y hM.2.2.1 (φ : W → ℂ_[p]) φ.2.2
      rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun e _ => h' e), zero_add] at hs
      intro e
      induction e using Fin.lastCases with
      | last => exact hs
      | cast e => exact h' e
    · intro h
      funext e
      exact h e.castSucc
  have hsingle : ∀ j, ∃ f : ContinuousPadicComplexHoms p W, L f = Pi.single j 1 := by
    intro j
    let t : Fin (m + 1) → ℤ_[p] := Fin.snoc (Pi.single j (1 : ℤ_[p]) : Fin m → ℤ_[p]) (-1)
    have ht : ∑ b, t b = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp [t]
    obtain ⟨T, hT, -, -, hx⟩ := SurfaceGroupDouble.dbl_markLim p α' β' y hM (Multiplicative ℤ_[p])
      (ActionOnDouble.proP_multiplicative_padicInt p) (fun _ => 1) (fun _ => 1) (fun b => Multiplicative.ofAdd (t b)) (by
        simp only [rel, List.prod_ofFn, ← ofAdd_sum, ht]
        simp)
    refine ⟨⟨fun z => AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.padicIntToPadicComplex₅ p (Multiplicative.toAdd (T z)),
      (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.continuous_padicIntToPadicComplex p).comp (continuous_toAdd.comp hT), fun u v => ?_⟩,
      funext fun e => ?_⟩
    · show AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.padicIntToPadicComplex₅ p (Multiplicative.toAdd (T (u * v))) =
        AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.padicIntToPadicComplex₅ p (Multiplicative.toAdd (T u)) +
          AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.padicIntToPadicComplex₅ p (Multiplicative.toAdd (T v))
      rw [map_mul, toAdd_mul, map_add]
    · show AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.padicIntToPadicComplex₅ p (Multiplicative.toAdd (T (y e.castSucc))) = _
      rw [hx, toAdd_ofAdd]
      simp only [t, Fin.snoc_castSucc, Pi.single_apply]
      split_ifs <;> simp
  have hsurj : LinearMap.range L = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℂ_[p] (Fin m)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨f, hf⟩ := hsingle j
    exact ⟨f, by rw [hf, Pi.basisFun_apply]⟩
  have := LinearMap.finrank_range_add_finrank_ker L
  rw [hsurj, hker, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  omega
end

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights
