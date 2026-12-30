import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.RegularLift
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.LocalQuotient

noncomputable section

open Classical

namespace PadicSections.G.ConstantModelAssembly

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.GeneratedSubfieldModel

theorem assemble2 (p : ℕ) (hp : p.Prime) {K₁ Ω E : Type} [Field K₁] [Field Ω] [Field E] [Algebra K₁ Ω]
    [Algebra Ω E] [Algebra K₁ E] [IsScalarTower K₁ Ω E] (hU : IsUniversalDomain p K₁ K₁ Ω)
    (Φ : IntermediateField K₁ E) (hF : B.IsFunField K₁ Φ) (g : ℕ) (hg : B.IsGenus K₁ Φ g)
    (hg1 : 1 ≤ g)
    (hfree : ∀ (n : ℕ) (x : Fin n → Φ), LinearIndependent K₁ x →
      LinearIndependent Ω (fun i => ((x i : Φ) : E)))
    (htop : Subfield.closure (Set.range (algebraMap Ω E) ∪ (Φ : Set E)) = ⊤) :
    ∃ (C₁ : Cv K₁ Ω) (Θ : C₁.F ≃ₐ[Ω] E), C₁.IsCurveModel ∧ (∀ f ∈ C₁.F₀, Θ f ∈ Φ) ∧
      ∀ φ ∈ Φ, Θ.symm φ ∈ C₁.F₀ := by
  have : IsAlgClosed K₁ := hU.2.1.isAlgClosed
  obtain ⟨-, -, -, -, hinf, hdeg1, -⟩ := PadicSections.V.CBaseT_base K₁ Φ hF
  have : Nonempty (B.HPlace K₁ Φ) := Infinite.nonempty _
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (B.HPlace K₁ Φ))
  have hκ : B.HDiv.deg (Finsupp.single v₀ ((g : ℤ) - 1) : B.HDiv K₁ Φ) = (g : ℤ) - 1 := by
    rw [PadicSections.G.SingleDegreeAssembly.deg_single, hdeg1 v₀]
    simp
  obtain ⟨C₁, j, e, hC₁, -, hF₀, -, -, -, -, -, -⟩ :=
    PadicSections.G.ThetaVarieties.functionFieldBaseExtension_holds p K₁ Ω hp hU Φ g hF hg hg1 v₀ _ hκ
  have hι : ∀ c : K₁, j (algebraMap K₁ Φ c) = algebraMap Ω C₁.F (algebraMap K₁ Ω c) := by
    intro c
    rw [j.commutes, IsScalarTower.algebraMap_apply K₁ Ω C₁.F]
  have hι' : ∀ c : K₁, (Φ.val : Φ →ₐ[K₁] E) (algebraMap K₁ Φ c) =
      algebraMap Ω E (algebraMap K₁ Ω c) := by
    intro c
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K₁ Ω E]
  have htop₁ : Subfield.closure (Set.range (algebraMap Ω C₁.F) ∪ Set.range (j : Φ →+* C₁.F)) = ⊤ := by
    have h := hC₁.2.2.2.2.1
    unfold Cv.FunctionSubfieldOver at h
    rw [← h, Set.union_comm]
    congr 2
    · rw [hF₀]
      ext x
      simp
    · ext x
      simp
  have hfree₁ : ∀ (n : ℕ) (x : Fin n → Φ), LinearIndependent K₁ x →
      LinearIndependent Ω ((j : Φ →+* C₁.F) ∘ x) := by
    intro n x hx
    refine hC₁.2.2.2.2.2.1 n _ (fun i => ?_) ?_
    · rw [hF₀]
      exact ⟨x i, rfl⟩
    · exact hx.map' j.toLinearMap (LinearMap.ker_eq_bot.2 j.toRingHom.injective)
  have htop' : Subfield.closure (Set.range (algebraMap Ω E) ∪
      Set.range ((Φ.val : Φ →ₐ[K₁] E) : Φ →+* E)) = ⊤ := by
    rw [← htop]
    congr 2
    ext x
    simp
  obtain ⟨J, hJ, hbij⟩ := PadicSections.G.FractionFieldExtension.ext_holds K₁ Ω C₁.F E Φ Φ (j : Φ →+* C₁.F)
    ((Φ.val : Φ →ₐ[K₁] E) : Φ →+* E) hι hι' htop₁ hfree₁ (fun n x hx => hfree n x hx)
    (AlgHom.id K₁ Φ)
  have hJb := hbij ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩ htop'
  have h2 : ∀ φ : Φ, J (j φ) = (φ : E) := fun φ => congrArg (fun h : Φ →+* E => h φ) ((hJ J).2 rfl)
  refine ⟨C₁, AlgEquiv.ofBijective J hJb, hC₁, ?_, ?_⟩
  · intro f hf
    rw [hF₀] at hf
    obtain ⟨φ, rfl⟩ := (AlgHom.mem_fieldRange).1 hf
    show J (j φ) ∈ Φ
    rw [h2]
    exact φ.2
  · intro φ hφ
    have e : (AlgEquiv.ofBijective J hJb).symm φ = j ⟨φ, hφ⟩ := by
      rw [AlgEquiv.symm_apply_eq]
      exact (h2 ⟨φ, hφ⟩).symm
    rw [e, hF₀]
    exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩


theorem reg (hKa0 : KodairaSpencerStatement) (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p k k Ω) (C : Cv k Ω) (hC : C.IsCurveModel) (L : Subfield k) (hSL : SL p L) (J : Finset C.F)
    (hJg : Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) =
      C.FunctionSubfieldOver (k0 k k Ω))
    (hJd : ∀ x ∈ J, ∀ y ∈ J, ¬ AlgebraicIndependent (⊥ : Subfield C.F) ![x, y])
    (D : Ω → Ω) (hD : DerOn (iO L) D) :
    ∃ δ : C.F → C.F, DerOn (PadicSections.G.ConstantModelFreeness.F1 C L J) δ ∧
      (∀ b ∈ iO L, δ (algebraMap Ω C.F b) = algebraMap Ω C.F (D b)) ∧
      ∀ V : C.CurvePlace₂, ∀ f ∈ PadicSections.G.ConstantModelFreeness.F1 C L J, f ∈ V.1 → δ f ∈ V.1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hk : CharP k p := hU.1
  have : IsAlgClosed k := hU.2.1.isAlgClosed
  have : IsAlgClosed Ω := hU.2.2.1
  have : IsSepClosed L := hSL.1
  let L0 := AlgebraicClosure (ZMod p)
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  let κ : L0 →ₐ[ZMod p] k := IsAlgClosed.lift
  letI : Algebra L0 k := κ.toRingHom.toAlgebra
  letI : Algebra L0 Ω := ((algebraMap k Ω).comp (algebraMap L0 k)).toAlgebra
  have : IsScalarTower L0 k Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra L0 C.F := ((algebraMap Ω C.F).comp (algebraMap L0 Ω)).toAlgebra
  have : IsScalarTower L0 Ω C.F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hcL0 : CharP L0 p := inferInstance
  have hκL : ∀ z : L0, κ z ∈ L := by
    intro z
    obtain ⟨m, hm, hzm⟩ := PadicSections.G.FinitePowerFreeness.fin_pow (p := p) z
    have hcp : κ z ^ p ^ m = κ z := by rw [← map_pow, hzm]
    exact PadicSections.G.FinitePowerFreeness.mem_L hp L (κ z) m hm hcp
  have hbot : ∀ r ∈ (⊥ : Subfield C.F), r ∈ Set.range (algebraMap L0 C.F) := by
    intro r hr
    exact (bot_le : (⊥ : Subfield C.F) ≤ (algebraMap L0 C.F).fieldRange) hr
  have hΦF1 : ∀ f ∈ Phi L0 C J, f ∈ PadicSections.G.ConstantModelFreeness.F1 C L J := by
    intro f hf
    have hle : (Phi L0 C J).toSubfield ≤ PadicSections.G.ConstantModelFreeness.F1 C L J := by
      unfold Phi
      rw [IntermediateField.adjoin_toSubfield]
      apply Subfield.closure_le.2
      rintro z (⟨w, rfl⟩ | hz)
      · refine Subfield.subset_closure (Or.inl ⟨κ w, hκL w, ?_⟩)
        show algebraMap k C.F (κ w) = algebraMap Ω C.F (algebraMap k Ω (κ w))
        rw [IsScalarTower.algebraMap_apply k Ω C.F]
      · exact Subfield.subset_closure (Or.inr hz)
    exact hle hf
  obtain ⟨g, hg1, hg⟩ := PadicSections.G.GenusLocalBaseChange.g1P p k Ω hp hU C hC J hJg hJd L0 hbot
  obtain ⟨C₁, Θ, hC₁, hΘ, hΘs⟩ := assemble2 p hp (PadicSections.G.PerfectUniversalDomain.umP p k Ω hU L0 hcL0)
    (Phi L0 C J) (PadicSections.G.AlgebraicDescentFunctionField.ffP p k Ω hp hU C hC J hJg hJd L0 hbot) g hg hg1
    (PadicSections.G.PerfectUniversalDomain.frP p k Ω hp hU C hC J hJg hJd L0 hbot)
    (PadicSections.G.PerfectUniversalDomain.topP p k Ω hp hU C hC J hJg hJd L0 hbot)
  let L' : IntermediateField L0 Ω :=
    { (iO L) with
      algebraMap_mem' := fun z => ⟨κ z, hκL z, rfl⟩ }
  have hL'mem : ∀ a : Ω, a ∈ L' ↔ a ∈ iO L := fun a => Iff.rfl
  obtain ⟨δ₀, hδS, hδL, hδV⟩ := PadicSections.G.DerivationRegularAtPlace.exists_everywhere_regular_derivation_lift hKa0 p hp
    (PadicSections.G.PerfectUniversalDomain.umP p k Ω hU L0 hcL0) C₁ hC₁ L' D hD
  have hfw : ∀ u ∈ C₁.FunctionSubfieldOver L', Θ u ∈ PadicSections.G.ConstantModelFreeness.F1 C L J := by
    intro u hu
    have hle : C₁.FunctionSubfieldOver L' ≤ (PadicSections.G.ConstantModelFreeness.F1 C L J).comap Θ.toRingEquiv.toRingHom := by
      unfold Cv.FunctionSubfieldOver
      apply Subfield.closure_le.2
      rintro z (hz | ⟨a, ha, rfl⟩)
      · exact hΦF1 _ (hΘ z hz)
      · obtain ⟨c, hc, rfl⟩ := (hL'mem a).1 ha
        show Θ (algebraMap Ω C₁.F (algebraMap k Ω c)) ∈ PadicSections.G.ConstantModelFreeness.F1 C L J
        rw [AlgEquiv.commutes]
        refine Subfield.subset_closure (Or.inl ⟨c, hc, ?_⟩)
        rw [IsScalarTower.algebraMap_apply k Ω C.F]
    exact hle hu
  have hbw : ∀ f ∈ PadicSections.G.ConstantModelFreeness.F1 C L J, Θ.symm f ∈ C₁.FunctionSubfieldOver L' := by
    intro f hf
    have hle : PadicSections.G.ConstantModelFreeness.F1 C L J ≤ (C₁.FunctionSubfieldOver L').comap Θ.symm.toRingEquiv.toRingHom := by
      unfold PadicSections.G.ConstantModelFreeness.F1
      apply Subfield.closure_le.2
      rintro z (⟨c, hc, rfl⟩ | hz)
      · show Θ.symm (algebraMap k C.F c) ∈ C₁.FunctionSubfieldOver L'
        rw [IsScalarTower.algebraMap_apply k Ω C.F, AlgEquiv.commutes]
        exact Subfield.subset_closure (Or.inr ⟨algebraMap k Ω c, (hL'mem _).2 ⟨c, hc, rfl⟩, rfl⟩)
      · exact Subfield.subset_closure (Or.inl (hΘs z (IntermediateField.subset_adjoin L0 _ hz)))
    exact hle hf
  refine ⟨fun f => Θ (δ₀ (Θ.symm f)), ?_, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨h1, h2, h3⟩ := hδS _ (hbw a ha) _ (hbw b hb)
    refine ⟨hfw _ h1, ?_, ?_⟩
    · simp only [map_add, h2]
    · simp only [map_mul, h3, map_add, AlgEquiv.apply_symm_apply]
  · intro b hb
    simp only [AlgEquiv.commutes]
    rw [hδL b ((hL'mem b).2 hb), AlgEquiv.commutes]
  · intro V f hf hfV
    have h1 : Θ.symm f ∈ (PadicSections.G.LocalBaseChangeOfModel.pl C₁ C Θ V).1 := by
      show Θ.toRingEquiv.toRingHom (Θ.symm f) ∈ V.1
      simpa using hfV
    have h2 := hδV _ _ (hbw f hf) h1
    exact h2

theorem kodairaSpencerVanishing_of (hKsE : KsE) (hKa0 : KodairaSpencerStatement) : PadicSections.G.ConstantModelFreeness.KodairaSpencerVanishing := by
  intro p k Ω _ _ _ hp hU C hC L hSL J hJg hJd hFm Δ D hD
  obtain ⟨δ, hδS, hδL, hδV⟩ := reg hKa0 p k Ω hp hU C hC L hSL J hJg hJd D hD
  obtain ⟨ks, hks, -⟩ := (hKsE p k Ω hp hU C hC Δ L _ hSL hFm).1 D hD
  intro δ' ξ hδ'S hδ'L hδ'V q hq
  rw [hks δ' ξ hδ'S hδ'L hδ'V q hq]
  have := hks δ 0 hδS hδL (fun V f hf hfV => by
    rw [Finsupp.coe_zero, Pi.zero_apply, zero_mul, sub_zero]
    exact hδV V f hf hfV) q hq
  rw [← this]
  unfold CoordinateDerivation₂.pr
  rw [Finsupp.sum_zero_index]
  rfl

theorem cst_of (hKsE : KsE) (hKa0 : KodairaSpencerStatement) : Cst :=
  PadicSections.G.ConstantModelOfFixedField.cst_of_fix PadicSections.G.LiftFixedField.fix (PadicSections.G.ConstantModelFreeness.partA_of PadicSections.G.FinitePowerFreeness.free
    (PadicSections.G.LocalBaseChange₂.loc_of PadicSections.G.GenusLocalBaseChange.regularFunctionLocalQuotient_holds) (kodairaSpencerVanishing_of hKsE hKa0))

end PadicSections.G.ConstantModelAssembly
