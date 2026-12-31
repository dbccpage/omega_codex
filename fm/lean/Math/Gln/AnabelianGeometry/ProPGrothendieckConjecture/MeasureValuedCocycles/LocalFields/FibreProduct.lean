import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.LocalFields.OpenSubgroupUniformity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Gam)
open AbsoluteGrothendieck.L0 (Qb IsLine1)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsPadicPower₂ chi)
open AbsoluteGrothendieck.ThricePuncturedLine (G1E)
open Multiplicative
variable (l : ℕ) [Fact l.Prime] {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E]
  (pr : E →* AbsGaloisGroup₂ k) (ι : Kb k →+* Qb l) (Γ : Subgroup (padicAbsGaloisGroup l))

def galoisFibreProduct : Subgroup (E × Γ) := (Gam pr l ι).comap ((MonoidHom.id E).prodMap Γ.subtype)

def galoisFibreProductSnd : galoisFibreProduct l pr ι Γ →* Γ := (MonoidHom.snd E Γ).comp (galoisFibreProduct l pr ι Γ).subtype

def galoisFibreProductKerEquiv : pr.ker ≃* (galoisFibreProductSnd l pr ι Γ).ker where
  toFun f := ⟨⟨(f, 1), fun z => by
    show ι (pr f z) = ι z
    rw [f.2]; rfl⟩, rfl⟩
  invFun g := ⟨g.1.1.1, AlgEquiv.ext fun z => ι.injective (by
    have h1 : ι (pr g.1.1.1 z) = (g.1.1.2 : padicAbsGaloisGroup l) (ι z) := g.1.2 z
    have h2 : g.1.1.2 = 1 := g.2
    rw [h1, h2]; rfl)⟩
  left_inv _ := rfl
  right_inv g := by
    have h2 : g.1.1.2 = 1 := g.2
    ext : 3
    · rfl
    · exact h2.symm
  map_mul' a b := by
    ext : 3
    · rfl
    · exact (mul_one _).symm

variable {pr ι Γ} [Pf E] [CharZero k] {x : Fin 3 → pr.ker}

theorem fibreProduct_conjNormal_eq_conj_cyclotomicChar (hM : ∀ e : E, pr e ∈ Dk l ι Γ → ∀ c, ∃ g : pr.ker,
      IsPadicPower₂ l (x c) (chi l k (pr e) : ℤ_[l]) (g * MulAut.conjNormal e (x c) * g⁻¹)) (c : Fin 3) :
    ∃ u : Multiplicative ℤ_[l] →* pr.ker, Continuous u ∧ u (ofAdd 1) = x c ∧ ∀ γ : galoisFibreProduct l pr ι Γ, ∃ t : pr.ker,
      MulAut.conjNormal γ.1.1 (x c) = t * u (ofAdd ((padicCyclotomicChar (γ.1.2 : padicAbsGaloisGroup l) : ℤ_[l]ˣ) : ℤ_[l])) * t⁻¹ := by
  obtain ⟨-, u, a, b, -⟩ := hM 1 (by rw [map_one]; exact one_mem _) c
  refine ⟨u, a, b, fun γ => ?_⟩
  have hγ : ∀ z, ι (pr γ.1.1 z) = (γ.1.2 : padicAbsGaloisGroup l) (ι z) := γ.2
  obtain ⟨g, hg⟩ := hM γ.1.1 ⟨(pr γ.1.1, γ.1.2), ⟨hγ, γ.1.2.2⟩, rfl⟩ c
  refine ⟨g⁻¹, ?_⟩
  rw [← cyclotomicChar_eq_of_compatible l hγ, ← AbsoluteGrothendieck.GenusZeroProLGluing.eq_one_parameter_of_pw hg u a b]
  simp only [mul_assoc, inv_inv, inv_mul_cancel_left, inv_mul_cancel, mul_one]

theorem exists_continuous_section_fibreProduct (hl : l ≠ 2) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup l))) {α β : Fin 0 → pr.ker} (hP : ProP l pr.ker)
    (hS : MarkSys l α β x) (hc : Continuous pr) (hs : ∀ τ ∈ Γ, ∃ e, (e, τ) ∈ Gam pr l ι)
    (hM : ∀ e : E, pr e ∈ Dk l ι Γ → ∀ c, ∃ g : pr.ker,
      IsPadicPower₂ l (x c) (chi l k (pr e) : ℤ_[l]) (g * MulAut.conjNormal e (x c) * g⁻¹)) :
    ∃ s : Γ →* galoisFibreProduct l pr ι Γ, Continuous s ∧ ∀ σ, (s σ).1.2 = σ := by
  have hcl := Γ.isClosed_of_isOpen hΓ
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 hcl.isCompact
  have hX : IsClosed (galoisFibreProduct l pr ι Γ : Set (E × Γ)) :=
    (isClosed_galois_fibreProduct l hc ι).preimage (continuous_id.prodMap continuous_subtype_val)
  have : CompactSpace (galoisFibreProduct l pr ι Γ) := isCompact_iff_compactSpace.1 hX.isCompact
  have e1 : Continuous (galoisFibreProductKerEquiv l pr ι Γ) := by
    refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
    exact continuous_subtype_val.prodMk continuous_const
  have e2 : Continuous (galoisFibreProductKerEquiv l pr ι Γ).symm := by
    refine continuous_induced_rng.2 ?_
    exact (continuous_subtype_val.comp continuous_subtype_val).fst
  have key := AbsoluteGrothendieck.CrossedProductTowers.markedExtensionSplits_of_ne_two l hl Γ (galoisFibreProduct l pr ι Γ) (galoisFibreProductSnd l pr ι Γ) 3 _ _ _ continuous_subtype_val.snd
    (fun σ => (hs σ σ.2).elim fun e he => ⟨⟨(e, σ), he⟩, rfl⟩) (AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions.proP_of_continuous_mulEquiv _ e1 hP)
    (AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions.tw_mark _ e1 e2 hS) ?_ hcl 0
  · exact key.imp fun s h => ⟨h.1, h.2.1⟩
  intro c
  obtain ⟨u, a, b, d⟩ := fibreProduct_conjNormal_eq_conj_cyclotomicChar l hM c
  refine ⟨(galoisFibreProductKerEquiv l pr ι Γ : pr.ker →* _).comp u, e1.comp a, by rw [← b]; rfl, fun γ => (d γ).elim fun t ht => ?_⟩
  refine ⟨galoisFibreProductKerEquiv l pr ι Γ t, ?_⟩
  ext : 2
  · exact congrArg Subtype.val ht
  · exact (mul_inv_eq_one.2 (mul_one _)).trans (mul_inv_eq_one.2 (mul_one _)).symm

theorem number_field_arithmetic_extension (l : ℕ) [Fact l.Prime] : NumberFieldArithmeticExtension l := by
  intro hl k _ _ E _ _ _ pr α β x ι Γ hΓ hP hS hc hs hM hG
  have hk : IsClosed (pr.ker : Set E) := isClosed_singleton.preimage hc
  have : CompactSpace pr.ker := isCompact_iff_compactSpace.1 hk.isCompact
  obtain ⟨s, s1, s2⟩ := exists_continuous_section_fibreProduct l hl hΓ hP hS hc hs hM
  let a : Γ →* E := (MonoidHom.fst E Γ).comp ((galoisFibreProduct l pr ι Γ).subtype.comp s)
  have a1 : Continuous a := (continuous_subtype_val.comp s1).fst
  have a2 : ∀ σ : Γ, (a σ, (σ : padicAbsGaloisGroup l)) ∈ Gam pr l ι := fun σ => by
    have h : (a σ, ((s σ).1.2 : padicAbsGaloisGroup l)) ∈ Gam pr l ι := (s σ).2
    rwa [s2] at h
  let H : Subgroup (padicInertiaSubgroup l) := Γ.subgroupOf (padicInertiaSubgroup l)
  have hH : IsOpen (H : Set (padicInertiaSubgroup l)) := hΓ.preimage continuous_subtype_val
  let i : H →* Γ := ⟨⟨fun τ => ⟨τ.1.1, τ.2⟩, rfl⟩, fun _ _ => rfl⟩
  have i0 : Continuous fun τ : H => (τ.1.1 : padicAbsGaloisGroup l) := continuous_subtype_val.comp continuous_subtype_val
  have i1 : Continuous i := i0.subtype_mk _
  let ρ : Γ →* MulAut pr.ker := MulAut.conjNormal.comp a
  have r1 : Continuous fun q : Γ × pr.ker => ρ q.1 q.2 := by
    refine continuous_induced_rng.2 ?_
    show Continuous fun q : Γ × pr.ker => a q.1 * (q.2 : E) * (a q.1)⁻¹
    have h := a1.comp (continuous_fst (Y := pr.ker))
    exact (h.mul (continuous_subtype_val.comp continuous_snd)).mul h.inv
  have r2 : isJointlyContinuousAction l H pr.ker (ρ.comp i) := by
    have h := r1.comp (i1.prodMap (continuous_id (X := pr.ker)))
    exact h
  have hX : AbsoluteGrothendieck.L0.Ext l ρ (ρ.comp i) x := by
    refine ⟨hΓ, r1, fun _ => Iff.rfl, fun τ σ h => congrArg ρ (Subtype.ext h), fun c => ?_⟩
    obtain ⟨u, u1, u2, u3⟩ := fibreProduct_conjNormal_eq_conj_cyclotomicChar l hM c
    refine ⟨u, u1, u2, fun σ => ?_⟩
    have h := u3 (s σ)
    rwa [s2] at h
  have hF : IsFreeProP l (⊤ : Subgroup pr.ker) := AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups.sys_freeP l (m := 2) le_rfl x α β hS
  let b : H →* Gam pr l ι := ((a.prod Γ.subtype).comp i).codRestrict _ fun τ => a2 (i τ)
  have b1 : Continuous b := continuous_induced_rng.2 ((a1.prodMk continuous_subtype_val).comp i1)
  have hG' : openSubgroupHomologyHodgeTate l H pr.ker (ρ.comp i) := by
    refine uniform_open_of_forall_mem_eigenHomSpanUnion l hP hF hH _ r2 fun U hU φ hφ => Submodule.span_le.2 ?_ (hG U hU φ hφ)
    rintro ψ ⟨hψ, m, W, W1, W2⟩
    refine ⟨(W.comap b).map H.subtype, hH.isOpenMap_subtype_val _ (W1.preimage b1),
      Submodule.subset_span ⟨m, hψ, ?_⟩⟩
    rintro σ ⟨τ, hτ, e⟩ u hu
    obtain rfl : τ = σ := Subtype.ext e
    obtain ⟨_, h⟩ := W2 (b τ) hτ τ.1.2 u _ (rfl : ((ρ (i τ) u : pr.ker) : E) = _)
    exact h.trans (congrArg (· * _) (AbsoluteGrothendieck.ThricePuncturedLine.chi_zpow_eq_cyclotomicCharPow l τ.1 m))
  have hY : MarkedGaloisHypotheses l H pr.ker (ρ.comp i) α β x := ⟨⟨hl, hH, hP, hF, r2, hG'⟩, hS, fun c =>
    (hX.2.2.2.2 c).imp fun u h => ⟨h.1, h.2.1, fun τ => h.2.2 (i τ)⟩⟩
  refine ⟨ρ, AbsoluteGrothendieck.PuncturedLineInertia.localTheoremGenusZeroSplit_holds l Γ H _ ρ _ 3 α β x hY hX le_rfl ?_, fun σ => ⟨a σ, a2 σ, rfl⟩⟩
  refine AbsoluteGrothendieck.PuncturedLineInertia.LineKummerCharacters.ns1_of_noStableNoncuspidalClass l ⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1⟩ ?_
  exact AbsoluteGrothendieck.PuncturedLineInertia.stableProcyclicClassMem_holds l H _ _ 3 x hH hP r2 (cuspSupportTripod_holds l H _ _ 0 3 α β x hY rfl rfl)

end ProPGrothendieck.MeasureValuedCocycles
