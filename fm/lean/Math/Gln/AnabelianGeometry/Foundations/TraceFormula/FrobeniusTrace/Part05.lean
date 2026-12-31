import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Corestriction
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂
theorem frobeniusTrace_five_holds : T5 := by
  intro l p _ ka K _ _ _ hB H H₁ Z d f F n hT hf
  have := geometricSubgroup_quotient_finite hT
  have := Fintype.ofFinite (GeometricCosets p H H₁)
  have hR := hT.2.2.2.2.2.1
  have hF := hT.2.2.2.2.2.2.1
  have hl := hT.2.1
  obtain ⟨R, eR⟩ := res (p := p) (Z := Z) (f := f) hl
  obtain ⟨C, eC⟩ := cor hT
  obtain ⟨D, eD⟩ := cob (p := p) hR
  obtain ⟨T₀, e₀⟩ := ex_tt hT
  have em : ((GeometricGaloisSubgroup₇ p H₁).relIndex (GeometricGaloisSubgroup₇ p H) : PadicAlgClosure₃ l) = Fintype.card (GeometricCosets p H H₁) := by rw [← Nat.card_eq_fintype_card]; rfl
  let c : GeometricCocycles₂ p H Z f →ₗ[PadicAlgClosure₃ l] Fin d → PadicAlgClosure₃ l := (∑ q : GeometricCosets p H H₁, LinearMap.proj q.out.1) ∘ₗ (GeometricCocycles₂ p H Z f).subtype
  have ec : ∀ z, c z = ∑ q : GeometricCosets p H H₁, z.1 q.out.1 := fun z => LinearMap.sum_apply _ _ _
  have h3 : C ∘ₗ R = (Fintype.card (GeometricCosets p H H₁) : PadicAlgClosure₃ l) • LinearMap.id + D ∘ₗ c := LinearMap.ext fun z => geometricCocycle_ext fun g => by
    have z4 := (mem_geometricCocycles.1 z.2).2.2.2
    have : ∀ q : GeometricCosets p H H₁, du f (g • q).out *ᵥ (R z).1 ((g • q).out⁻¹ * g * q.out).1 = z.1 g + du f g *ᵥ z.1 q.out - z.1 (g • q).out := fun q => by
      rw [eR z ⟨_, out_inv_mul_mul_out_mem₃ g q⟩, ← z4 _ g.2 _ q.out.2, eq_sub_iff_add_eq', ← z4 _ (g • q).out.2 _ (Subtype.prop _)]
      simp [mul_assoc]
    show (C (R z)).1 g = (Fintype.card (GeometricCosets p H H₁) : PadicAlgClosure₃ l) • z.1 g + (D (c z)).1 g
    rw [eC, eD, ec, Finset.sum_congr rfl fun q _ => this q, Finset.sum_sub_distrib, Finset.sum_add_distrib, mulVec_sum,
      Fintype.sum_equiv (MulAction.toPerm g) (fun q : GeometricCosets p H H₁ => z.1 (g • q).out) (fun q : GeometricCosets p H H₁ => z.1 q.out) fun _ => rfl,
      Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul, add_sub_assoc]
  have m0 : (Fintype.card (GeometricCosets p H H₁) : PadicAlgClosure₃ l) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hf' : Module.Finite (PadicAlgClosure₃ l) (GeometricCocycles₂ p H Z f) := by
    refine Module.Finite.of_surjective (C.coprod D) fun z => ⟨(Fintype.card (GeometricCosets p H H₁) : PadicAlgClosure₃ l)⁻¹ • (R z, -c z), ?_⟩
    have : C (R z) = _ := congrArg (· z) h3
    rw [map_smul, LinearMap.coprod_apply, this]
    simp [smul_smul, m0]
  refine ⟨hf', fun T T₁ hT' hT₁ => ?_⟩
  have c1 : ∀ g ∈ GeometricGaloisSubgroup₇ p H₁, F⁻¹ * g * F ∈ GeometricGaloisSubgroup₇ p H₁ := fun g hg => by
    simpa using conj_mem_geometricSubgroup_of_mem (a := F⁻¹) hg (hT.2.2.1 _ (H.inv_mem hF) _ hg.1)
  have c2 : ∀ g ∈ GeometricGaloisSubgroup₇ p H, F⁻¹ * g * F ∈ GeometricGaloisSubgroup₇ p H := fun g hg => by
    simpa using conj_mem_geometricSubgroup_of_mem (a := F⁻¹) hg ((isUnramifiedNormalTower_refl hT).2.2.1 _ (H.inv_mem hF) _ hg.1)
  have h1 : ∑ q, T₁ q = R ∘ₗ C ∘ₗ T₀ := LinearMap.ext fun z => geometricCocycle_ext fun g => by
    show _ = (R (C (T₀ z))).1 g
    rw [eR, eC _ ⟨g, ge_mono hl g.2⟩, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hT₁, sm1 hT _ g.2.1, e₀, dualRep_mulVec_dualRep_mulVec hR.1 q.out.2.1 hF]
    simp [mul_assoc]
  have h2 : T₀ ∘ₗ R = R ∘ₗ T := LinearMap.ext fun z => geometricCocycle_ext fun g => by
    show (T₀ (R z)).1 g = (R (T z)).1 g
    rw [e₀, eR, hT', eR z ⟨_, c1 _ g.2⟩]
  have h4 : T ∘ₗ D = D ∘ₗ toLin' (du f F) := LinearMap.ext fun v => geometricCocycle_ext fun g => by
    show (T (D v)).1 g = (D (du f F *ᵥ v)).1 g
    rw [hT', eD, eD v ⟨_, c2 _ g.2⟩, mulVec_sub, dualRep_mulVec_dualRep_mulVec hR.1 hF (c2 _ g.2).1, dualRep_mulVec_dualRep_mulVec hR.1 g.2.1 hF]
    simp [mul_assoc]
  have h5 : c ∘ₗ D ∘ₗ toLin' (du f F) = ∑ q : GeometricCosets p H H₁, toLin' (du f (q.out.1 * F) - du f F) := LinearMap.ext fun v => by
    show c (D (du f F *ᵥ v)) = _
    rw [ec, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun q _ => by rw [eD, dualRep_mulVec_dualRep_mulVec hR.1 q.out.2.1 hF, toLin'_apply, sub_mulVec]
  rw [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, ← map_sum, h1, LinearMap.trace_comp_comm', LinearMap.comp_assoc, h2,
    ← LinearMap.comp_assoc, h3, LinearMap.add_comp, map_add, LinearMap.comp_assoc, LinearMap.trace_comp_comm' (c ∘ₗ T) D, LinearMap.comp_assoc,
    h4, h5, map_sum, LinearMap.smul_comp, map_smul, LinearMap.id_comp, em]
  simp only [trace_toLin'_eq, trace_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  ring
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
