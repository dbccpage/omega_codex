import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CoefficientLattice.LocalFactors
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open AutomorphyLiftingStatement (Ql conjPlace)
open LocalLiftingRing (Cf OE)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open scoped Matrix Classical
noncomputable section

theorem ArtinGalois.DC.coefficientsOfWeylLattice_holds : ArtinGalois.DC.CoefficientsOfWeylLattice := by
  unfold ArtinGalois.DC.CoefficientsOfWeylLattice ArtinGalois.DC.PadicCoefficientSystem ArtinGalois.UnitaryFormCount.ForallHyperspecialFrames
  intro hW k _ _ B _ _ _ _ _ N C S A F l hU hOdd hN1 D hHyp p hpF ι b κ f w₀ h₀ hN hκ ha hSp hp1 hp2 hq
  subst hN
  have hc0 : conjPlace k w₀ ≠ w₀ := (hSp w₀ hp1).1
  have nf := DefiniteUnitaryGroup.reducedNormStatement_holds (2 * b + 1) k B (by omega) D.central D.dim
  have hFF : DefiniteUnitaryGroup.FrameFacts F := DefiniteUnitaryGroup.tFacts _ _ _ _ _ F
  let cj : k →+* k := (IsCMField.complexConj k).toRingEquiv.toRingHom
  let τ0 : A.I → (k →+* Ql p) := fun i => ι.symm.toRingHom.comp (A.φ i)
  let fl : A.I → Prop := fun i => DefiniteUnitaryGroup.placeOfEmbedding₄ (τ0 i) = conjPlace k w₀
  let τ : A.I → (k →+* Ql p) := fun i => if fl i then (τ0 i).comp cj else τ0 i
  have hpl : ∀ i, DefiniteUnitaryGroup.placeOfEmbedding₄ (τ i) ≠ conjPlace k w₀ := by
    intro i
    by_cases h : fl i
    · show DefiniteUnitaryGroup.placeOfEmbedding₄ (if fl i then (τ0 i).comp cj else τ0 i) ≠ _
      rw [if_pos h, ArtinGaloisProofs.CoefficientPlaceEmbedding.placeOf_comp_complexConj, show DefiniteUnitaryGroup.placeOfEmbedding₄ (τ0 i) = conjPlace k w₀ from h, AutomorphyLiftingStatement.cPl_cPl]
      exact hc0.symm
    · show DefiniteUnitaryGroup.placeOfEmbedding₄ (if fl i then (τ0 i).comp cj else τ0 i) ≠ _
      rw [if_neg h]
      exact h
  have wpp : ∀ i, (p : 𝓞 k) ∈ (DefiniteUnitaryGroup.placeOfEmbedding₄ (τ i)).asIdeal := fun i => DefiniteUnitaryGroup.prime_mem_embeddingIdeal (τ i)
  have wS : ∀ i, DefiniteUnitaryGroup.placeOfEmbedding₄ (τ i) ∉ S := fun i => (hSp _ (wpp i)).2
  choose ext c1 c2 c3 using fun i => DefiniteUnitaryGroup.ex_ext (l := p) (τ i)
  have hWP : ∀ i, ∃ X, ArtinGaloisProofs.CoefficientPlaceEmbedding.WeylLatticeCondition ι (l.ξ i) (l.a (A.φ i)) X := fun i =>
    hW p (2 * b + 1) (l.d i) ι (l.a (A.φ i)) (l.ξ i) (l.hw i)
  choose X hX using hWP
  let ψ : ∀ i, DefiniteUnitaryGroup.Spl B (2 * b + 1) (DefiniteUnitaryGroup.placeOfEmbedding₄ (τ i)) := fun i => F.ψ _ (wS i)
  let G : A.I → (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* GL (Fin (2 * b + 1)) (Ql p)) := fun i =>
    (Matrix.GeneralLinearGroup.map (ext i)).comp (DefiniteUnitaryGroup.splitPlaceProjection C (ψ i))
  let ξ' : ∀ i, GL (Fin (2 * b + 1)) ℂ →* WeilDeligneTheory.Mat (l.d i) ℂ := fun i => ArtinGaloisProofs.CoefficientPlaceEmbedding.tw (fl i) (l.ξ i)
  let T : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix l.κ l.κ ℂ := DefiniteUnitaryGroup.piHom fun i =>
    (TameTaylorWilesSystems.UnitaryDatumConstruction₂.cjH (X i)).comp ((ξ' i).comp ((Matrix.GeneralLinearGroup.map ι.toRingHom).comp (G i)))
  let e : Fin (Fintype.card l.κ) ≃ l.κ := (Fintype.equivFin l.κ).symm
  let ξ : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix (Fin (Fintype.card l.κ)) (Fin (Fintype.card l.κ)) (Ql p) := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.trM ι e).comp T
  have hξ : ∀ g r s, ξ g r s = ∏ i, ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι (ξ' i) (X i) (G i g) (e r i) (e s i) := fun g r s => by
    show ι.symm (∏ i, _) = _
    rw [map_prod]
    rfl
  let Q : Set (Ql p) := ⋃ i, τ i '' Set.range (Module.finBasis ℚ k)
  have hQ : Q.Finite := Set.finite_iUnion fun i => (Set.finite_range _).image _
  let Ef : Cf p := IntermediateField.adjoin ℚ_[p] Q
  have fd : FiniteDimensional ℚ_[p] Ef := TameTaylorWilesSystems.UnitaryDatumConstruction₂.fd_adjoin hQ
  have hext : ∀ i x, ext i x ∈ Ef := fun i x => TameTaylorWilesSystems.UnitaryDatumConstruction₂.ext_mem Ef fd (ext i) (c1 i) (fun y => by
    rw [c2]
    exact TameTaylorWilesSystems.UnitaryDatumConstruction₂.range_sub (τ i) Ef (fun z hz => IntermediateField.subset_adjoin _ _
      (Set.mem_iUnion.2 ⟨i, Set.mem_image_of_mem _ hz⟩)) y) x
  have hGE : ∀ i g, (∀ r s, (G i g).val r s ∈ Ef) ∧ (∀ r s, ((G i g)⁻¹).val r s ∈ Ef) := fun i g =>
    ⟨fun r s => hext i _, fun r s => by rw [← map_inv]; exact hext i _⟩
  let ψ'' : A.I → (B →+* Matrix (Fin (2 * b + 1)) (Fin (2 * b + 1)) ℂ) := fun i =>
    if fl i then (RingHom.mapMatrix (starRingEnd ℂ)).comp (A.ψ i) else A.ψ i
  have hsc : ∀ i a, ψ'' i (algebraMap k B a) = Matrix.scalar _ ((ι.toRingHom.comp (τ i)) a) := by
    intro i a
    by_cases h : fl i
    · show (if fl i then (RingHom.mapMatrix (starRingEnd ℂ)).comp (A.ψ i) else A.ψ i) (algebraMap k B a) =
        Matrix.scalar _ (ι ((if fl i then (τ0 i).comp cj else τ0 i) a))
      rw [if_pos h, if_pos h, RingHom.comp_apply, A.scal]
      show (Matrix.scalar _ (A.φ i a)).map (starRingEnd ℂ) = _
      rw [ArtinGaloisProofs.CoefficientPlaceEmbedding.scalar_map]
      congr 1
      simp [τ0, cj, IsCMField.complexEmbedding_complexConj]
    · show (if fl i then (RingHom.mapMatrix (starRingEnd ℂ)).comp (A.ψ i) else A.ψ i) (algebraMap k B a) =
        Matrix.scalar _ (ι ((if fl i then (τ0 i).comp cj else τ0 i) a))
      rw [if_neg h, if_neg h, A.scal]
      simp [τ0]
  have hsc' : ∀ i a, DefiniteUnitaryGroup.complexMatrixEmbedding (ψ i) (ι.toRingHom.comp (ext i)) (algebraMap k B a) =
      Matrix.scalar _ ((ι.toRingHom.comp (τ i)) a) := fun i a => by
    rw [DefiniteUnitaryGroup.complexMatrixEmbedding_algebraMap]
    simp [c2]
  choose Z hZ using fun i => DefiniteUnitaryGroup.sn nf (ι.toRingHom.comp (τ i)) (DefiniteUnitaryGroup.complexMatrixEmbedding (ψ i) (ι.toRingHom.comp (ext i)))
    (ψ'' i) (hsc' i) (hsc i)
  let Ω : (∀ i, GL (Fin (l.d i)) ℂ) →* Matrix l.κ l.κ ℂ :=
    DefiniteUnitaryGroup.piHom fun i => (Units.coeHom _).comp (Pi.evalMonoidHom (fun i => GL (Fin (l.d i)) ℂ) i)
  let V : ∀ i, GL (Fin (l.d i)) ℂ := fun i => X i * ((ξ' i).toHomUnits (Z i))⁻¹
  let W : unitary B → ∀ i, GL (Fin (l.d i)) ℂ := fun γ i =>
    (l.ξ i).toHomUnits (Units.map (A.ψ i).toMonoidHom (Unitary.toUnits γ))
  have hWi : ∀ γ i, (ξ' i).toHomUnits (Units.map (ψ'' i).toMonoidHom (Unitary.toUnits γ)) = W γ i := by
    intro γ i
    apply Units.ext
    by_cases h : fl i
    · show (if fl i then (l.ξ i).comp ArtinGaloisProofs.CoefficientPlaceEmbedding.invTransposeHom₂ else l.ξ i)
        (Units.map (if fl i then (RingHom.mapMatrix (starRingEnd ℂ)).comp (A.ψ i) else A.ψ i).toMonoidHom
          (Unitary.toUnits γ)) = _
      rw [if_pos h, if_pos h, MonoidHom.comp_apply, ArtinGaloisProofs.CoefficientPlaceEmbedding.unit_flip]
      rfl
    · show (if fl i then (l.ξ i).comp ArtinGaloisProofs.CoefficientPlaceEmbedding.invTransposeHom₂ else l.ξ i)
        (Units.map (if fl i then (RingHom.mapMatrix (starRingEnd ℂ)).comp (A.ψ i) else A.ψ i).toMonoidHom
          (Unitary.toUnits γ)) = _
      rw [if_neg h, if_neg h]
      rfl
  have hTi : ∀ γ i, TameTaylorWilesSystems.UnitaryDatumConstruction₂.cjH (X i) ((ξ' i) (Matrix.GeneralLinearGroup.map ι.toRingHom (G i (DefiniteUnitaryGroup.jG B C γ)))) =
      (V i * W γ i * (V i)⁻¹).val := by
    intro γ i
    have hH : Z i * Matrix.GeneralLinearGroup.map ι.toRingHom (G i (DefiniteUnitaryGroup.jG B C γ)) =
        Units.map (ψ'' i).toMonoidHom (Unitary.toUnits γ) * Z i := Units.ext (hZ i γ.1).symm
    have hH' := eq_inv_mul_of_mul_eq hH
    have e1 : (ξ' i).toHomUnits (Matrix.GeneralLinearGroup.map ι.toRingHom (G i (DefiniteUnitaryGroup.jG B C γ))) =
        ((ξ' i).toHomUnits (Z i))⁻¹ * W γ i * (ξ' i).toHomUnits (Z i) := by
      rw [hH', map_mul, map_mul, map_inv, hWi, mul_assoc]
    show (X i).val * (ξ' i) (Matrix.GeneralLinearGroup.map ι.toRingHom (G i (DefiniteUnitaryGroup.jG B C γ))) * (X i)⁻¹.val = _
    rw [show (ξ' i) (Matrix.GeneralLinearGroup.map ι.toRingHom (G i (DefiniteUnitaryGroup.jG B C γ))) =
      ((ξ' i).toHomUnits (Matrix.GeneralLinearGroup.map ι.toRingHom (G i (DefiniteUnitaryGroup.jG B C γ))) : _) from rfl, e1]
    simp only [V, mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  have hT : ∀ γ, T (DefiniteUnitaryGroup.jG B C γ) = Ω (V * W γ * V⁻¹) := by
    intro γ
    ext a c
    show ∏ i, _ = ∏ i, _
    exact Finset.prod_congr rfl fun i _ => by
      show (TameTaylorWilesSystems.UnitaryDatumConstruction₂.cjH (X i)) ((ξ' i) (Matrix.GeneralLinearGroup.map ι.toRingHom (G i (DefiniteUnitaryGroup.jG B C γ)))) (a i) (c i) =
        ((V * W γ * V⁻¹) i).val (a i) (c i)
      rw [hTi]
      rfl
  have hρ : ∀ γ, l.ρ γ = Ω (W γ) := fun γ => by ext a c; rfl
  let Y : GL l.κ ℂ := Ω.toHomUnits V⁻¹
  refine ⟨Ef, Fintype.card l.κ, ξ, e, Y, fd, fun γ => ?_, fun g hg => ?_, fun u hu r s => ?_, ?_⟩
  · rw [show Matrix.reindex e e ((ξ (DefiniteUnitaryGroup.jG B C γ)).map ι) = T (DefiniteUnitaryGroup.jG B C γ) from TameTaylorWilesSystems.UnitaryDatumConstruction₂.reindexMap_transport ι e _, hT, hρ]
    show Ω V⁻¹ * Ω (V * W γ * V⁻¹) = Ω (W γ) * Ω V⁻¹
    rw [← map_mul, ← map_mul]
    congr 1
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
  · have h1 : ∀ i, G i g = 1 := fun i => by
      show Matrix.GeneralLinearGroup.map (ext i) (DefiniteUnitaryGroup.splitPlaceProjection C (ψ i) g) = 1
      rw [(DefiniteUnitaryGroup.iw_eq_one_iff_prG_eq_one _).2 (hg _ (wpp i)), map_one]
    calc ξ g = ξ 1 := by
          ext r s
          rw [hξ, hξ]
          exact Finset.prod_congr rfl fun i _ => by simp only [h1 i, map_one]
      _ = 1 := map_one ξ
  · rw [hξ]
    refine prod_mem fun i _ => ?_
    have hO : ∀ g ∈ F.K, ∀ r s, ‖(G i g).val r s‖ ≤ 1 := fun g hg r s => by
      have e0 := F.O_spl _ (wS i)
      have m0 : ((DefiniteUnitaryGroup.prG C (DefiniteUnitaryGroup.placeOfEmbedding₄ (τ i)) g : DefiniteUnitaryGroup.LocalAlgebraAt B _) : DefiniteUnitaryGroup.LocalAlgebraAt B _) ∈
          (F.O (DefiniteUnitaryGroup.placeOfEmbedding₄ (τ i)) : Set (DefiniteUnitaryGroup.LocalAlgebraAt B (DefiniteUnitaryGroup.placeOfEmbedding₄ (τ i)))) := (hFF.mem_K g).1 hg _
      rw [e0] at m0
      exact (c3 i _).1 (m0 r s)
    have hint : ∀ r s, ‖(G i u).val r s‖ ≤ 1 ∧ ‖((G i u)⁻¹).val r s‖ ≤ 1 := fun r s =>
      ⟨hO u hu r s, by rw [← map_inv]; exact hO u⁻¹ (inv_mem hu) r s⟩
    exact ⟨ArtinGaloisProofs.CoefficientPlaceEmbedding.mu_mem ι (hX i) (fl i) Ef (G i u) (hGE i u).1 (hGE i u).2 _ _,
      ArtinGaloisProofs.CoefficientPlaceEmbedding.mem_Ol'.2 (ArtinGaloisProofs.CoefficientPlaceEmbedding.mu_int ι (hX i) (fl i) (G i u) hint _ _)⟩
  · intro kk hkk x hx y hy r s
    have ha' : ∀ i (r : Fin (2 * b + 1)), l.a (A.φ i) (Fin.rev r) = -l.a (A.φ i) r := fun i r => by
      have hr : ((Fin.rev r : ℕ) : ℤ) = 2 * b - (r : ℕ) := by
        rw [Fin.val_rev]
        have := r.2
        omega
      rw [ha, ha, hr]
      ring
    have hfac : ∀ i, ‖ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι (ξ' i) (X i)
        (G i (ArtinGalois.DC.jw F w₀ h₀ (x * (UnitaryTraceFormula.tk w₀ (2 * b + 1) kk)⁻¹ * y))) (e r i) (e s i)‖ ≤
        if DefiniteUnitaryGroup.placeOfEmbedding₄ (τ i) = w₀ then (p : ℝ) ^ ((κ - 1) * kk * (2 * b + 1 - kk) / 2) else 1 := by
      intro i
      split_ifs with h
      · have := ArtinGaloisProofs.CoefficientPlaceEmbedding.factor_w0 F w₀ h₀ hc0 hp1 hp2 ι (hX i) (ha' i) (fl i) (DefiniteUnitaryGroup.placeOfEmbedding₄ (τ i)) (wS i)
          (ext i) (c3 i) h kk x y hx hy (e r i) (e s i)
        rw [ArtinGaloisProofs.CoefficientPlaceEmbedding.prod_p κ b kk hκ hkk _ (ha _)] at this
        exact this
      · exact ArtinGaloisProofs.CoefficientPlaceEmbedding.factor_other F w₀ h₀ hc0 ι (ξ' i) (X i) _ (wS i) (ext i) h (hpl i) _ _ _
    have hmk : ∀ i, InfinitePlace.mk (ι.toRingHom.comp (τ i)) = InfinitePlace.mk (A.φ i) := by
      intro i
      by_cases h : fl i
      · have e1 : ι.toRingHom.comp (τ i) = NumberField.ComplexEmbedding.conjugate (A.φ i) := by
          ext x
          show ι ((if fl i then (τ0 i).comp cj else τ0 i) x) = _
          rw [if_pos h]
          simp [τ0, cj, IsCMField.complexEmbedding_complexConj]
        rw [e1, NumberField.InfinitePlace.mk_conjugate_eq]
      · congr 1
        ext x
        show ι ((if fl i then (τ0 i).comp cj else τ0 i) x) = _
        rw [if_neg h]
        simp [τ0]
    have hinj : Function.Injective τ := fun i j hij => A.bij.1 (by
      show InfinitePlace.mk (A.φ i) = InfinitePlace.mk (A.φ j)
      rw [← hmk, ← hmk, hij])
    have hnorm : Ideal.absNorm w₀.asIdeal = p ^ f := by
      have := hq
      unfold SymplecticTransfer.qv at this
      exact_mod_cast this
    have hcount : (Finset.univ.filter fun i => DefiniteUnitaryGroup.placeOfEmbedding₄ (τ i) = w₀).card ≤ f := by
      have := ArtinGaloisProofs.CoefficientPlaceEmbedding.count_le w₀ f hp1 hp2 hnorm
        ((Finset.univ.filter fun i => DefiniteUnitaryGroup.placeOfEmbedding₄ (τ i) = w₀).image τ) (by
          intro σ hσ
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hσ
          exact (Finset.mem_filter.1 hi).2)
      rwa [Finset.card_image_of_injective _ hinj] at this
    have hpn : ‖(p : Ql p)‖ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] (Ql p)), PadicAlgCl.norm_extends, Padic.norm_p]
    have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hpF.out.one_lt.le
    refine ⟨mul_mem (pow_mem (IntermediateField.natCast_mem Ef p) _) ?_, ?_⟩
    · rw [hξ]
      exact prod_mem fun i _ => ArtinGaloisProofs.CoefficientPlaceEmbedding.mu_mem ι (hX i) (fl i) Ef _ (hGE i _).1 (hGE i _).2 _ _
    · refine ArtinGaloisProofs.CoefficientPlaceEmbedding.mem_Ol'.2 ?_
      rw [norm_mul, norm_pow, hξ, norm_prod, hpn]
      calc ((p : ℝ)⁻¹) ^ (f * ((κ - 1) * kk * (2 * b + 1 - kk) / 2)) * ∏ i, ‖ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι (ξ' i) (X i)
            (G i (ArtinGalois.DC.jw F w₀ h₀ (x * (UnitaryTraceFormula.tk w₀ (2 * b + 1) kk)⁻¹ * y))) (e r i) (e s i)‖
          ≤ ((p : ℝ)⁻¹) ^ (f * ((κ - 1) * kk * (2 * b + 1 - kk) / 2)) *
            ∏ i, (if DefiniteUnitaryGroup.placeOfEmbedding₄ (τ i) = w₀ then (p : ℝ) ^ ((κ - 1) * kk * (2 * b + 1 - kk) / 2) else 1) :=
            mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hfac i)
              (by positivity)
        _ = ((p : ℝ)⁻¹) ^ (f * ((κ - 1) * kk * (2 * b + 1 - kk) / 2)) *
            ((p : ℝ) ^ ((κ - 1) * kk * (2 * b + 1 - kk) / 2)) ^
              (Finset.univ.filter fun i => DefiniteUnitaryGroup.placeOfEmbedding₄ (τ i) = w₀).card := by
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        _ ≤ ((p : ℝ)⁻¹) ^ (f * ((κ - 1) * kk * (2 * b + 1 - kk) / 2)) *
            ((p : ℝ) ^ ((κ - 1) * kk * (2 * b + 1 - kk) / 2)) ^ f :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hp1') hcount) (by positivity)
        _ = 1 := by
            rw [← pow_mul, inv_pow, mul_comm ((κ - 1) * kk * (2 * b + 1 - kk) / 2) f,
              inv_mul_cancel₀ (by positivity)]
