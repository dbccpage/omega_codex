import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.DiagonalConjugation
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OperatorTransferNebentypus
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.CohomologicalHeckeSystems (comp IsLoc IsProd)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
  {U' : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}

theorem phi_comm {Mp : Type} [AddCommGroup Mp] [Module (Ql B.p) Mp]
    {σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp} {k : Mp ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0)}
    {Φ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σp)}
    (hΦ : IsPhi W0 f cc U' σp k Φ) {t : FiniteAdelicGL₁₁ D}
    {ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σp) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σp)} (hψ : IsHeckeOperatorOverRing D U' σp t ψ)
    {ψ0 : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)}
    (Rs : Finset (FiniteAdelicGL₁₁ D))
    (hsum : ∀ x g, (Rep.fn D ψ0 x).1 g = ∑ y ∈ Rs, x.1 (g * y))
    (hp : ∀ y ∈ Rs, pPart D y = 1)
    (horb : ∀ (M : Type) [AddCommMonoid M] (F : FiniteAdelicGL₁₁ D → M), (∀ u ∈ U', ∀ g, F (g * u) = F g) →
        ∑ᶠ h ∈ MulAction.orbit U' (t : FiniteAdelicGL₁₁ D ⧸ U'), F (Quotient.out h) = ∑ y ∈ Rs, F y) :
    ψ0 ≫ Φ = Φ ≫ ψ := by
  refine Rep.hom_ext (DFunLike.ext _ _ fun x => ?_)
  apply Subtype.ext
  funext g
  apply k.injective
  apply Subtype.ext
  show ((k ((Φ.hom (ψ0.hom x)).1 g) : WeylModuleTensorSpan (WFb W0)) : AmbientWeightTensorSpace (WFb W0)) = k ((ψ.hom (Φ.hom x)).1 g)
  have e1 := hΦ (ψ0.hom x) g
  have e2 := hψ (Φ.hom x) g
  refine e1.trans ?_
  rw [e2, horb _ (fun y => (Φ.hom x).1 (g * y)) (fun u hu y => by
    show (Φ.hom x).1 (g * (y * u)) = (Φ.hom x).1 (g * y)
    rw [← mul_assoc]; exact (Φ.hom x).2 u hu (g * y))]
  rw [show (ψ0.hom x).1 g = ∑ y ∈ Rs, x.1 (g * y) from hsum x g, map_sum, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [hΦ x (g * y), ArtinGaloisProofs.LocalLevelHeckeOperator.pPart_mul, hp y hy, mul_one]

section lev
variable (hP : IsProd D U' Uw)
  (hU : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w)
include hP hU

theorem invNebentypusAtPoint_one (w : RamanujanSelberg.Pl D.K) : invNebentypusAtPoint f (1 : FiniteAdelicGL₁₁ D) = 1 :=
  (invNebentypusAtPoint_one₂ hP hU).resolve_right fun h => h.false w

theorem split {w : RamanujanSelberg.Pl D.K} {t : FiniteAdelicGL₁₁ D} {e : Fin D.N → w.adicCompletion D.K}
    (ht : IsLocAt D w (Matrix.diagonal e) t) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D n cc)
    {d : FiniteAdelicGL₁₁ D} {ε : Fin D.N → w.adicCompletion D.K} (hd : IsLocAt D w (Matrix.diagonal ε) d)
    (hdU : d ∈ LevelSubgroup D n cc)
    (hdP : D.LiesAbovePlaceSet₂ D.P w → False)
    (hdR : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w → lowerBlockDet D (B.b + 1) (atW D w u) = ∏ i : {i : Fin D.N // B.b + 1 ≤ i.val}, ε i.1)
    (hdne : ∀ i, ε i ≠ 0) :
    ∃ a ∈ U', ((∀ w', w' ≠ w → atW D w' a = 1) ∧ invNebentypusAtPoint f a = 1) ∧ t⁻¹ * (a⁻¹ * u) * t ∈ LevelSubgroup D n cc := by
  obtain ⟨l, hl⟩ := ArtinGalois.Fam.locEx_holds B D w (atW D w u)
  have hl1 : atW D w l = atW D w u := Units.ext hl.1
  have hlU : l ∈ LevelSubgroup D n cc := loc_mem hl.2 (by rw [hl1]; exact levelSubgroup_mem.1 hu w)
  have haU : l * d⁻¹ ∈ LevelSubgroup D n cc := (LevelSubgroup D n cc).mul_mem hlU ((LevelSubgroup D n cc).inv_mem hdU)
  have ha1 : ∀ w', w' ≠ w → atW D w' (l * d⁻¹) = 1 := fun w' h => by
    rw [map_mul, map_inv, hl.2 w' h, hd.2 w' h, inv_one, mul_one]
  have hneb : invNebentypusAtPoint f (l * d⁻¹) = 1 := by
    rw [← invNebentypusAtPoint_one hP hU w]
    refine invNebentypusAtPoint_congr₃ f (fun v hv => ?_) fun v hv => ?_
    · rw [ha1 v (fun h => hdP (h ▸ hv)), map_one]
    · by_cases hvw : v = w
      · subst hvw
        have hne : (∏ i : {i : Fin D.N // B.b + 1 ≤ i.val}, ε i.1) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun i _ => hdne i.1
        have hval : (atW D v l).val = (atW D v (l * d⁻¹)).val * Matrix.diagonal ε := by
          rw [← hd.1, ← Units.val_mul, ← map_mul, inv_mul_cancel_right]
        have h := lowerBlockDet_mul_diagonal (D := D) (B.b + 1) _ _ ε hval
        rw [hl1, hdR hv] at h
        rw [map_one, ArtinGaloisProofs.AuxiliaryPlaceOperator.blockDet_one₂]
        exact mul_right_cancel₀ hne (h.symm.trans (one_mul _).symm)
      · rw [ha1 v hvw, map_one]
  refine ⟨l * d⁻¹, local_mem hP hU ha1 (levelSubgroup_mem.1 haU w) hneb, ⟨ha1, hneb⟩, ?_⟩
  have hc : (l * d⁻¹)⁻¹ * u * t = t * ((l * d⁻¹)⁻¹ * u) := by
    refine ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq D fun v => ?_
    by_cases hv : v = w
    · subst hv
      simp only [map_mul, map_inv, hl1, mul_inv_rev, inv_inv, inv_mul_cancel_right]
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, hd.1, ht.1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      simp only [mul_comm]
    · simp only [map_mul, ht.2 v hv, mul_one, one_mul]
  rw [mul_assoc, hc, inv_mul_cancel_left]
  exact (LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).inv_mem haU) hu

theorem reps_loc {w : RamanujanSelberg.Pl D.K} {t : FiniteAdelicGL₁₁ D} {e : Fin D.N → w.adicCompletion D.K}
    (ht : IsLocAt D w (Matrix.diagonal e) t) (he : ∀ i, e i ≠ 0) (hle : U' ≤ LevelSubgroup D n cc)
    (hd : ∀ u ∈ LevelSubgroup D n cc, ∃ (d : FiniteAdelicGL₁₁ D) (ε : Fin D.N → w.adicCompletion D.K),
      IsLocAt D w (Matrix.diagonal ε) d ∧ d ∈ LevelSubgroup D n cc ∧ (∀ i, ε i ≠ 0) ∧
      (D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w → lowerBlockDet D (B.b + 1) (atW D w u) = ∏ i : {i : Fin D.N // B.b + 1 ≤ i.val}, ε i.1))
    (hdP : D.LiesAbovePlaceSet₂ D.P w → False) :
    ∃ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D (LevelSubgroup D n cc) t Rs ∧
      (∀ x ∈ Rs, ∃ a ∈ U', ((∀ w', w' ≠ w → atW D w' a = 1) ∧ invNebentypusAtPoint f a = 1) ∧ x = a * t) ∧
      ∀ (M : Type) [AddCommMonoid M] (F : FiniteAdelicGL₁₁ D → M), (∀ u ∈ U', ∀ g, F (g * u) = F g) →
        ∑ᶠ h ∈ MulAction.orbit U' (t : FiniteAdelicGL₁₁ D ⧸ U'), F (Quotient.out h) = ∑ y ∈ Rs, F y := by
  refine reps_transfer _ U' t _ hle (fun u hu => ?_) (fun z hz hc => conj_mem hP hU ht he hz hc) ?_
  · obtain ⟨d, ε, h1, h2, h3, h4⟩ := hd u hu
    exact split hP hU ht hu h1 h2 hdP h4 h3
  · have h6 := ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc
    obtain ⟨Rs, h⟩ := ArtinGalois.Fam.repsEx_holds B D (LevelSubgroup D n cc) h6.2.1 h6.2.2 t
    exact ⟨Rs, h.1⟩

end lev

theorem diagonal_unit_mem_parahoric {w : RamanujanSelberg.Pl D.K} (g : GL (Fin D.N) (w.adicCompletion D.K)) (ε : Fin D.N → w.adicCompletion D.K)
    (hg : g.val = Matrix.diagonal ε) (he : ∀ i, Valued.v (ε i) = 1) : g ∈ BlockCongruenceSubgroup D w (B.b + 1) 1 := by
  refine ⟨ArtinGaloisProofs.DoubleCosetSumOperator.mem_integralPoints_of_diagonal_unit g ε hg he, fun i j h => ?_⟩
  have hij : i ≠ j := by
    rintro rfl; split at h <;> omega
  rw [hg, Matrix.diagonal_apply_ne _ hij]; simp

theorem ex_d {w : RamanujanSelberg.Pl D.K} (hwR : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D n cc) :
    ∃ (d : FiniteAdelicGL₁₁ D) (ε : Fin D.N → w.adicCompletion D.K),
      IsLocAt D w (Matrix.diagonal ε) d ∧ d ∈ LevelSubgroup D n cc ∧ (∀ i, ε i ≠ 0) ∧
      lowerBlockDet D (B.b + 1) (atW D w u) = ∏ i : {i : Fin D.N // B.b + 1 ≤ i.val}, ε i.1 := by
  set δ := lowerBlockDet D (B.b + 1) (atW D w u) with hδ
  have hv : Valued.v δ = 1 := ArtinGaloisProofs.AuxiliaryPlaceOperator.valued_blockDet_eq_one_of_mem_parahoric ((levelSubgroup_mem.1 hu w).2.2.1 hwR)
    (by rw [← map_inv]; exact (levelSubgroup_mem.1 ((LevelSubgroup D n cc).inv_mem hu) w).2.2.1 hwR)
  let ε : Fin D.N → w.adicCompletion D.K := fun i => if i = lastIndex₂ D then δ else 1
  have hε : ∀ i, Valued.v (ε i) = 1 := fun i => by
    simp only [ε]; split_ifs
    · exact hv
    · exact map_one _
  have hne : ∀ i, ε i ≠ 0 := fun i h => by simpa [h] using hε i
  obtain ⟨d, hd⟩ := ArtinGalois.Fam.locEx_holds B D w
    (⟨Matrix.diagonal ε, Matrix.diagonal fun i => (ε i)⁻¹, by simp [Matrix.diagonal_mul_diagonal, hne],
      by simp [Matrix.diagonal_mul_diagonal, hne]⟩ : GL (Fin D.N) (w.adicCompletion D.K))
  refine ⟨d, ε, hd, loc_mem hd.2 ?_, hne, ?_⟩
  · obtain ⟨i, hi⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above hwR
    refine ⟨fun h => absurd hwR fun h' => ArtinGaloisProofs.LocalLevelHeckeOperator.not_in_auxiliary_of_isPlaceOutsideP D h h', fun h => absurd h (ArtinGaloisProofs.AuxiliaryPlaceOperator.not_P hi),
      fun _ => diagonal_unit_mem_parahoric _ ε hd.1 hε, fun _ => ArtinGaloisProofs.DoubleCosetSumOperator.mem_integralPoints_of_diagonal_unit _ ε hd.1 hε⟩
  · by_cases hN : B.b + 1 ≤ (lastIndex₂ D).val
    · rw [Finset.prod_eq_single (⟨lastIndex₂ D, hN⟩ : {i : Fin D.N // B.b + 1 ≤ i.val})]
      · simp [ε]
      · intro i _ hi; simp only [ε]; exact if_neg fun h => hi (Subtype.ext h)
      · simp
    · have : IsEmpty {i : Fin D.N // B.b + 1 ≤ i.val} := ⟨fun i => hN (by
        have := i.1.isLt; have := i.2; show B.b + 1 ≤ D.N - 1; omega)⟩
      rw [Fintype.prod_empty, hδ]; unfold lowerBlockDet; exact Matrix.det_isEmpty

theorem scAct_one (y : LatticeScalarExtension W0) : scAct D (DescendedBasicLattice c W0) (Ql B.p) 1 (1 : PadicGeneralLinearProduct D) y = y := by
  have h : ∀ x ∈ DescendedBasicLattice c W0, ((1 : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (1 : PadicGeneralLinearProduct D)) x ∈ DescendedBasicLattice c W0 := fun x hx => by
    simpa using hx
  unfold scAct
  rw [dif_pos h]
  have e : (((1 : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (1 : PadicGeneralLinearProduct D)).restrictScalars c.O).restrict h = LinearMap.id := by ext x; simp
  rw [e, LinearMap.baseChange_id]; rfl

theorem monoidActionAtPoint_mul_eq_self {w : RamanujanSelberg.Pl D.K} (hwR : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) {kk : ℕ} {t : FiniteAdelicGL₁₁ D}
    (htG : ArtinGaloisProofs.AuxiliaryPlaceOperator.Good D w kk t) {a : FiniteAdelicGL₁₁ D} (ha : a ∈ LevelSubgroup D n cc)
    (ha1 : ∀ w', w' ≠ w → atW D w' a = 1) (hneb : invNebentypusAtPoint f a = 1) (y : LatticeScalarExtension W0) :
    pPart D (a * t) = 1 ∧ monoidActionAtPoint W0 f (a * t) y = y := by
  obtain ⟨i0, hi0⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above hwR
  have htG' := htG
  obtain ⟨n', j, hj, e, he, ht1, ht2⟩ := htG'
  have hxw : ∀ v, v ≠ w → atW D v (a * t) = atW D v a := fun v hv => by rw [map_mul, ht2 v hv, mul_one]
  have hp : pPart D (a * t) = 1 := funext fun wp => by
    show atW D wp.1 (a * t) = 1
    rw [hxw _ (ArtinGaloisProofs.AuxiliaryPlaceOperator.not_p hi0 wp), ha1 _ (ArtinGaloisProofs.AuxiliaryPlaceOperator.not_p hi0 wp)]
  refine ⟨hp, ?_⟩
  have hn : normDetCharacter D (a * t) = normDetCharacter D a := by
    unfold normDetCharacter
    exact finprod_congr fun v => finprod_congr fun hv => by rw [hxw v fun h => ArtinGaloisProofs.AuxiliaryPlaceOperator.not_P hi0 (h ▸ hv)]
  have hl : logUnitPartLeviLowerBlockDet D n (a * t) = logLowerBlockDet D n a := by
    unfold logUnitPartLeviLowerBlockDet logLowerBlockDet
    refine finprod_congr fun v => finprod_congr fun hv => ?_
    have hJ : atW D v a ∈ BlockCongruenceSubgroup D v (B.b + 1) 1 := (levelSubgroup_mem.1 ha v).2.2.1 hv
    have hJ' : (atW D v a)⁻¹ ∈ BlockCongruenceSubgroup D v (B.b + 1) 1 := by
      rw [← map_inv]; exact (levelSubgroup_mem.1 ((LevelSubgroup D n cc).inv_mem ha) v).2.2.1 hv
    refine ArtinGaloisProofs.AuxiliaryPlaceOperator.term_eq n v _ _ (ArtinGaloisProofs.AuxiliaryPlaceOperator.valued_blockDet_eq_one_of_mem_parahoric hJ hJ') (fun i hi => ArtinGalois.Fam.resOne_holds B D i n v hi)
      (fun i hi => ArtinGalois.Fam.eUnif_holds B D i n v hi) fun i hi e0 he0 => ?_
    by_cases hvw : v = w
    · subst hvw
      have hd := ArtinGaloisProofs.AuxiliaryPlaceOperator.good_diag ArtinGalois.Fam.eUnif_holds htG hi e0 he0
      have h1J : (1 : GL (Fin D.N) (v.adicCompletion D.K)) ∈ BlockCongruenceSubgroup D v (B.b + 1) 1 := ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ _ _
      have := ArtinGaloisProofs.AuxiliaryPlaceOperator.localTerm_w0 hJ hJ' h1J (by rw [inv_one]; exact h1J) (by rw [mul_one]; exact hJ)
        (by rw [mul_one]; exact hJ') _ ((ArtinGalois.Fam.eUnif_holds B D i n v hi).2 e0 e0 he0 he0).1
        (ArtinGaloisProofs.AuxiliaryPlaceOperator.unif_ne e0) kk hd.1
      rw [mul_one, mul_one, ← map_mul] at this
      exact this
    · rw [hxw v hvw]; exact ArtinGaloisProofs.AuxiliaryPlaceOperator.localTerm_triv hJ hJ' _
  have hc : chS f (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) (normDetCharacter D (a * t))⁻¹) *
      LevelWeightDiamondAlgebra.of D c (logUnitPartLeviLowerBlockDet D n (a * t))⁻¹) = 1 := by
    rw [hn, hl]
    exact Units.val_eq_one.2 hneb
  unfold monoidActionAtPoint
  rw [hc, one_smul, hp]
  exact scAct_one y

theorem locAt_of_comp {w : RamanujanSelberg.Pl D.K} {t : FiniteAdelicGL₁₁ D} {M : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)}
    (h1 : ArtinGalois.CohomologicalHeckeSystems.comp D t w = M) (h2 : ∀ w', w' ≠ w → ArtinGalois.CohomologicalHeckeSystems.comp D t w' = 1) : IsLocAt D w M t :=
  ⟨h1, fun w' h => Units.ext (h2 w' h)⟩

end ArtinGaloisProofs.OperatorTransferNebentypus

open ArtinGaloisProofs.OperatorTransferNebentypus in
theorem ArtinGalois.Fam.opsPhiTR_holds : ArtinGalois.Fam.OpsPhiTR := by
  unfold ArtinGalois.Fam.OpsPhiTR
  intro B D c W0 n χ f φ hyp cc U' Uw hlev Mp _ _ σp k hk Φ hΦ
  obtain ⟨hP, hU, hle, -, -⟩ := hlev
  refine ⟨fun w j ϖ t ψ0 ψ hϖ hloc hψ0 hψ => ?_, fun w hwR kk plus ψ0 hψ0 j m hj emb hemb t ψ ht2 ht1 hψ => ?_⟩
  · obtain ⟨w, hw⟩ := w
    have ht : IsLocAt D w (Matrix.diagonal fun a : Fin D.N => if a.val < j.val + 1 then (ϖ : w.adicCompletion D.K) else 1) t := by
      refine locAt_of_comp ?_ fun w' hne => ?_
      · ext a b; rw [hloc a b w, Matrix.diagonal_apply]; simp
      · ext a b; rw [hloc a b w', dif_neg (fun h => hne h.1), Matrix.one_apply]
    have hP' : ¬ D.LiesAbovePlaceSet₂ D.P w := ArtinGaloisProofs.DoubleCosetSumOperator.notP hw
    have hR' : ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w := ArtinGaloisProofs.DoubleCosetSumOperator.notRn hw
    have hnp : ∀ wp : PlP D, wp.1 ≠ w := fun wp h => ArtinGaloisProofs.DoubleCosetSumOperator.p_not_mem_asIdeal hw (h ▸ wp.2)
    obtain ⟨Rs, hRs, hform, horb⟩ := reps_loc hP hU ht
      (fun i => by split_ifs; exacts [ϖ.ne_zero, one_ne_zero]) hle
      (fun u hu => ⟨1, fun _ => 1, ⟨by rw [map_one, Units.val_one, Matrix.diagonal_one], fun _ _ => map_one _⟩,
        (LevelSubgroup D n cc).one_mem, fun _ => one_ne_zero, fun h => absurd h hR'⟩) hP'
    have hT : ∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n cc := fun x hx => by
      obtain ⟨a, ha, -, rfl⟩ := hform x hx
      rw [mul_inv_cancel_right]; exact hle ha
    refine phi_comm hΦ hψ Rs (fun x g => ?_) (fun y hy => ?_) horb
    · rw [hψ0 (ϖ : w.adicCompletion D.K) hϖ t ht Rs hRs hT x g]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [dif_pos (hT y hy)]
      obtain ⟨a, ha, ⟨ha1, hneb⟩, rfl⟩ := hform y hy
      have he : (⟨a * t * t⁻¹, hT _ hy⟩ : LevelSubgroup D n cc) = ⟨a, hle ha⟩ := Subtype.ext (mul_inv_cancel_right a t)
      rw [he]
      have : twistedLevelRepAtPoint₂ W0 f cc ⟨a, hle ha⟩ = 1 := by
        unfold twistedLevelRepAtPoint₂
        refine ArtinGaloisProofs.DoubleCosetSumOperator.twRep_triv _ _ _ _ ?_ ?_
        · funext wp
          show atW D wp.1 a = atW D wp.1 1
          rw [ha1 _ (hnp wp), map_one]
        · exact hneb.trans (invNebentypusAtPoint_one hP hU w).symm
      rw [this]; rfl
    · obtain ⟨a, ha, ⟨ha1, -⟩, rfl⟩ := hform y hy
      funext wp
      show atW D wp.1 (a * t) = 1
      rw [map_mul, ha1 _ (hnp wp), ht.2 _ (hnp wp), mul_one]
  · obtain ⟨k0, hk0, hpos⟩ : ∃ k0, (if plus then kk else B.b + 1 + kk) = k0 ∧
        IsPosK D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w k0 (monoidActionAtPoint W0 f) ψ0 := by
      cases plus
      · exact ⟨_, by simp, hψ0.2⟩
      · exact ⟨_, by simp, hψ0.2⟩
    rw [hk0] at ht1
    have ht := locAt_of_comp ht1 ht2
    have htG : ArtinGaloisProofs.AuxiliaryPlaceOperator.Good D w k0 t := ⟨m, j, hj, emb, hemb, ht⟩
    obtain ⟨i0, hi0⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above hwR
    obtain ⟨Rs, hRs, hform, horb⟩ := reps_loc hP hU ht
      (fun i => by
        split_ifs
        exacts [ArtinGaloisProofs.AuxiliaryPlaceOperator.unif_ne emb, inv_ne_zero (ArtinGaloisProofs.AuxiliaryPlaceOperator.unif_ne emb), one_ne_zero]) hle
      (fun u hu => by
        obtain ⟨d, ε, h1, h2, h3, h4⟩ := ex_d hwR hu
        exact ⟨d, ε, h1, h2, h3, fun _ => h4⟩) (ArtinGaloisProofs.AuxiliaryPlaceOperator.not_P hi0)
    refine phi_comm hΦ hψ Rs (fun x g => ?_) (fun y hy => ?_) horb
    · rw [hpos m j hj emb hemb t ht Rs hRs x g]
      refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨a, ha, ⟨ha1, hneb⟩, rfl⟩ := hform y hy
      exact (monoidActionAtPoint_mul_eq_self hwR htG (hle ha) ha1 hneb _).2
    · obtain ⟨a, ha, ⟨ha1, hneb⟩, rfl⟩ := hform y hy
      exact (monoidActionAtPoint_mul_eq_self (W0 := W0) hwR htG (hle ha) ha1 hneb 0).1
