import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.CurvePoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.DecompositionIndex


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem section_mul_and_gaussHom_comp_atEveryPrime (hI : InAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hCnt : OrbitCountBoundAtEveryPrime p) (hG : G0AtEveryPrime X) {Φ : FamAtEveryPrime A}
    {a : Φ.J 0} {T : Pre0AtEveryPrime A} {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.IsGeneratedByEquivariantFamily T f)
    (hP : Φ.CrossedMapsGeneratorsToChain a T f τ) (q : (Φ.z 0).G.De → X.F) (hq : Φ.IsCrossedDecompositionLift T τ q) (l : ℕ) :
    ∃ W : Subgroup (Φ.z 0).G.De,
      (∀ σ, σ ∈ W ↔ Φ.Cov T τ σ (q σ) ∧ q σ ∈ Φ.V l) ∧ (Φ.z 0).G.HoldsOnOpenGaussSubgroup (· ∈ W) ∧ W.index < (Φ.M l).R ∧
      (∀ σ ∈ W, ∀ σ' ∈ W, q (σ * σ') = q σ * q σ') ∧
      ∀ (h : ℕ) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p (Φ.V l) fun v => P v i) →
        (Φ.z 0).G.IsContinuousHomOnOpenSubgroup fun σ => P (q σ) := by
  have hVl : IsOpen (Φ.V l : Set X.F) := (hNL X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.1
  refine ⟨twWAtEveryPrime Φ T τ hq (Φ.V l), fun σ => Iff.rfl, tw_gal_ev_atEveryPrime hI hYY hG hT hP hq _ hVl,
    tw_index_atEveryPrime hYY hNL hCnt hG hT hP hq l, fun σ h σ' h' => (tw_q_mul_atEveryPrime Φ T τ hq h.1 h'.1).2, ?_⟩
  intro h P hPh
  obtain ⟨S, hS, hW⟩ := tw_gal_ev_atEveryPrime hI hYY hG hT hP hq _ hVl
  refine ⟨S, hS, fun σ σ' h1 h2 => ?_, fun k => ?_⟩
  · show P (q (σ * σ')) = P (q σ) + P (q σ')
    rw [(tw_q_mul_atEveryPrime Φ T τ hq (hW σ h1).1 (hW σ' h2).1).2]
    funext i
    exact (hPh i).2 _ (hW σ h1).2 _ (hW σ' h2).2
  · obtain ⟨S', hS', h'⟩ := tw_gal_ev_atEveryPrime hI hYY hG hT hP hq _ (tw_congruenceKernelSubgroup_open_atEveryPrime _ hVl P hPh k)
    exact ⟨S', hS', fun σ hσ => (h' σ hσ).2.2⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}
open MvPolynomial

theorem tw_specs_atEveryPrime (hI : InAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p) (hG : G0AtEveryPrime X) {Φ : FamAtEveryPrime A}
    {a : Φ.J 0} {T : Pre0AtEveryPrime A} {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0}
    (hP : Φ.CrossedMapsGeneratorsToChain a T f τ) (l : ℕ) (y' : Φ.J l → Φ.C 0) (hs : Spec p (fun j => τ (f l j)) y') (h0 : y' ≠ 0)
    (hθ : ∑ j, (Φ.z 0).G.θ j * y' (Φ.ι0 l j) = 0) :
    IsSpecializationOverAlgClosure p (fun j => τ (f l j)) y' ∧ IsSpecializationOverAlgClosure p y' (fun j => τ (f l j)) ∧ y' (Φ.ι0 l a) ≠ 0 := by
  set y : Φ.J l → Φ.C 0 := fun j => τ (f l j) with hydef
  have hy : y ∈ Φ.CrossedVisiblePointLimits a l := (hP.2.2 l).1
  obtain ⟨-, htrK, -, ⟨j1, hj1⟩, -, -, hnb⟩ := (hYY X A hG Φ a l).2 y hy
  have hya : y (Φ.ι0 l a) = 1 := hy.1
  have hnc : ∃ j k, ∀ c : ℂ_[p], y j / y k ≠ algebraMap ℂ_[p] (Φ.C 0) c := by
    refine ⟨Φ.ι0 l j1, Φ.ι0 l a, fun c hc => hj1 ((((Φ.z 0).G).memIffMemRangeEmbedding _).2 ⟨c, ?_⟩)⟩
    rw [hya, div_one] at hc
    exact hc.symm
  obtain ⟨-, -, hΩ⟩ := hI.gen (Φ.C 0) _ y htrK.le hnc
  have h1 : IsSpecializationOverAlgClosure p y y' := (hΩ (Φ.C 0) y').1.1 hs
  have hnc' : ∃ j k, ∀ c : Qb p, y' j / y' k ≠ algebraMap (Qb p) (Φ.C 0) c := by
    by_contra hn
    push Not at hn
    obtain ⟨k0, hk0⟩ := Function.ne_iff.1 h0
    choose c hc using fun j => hn j k0
    have hc' : ∀ j, y' j = (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] (c j)) * y' k0 := fun j => by
      have := hc j
      rwa [div_eq_iff hk0] at this
    have hsum : ∑ j, (Φ.z 0).G.θ j * (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] (c (Φ.ι0 l j))) = 0 := by
      have : (∑ j, (Φ.z 0).G.θ j * (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] (c (Φ.ι0 l j)))) * y' k0 = 0 := by
        rw [← hθ, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [hc' (Φ.ι0 l j)]; ring
      exact (mul_eq_zero.1 this).resolve_right hk0
    have hz := tw_th _ _ hsum
    set cc : Φ.J l → ℂ_[p] := fun j => algebraMap (Qb p) ℂ_[p] (c j) with hcc
    let ioA : ℂ_[p] →ₐ[Qb p] Φ.C 0 := { (Φ.z 0).G.io with commutes' := fun r => rfl }
    have hy'e : y' = y' k0 • (ioA ∘ cc) := funext fun j => by
      rw [hc' j, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
    have hS : IsSpecializationOverAlgClosure p y cc := fun k g hg hy0 => by
      have h3 := h1 k g hg hy0
      rw [hy'e, tw_hom_smul hg] at h3
      have h5 : MvPolynomial.aeval (ioA ∘ cc) g = ioA (MvPolynomial.aeval cc g) :=
        (MvPolynomial.comp_aeval_apply cc ioA g).symm
      rw [h5] at h3
      have h4 := (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hk0)
      exact ((Φ.z 0).G.io.injective (h4.trans (map_zero _).symm))
    have hcc0 := hnb cc hS fun j => congrFun hz j
    refine h0 (funext fun j => ?_)
    rw [hy'e, hcc0]; simp
  have h2 : IsSpecializationOverAlgClosure p y' y := (hΩ (Φ.C 0) y').2 h1 hnc'
  refine ⟨h1, h2, fun hz => ?_⟩
  have := h2 1 (MvPolynomial.X (Φ.ι0 l a)) (isHomogeneous_X _ _) (by simp [hz])
  simp only [aeval_X] at this
  rw [hya] at this
  exact one_ne_zero this

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem tw_f0_atEveryPrime {Φ : FamAtEveryPrime A} {K : Type} {f : ∀ l, Φ.J l → K} (h : ∀ l j, f (l + 1) ((Φ.s l).ι j) = f l j) :
    ∀ l j, f l (Φ.ι0 l j) = f 0 j
  | 0, _ => rfl
  | l + 1, j => (h l _).trans (tw_f0_atEveryPrime h l j)

theorem tw_towerAlgebraic_atEveryPrime (hI : InAtEveryPrime p) (T : Pre0AtEveryPrime A) (z : T.KK) : IsAlgebraic (RatFunc (Qb p)) z := by
  obtain ⟨V, hV, hz⟩ := (hI.gal X A T ⊤ (by simp)).2.2.2.2.1 z
  have := (hI.gal X A T V hV).1
  exact (IntermediateField.isAlgebraic_iff (x := (⟨z, hz⟩ : T.M V))).1 (Algebra.IsAlgebraic.isAlgebraic _)

theorem isPoint_of_mem_hyperplane_atEveryPrime (hI : InAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hG : G0AtEveryPrime X) {Φ : FamAtEveryPrime A}
    {a : Φ.J 0} {T : Pre0AtEveryPrime A} {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.IsGeneratedByEquivariantFamily T f)
    (hP : Φ.CrossedMapsGeneratorsToChain a T f τ) (τ' : T.KK →+* Φ.C 0) (ho : Φ.IsEmbeddingOverAlgClosure τ')
    (hθ : ∑ j, (Φ.z 0).G.θ j * τ' (f 0 j) = 0) : Φ.CrossedMapsGeneratorsToChain a T f τ' := by
  have hch : Φ.Chain a fun l j => τ' (f l j) := fun m => by
    refine ⟨?_, fun j => by simp only [hT.2.2.1 m j]⟩
    have h := ((hYY X A hG Φ a m).2 _ (hP.2.2 m).1).1 1 Φ.E0.one_mem T.KK (f m) τ τ' hP.1 (fun j => rfl)
      (fun s => by rw [ho s]; simp [glAtEveryPrime]) (by simpa only [tw_f0_atEveryPrime hT.2.2.1] using hθ)
    rwa [levelAction_one₃_atEveryPrime hNL] at h
  refine ⟨ho, fun hx => ?_, hch⟩
  obtain ⟨c, hc⟩ := ((Φ.z 0).G.memIffMemRangeEmbedding _).1 hx
  obtain ⟨j, hj⟩ := ((hYY X A hG Φ a 0).2 _ (hch 0).1).2.2.2.1
  exact hj (((Φ.z 0).G.memIffMemRangeEmbedding _).2 (tw_const _ τ' ho c hc _ (tw_towerAlgebraic_atEveryPrime hI T _)))

theorem exists_towerPoint_of_curvePoint_atEveryPrime (hI : InAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hG : G0AtEveryPrime X) {Φ : FamAtEveryPrime A}
    {a : Φ.J 0} {T : Pre0AtEveryPrime A} {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.IsGeneratedByEquivariantFamily T f)
    (hP : Φ.CrossedMapsGeneratorsToChain a T f τ) (l : ℕ) (y' : Φ.J l → Φ.C 0) (hs : Spec p (fun j => τ (f l j)) y') (h0 : y' ≠ 0)
    (hθ : ∑ j, (Φ.z 0).G.θ j * y' (Φ.ι0 l j) = 0) :
    ∃ (τ' : T.KK →+* Φ.C 0) (la : Φ.C 0), Φ.CrossedMapsGeneratorsToChain a T f τ' ∧ ∀ j, y' j = la * τ' (f l j) := by
  obtain ⟨h1, h2, hla⟩ := tw_specs_atEveryPrime hI hYY hG hP l y' hs h0 hθ
  have hya : τ (f l (Φ.ι0 l a)) = 1 := (hP.2.2 l).1.1
  let τA : T.KK →ₐ[Qb p] Φ.C 0 := { τ with commutes' := hP.1 }
  let w : Φ.J l → Φ.C 0 := (y' (Φ.ι0 l a))⁻¹ • y'
  have hw : w (Φ.ι0 l a) = 1 := inv_mul_cancel₀ hla
  have hker : ∀ g : MvPolynomial (Φ.J l) (Qb p), (MvPolynomial.aeval (f l)).toRingHom g = 0 ↔
      (MvPolynomial.aeval w).toRingHom g = 0 := fun g => by
    change MvPolynomial.aeval (f l) g = 0 ↔ MvPolynomial.aeval w g = 0
    have e1 : τ (MvPolynomial.aeval (f l) g) = MvPolynomial.aeval (fun j => τ (f l j)) g :=
      MvPolynomial.comp_aeval_apply (f l) τA g
    have hh := tw_hom_isHom (Φ.ι0 l a) g
    rw [← map_eq_zero_iff τ τ.injective, e1, ← tw_hom_eval (Φ.ι0 l a) g _ hya, ← tw_hom_eval _ g w hw,
      tw_hom_smul hh, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hla))]
    exact ⟨h1 _ _ hh, h2 _ _ hh⟩
  obtain ⟨j0, hj0⟩ := hT.2.2.2.1
  obtain ⟨τ', hτ'⟩ := tw_lift _ _ hker fun z => by
    obtain ⟨Q, hQ, h⟩ := tw_poly z (tw_towerAlgebraic_atEveryPrime hI T z)
    let ρ : Polynomial (Qb p) →+* MvPolynomial (Φ.J l) (Qb p) :=
      (Polynomial.aeval (MvPolynomial.X (Φ.ι0 l j0))).toRingHom
    have he : (MvPolynomial.aeval (f l)).toRingHom.comp ρ = (Polynomial.aeval (R := Qb p) T.x).toRingHom :=
      Polynomial.ringHom_ext (fun s => by simp [ρ]) (by simp [ρ, tw_f0_atEveryPrime hT.2.2.1, hj0])
    exact ⟨Q.map ρ, by rw [Polynomial.map_map, he]; exact hQ, by rw [Polynomial.eval₂_map, he]; exact h⟩
  have hf : ∀ j, τ' (f l j) = w j := fun j => by simpa using hτ' (MvPolynomial.X j)
  have hy : ∀ j, y' j = y' (Φ.ι0 l a) * τ' (f l j) := fun j => by
    rw [hf]; exact (mul_inv_cancel_left₀ hla _).symm
  refine ⟨τ', _, isPoint_of_mem_hyperplane_atEveryPrime hI hYY hNL hG hT hP τ' (fun s => ?_) ?_, hy⟩
  · have := hτ' (MvPolynomial.C s)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C] at this
    exact this
  · refine (mul_eq_zero.1 ?_).resolve_left hla
    rw [← hθ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hy (Φ.ι0 l j), tw_f0_atEveryPrime hT.2.2.1]; ring

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem towerStabiliserGroup_of_limitPoints_atEveryPrime (hI : InAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hCnt : OrbitCountBoundAtEveryPrime p) : TowerStabiliserGroupAtEveryPrime p := by
  intro X A hG Φ a T f τ hT hP
  exact ⟨tw_free_atEveryPrime Φ a T f τ hT hP, exists_isQ₃_atEveryPrime Φ T τ, fun q hq l => section_mul_and_gaussHom_comp_atEveryPrime hI hYY hNL hCnt hG hT hP q hq l,
    fun l y' hs h0 hθ => exists_towerPoint_of_curvePoint_atEveryPrime hI hYY hNL hG hT hP l y' hs h0 hθ⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tw

end
