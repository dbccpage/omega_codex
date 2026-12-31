import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.CurvePoints02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.ConjugateChain02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Specialisations


namespace AbsoluteGrothendieck.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem tw_f0_atEveryPrime {Φ : FamAtEveryPrime A} {K : Type} {f : ∀ l, Φ.J l → K} (h : ∀ l j, f (l + 1) ((Φ.s l).ι j) = f l j) :
    ∀ l j, f l (Φ.ι0 l j) = f 0 j
  | 0, _ => rfl
  | l + 1, j => (h l _).trans (tw_f0_atEveryPrime h l j)

theorem tw_towerAlgebraic_atEveryPrime (hI : InAtEveryPrime p) (T : Pre0AtEveryPrime A) (z : T.KK) : IsAlgebraic (RatFunc (Qb p)) z := by
  obtain ⟨V, hV, hz⟩ := (hI.gal X A T ⊤ (by simp)).2.2.2.2.1 z
  have := (hI.gal X A T V hV).1
  exact (IntermediateField.isAlgebraic_iff (x := (⟨z, hz⟩ : T.M V))).1 (Algebra.IsAlgebraic.isAlgebraic _)

theorem pnt_of_overQ_of_hyperplane_atEveryPrime (hI : InAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hG : G0AtEveryPrime X) {Φ : FamAtEveryPrime A}
    {a : Φ.J 0} {T : Pre0AtEveryPrime A} {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.GeneratedWithMatrixAction T f)
    (hP : Φ.SendsGeneratorsToChain a T f τ) (τ' : T.KK →+* Φ.C 0) (ho : Φ.IsOverPadicAlgClosure τ')
    (hθ : ∑ j, (Φ.z 0).G.θ j * τ' (f 0 j) = 0) : Φ.SendsGeneratorsToChain a T f τ' := by
  have hch : Φ.Chain a fun l j => τ' (f l j) := fun m => by
    refine ⟨?_, fun j => by simp only [hT.2.2.1 m j]⟩
    have h := ((hYY X A hG Φ a m).2 _ (hP.2.2 m).1).1 1 Φ.E0.one_mem T.KK (f m) τ τ' hP.1 (fun j => rfl)
      (fun s => by rw [ho s]; simp [glAtEveryPrime]) (by simpa only [tw_f0_atEveryPrime hT.2.2.1] using hθ)
    rwa [nv_one_apply₃_atEveryPrime hNL] at h
  refine ⟨ho, fun hx => ?_, hch⟩
  obtain ⟨c, hc⟩ := ((Φ.z 0).G.memIffMemRangeEmbedding _).1 hx
  obtain ⟨j, hj⟩ := ((hYY X A hG Φ a 0).2 _ (hch 0).1).2.2.2.1
  exact hj (((Φ.z 0).G.memIffMemRangeEmbedding _).2 (tw_const _ τ' ho c hc _ (tw_towerAlgebraic_atEveryPrime hI T _)))

theorem exists_pnt_proportional_to_curvePoint_atEveryPrime (hI : InAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hG : G0AtEveryPrime X) {Φ : FamAtEveryPrime A}
    {a : Φ.J 0} {T : Pre0AtEveryPrime A} {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.GeneratedWithMatrixAction T f)
    (hP : Φ.SendsGeneratorsToChain a T f τ) (l : ℕ) (y' : Φ.J l → Φ.C 0) (hs : Spec p (fun j => τ (f l j)) y') (h0 : y' ≠ 0)
    (hθ : ∑ j, (Φ.z 0).G.θ j * y' (Φ.ι0 l j) = 0) :
    ∃ (τ' : T.KK →+* Φ.C 0) (la : Φ.C 0), Φ.SendsGeneratorsToChain a T f τ' ∧ ∀ j, y' j = la * τ' (f l j) := by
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
  refine ⟨τ', _, pnt_of_overQ_of_hyperplane_atEveryPrime hI hYY hNL hG hT hP τ' (fun s => ?_) ?_, hy⟩
  · have := hτ' (MvPolynomial.C s)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C] at this
    exact this
  · refine (mul_eq_zero.1 ?_).resolve_left hla
    rw [← hθ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hy (Φ.ι0 l j), tw_f0_atEveryPrime hT.2.2.1]; ring

end

end AbsoluteGrothendieck.LevelTower.Tw
