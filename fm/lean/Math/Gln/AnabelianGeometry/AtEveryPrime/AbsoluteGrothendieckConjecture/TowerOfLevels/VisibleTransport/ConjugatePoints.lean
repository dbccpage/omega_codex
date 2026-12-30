import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.VisibleTransport.ConjugatePoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.LevelZero02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.VisibleTransport.AutomorphismExistence


namespace AbsoluteGrothendieck.LevelTower.Vt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Cl
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem approximant_E_eq_pow_mul_Y_atEveryPrime (l : ℕ) (x : Φ.I l) (t : ℕ) (j : Φ.J l) (b : Φ.J 0) :
    (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l b) = (p : Φ.C l) ^ Φ.e t l j * Φ.Y l x t j b := by
  simp only [PtAtEveryPrime.E, FamAtEveryPrime.Y, FamAtEveryPrime.et, GaussField₂.frm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Φ.z l).G.io ((p : ℂ_[p]) ^ _ * _) * _ = _
  rw [map_mul, map_pow, map_natCast]
  exact mul_assoc _ _ _

theorem sum_mul_levelMatrix_row_iota0₂_atEveryPrime (l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) (b : Φ.J 0) (w : Φ.J l → Φ.C l) :
    ∑ k, w k * (Φ.z l).G.io (Φ.N l e (Φ.ι0 l b) k) = w (Φ.ι0 l b) := by
  classical
  have h : ∀ k, Φ.N l e (Φ.ι0 l b) k = if k = Φ.ι0 l b then 1 else 0 := fun k => by
    have := nv_apply_iota0₂_atEveryPrime Φ.toScAtEveryPrime l he (Pi.single k 1) b
    apply (Φ.z 0).G.io.injective
    simpa [ScAtEveryPrime.nv, Pi.single_apply, eq_comm, apply_ite] using this
  simp [h, apply_ite]

theorem nv_automorphism_mem_limitPoints₂_atEveryPrime (hI : InAtEveryPrime p) (a : Φ.J 0) (l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) (γ0 : Φ.C 0 →+* Φ.C 0)
    (g1 : ∀ a, ‖γ0 a‖ = ‖a‖) (g2 : ∀ a, γ0 ((Φ.z 0).G.io a) = (Φ.z 0).G.io (glAtEveryPrime e • a))
    (g3 : ∀ j, γ0 ((Φ.z 0).G.θ j) = (Φ.z 0).G.θ j) {y : Φ.J l → Φ.C 0} (hy : y ∈ Φ.LimitsOfVisiblePoints a l) :
    Φ.nv l e (fun j => γ0 (y j)) ∈ Φ.LimitsOfVisiblePoints a l := by
  classical
  obtain ⟨h1, x, hv, hat⟩ := hy
  obtain ⟨γ, c1, c2, c3, c4⟩ := exists_automorphism_extending_baseLevel_atEveryPrime Φ.toApAtEveryPrime hI l he γ0 g1 g2 g3
  choose T d1 d2 d3 using fun t => exists_transport_levelMatrix_atEveryPrime Φ.toApAtEveryPrime hI t l he γ c1 c2 c3
  obtain ⟨x', hx'⟩ : ∃ x' : Φ.I l, ∀ᶠ t in NonprincipalUltrafilter, Eqv (Φ.zt t l).β (Φ.rep l x' t) ((T t).map (Φ.rep l x t)) := by
    refine Ultrafilter.eventually_exists_iff.1 ?_
    filter_upwards [Φ.reps l, cl_repCl_atEveryPrime Φ l] with t a1 a2
    obtain ⟨u, hu, e1⟩ := a1.2.2.2 _ ((levelClassesAtPoint_transport_map_iff_atEveryPrime (T t) hI.tr _).2 (a2 x))
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hu
    exact ⟨u, e1⟩
  have hE : ∀ᶠ t in NonprincipalUltrafilter, ∀ j b, (Φ.zt t l).E (Φ.rep l x' t) j (Φ.ι0 l b) =
      ∑ i, (Φ.z l).G.io (Φ.N l e j i) * γ ((Φ.zt t l).E (Φ.rep l x t) i (Φ.ι0 l b)) := by
    filter_upwards [hx', cl_repCl_atEveryPrime Φ l] with t a1 a2 j b
    have e1 := (((hI.cl X _ (Φ.zt t l)).2.2.2.2.2.2.1 _).2.2.2.1 _ a1).2
    have e2 := congrFun (congrFun (etaFormMatrix_transport_map_atEveryPrime (T t) hI.tr (a2 x)) j) (Φ.ι0 l b)
    rw [transportFormMatrix₃AtEveryPrime, d1, d3, Matrix.mul_apply] at e2
    refine Eq.trans ?_ (e2.trans (sum_mul_levelMatrix_row_iota0₂_atEveryPrime Φ l he b _))
    simp only [PtAtEveryPrime.E, Matrix.of_apply, e1]
  have hY : ∀ᶠ t in NonprincipalUltrafilter, ∀ j b, Φ.Y l x' t j b = ∑ i, (Φ.z l).G.io (Φ.N l e j i) * γ (Φ.Y l x t i b) := by
    filter_upwards [hE] with t a1 j b
    have hp : (p : Φ.C l) ^ Φ.e t l j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    apply mul_left_cancel₀ hp
    rw [← approximant_E_eq_pow_mul_Y_atEveryPrime, a1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : Φ.N l e j i = 0
    · simp [h]
    · rw [approximant_E_eq_pow_mul_Y_atEveryPrime, map_mul, map_pow, map_natCast, exponent_eq_of_levelMatrix_block₂_atEveryPrime Φ.toApAtEveryPrime t he l j i h]
      ring
  refine ⟨(nv_apply_iota0₂_atEveryPrime _ l he _ a).trans (by rw [h1, map_one]), x', ?_, fun b j j' => ?_⟩
  · filter_upwards [hE, hv] with t a1 a2
    have := vis_levelMatrix_mulVec₃_atEveryPrime Φ.toApAtEveryPrime hI t l he γ c1 c2 c3 a2
    exact (funext fun j => a1 j a : (fun j => (Φ.zt t l).E (Φ.rep l x' t) j (Φ.ι0 l a)) = _) ▸ this
  · have n3 := (levelMatricesCocycle_holds₉_atEveryPrime hI X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hn : ∀ j, Φ.φ0 l (Φ.nv l e (fun j => γ0 (y j)) j) = ∑ i, (Φ.z l).G.io (Φ.N l e j i) * γ (Φ.φ0 l (y i)) :=
      fun j => by simp only [ScAtEveryPrime.nv, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, n3, c4]
    have hc : Continuous γ := (AddMonoidHomClass.isometry_of_norm γ c1).continuous
    have lim : Tendsto (fun t => ∑ i, ∑ i', (Φ.z l).G.io (Φ.N l e j i) * (Φ.z l).G.io (Φ.N l e j' i') *
        γ (Φ.Y l x t i b * Φ.φ0 l (y i') - Φ.Y l x t i' b * Φ.φ0 l (y i))) NonprincipalUltrafilter (𝓝 (∑ i : Φ.J l, ∑ i' : Φ.J l, 0)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun i' _ => by
        have := ((hc.tendsto 0).comp (hat b i i')).const_mul
          ((Φ.z l).G.io (Φ.N l e j i) * (Φ.z l).G.io (Φ.N l e j' i'))
        rwa [map_zero, mul_zero] at this
    simp only [Finset.sum_const_zero] at lim
    refine lim.congr' (hY.mono fun t ht => ?_)
    simp only [ht, hn, map_sub, map_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem nv_conjugate_mem_limitPoints₂_atEveryPrime (hI : InAtEveryPrime p) (a : Φ.J 0) (l δ : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (hF : SplitsOnHyperplanes p (Φ.C 0) δ Ch)
    (hK : HasAlgebraicCoefficients p Ch)
    (hD : ∀ y, y ∈ Φ.LimitsOfVisiblePoints a l ↔ y (Φ.ι0 l a) = 1 ∧ Supp p Ch y ∧ ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0)
    {y : Φ.J l → Φ.C 0} (hy : y ∈ Φ.LimitsOfVisiblePoints a l) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) (K : Type) [Field K] [Algebra (Qb p) K]
    (f : Φ.J l → K) (τ τ' : K →+* Φ.C 0) (hτ : Φ.IsOverPadicAlgClosure τ) (hf : ∀ j, τ (f j) = y j)
    (hτ' : ∀ s : Qb p, τ' (algebraMap (Qb p) K s) = (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] (glAtEveryPrime e s)))
    (hθ : ∑ j, (Φ.z 0).G.θ j * τ' (f (Φ.ι0 l j)) = 0) : Φ.nv l e (fun j => τ' (f j)) ∈ Φ.LimitsOfVisiblePoints a l := by
  classical
  have hn : ∀ i j : Φ.J 0, ‖(1 : Matrix (Φ.J 0) (Φ.J 0) ℂ_[p]) i j‖ ≤ 1 := fun i j => by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  obtain ⟨γ0, g1, g2, g3, g4⟩ := (hI.emb _ _ (Φ.z 0).G (Φ.z 0).G (glAtEveryPrime e) 1 1 hn hn (mul_one _)).1
  have g3' : ∀ j, γ0 ((Φ.z 0).G.θ j) = (Φ.z 0).G.θ j := fun j => by simp [g3, Matrix.one_apply, apply_ite]
  let γ := RingEquiv.ofBijective γ0 ⟨γ0.injective, g4 (mul_one _)⟩
  let t : K →+* Φ.C 0 := γ.symm.toRingHom.comp τ'
  have ht : ∀ z, γ0 (t z) = τ' z := fun z => γ.apply_symm_apply _
  have htQ : Φ.IsOverPadicAlgClosure t := fun s => γ0.injective (by
    rw [ht, hτ', g2]
    exact congrArg _ (padicAbsGalois_smul_coe _ _).symm)
  have hf1 : f (Φ.ι0 l a) = 1 := τ.injective (by rw [hf, hy.1, map_one])
  have h1 : t (f (Φ.ι0 l a)) = 1 := by rw [hf1, map_one]
  have hev : ∀ (s : K →+* Φ.C 0), Φ.IsOverPadicAlgClosure s → ∀ P : MvPolynomial (Φ.J l) (PadicAlgCl p),
      MvPolynomial.aeval (fun j => s (f j)) P = s (MvPolynomial.aeval f P) := fun s hs P =>
    (MvPolynomial.comp_aeval_apply f (⟨s, hs⟩ : K →ₐ[Qb p] Φ.C 0) P).symm
  have hS : IsSpecializationOverAlgClosure p y fun j => t (f j) := fun k P _ h => by
    rw [← funext hf, hev τ hτ, map_eq_zero] at h
    rw [hev t htQ, h, map_zero]
  have hmem : (fun j => t (f j)) ∈ Φ.LimitsOfVisiblePoints a l := (hD _).2 ⟨h1, ((hI.dim (Φ.C 0) _ δ Ch y hF ((hD y).1 hy).2.1).2.2
    (Φ.C 0) _ fun h => one_ne_zero (h1.symm.trans (congrFun h _))).2 hK hS, γ0.injective (by
      simp only [map_sum, map_mul, g3', ht, hθ, map_zero])⟩
  simpa only [ht] using nv_automorphism_mem_limitPoints₂_atEveryPrime Φ hI a l he γ0 g1 g2 g3' hmem

end

end AbsoluteGrothendieck.LevelTower.Vt
