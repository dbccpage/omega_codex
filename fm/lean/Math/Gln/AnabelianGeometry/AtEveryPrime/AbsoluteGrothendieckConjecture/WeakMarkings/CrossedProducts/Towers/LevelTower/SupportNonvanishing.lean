import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.SupportNonvanishing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.LevelZeroClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.FormDetection


section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Vt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Dc AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Nl
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : ApAtEveryPrime A)

theorem levelMatrix_preserves_exponent_blocks₅_atEveryPrime (t : ℕ) {e : CrossedProductGroupAtEveryPrime A} (he : e ∈ Φ.E0) : ∀ (l : ℕ) (i j : Φ.J l), Φ.N l e i j ≠ 0 → Φ.e t l i = Φ.e t l j
  | 0, i, j, _ => (Φ.e0 t i).trans (Φ.e0 t j).symm
  | l + 1, i, j, h => by
    by_cases hi : i ∈ Set.range (Φ.s l).ι <;> by_cases hj : j ∈ Set.range (Φ.s l).ι
    · obtain ⟨i, rfl⟩ := hi
      obtain ⟨j, rfl⟩ := hj
      rw [levelMatrix_succ_restrict₂_atEveryPrime _ l he] at h
      rw [Φ.eι, Φ.eι, levelMatrix_preserves_exponent_blocks₅_atEveryPrime t he l i j h]
    · exact absurd (Φ.N_blk l e he i j (iff_of_true hi hj)) h
    · exact absurd (Φ.N_blk l e he i j (iff_of_false hi (not_not.2 hj))) h
    · exact Φ.same t l i j hi hj

theorem sym_lat_levelMatrix_atEveryPrime (t l : ℕ) {e : CrossedProductGroupAtEveryPrime A} (he : e ∈ Φ.E0) (y : SymAtEveryPrime (Φ.M l) (Φ.M l)) (h1 : y.σ = glAtEveryPrime e)
    (h2 : ∀ v ∈ Φ.V l, y.φ v = cjAtEveryPrime e v) : y.Lat (Φ.zt t l) (Φ.zt t l) (Φ.N l e) := by
  have hi : Φ.N l e * (Φ.N l e⁻¹).map (glAtEveryPrime e • ·) = 1 := by
    rw [← levelMatrix_mul₄_atEveryPrime _ l he (inv_mem he), mul_inv_cancel]
    exact levelMatrix_inl_atEveryPrime _ l (one_mem _)
  refine ⟨Φ.N_int l e he, ⟨_, fun j i => (norm_padicAbsGalois_smul _ _).trans_le (Φ.N_int l _ (inv_mem he) j i), hi,
    mul_eq_one_comm.1 hi⟩, fun i a => ?_⟩
  obtain ⟨v, hv, rfl⟩ := genusZero_exists_mem_ab_eq_atEveryPrime (Φ.M l) a
  rw [← y.hq v hv, h2 v hv, h1]
  change form (_ • _) _ = _ * ∑ j, _ * _ • form (_ • _) _
  simp only [form_smul, (Φ.N_eq l e he v hv).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : glAtEveryPrime e • (p : ℂ_[p]) ^ Φ.e t l j = (p : ℂ_[p]) ^ Φ.e t l j := by
    rw [← Nat.cast_pow, padicAbsGalois_smul_natCast]
  by_cases h : Φ.N l e i j = 0
  · simp [h]
  · rw [padicAbsGalois_smul_mul₂, hp, levelMatrix_preserves_exponent_blocks₅_atEveryPrime Φ t he l i j h]
    ring

theorem exists_transport_with_automorphism₅_atEveryPrime (hI : InAtEveryPrime p) (t l : ℕ) {e : CrossedProductGroupAtEveryPrime A} (he : e ∈ Φ.E0) (γ : Φ.C l ≃+* Φ.C l) (h1 : ∀ a, ‖γ a‖ = ‖a‖)
    (h2 : ∀ a, γ ((Φ.z l).G.io a) = (Φ.z l).G.io (glAtEveryPrime e • a))
    (h3 : ∀ j, γ ((Φ.z l).G.θ j) = ∑ i, (Φ.z l).G.θ i * (Φ.z l).G.io (Φ.N l e i j)) :
    ∃ T : TrAtEveryPrime (Φ.zt t l) (Φ.zt t l), T.N = Φ.N l e ∧ T.y.σ = glAtEveryPrime e ∧ T.γ = γ := by
  obtain ⟨y, a1, a2⟩ := (hI.pair.2 X (Φ.M l)).2.1 A e.left e.right (Φ.full l) fun w =>
    ⟨fun hw => (Φ.N_eq l e he w hw).1, fun hw => by
      have := (Φ.N_eq l _ (inv_mem he) _ hw).1
      change cjAtEveryPrime e⁻¹ (cjAtEveryPrime e w) ∈ _ at this
      rw [← conjAction_mul_atEveryPrime, inv_mul_cancel] at this
      simpa [cjAtEveryPrime] using this⟩
  obtain ⟨T, b1, b2⟩ := hI.pair.1 X X _ _ _ _ y _ (sym_lat_levelMatrix_atEveryPrime Φ t l he y a1 a2)
  exact ⟨{ T with γ := γ, γ_norm := h1, mapEmbeddingEqSmul := by rw [b1, a1]; exact h2, γ_θ := by rw [b2]; exact h3 }, b2,
    (congrArg SymAtEveryPrime.σ b1).trans a1, rfl⟩

theorem vis_levelMatrix_mulVec_atEveryPrime (hI : InAtEveryPrime p) (t l : ℕ) {e : CrossedProductGroupAtEveryPrime A} (he : e ∈ Φ.E0) (γ : Φ.C l ≃+* Φ.C l) (h1 : ∀ a, ‖γ a‖ = ‖a‖)
    (h2 : ∀ a, γ ((Φ.z l).G.io a) = (Φ.z l).G.io (glAtEveryPrime e • a))
    (h3 : ∀ j, γ ((Φ.z l).G.θ j) = ∑ i, (Φ.z l).G.θ i * (Φ.z l).G.io (Φ.N l e i j))
    {y : Φ.J l → Φ.C l} (hy : (Φ.zt t l).IsVisible₂ y) :
    (Φ.zt t l).IsVisible₂ ((Φ.N l e).map (Φ.z l).G.io *ᵥ fun j => γ (y j)) := by
  obtain ⟨T, b1, -, b3⟩ := exists_transport_with_automorphism₅_atEveryPrime Φ hI t l he γ h1 h2 h3
  have := vis_transportFormMatrix_mulVec_atEveryPrime T hI.tr hy
  rwa [transportFormMatrix₃AtEveryPrime, b1, b3] at this

theorem exists_automorphism_extending_base_level_atEveryPrime (hI : InAtEveryPrime p) (l : ℕ) {e : CrossedProductGroupAtEveryPrime A} (he : e ∈ Φ.E0) (γ0 : Φ.C 0 →+* Φ.C 0) (g1 : ∀ a, ‖γ0 a‖ = ‖a‖)
    (g2 : ∀ a, γ0 ((Φ.z 0).G.io a) = (Φ.z 0).G.io (glAtEveryPrime e • a)) (g3 : ∀ j, γ0 ((Φ.z 0).G.θ j) = (Φ.z 0).G.θ j) :
    ∃ γ : Φ.C l ≃+* Φ.C l, (∀ a, ‖γ a‖ = ‖a‖) ∧ (∀ a, γ ((Φ.z l).G.io a) = (Φ.z l).G.io (glAtEveryPrime e • a)) ∧
      (∀ j, γ ((Φ.z l).G.θ j) = ∑ i, (Φ.z l).G.θ i * (Φ.z l).G.io (Φ.N l e i j)) ∧
      ∀ a, γ (Φ.φ0 l a) = Φ.φ0 l (γ0 a) := by
  classical
  have hi : Φ.N l e * (Φ.N l e⁻¹).map (glAtEveryPrime e • ·) = 1 := by
    rw [← levelMatrix_mul₄_atEveryPrime _ l he (inv_mem he), mul_inv_cancel]
    exact levelMatrix_inl_atEveryPrime _ l (one_mem _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, n1, n2, n3, n4⟩ := levelMatricesCocycle_of_inputs₃_atEveryPrime hI X A Φ.toScAtEveryPrime l
  have hcol : ∀ (m : ℕ) (i : Φ.J m) (j : Φ.J 0), Φ.N m e i (Φ.ι0 m j) = if i = Φ.ι0 m j then 1 else 0 := by
    intro m
    induction m with
    | zero => intro i j; rw [Φ.N_zero e he, Matrix.one_apply]
    | succ m ih =>
      intro i j
      change Φ.N (m + 1) e i ((Φ.s m).ι _) = if i = (Φ.s m).ι _ then 1 else 0
      by_cases h : i ∈ Set.range (Φ.s m).ι
      · obtain ⟨i, rfl⟩ := h
        rw [levelMatrix_succ_restrict₂_atEveryPrime _ m he, ih]
        simp
      · rw [Φ.N_blk m e he i _ (iff_of_false h (not_not.2 ⟨_, rfl⟩)), if_neg fun h' => h ⟨_, h'.symm⟩]
  obtain ⟨φ, a1, a2, a3, a4⟩ := (hI.emb _ _ (Φ.z l).G (Φ.z l).G (glAtEveryPrime e) (Φ.N l e) _ (Φ.N_int l e he)
    (fun j i => (norm_padicAbsGalois_smul _ _).trans_le (Φ.N_int l _ (inv_mem he) j i)) (mul_eq_one_comm.1 hi)).2 _ (Φ.z 0).G
    ⟨Φ.ι0 l, n1⟩ (Φ.φ0 l) ((Φ.φ0 l).comp γ0) n2 n3 n4 (fun a => (n2 _).trans (g1 a))
    (fun a => (congrArg _ (g2 a)).trans (n3 _)) fun j => by
      simp [hcol, apply_ite, g3, n4]
  exact ⟨RingEquiv.ofBijective φ ⟨φ.injective, a4 hi⟩, a1, fun a => by
    rw [← n3, ← n3, ← g2]; exact a2 _, a3, a2⟩

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Vt

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Vt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Dc AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Nl AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cl
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem zt_E_rep_eq_pow_mul_Y_atEveryPrime (l : ℕ) (x : Φ.I l) (t : ℕ) (j : Φ.J l) (b : Φ.J 0) :
    (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l b) = (p : Φ.C l) ^ Φ.e t l j * Φ.Y l x t j b := by
  simp only [GaussPoint₂AtEveryPrime.E, FamAtEveryPrime.Y, FamAtEveryPrime.et, GF.frm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Φ.z l).G.io ((p : ℂ_[p]) ^ _ * _) * _ = _
  rw [map_mul, map_pow, map_natCast]
  exact mul_assoc _ _ _

theorem sum_mul_levelMatrix_base_row_atEveryPrime (l : ℕ) {e : CrossedProductGroupAtEveryPrime A} (he : e ∈ Φ.E0) (b : Φ.J 0) (w : Φ.J l → Φ.C l) :
    ∑ k, w k * (Φ.z l).G.io (Φ.N l e (Φ.ι0 l b) k) = w (Φ.ι0 l b) := by
  classical
  have h : ∀ k, Φ.N l e (Φ.ι0 l b) k = if k = Φ.ι0 l b then 1 else 0 := fun k => by
    have := matrixAction_apply_baseIndex₂_atEveryPrime Φ.toScAtEveryPrime l he (Pi.single k 1) b
    apply (Φ.z 0).G.io.injective
    simpa [ScAtEveryPrime.nv, Pi.single_apply, eq_comm, apply_ite] using this
  simp [h, apply_ite]

theorem nv_mem_YY_atEveryPrime (hI : InAtEveryPrime p) (a : Φ.J 0) (l : ℕ) {e : CrossedProductGroupAtEveryPrime A} (he : e ∈ Φ.E0) (γ0 : Φ.C 0 →+* Φ.C 0)
    (g1 : ∀ a, ‖γ0 a‖ = ‖a‖) (g2 : ∀ a, γ0 ((Φ.z 0).G.io a) = (Φ.z 0).G.io (glAtEveryPrime e • a))
    (g3 : ∀ j, γ0 ((Φ.z 0).G.θ j) = (Φ.z 0).G.θ j) {y : Φ.J l → Φ.C 0} (hy : y ∈ Φ.VisiblePointLimits₂ a l) :
    Φ.nv l e (fun j => γ0 (y j)) ∈ Φ.VisiblePointLimits₂ a l := by
  classical
  obtain ⟨h1, x, hv, hat⟩ := hy
  obtain ⟨γ, c1, c2, c3, c4⟩ := exists_automorphism_extending_base_level_atEveryPrime Φ.toApAtEveryPrime hI l he γ0 g1 g2 g3
  choose T d1 d2 d3 using fun t => exists_transport_with_automorphism₅_atEveryPrime Φ.toApAtEveryPrime hI t l he γ c1 c2 c3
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
    refine Eq.trans ?_ (e2.trans (sum_mul_levelMatrix_base_row_atEveryPrime Φ l he b _))
    simp only [GaussPoint₂AtEveryPrime.E, Matrix.of_apply, e1]
  have hY : ∀ᶠ t in NonprincipalUltrafilter, ∀ j b, Φ.Y l x' t j b = ∑ i, (Φ.z l).G.io (Φ.N l e j i) * γ (Φ.Y l x t i b) := by
    filter_upwards [hE] with t a1 j b
    have hp : (p : Φ.C l) ^ Φ.e t l j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    apply mul_left_cancel₀ hp
    rw [← zt_E_rep_eq_pow_mul_Y_atEveryPrime, a1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : Φ.N l e j i = 0
    · simp [h]
    · rw [zt_E_rep_eq_pow_mul_Y_atEveryPrime, map_mul, map_pow, map_natCast, levelMatrix_preserves_exponent_blocks₅_atEveryPrime Φ.toApAtEveryPrime t he l j i h]
      ring
  refine ⟨(matrixAction_apply_baseIndex₂_atEveryPrime _ l he _ a).trans (by rw [h1, map_one]), x', ?_, fun b j j' => ?_⟩
  · filter_upwards [hE, hv] with t a1 a2
    have := vis_levelMatrix_mulVec_atEveryPrime Φ.toApAtEveryPrime hI t l he γ c1 c2 c3 a2
    exact (funext fun j => a1 j a : (fun j => (Φ.zt t l).E (Φ.rep l x' t) j (Φ.ι0 l a)) = _) ▸ this
  · have n3 := (levelMatricesCocycle_of_inputs₃_atEveryPrime hI X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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

theorem nv_conjugate_mem_YY₂_atEveryPrime (hI : InAtEveryPrime p) (a : Φ.J 0) (l δ : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (hF : SplitsOnHyperplanes p (Φ.C 0) δ Ch)
    (hK : HasAlgebraicCoefficients p Ch)
    (hD : ∀ y, y ∈ Φ.VisiblePointLimits₂ a l ↔ y (Φ.ι0 l a) = 1 ∧ Supp p Ch y ∧ ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0)
    {y : Φ.J l → Φ.C 0} (hy : y ∈ Φ.VisiblePointLimits₂ a l) {e : CrossedProductGroupAtEveryPrime A} (he : e ∈ Φ.E0) (K : Type) [Field K] [Algebra (Qb p) K]
    (f : Φ.J l → K) (τ τ' : K →+* Φ.C 0) (hτ : Φ.IsEmbeddingOverPadicClosure τ) (hf : ∀ j, τ (f j) = y j)
    (hτ' : ∀ s : Qb p, τ' (algebraMap (Qb p) K s) = (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] (glAtEveryPrime e s)))
    (hθ : ∑ j, (Φ.z 0).G.θ j * τ' (f (Φ.ι0 l j)) = 0) : Φ.nv l e (fun j => τ' (f j)) ∈ Φ.VisiblePointLimits₂ a l := by
  classical
  have hn : ∀ i j : Φ.J 0, ‖(1 : Matrix (Φ.J 0) (Φ.J 0) ℂ_[p]) i j‖ ≤ 1 := fun i j => by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  obtain ⟨γ0, g1, g2, g3, g4⟩ := (hI.emb _ _ (Φ.z 0).G (Φ.z 0).G (glAtEveryPrime e) 1 1 hn hn (mul_one _)).1
  have g3' : ∀ j, γ0 ((Φ.z 0).G.θ j) = (Φ.z 0).G.θ j := fun j => by simp [g3, Matrix.one_apply, apply_ite]
  let γ := RingEquiv.ofBijective γ0 ⟨γ0.injective, g4 (mul_one _)⟩
  let t : K →+* Φ.C 0 := γ.symm.toRingHom.comp τ'
  have ht : ∀ z, γ0 (t z) = τ' z := fun z => γ.apply_symm_apply _
  have htQ : Φ.IsEmbeddingOverPadicClosure t := fun s => γ0.injective (by
    rw [ht, hτ', g2]
    exact congrArg _ (padicAbsGalois_smul_coe _ _).symm)
  have hf1 : f (Φ.ι0 l a) = 1 := τ.injective (by rw [hf, hy.1, map_one])
  have h1 : t (f (Φ.ι0 l a)) = 1 := by rw [hf1, map_one]
  have hev : ∀ (s : K →+* Φ.C 0), Φ.IsEmbeddingOverPadicClosure s → ∀ P : MvPolynomial (Φ.J l) (PadicAlgCl p),
      MvPolynomial.aeval (fun j => s (f j)) P = s (MvPolynomial.aeval f P) := fun s hs P =>
    (MvPolynomial.comp_aeval_apply f (⟨s, hs⟩ : K →ₐ[Qb p] Φ.C 0) P).symm
  have hS : IsSpecializationOverAlgClosure p y fun j => t (f j) := fun k P _ h => by
    rw [← funext hf, hev τ hτ, map_eq_zero] at h
    rw [hev t htQ, h, map_zero]
  have hmem : (fun j => t (f j)) ∈ Φ.VisiblePointLimits₂ a l := (hD _).2 ⟨h1, ((hI.dim (Φ.C 0) _ δ Ch y hF ((hD y).1 hy).2.1).2.2
    (Φ.C 0) _ fun h => one_ne_zero (h1.symm.trans (congrFun h _))).2 hK hS, γ0.injective (by
      simp only [map_sum, map_mul, g3', ht, hθ, map_zero])⟩
  simpa only [ht] using nv_mem_YY_atEveryPrime Φ hI a l he γ0 g1 g2 g3' hmem

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Vt

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Vt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Dc AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Nl AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cl
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem vis_scaled_coord_norm_le_atEveryPrime (hI : InAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (l : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in NonprincipalUltrafilter, ∀ y : Φ.J l → Φ.C l,
    (Φ.zt t l).IsVisible₂ y → ∀ j, ‖((p : Φ.C l) ^ Φ.e t l j)⁻¹ * y j‖ ≤ C * ‖y‖ := by
  classical
  have n2 := (levelMatricesCocycle_of_inputs₃_atEveryPrime hI X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he0 : ∀ t (m : ℕ) b, Φ.e t m (Φ.ι0 m b) = 0 := fun t m b => by
    induction m with
    | zero => exact Φ.e0 t b
    | succ m ih => exact (Φ.eι t m _).trans ih
  have h1 : ∀ x : Φ.I l, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in NonprincipalUltrafilter, ∀ y : Φ.J l → Φ.C l, (Φ.zt t l).HasBlockPointAt (Φ.rep l x t) y →
      ∀ j, ‖((p : Φ.C l) ^ Φ.e t l j)⁻¹ * y j‖ ≤ C * ‖y‖ := fun x => by
    obtain ⟨a1, ⟨C, a2⟩, -⟩ := (hB0 X A Φ).1 l x
    obtain ⟨r, F, hr, hF, hE⟩ := cl_E_R1_atEveryPrime Φ hI (Φ.ancestorZero l x)
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hF
    have hne : Φ.EtaCoordinateLevelZero (Φ.ancestorZero l x) a a ≠ 0 := hE a a ▸ mul_ne_zero (mul_ne_zero hr ha) ha
    have hpos : 0 < ‖Φ.EtaCoordinateLevelZero (Φ.ancestorZero l x) a a‖ / 2 := half_pos (norm_pos_iff.2 hne)
    have a3 := (a1 a a).norm.eventually (lt_mem_nhds (show ‖Φ.EtaCoordinateLevelZero (Φ.ancestorZero l x) a a‖ / 2 < _ by
      rw [n2]; exact half_lt_self (norm_pos_iff.2 hne)))
    refine ⟨(|C| + 1) / (‖Φ.EtaCoordinateLevelZero (Φ.ancestorZero l x) a a‖ / 2), by positivity, ?_⟩
    filter_upwards [a2, a3] with t b2 b3 y hy j
    obtain ⟨la, hla⟩ : ∃ la : Φ.C l, ∀ j, (p : Φ.C l) ^ Φ.e t l j * Φ.Y l x t j a = la * y j :=
      let ⟨la, h⟩ := hy.2 (Φ.ι0 l a)
      ⟨la, fun j => (zt_E_rep_eq_pow_mul_Y_atEveryPrime Φ l x t j a).symm.trans (h j)⟩
    have hp : (p : Φ.C l) ^ Φ.e t l j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have e1 : Φ.Y l x t j a = la * (((p : Φ.C l) ^ Φ.e t l j)⁻¹ * y j) := by
      rw [mul_left_comm, ← hla, inv_mul_cancel_left₀ hp]
    have e2 : Φ.Y l x t (Φ.ι0 l a) a = la * y (Φ.ι0 l a) := by
      rw [← hla, he0, pow_zero, one_mul]
    have f1 := b2 j a
    rw [e1, norm_mul] at f1
    rw [e2, norm_mul] at b3
    have f2 := norm_le_pi_norm y (Φ.ι0 l a)
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    calc _ ≤ ‖((p : Φ.C l) ^ Φ.e t l j)⁻¹ * y j‖ * (‖la‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (b3.le.trans (by gcongr)) (norm_nonneg _)
      _ = ‖la‖ * ‖((p : Φ.C l) ^ Φ.e t l j)⁻¹ * y j‖ * ‖y‖ := by ring
      _ ≤ (|C| + 1) * ‖y‖ := by
          gcongr
          exact f1.trans ((le_abs_self C).trans (by linarith))
  choose C hC h2 using h1
  refine ⟨∑ x, C x + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun x _ => (hC x).le) one_pos, ?_⟩
  filter_upwards [Filter.eventually_all.2 h2, Φ.reps l] with t a1 a2 y ⟨_, XX, hX, hne⟩ j
  obtain ⟨x, hx, hxy⟩ : ∃ x ∈ XX, (Φ.zt t l).HasBlockPointAt x y := by
    by_contra hc
    push Not at hc
    apply hne
    funext i k
    simp only [GaussPoint₂AtEveryPrime.etaAt, Finset.filter_false_of_mem hc, Finset.sum_empty, Pi.zero_apply]
  obtain ⟨u, hu, e1⟩ := a2.2.2.2 x (hX.1 x hx)
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hu
  have e2 := (((hI.cl X _ (Φ.zt t l)).2.2.2.2.2.2.1 _).2.2.2.1 _ e1).2
  refine (a1 u y (by simpa only [GaussPoint₂AtEveryPrime.HasBlockPointAt, GaussPoint₂AtEveryPrime.E, e2] using hxy) j).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have := Finset.single_le_sum (fun x _ => (hC x).le) (Finset.mem_univ u)
  linarith

theorem exists_base_coord_ne_zero_of_supp_atEveryPrime (hI : InAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (l δ : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (Cht : ℕ → BigradedPolynomial p ((Φ.M l).d + 1))
    (hAB : ∀ t y, (Φ.zt t l).IsVisible₂ y → Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1 ∧ ∀ y' : Φ.J l → Φ.C l, y' ≠ 0 →
      Spec p y y' → ∑ j, (Φ.z l).G.θ j * y' j = 0 → (Φ.zt t l).IsVisible₂ y')
    (h0 : Ch ≠ 0) (hlim : ∀ m, Tendsto (fun t => (Cht t).coeff m) NonprincipalUltrafilter (𝓝 (Ch.coeff m)))
    (hev : ∀ᶠ t in NonprincipalUltrafilter, SplitsOnHyperplanes p ℂ_[p] δ (Cht t) ∧ ∀ y : Φ.J l → ℂ_[p], y ≠ 0 → Supp p (Cht t) y →
      ∃ y0, (Φ.zt t l).IsVisible₂ y0 ∧ Spec p y0 fun j => algebraMap ℂ_[p] ℂ_[p] ((p : ℂ_[p]) ^ Φ.e t l j) * y j)
    (y : Φ.J l → ℂ_[p]) (hy : y ≠ 0) (hS : Supp p Ch y) : ∃ j, y (Φ.ι0 l j) ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨C, hC, hb⟩ := vis_scaled_coord_norm_le_atEveryPrime Φ hI hB0 l
  have norms_le_uniformBound : ∀ t (m : ℕ) j, j ∉ Set.range (Φ.ι0 m) → t ≤ Φ.e t m j := fun t m => by
    induction m with
    | zero => exact fun j h => absurd ⟨j, rfl⟩ h
    | succ m ih =>
      intro j h
      by_cases hj : j ∈ Set.range (Φ.s m).ι
      · obtain ⟨j', rfl⟩ := hj
        rw [Φ.eι]
        exact ih j' fun ⟨b, hb⟩ => h ⟨b, congrArg (Φ.s m).ι hb⟩
      · exact Φ.big t m j hj
  obtain ⟨l1, -, l3⟩ := hI.lim (hyperfilter ℕ) ℂ_[p] _ δ Cht Ch (fun _ => rfl) (hev.mono fun _ h => h.1) h0 hlim
  obtain ⟨θ, t1, t2⟩ := (hI.pts ℂ_[p] _ δ Ch l1).1 y hy
  obtain ⟨yt, y1, y2⟩ := (l3 (fun _ => θ) θ tendsto_const_nhds t2).2.2 y hy t1 hS
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have key : ∀ᶠ t in NonprincipalUltrafilter, ‖yt t‖ ≤ C * (‖fun b => yt t (Φ.ι0 l b)‖ + (p : ℝ) ^ (-(t : ℝ)) * ‖yt t‖) := by
    filter_upwards [hb, hev, y2] with t a1 a2 a3
    obtain ⟨y0, b1, b2⟩ := a2.2 _ a3.1 a3.2.2
    have hp : ∀ j, (p : ℂ_[p]) ^ Φ.e t l j ≠ 0 := fun j =>
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have hap : ∀ {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] (c : ℂ_[p]) (j : Φ.J l) (w : Φ.J l → Ω),
        ap p (Pi.single j c) w = algebraMap ℂ_[p] Ω c * w j := fun c j w => by
      simp [ap, Pi.single_apply, apply_ite]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have := hI.pl (Φ.zt t l).G.CC _ _ y0 (Φ.z l).G (fun j => Pi.single j 1) (Pi.single j ((p : ℂ_[p]) ^ Φ.e t l j)⁻¹) C
      (hAB t y0 b1).1 (fun w _ h => funext fun i => by simpa [hap] using h i) (fun w h1 h2 => by
        simp only [hap, map_one, one_mul, map_inv₀, map_pow, map_natCast] at h2 ⊢
        by_cases hw : w = 0
        · simp [hw]
        · exact a1 w ((hAB t y0 b1).2 w hw h1 h2) j) _ b2
    simp only [hap, map_one, one_mul, Algebra.algebraMap_self, RingHom.id_apply, inv_mul_cancel_left₀ (hp j)] at this
    refine this.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) hC.le)
    rw [norm_mul, norm_pow, padicComplex_norm_prime₄]
    by_cases hi : i ∈ Set.range (Φ.ι0 l)
    · obtain ⟨b, rfl⟩ := hi
      exact le_add_of_le_of_nonneg ((mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp1.le))).trans
        (norm_le_pi_norm (fun b => yt t (Φ.ι0 l b)) b)) (by positivity)
    · refine le_add_of_nonneg_of_le (norm_nonneg _) (mul_le_mul ?_ (norm_le_pi_norm _ i) (norm_nonneg _) (by positivity))
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow]
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1.le) (norms_le_uniformBound t l i hi)
  have l4 : Tendsto (fun t => fun b => yt t (Φ.ι0 l b)) NonprincipalUltrafilter (𝓝 0) :=
    tendsto_pi_nhds.2 fun b => by simpa [hc b] using tendsto_pi_nhds.1 y1 (Φ.ι0 l b)
  have l5 := (l4.norm.add ((cl_pow_neg (p := p)).mul y1.norm)).const_mul C
  have := le_of_tendsto_of_tendsto y1.norm l5 key
  rw [norm_zero, zero_mul, add_zero, mul_zero] at this
  exact hy (norm_le_zero_iff.1 this)

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Vt

end
