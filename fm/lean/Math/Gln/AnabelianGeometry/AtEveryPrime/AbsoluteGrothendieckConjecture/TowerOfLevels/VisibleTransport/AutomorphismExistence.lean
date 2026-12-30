import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.VisibleTransport.AutomorphismExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.LevelMatrices.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.VisibleTransport.TransportedVisibility


namespace AbsoluteGrothendieck.LevelTower.Vt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : ApAtEveryPrime A)

theorem exponent_eq_of_levelMatrix_block₂_atEveryPrime (t : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) : ∀ (l : ℕ) (i j : Φ.J l), Φ.N l e i j ≠ 0 → Φ.e t l i = Φ.e t l j
  | 0, i, j, _ => (Φ.e0 t i).trans (Φ.e0 t j).symm
  | l + 1, i, j, h => by
    by_cases hi : i ∈ Set.range (Φ.s l).ι <;> by_cases hj : j ∈ Set.range (Φ.s l).ι
    · obtain ⟨i, rfl⟩ := hi
      obtain ⟨j, rfl⟩ := hj
      rw [levelMatrix_succ_iota_iota₃_atEveryPrime _ l he] at h
      rw [Φ.eι, Φ.eι, exponent_eq_of_levelMatrix_block₂_atEveryPrime t he l i j h]
    · exact absurd (Φ.N_blk l e he i j (iff_of_true hi hj)) h
    · exact absurd (Φ.N_blk l e he i j (iff_of_false hi (not_not.2 hj))) h
    · exact Φ.same t l i j hi hj

theorem sym_lat_levelMatrix₂_atEveryPrime (t l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) (y : SymAtEveryPrime (Φ.M l) (Φ.M l)) (h1 : y.σ = glAtEveryPrime e)
    (h2 : ∀ v ∈ Φ.V l, y.φ v = cjAtEveryPrime e v) : y.Lat (Φ.zt t l) (Φ.zt t l) (Φ.N l e) := by
  have hi : Φ.N l e * (Φ.N l e⁻¹).map (glAtEveryPrime e • ·) = 1 := by
    rw [← levelMatrix_mul_cocycle₃_atEveryPrime _ l he (inv_mem he), mul_inv_cancel]
    exact levelMatrix_inl_eq_one₆_atEveryPrime _ l (one_mem _)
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
  · rw [padicAbsGalois_smul_mul₂, hp, exponent_eq_of_levelMatrix_block₂_atEveryPrime Φ t he l i j h]
    ring

theorem exists_transport_levelMatrix_atEveryPrime (hI : InAtEveryPrime p) (t l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) (γ : Φ.C l ≃+* Φ.C l) (h1 : ∀ a, ‖γ a‖ = ‖a‖)
    (h2 : ∀ a, γ ((Φ.z l).G.io a) = (Φ.z l).G.io (glAtEveryPrime e • a))
    (h3 : ∀ j, γ ((Φ.z l).G.θ j) = ∑ i, (Φ.z l).G.θ i * (Φ.z l).G.io (Φ.N l e i j)) :
    ∃ T : TrAtEveryPrime (Φ.zt t l) (Φ.zt t l), T.N = Φ.N l e ∧ T.y.σ = glAtEveryPrime e ∧ T.γ = γ := by
  obtain ⟨y, a1, a2⟩ := (hI.pair.2 X (Φ.M l)).2.1 A e.left e.right (Φ.full l) fun w =>
    ⟨fun hw => (Φ.N_eq l e he w hw).1, fun hw => by
      have := (Φ.N_eq l _ (inv_mem he) _ hw).1
      change cjAtEveryPrime e⁻¹ (cjAtEveryPrime e w) ∈ _ at this
      rw [← cj_mul_apply₃_atEveryPrime, inv_mul_cancel] at this
      simpa [cjAtEveryPrime] using this⟩
  obtain ⟨T, b1, b2⟩ := hI.pair.1 X X _ _ _ _ y _ (sym_lat_levelMatrix₂_atEveryPrime Φ t l he y a1 a2)
  exact ⟨{ T with γ := γ, γ_norm := h1, mapEmbeddingEqSmul := by rw [b1, a1]; exact h2, γ_θ := by rw [b2]; exact h3 }, b2,
    (congrArg SymAtEveryPrime.σ b1).trans a1, rfl⟩

theorem vis_levelMatrix_mulVec₃_atEveryPrime (hI : InAtEveryPrime p) (t l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) (γ : Φ.C l ≃+* Φ.C l) (h1 : ∀ a, ‖γ a‖ = ‖a‖)
    (h2 : ∀ a, γ ((Φ.z l).G.io a) = (Φ.z l).G.io (glAtEveryPrime e • a))
    (h3 : ∀ j, γ ((Φ.z l).G.θ j) = ∑ i, (Φ.z l).G.θ i * (Φ.z l).G.io (Φ.N l e i j))
    {y : Φ.J l → Φ.C l} (hy : (Φ.zt t l).IsVisible₂ y) :
    (Φ.zt t l).IsVisible₂ ((Φ.N l e).map (Φ.z l).G.io *ᵥ fun j => γ (y j)) := by
  obtain ⟨T, b1, -, b3⟩ := exists_transport_levelMatrix_atEveryPrime Φ hI t l he γ h1 h2 h3
  have := vis_transportFormMatrix_mulVec_atEveryPrime T hI.tr hy
  rwa [transportFormMatrix₃AtEveryPrime, b1, b3] at this

theorem exists_automorphism_extending_baseLevel_atEveryPrime (hI : InAtEveryPrime p) (l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) (γ0 : Φ.C 0 →+* Φ.C 0) (g1 : ∀ a, ‖γ0 a‖ = ‖a‖)
    (g2 : ∀ a, γ0 ((Φ.z 0).G.io a) = (Φ.z 0).G.io (glAtEveryPrime e • a)) (g3 : ∀ j, γ0 ((Φ.z 0).G.θ j) = (Φ.z 0).G.θ j) :
    ∃ γ : Φ.C l ≃+* Φ.C l, (∀ a, ‖γ a‖ = ‖a‖) ∧ (∀ a, γ ((Φ.z l).G.io a) = (Φ.z l).G.io (glAtEveryPrime e • a)) ∧
      (∀ j, γ ((Φ.z l).G.θ j) = ∑ i, (Φ.z l).G.θ i * (Φ.z l).G.io (Φ.N l e i j)) ∧
      ∀ a, γ (Φ.φ0 l a) = Φ.φ0 l (γ0 a) := by
  classical
  have hi : Φ.N l e * (Φ.N l e⁻¹).map (glAtEveryPrime e • ·) = 1 := by
    rw [← levelMatrix_mul_cocycle₃_atEveryPrime _ l he (inv_mem he), mul_inv_cancel]
    exact levelMatrix_inl_eq_one₆_atEveryPrime _ l (one_mem _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, n1, n2, n3, n4⟩ := levelMatricesCocycle_holds₉_atEveryPrime hI X A Φ.toScAtEveryPrime l
  have hcol : ∀ (m : ℕ) (i : Φ.J m) (j : Φ.J 0), Φ.N m e i (Φ.ι0 m j) = if i = Φ.ι0 m j then 1 else 0 := by
    intro m
    induction m with
    | zero => intro i j; rw [Φ.N_zero e he, Matrix.one_apply]
    | succ m ih =>
      intro i j
      change Φ.N (m + 1) e i ((Φ.s m).ι _) = if i = (Φ.s m).ι _ then 1 else 0
      by_cases h : i ∈ Set.range (Φ.s m).ι
      · obtain ⟨i, rfl⟩ := h
        rw [levelMatrix_succ_iota_iota₃_atEveryPrime _ m he, ih]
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

end AbsoluteGrothendieck.LevelTower.Vt
