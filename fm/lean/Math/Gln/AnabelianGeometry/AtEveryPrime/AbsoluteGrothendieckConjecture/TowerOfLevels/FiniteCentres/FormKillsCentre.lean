import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.FormKillsCentre
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.DivisibilitySubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.FormsDetectLattice
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.FamilyExistence.Existence


namespace AbsoluteGrothendieck.W77.FiniteCentres
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.W77.PeriodEquivariance AbsoluteGrothendieck.W77.FormDecomposition AbsoluteGrothendieck.W77.NormBoundLevels AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction AbsoluteGrothendieck.W77.DiagonalCoordinateBound₂
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem form_kills_centre_key_atEveryPrime (hI : InAtEveryPrime p) (Φ : FamAtEveryPrime A) {G : ℤ_[p] → X.F} (hG : isOneParameterSubgroupAtEveryPrime G) {a : ℤ_[p]} (ha : G a ∈ Φ.V 0)
    (h0 : (Φ.M 0).ab (G a) ≠ 0) (δ c : ℕ → ℝ) (hδ : ∀ l, 0 < δ l)
    (hδ' : ∀ l, (∃ b, G b ∈ Φ.V l ∧ (Φ.M l).ab (G b) ≠ 0) → ∃ b i, G b ∈ Φ.V l ∧ δ l ≤ ‖(Φ.M l).ab (G b) i‖)
    (hk : ∀ l, ‖(p : ℤ_[p]) ^ Φ.k l‖ * (‖(p : ℤ_[p]) ^ Φ.k l‖ / δ l * (p : ℝ) ^ ((Φ.k l : ℝ) + c l)) ≤
      ((p : ℝ)⁻¹) ^ l) (y : Φ.J 0 → ℂ_[p])
    (hy : ∀ l, ∃ y' : Φ.J (l + 1) → ℂ_[p], (∀ j, y' (Φ.ι0 (l + 1) j) = y j) ∧
      (∀ i, ∑ j, Φ.N (l + 1) (SemidirectProduct.inl (G a)) i j * y' j = y' i) ∧
      ∀ (lam : X.F → ℤ_[p]) (la : Φ.J (l + 1) → ℂ_[p]), IsHom p (Φ.V (l + 1)) lam →
        (fun v : Φ.V (l + 1) => GaussFieldAbelConverse.zc p (lam v) - ∑ j, la j * form ((Φ.z (l + 1)).c j) ((Φ.M (l + 1)).ab v)) ∈
          Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ (Φ.V (l + 1)) 0) →
        ‖ap p la y'‖ ≤ (p : ℝ) ^ ((Φ.k l : ℝ) + c l) * ‖y‖)
    (u : Φ.J 0 → ℂ_[p]) (hu : ∑ j, u j * form ((Φ.z 0).c j) ((Φ.M 0).ab (G a)) = 0) : ∑ j, u j * y j = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have hi : (Φ.M 0).ab (G a) i ≠ 0 := hi
  have ho : ∀ l, IsOpen (Φ.V l : Set X.F) := fun l => (Φ.M l).ex.1
  obtain ⟨W, hW, hWd⟩ := exists_open_subgroup_dvd_ab_atEveryPrime (Φ.M 0) i hi
  obtain ⟨l0, hl0⟩ := (FamilyExistence₅.approximantFamilyExists_of_in₂_atEveryPrime hI X A).2 Φ W hW
  have han : Antitone Φ.V := antitone_nat_of_succ_le (stepChain_subgroup_succ_le_atEveryPrime Φ.toScAtEveryPrime)
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let c0 := ∑ j, u j • (Φ.z 0).c j
  have main : ∀ l, l0 ≤ l → ‖∑ j, u j * y j‖ ≤ ‖c0‖ * ‖y‖ * ((p : ℝ)⁻¹) ^ l := by
    intro l hl
    have : Finite (X.F ⧸ Φ.V l) := (Φ.V l).quotient_finite_of_isOpen (ho l)
    obtain ⟨m, hm0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := Φ.V l)
      Subgroup.index_ne_zero_of_finite (G a)
    obtain ⟨b, i0, hb, hb'⟩ := hδ' l ⟨m * a, by rwa [finiteCentre_nat_atEveryPrime hG], fun h => by
      have := congrFun (ab_zero_eq_zero_of_ab_eq_zero_atEveryPrime Φ.toScAtEveryPrime l (by rwa [finiteCentre_nat_atEveryPrime hG]) h) i
      rw [show (Φ.M 0).ab (G (m * a)) i = _ from finiteCentre_pow_hom_atEveryPrime hG (ho 0) ha (isHom_ab_coord₉_atEveryPrime _ i) m] at this
      exact mul_ne_zero (Nat.cast_ne_zero.2 hm0.ne') hi this⟩
    have hb0 : G b ∈ Φ.V 0 := stepChain_subgroup_le_zero_atEveryPrime Φ.toScAtEveryPrime l hb
    obtain ⟨γ, hγ⟩ := hWd _ (hl0 (han hl hb))
    have hbγ : b = γ * a := mul_right_cancel₀ hi (by rw [finiteCentre_cross_atEveryPrime hG (Φ.M 0) ha hb0 i, hγ]; ring)
    obtain ⟨y', e1, e2, e3⟩ := hy l
    obtain ⟨𝒴, h𝒴, -⟩ := ((weightZeroOneDecomposition_of_in₂_atEveryPrime hI).1 X _ (Φ.z (l + 1)) (Φ.full _)).2.1 ℂ_[p] y'
    have hle := finiteCentre_le_St_atEveryPrime (conj_mem_levelSubgroup₂_atEveryPrime Φ.toScAtEveryPrime (l + 1)) 𝒴 (stepChain_subgroup_le_zero_atEveryPrime Φ.toScAtEveryPrime (l + 1))
    have hst : G b ∈ conjInvariantSubgroupAtEveryPrime _ _ (conj_mem_levelSubgroup₂_atEveryPrime Φ.toScAtEveryPrime (l + 1)) 𝒴 :=
      hbγ ▸ finiteCentre_pow_atEveryPrime hG (Subgroup.isOpen_mono hle (ho _)) ⟨ha, isConjInvariant_of_matrix_fixes_atEveryPrime hI Φ.toScAtEveryPrime _ ha e2 h𝒴⟩ γ
    have hC : 0 ≤ (p : ℝ) ^ ((Φ.k l : ℝ) + c l) * ‖y‖ := by positivity
    have hint := norm_le_of_integral_homs_atEveryPrime (ho (l + 1)) 𝒴 hC fun lam φ hlam hφ => by
      obtain ⟨la, hla⟩ := ((weightZeroOneDecomposition_of_in₂_atEveryPrime hI).1 X _ (Φ.z (l + 1)) (Φ.full _)).1 φ φ.2
      rw [eval_eq_of_sub_mem_span_weight_zero_atEveryPrime h𝒴 φ la hla]
      exact e3 lam la hlam (by simpa only [hφ] using hla)
    have hcl : ∀ l, ∀ v ∈ Φ.V l, form (∑ j, u j • (Φ.z l).c (Φ.ι0 l j)) ((Φ.M l).ab v) =
        form c0 ((Φ.M 0).ab v) := fun l v hv => by
      simp only [c0, form_sum_smul₄, form_iota0_ab_atEveryPrime Φ.toScAtEveryPrime l _ hv]
    have hH : ∀ j, (fun v : Φ.V (l + 1) => form ((Φ.z (l + 1)).c j) ((Φ.M (l + 1)).ab v)) ∈ ContinuousPadicComplexHoms p (Φ.V (l + 1)) :=
      fun j => by
        obtain ⟨_, _, _, h⟩ := (Φ.z (l + 1)).c_wt j
        exact h.1
    have := finiteCentre_lev_atEveryPrime (Φ.M l) (Φ.s l).hV (ho _) hle 𝒴 (fun g hg => hg.2) hC hint hb hst (hδ l) hb'
      (c := ∑ j, u j • (Φ.z l).c (Φ.ι0 l j)) (norm_nonneg c0) (fun r => by
        obtain ⟨v, hv, e⟩ := ab_surjOn₂_atEveryPrime (Φ.M l) (Pi.single r 1)
        rw [← form_single_one₆ (∑ j, u j • (Φ.z l).c (Φ.ι0 l j)) r, ← e, hcl l v hv]
        exact finiteCentre_form_le _ _) (by
        have ha0 : GaussFieldAbelConverse.zc p a ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_zc₂, norm_ne_zero_iff]
          rintro rfl
          have := finiteCentre_pow_hom_atEveryPrime hG (ho 0) ha (isHom_ab_coord₉_atEveryPrime _ i) 0
          rw [zero_mul, zero_mul] at this
          exact hi this
        refine (mul_eq_zero.1 ?_).resolve_left ha0
        rw [hcl l _ hb, ← cross_form_atEveryPrime hG (Φ.M 0) ha hb0, form_sum_smul₄, hu, mul_zero])
      (∑ j, u j • ⟨_, hH (Φ.ι0 (l + 1) j)⟩) fun v => by
        rw [hcl l v (stepChain_subgroup_succ_le_atEveryPrime Φ.toScAtEveryPrime l v.2), ← hcl (l + 1) v v.2, form_sum_smul₄, Submodule.coe_sum, Finset.sum_apply]
        rfl
    rw [map_sum] at this
    simp only [map_smul, smul_eq_mul, h𝒴.2 _ ⟨_, hH _⟩ fun _ => rfl, e1] at this
    refine this.trans ?_
    rw [mul_assoc ‖c0‖, ← mul_assoc (_ / _), ← mul_assoc ‖(p : ℤ_[p]) ^ _‖, mul_comm ‖y‖]
    gcongr
    exact hk l
  have ht : Tendsto (fun l : ℕ => ‖c0‖ * ‖y‖ * ((p : ℝ)⁻¹) ^ l) atTop (𝓝 (‖c0‖ * ‖y‖ * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h1)).const_mul _
  rw [mul_zero] at ht
  exact norm_le_zero_iff.1 (ge_of_tendsto ht (eventually_atTop.2 ⟨l0, main⟩))

end

end AbsoluteGrothendieck.W77.FiniteCentres
