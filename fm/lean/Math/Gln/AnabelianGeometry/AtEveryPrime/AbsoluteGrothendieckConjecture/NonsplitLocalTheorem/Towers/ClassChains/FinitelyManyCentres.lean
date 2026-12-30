import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.FinitelyManyCentres
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.Decomposition
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.FixedCentre
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.FamilyExistence


section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Fi
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Xx AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Dc AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Nl AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Bp
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem conj_mem_V_of_mem_V_zero_atEveryPrime (S : ScAtEveryPrime A) (l : ℕ) : ∀ g ∈ S.V 0, ∀ v ∈ S.V l, g * v * g⁻¹ ∈ S.V l := fun g hg v hv => by
  have := (S.N_eq l _ ((inl_mem_E0_iff₃_atEveryPrime S g).2 hg) v hv).1
  rwa [cj_inl₂_atEveryPrime] at this

theorem lift_invariant_of_matrix_fixed₂_atEveryPrime (hI : InAtEveryPrime p) (S : ScAtEveryPrime A) (l : ℕ) {d : X.F} (hd : d ∈ S.V 0) {y : S.J l → ℂ_[p]}
    (hy : ∀ i, ∑ j, S.N l (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d) i j * y j = y i) {𝒴 : ContinuousPadicComplexHoms p (S.V l) →ₗ[ℂ_[p]] ℂ_[p]}
    (h𝒴 : IsEvAtEveryPrime (S.z l) y 𝒴) : isConjInvariantFunctionalAtEveryPrime (S.V l) 𝒴 d := fun φ ψ h => by
  obtain ⟨la, hla⟩ := ((weightZeroOneDecomposition_of_In_atEveryPrime hI).1 X _ (S.z l) (S.full l)).1 φ φ.2
  have h1 := finiteCentre_span_cj_atEveryPrime (S.M l).ex.1 d (conj_mem_V_of_mem_V_zero_atEveryPrime S l d hd) hla
  rw [weight_one_lift_apply_eq_atEveryPrime h𝒴 φ la hla, weight_one_lift_apply_eq_atEveryPrime h𝒴 ψ (fun j => ∑ i, la i * S.N l (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d) i j) ?_]
  · simp only [ap, Algebra.algebraMap_self, RingHom.id_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hy]
  · convert h1 using 2 with v
    rw [h v ⟨_, conj_mem_V_of_mem_V_zero_atEveryPrime S l d hd v v.2⟩ rfl]
    have h2 := (S.N_eq l _ ((inl_mem_E0_iff₃_atEveryPrime S d).2 hd) v v.2).2
    simp only [cj_inl₂_atEveryPrime, gl_inl₃_atEveryPrime, chi_one_eq_one, padicAbsGalois_one_smul, one_mul] at h2
    simp only [h2, Finset.sum_mul, Finset.mul_sum, mul_assoc (la _)]
    rw [Finset.sum_comm]

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Fi

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Fi
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Xx AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Dc AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Nl AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem chain_form_iota0_atEveryPrime (S : ScAtEveryPrime A) (l : ℕ) (j : S.J 0) {v : X.F} (hv : v ∈ S.V l) :
    form ((S.z l).c (S.ι0 l j)) ((S.M l).ab v) = form ((S.z 0).c j) ((S.M 0).ab v) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [← ih (chain_V_succ_le₂_atEveryPrime S l hv), (S.s l).hπ v hv, ← (S.s l).hc]; rfl

theorem ab_zero_eq_zero_of_ab_eq_zero₂_atEveryPrime (S : ScAtEveryPrime A) (l : ℕ) {v : X.F} (hv : v ∈ S.V l) (h : (S.M l).ab v = 0) : (S.M 0).ab v = 0 := by
  induction l with
  | zero => exact h
  | succ l ih => exact ih (chain_V_succ_le₂_atEveryPrime S l hv) (by rw [(S.s l).hπ v hv, h, map_zero])

theorem exists_form_ne_zero_of_ab_ne_zero₂_atEveryPrime (hI : InAtEveryPrime p) {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) (hM : M.IsFull) {v : X.F} (hv : v ∈ M.V) (h : M.ab v ≠ 0) :
    ∃ j, form (z.c j) (M.ab v) ≠ 0 := by
  by_contra hn
  push Not at hn
  refine h ((hM ⟨v, hv⟩).2 fun φ hφ => ?_)
  obtain ⟨la, rfl⟩ := exists_eq_sum_form_of_mem_span_Hw_one_atEveryPrime hI X M z hM φ (Submodule.subset_span hφ)
  simp [hn]

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Fi

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Fi
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Xx AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Dc AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Nl AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Bp
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem form_kills_centre_chain_key_atEveryPrime (hI : InAtEveryPrime p) (Φ : FamAtEveryPrime A) {G : ℤ_[p] → X.F} (hG : isPadicOneParameterSubgroupAtEveryPrime G) {a : ℤ_[p]} (ha : G a ∈ Φ.V 0)
    (h0 : (Φ.M 0).ab (G a) ≠ 0) (δ c : ℕ → ℝ) (hδ : ∀ l, 0 < δ l)
    (hδ' : ∀ l, (∃ b, G b ∈ Φ.V l ∧ (Φ.M l).ab (G b) ≠ 0) → ∃ b i, G b ∈ Φ.V l ∧ δ l ≤ ‖(Φ.M l).ab (G b) i‖)
    (hk : ∀ l, ‖(p : ℤ_[p]) ^ Φ.k l‖ * (‖(p : ℤ_[p]) ^ Φ.k l‖ / δ l * (p : ℝ) ^ ((Φ.k l : ℝ) + c l)) ≤
      ((p : ℝ)⁻¹) ^ l) (y : Φ.J 0 → ℂ_[p])
    (hy : ∀ l, ∃ y' : Φ.J (l + 1) → ℂ_[p], (∀ j, y' (Φ.ι0 (l + 1) j) = y j) ∧
      (∀ i, ∑ j, Φ.N (l + 1) (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (G a)) i j * y' j = y' i) ∧
      ∀ (lam : X.F → ℤ_[p]) (la : Φ.J (l + 1) → ℂ_[p]), IsHom p (Φ.V (l + 1)) lam →
        (fun v : Φ.V (l + 1) => GaussFieldAbelConverse.zc p (lam v) - ∑ j, la j * form ((Φ.z (l + 1)).c j) ((Φ.M (l + 1)).ab v)) ∈
          Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ (Φ.V (l + 1)) 0) →
        ‖ap p la y'‖ ≤ (p : ℝ) ^ ((Φ.k l : ℝ) + c l) * ‖y‖)
    (u : Φ.J 0 → ℂ_[p]) (hu : ∑ j, u j * form ((Φ.z 0).c j) ((Φ.M 0).ab (G a)) = 0) : ∑ j, u j * y j = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have hi : (Φ.M 0).ab (G a) i ≠ 0 := hi
  have ho : ∀ l, IsOpen (Φ.V l : Set X.F) := fun l => (Φ.M l).ex.1
  obtain ⟨W, hW, hWd⟩ := exists_open_subgroup_dvd_ab_coord_atEveryPrime (Φ.M 0) i hi
  obtain ⟨l0, hl0⟩ := (Fm.approximantFamilyExists_of_In_atEveryPrime hI X A).2 Φ W hW
  have han : Antitone Φ.V := antitone_nat_of_succ_le (chain_V_succ_le₂_atEveryPrime Φ.toScAtEveryPrime)
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let c0 := ∑ j, u j • (Φ.z 0).c j
  have main : ∀ l, l0 ≤ l → ‖∑ j, u j * y j‖ ≤ ‖c0‖ * ‖y‖ * ((p : ℝ)⁻¹) ^ l := by
    intro l hl
    have : Finite (X.F ⧸ Φ.V l) := (Φ.V l).quotient_finite_of_isOpen (ho l)
    obtain ⟨m, hm0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := Φ.V l)
      Subgroup.index_ne_zero_of_finite (G a)
    obtain ⟨b, i0, hb, hb'⟩ := hδ' l ⟨m * a, by rwa [finiteCentre_nat_atEveryPrime hG], fun h => by
      have := congrFun (ab_zero_eq_zero_of_ab_eq_zero₂_atEveryPrime Φ.toScAtEveryPrime l (by rwa [finiteCentre_nat_atEveryPrime hG]) h) i
      rw [show (Φ.M 0).ab (G (m * a)) i = _ from finiteCentre_pow_hom_atEveryPrime hG (ho 0) ha (genusZero_isHom_ab_coord_atEveryPrime _ i) m] at this
      exact mul_ne_zero (Nat.cast_ne_zero.2 hm0.ne') hi this⟩
    have hb0 : G b ∈ Φ.V 0 := chain_V_le_V_zero₂_atEveryPrime Φ.toScAtEveryPrime l hb
    obtain ⟨γ, hγ⟩ := hWd _ (hl0 (han hl hb))
    have hbγ : b = γ * a := mul_right_cancel₀ hi (by rw [finiteCentre_cross_atEveryPrime hG (Φ.M 0) ha hb0 i, hγ]; ring)
    obtain ⟨y', e1, e2, e3⟩ := hy l
    obtain ⟨𝒴, h𝒴, -⟩ := ((weightZeroOneDecomposition_of_In_atEveryPrime hI).1 X _ (Φ.z (l + 1)) (Φ.full _)).2.1 ℂ_[p] y'
    have hle := finiteCentre_le_St_atEveryPrime (conj_mem_V_of_mem_V_zero_atEveryPrime Φ.toScAtEveryPrime (l + 1)) 𝒴 (chain_V_le_V_zero₂_atEveryPrime Φ.toScAtEveryPrime (l + 1))
    have hst : G b ∈ functionalStabiliserAtEveryPrime _ _ (conj_mem_V_of_mem_V_zero_atEveryPrime Φ.toScAtEveryPrime (l + 1)) 𝒴 :=
      hbγ ▸ finiteCentre_pow_atEveryPrime hG (Subgroup.isOpen_mono hle (ho _)) ⟨ha, lift_invariant_of_matrix_fixed₂_atEveryPrime hI Φ.toScAtEveryPrime _ ha e2 h𝒴⟩ γ
    have hC : 0 ≤ (p : ℝ) ^ ((Φ.k l : ℝ) + c l) * ‖y‖ := by positivity
    have hint := norm_le_of_integral_homs_second_atEveryPrime (ho (l + 1)) 𝒴 hC fun lam φ hlam hφ => by
      obtain ⟨la, hla⟩ := ((weightZeroOneDecomposition_of_In_atEveryPrime hI).1 X _ (Φ.z (l + 1)) (Φ.full _)).1 φ φ.2
      rw [weight_one_lift_apply_eq_atEveryPrime h𝒴 φ la hla]
      exact e3 lam la hlam (by simpa only [hφ] using hla)
    have hcl : ∀ l, ∀ v ∈ Φ.V l, form (∑ j, u j • (Φ.z l).c (Φ.ι0 l j)) ((Φ.M l).ab v) =
        form c0 ((Φ.M 0).ab v) := fun l v hv => by
      simp only [c0, form_sum_smul₅, chain_form_iota0_atEveryPrime Φ.toScAtEveryPrime l _ hv]
    have hH : ∀ j, (fun v : Φ.V (l + 1) => form ((Φ.z (l + 1)).c j) ((Φ.M (l + 1)).ab v)) ∈ ContinuousPadicComplexHoms p (Φ.V (l + 1)) :=
      fun j => by
        obtain ⟨_, _, _, h⟩ := (Φ.z (l + 1)).c_wt j
        exact h.1
    have := finiteCentre_lev_atEveryPrime (Φ.M l) (Φ.s l).hV (ho _) hle 𝒴 (fun g hg => hg.2) hC hint hb hst (hδ l) hb'
      (c := ∑ j, u j • (Φ.z l).c (Φ.ι0 l j)) (norm_nonneg c0) (fun r => by
        obtain ⟨v, hv, e⟩ := genusZero_exists_mem_ab_eq_atEveryPrime (Φ.M l) (Pi.single r 1)
        rw [← form_single_one₇ (∑ j, u j • (Φ.z l).c (Φ.ι0 l j)) r, ← e, hcl l v hv]
        exact finiteCentre_form_le _ _) (by
        have ha0 : GaussFieldAbelConverse.zc p a ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_zc₂, norm_ne_zero_iff]
          rintro rfl
          have := finiteCentre_pow_hom_atEveryPrime hG (ho 0) ha (genusZero_isHom_ab_coord_atEveryPrime _ i) 0
          rw [zero_mul, zero_mul] at this
          exact hi this
        refine (mul_eq_zero.1 ?_).resolve_left ha0
        rw [hcl l _ hb, ← cross_form_atEveryPrime hG (Φ.M 0) ha hb0, form_sum_smul₅, hu, mul_zero])
      (∑ j, u j • ⟨_, hH (Φ.ι0 (l + 1) j)⟩) fun v => by
        rw [hcl l v (chain_V_succ_le₂_atEveryPrime Φ.toScAtEveryPrime l v.2), ← hcl (l + 1) v v.2, form_sum_smul₅, Submodule.coe_sum, Finset.sum_apply]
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

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Fi

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Fi
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Dc AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Nl AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Rm
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem centre_candidates_finite_atEveryPrime (hI : InAtEveryPrime p) {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) (hM : M.IsFull) (t : X.F) (e : ℤ_[p] → X.F) :
    (cuspClassNormalisedPointsAtEveryPrime z t e).Finite := by
  rcases (cuspClassNormalisedPointsAtEveryPrime z t e).eq_empty_or_nonempty with h | ⟨y0, -, ⟨b, hb, h0⟩, -⟩
  · rw [h]
    exact Set.finite_empty
  obtain ⟨j1, hj1⟩ := exists_form_ne_zero_of_ab_ne_zero₂_atEveryPrime hI z hM hb h0
  refine (Set.finite_iUnion fun j0 => Set.Subsingleton.finite
    (s := {y ∈ cuspClassNormalisedPointsAtEveryPrime z t e | y j0 = 1}) fun y hy y' hy' => funext fun j => ?_).subset
    fun y hy => by
      obtain ⟨j0, h⟩ := hy.1
      exact Set.mem_iUnion.2 ⟨j0, hy, h⟩
  have h1 := fun j => hy.1.2.2 b hb j j0
  have h2 := hy'.1.2.2 b hb j j0
  rw [hy'.2, map_one, one_mul] at h2
  simp only [hy.2, map_one, one_mul] at h1
  refine (algebraMap (Qb p) ℂ_[p]).injective (mul_right_cancel₀ (fun h => hj1 ?_) ((h1 j).trans h2.symm))
  rw [← h1 j1, h, mul_zero]

theorem ramifiedCentresFinite_of_bound_atEveryPrime (hI : InAtEveryPrime p) (hyy : LimitPointPropertiesAtEveryPrime p) (hB : LevelCurveFormBound₂AtEveryPrime p) : RamifiedCentresFinite₂AtEveryPrime p := by
  classical
  intro X A hG
  obtain ⟨cB, hcB⟩ := hB X A hG
  obtain ⟨e, he, hcyc⟩ := finiteCentre_ex_atEveryPrime X
  choose δ hδ hδ' using finiteCentre_del_atEveryPrime e
  choose n hn using fun (M0 : L0.ModAtEveryPrime X) (z0 : PtAtEveryPrime M0) (M : L0.ModAtEveryPrime X) => finiteCentre_arith (p := p) (cB M0 z0 M) (hδ M)
  refine ⟨fun M0 z0 M => n M0 z0 M + M.V.relIndex M0.V, fun Φ hΦ a T f τ hT hτ hP hC => ?_⟩
  obtain ⟨S, hS, hs⟩ := finiteCentre_cos_atEveryPrime (Φ.M 0).ex.1
  refine ⟨⋃ c, ⋃ t ∈ S, cuspClassNormalisedPointsAtEveryPrime (Φ.z 0) t (e c),
    Set.finite_iUnion fun c => hS.biUnion fun t _ => centre_candidates_finite_atEveryPrime hI _ (Φ.full 0) t _, fun O g hg hne hO y hy => ?_⟩
  obtain ⟨j0, h1, hy⟩ := hy
  obtain ⟨c, t, hct⟩ := hC O
  have hd := hct g hg hO
  obtain ⟨b0, hb0⟩ := hcyc c t _ hd
  have hgi : (g : GroupCrossedProductAtEveryPrime A) = CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (t * e c b0 * t⁻¹) := by
    rw [← hb0]
    exact CrossedProductTowers.GroupCrossedProductAtEveryPrime.ext rfl hg
  have hV : t * e c b0 * t⁻¹ ∈ Φ.V 0 := (inl_mem_E0_iff₃_atEveryPrime Φ.toScAtEveryPrime _).1 (hgi ▸ hT.2.1 g.2)
  have h0 : (Φ.M 0).ab (t * e c b0 * t⁻¹) ≠ 0 := fun h => hne (Subtype.ext (by
    rw [hgi, hI.perf X A (Φ.M 0) (by have := hG.2.1; omega) (Φ.full 0) _ hV ⟨c, t, hb0 ▸ hd⟩ h, map_one]
    rfl))
  have key := form_kills_centre_chain_key_atEveryPrime hI Φ (he c t) hV h0 (fun l => δ (Φ.M l)) (fun l => cB (Φ.M 0) (Φ.z 0) (Φ.M l))
    (fun l => hδ _) (fun l => hδ' _ c t)
    (fun l => hn _ _ _ _ l ((Nat.add_le_add_left
      (levelMatricesCocycle_of_In_atEveryPrime hI X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _).trans (hΦ l)))
    (fun j => algebraMap (Qb p) ℂ_[p] (y j)) fun l => by
      obtain ⟨y', e1, e2, e3⟩ := exists_centre_at_level₃_atEveryPrime hI hyy hG hT hτ h1 hy (l + 1)
      refine ⟨fun j => algebraMap (Qb p) ℂ_[p] (y' j), fun j => congrArg _ (e2 j), fun i => ?_, fun lam la hl hla => ?_⟩
      · rw [← hgi]
        exact centre_fixed_by_matrix₃_atEveryPrime hI hT hτ.1 g hg hO _ j0 e1 i
      · simpa only [e2] using hcB Φ a T f τ hT hτ hP l lam la hl hla _ e3
  obtain ⟨t0, ht0, v, hv, rfl⟩ := hs t
  refine Set.mem_iUnion.2 ⟨c, Set.mem_iUnion₂.2 ⟨t0, ht0, Z_mv_atEveryPrime _ hv _ _
    ⟨⟨j0, h1⟩, ⟨b0, hV, h0⟩, fun b hb j j' => ?_⟩⟩⟩
  have hb00 : GaussFieldAbelConverse.zc p b0 ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_zc₂, norm_ne_zero_iff]
    rintro rfl
    refine h0 (funext fun i => ?_)
    have := finiteCentre_pow_hom_atEveryPrime (he c _) (Φ.M 0).ex.1 hV (genusZero_isHom_ab_coord_atEveryPrime _ i) 0
    rwa [zero_mul, zero_mul] at this
  have h2 := key (Pi.single j (form ((Φ.z 0).c j') ((Φ.M 0).ab (v * t0 * e c b0 * (v * t0)⁻¹))) -
    Pi.single j' (form ((Φ.z 0).c j) ((Φ.M 0).ab (v * t0 * e c b0 * (v * t0)⁻¹)))) (by
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring)
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  have h3 := fun j => cross_form_atEveryPrime (he c _) (Φ.M 0) hV hb ((Φ.z 0).c j)
  refine mul_left_cancel₀ hb00 ?_
  linear_combination GaussFieldAbelConverse.zc p b * h2 - algebraMap (Qb p) ℂ_[p] (y j) * h3 j' + algebraMap (Qb p) ℂ_[p] (y j') * h3 j

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Fi

end
