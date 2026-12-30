import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.EmbeddingParameters
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.PartialLFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.IsobaricTensorProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.PrincipalSeriesQuadraticStep
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CosetProjectors
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.RegularCharacters
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.HeckeCharacterAction
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.ConjugateSelfTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.EnlargingTypes
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.PrescribedComplexComponent
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.CharacterParameters
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField.SatakeParameterBounds
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction AdmissibleField.In
open CyclicBaseChange (Bd ExponentBoundAE)
section bd
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem ev_down (h : k ≤ k') {p : AutomorphicTensorProduct.Pl k' → Prop} (e : ∀ᶠ w in cofinite, p w) :
    ∀ᶠ v in cofinite, ∀ w, und h w = v → p w := by
  have fin : (und h '' {w | ¬ p w}).Finite := (Filter.eventually_cofinite.1 e).image _
  refine Filter.eventually_cofinite.2 (fin.subset fun v hv => ?_)
  simp only [Set.mem_ofPred_eq, not_forall] at hv
  obtain ⟨w, e', hw⟩ := hv
  exact ⟨w, hw, e'⟩
theorem satakeBound_baseChange (h : k ≤ k') {A : Isob k} {A' : Isob k'} {δ : ℝ} (W : WBC h A A') (b : ExponentBoundAE A δ) : ExponentBoundAE A' δ := by
  filter_upwards [W, BaseChangeAndInduction.eventually_placeUnder (h := h) b] with w a c α mα
  rw [a] at mα
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 mα
  have q0 : 0 ≤ SymplecticTransfer.qv (und h w : AutomorphicTensorProduct.Pl k) := (SymplecticTransfer.residueCard_pos₃ _).le
  rw [BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree h w, norm_pow, ← Real.rpow_natCast (SymplecticTransfer.qv (und h w : AutomorphicTensorProduct.Pl k)), ← Real.rpow_mul q0, mul_comm,
    Real.rpow_mul q0, Real.rpow_natCast]
  exact pow_le_pow_left₀ (norm_nonneg _) (c β hβ) _
theorem bd_mem {A : Isob k} {a : CF k} {δ : ℝ} (m : a ∈ A) (b : ExponentBoundAE A δ) : ExponentBoundAE {a} δ := by
  filter_upwards [b] with v c α mα
  exact c α (Multiset.mem_bind.2 ⟨a, m, by simpa [satI] using mα⟩)
theorem satakeBound_induction (h : k ≤ k') {A' : Isob k'} {A : Isob k} {δ : ℝ} (W : IsWeakAutomorphicInduction h A' A) (b : ExponentBoundAE A' δ) : ExponentBoundAE A δ := by
  filter_upwards [W, ev_down h b] with v e hv α mα
  by_cases a0 : α = 0
  · rw [a0, norm_zero]; exact Real.rpow_nonneg (SymplecticTransfer.residueCard_pos₃ v).le _
  have z : (eulerPolynomial₂ (satI A v)).eval α⁻¹ = 0 := by
    rw [eulerPolynomial₂, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
    refine Multiset.mem_map.2 ⟨_, Multiset.mem_map_of_mem _ mα, ?_⟩
    simp [a0]
  rw [e] at z
  change Polynomial.eval α⁻¹ (∏ᶠ w ∈ {w | und h w = v}, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (satI A' w))) = 0 at z
  rw [finprod_mem_eq_finite_toFinset_prod _ (AutomorphicTensorProduct.finite_places_above₂ h v), Polynomial.eval_prod, Finset.prod_eq_zero_iff] at z
  obtain ⟨w, mw, zw⟩ := z
  have ew : und h w = v := (Set.Finite.mem_toFinset (AutomorphicTensorProduct.finite_places_above₂ h v)).1 mw
  rw [Polynomial.expand_eval, eulerPolynomial₂, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at zw
  obtain ⟨_, m1, z1⟩ := Multiset.mem_map.1 zw
  obtain ⟨β, mβ, rfl⟩ := Multiset.mem_map.1 m1
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at z1
  have eβ : β = α ^ fd h w := by
    have : β * (α⁻¹) ^ fd h w = 1 := by linear_combination -z1
    rw [inv_pow] at this
    exact (mul_inv_eq_one₀ (pow_ne_zero _ a0)).1 this
  have bw := hv w ew β mβ
  rw [eβ, norm_pow, BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree h w, ew] at bw
  have q0 : 0 ≤ SymplecticTransfer.qv v := (SymplecticTransfer.residueCard_pos₃ _).le
  rw [← Real.rpow_natCast (SymplecticTransfer.qv v), ← Real.rpow_mul q0, mul_comm, Real.rpow_mul q0, Real.rpow_natCast] at bw
  exact le_of_pow_le_pow_left₀ (BaseChangeAndInduction.fd_pos h w).ne' (Real.rpow_nonneg q0 _) bw
theorem bd_tw (I : AutomorphicTensorProduct.In) (χ : Hecke k) (u : UH χ) {A : Isob k} {δ : ℝ} (b : ExponentBoundAE A δ) : ExponentBoundAE (twI χ A) δ := by
  filter_upwards [b, AutomorphicTensorProduct.Sl.isobaric_satake_twist_eventually_eq I χ A] with v c e α mα
  rw [e] at mα
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 mα
  have n1 : ‖((χ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)‖ = 1 := by rw [Hecke.loc_apply]; exact u _
  rw [norm_mul, n1, mul_one]
  exact c β hβ
end bd
end AdmissibleField.SatakeParameterBounds
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField.SatakeParameterBounds
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction AdmissibleField.In
open TotallyRealFunctoriality (coI)
open CyclicBaseChange (projectionDatum ExponentBoundAE)
open BaseChangeAndInduction.Ar (wOf negateWeights₃)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
theorem pairCount_bind_left {α : Type} (M : Multiset α) (f : α → Multiset (ℤ × ℂ)) (Y : Multiset (ℤ × ℂ)) (c : ℤ × ℂ) :
    projectionDatum (M.bind f) Y c = (M.map fun a => projectionDatum (f a) Y c).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [CyclicBaseChange.projectionDatum]
  | cons a M ih => rw [Multiset.cons_bind, CyclicBaseChange.ParameterPairCount.prs_add_left, ih, Multiset.map_cons, Multiset.sum_cons]
theorem pairCount_bind_right {α : Type} (X : Multiset (ℤ × ℂ)) (M : Multiset α) (f : α → Multiset (ℤ × ℂ)) (c : ℤ × ℂ) :
    projectionDatum X (M.bind f) c = (M.map fun a => projectionDatum X (f a) c).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [CyclicBaseChange.projectionDatum]
  | cons a M ih => rw [Multiset.cons_bind, CyclicBaseChange.ParameterPairCount.prs_add_right, ih, Multiset.map_cons, Multiset.sum_cons]
theorem pairCount_negFst_negFst (X Y : Multiset (ℤ × ℂ)) (c : ℤ × ℂ) : projectionDatum (negateWeights₃ X) (negateWeights₃ Y) c = projectionDatum X Y (neg1st c) := by
  have := pairCount_negFst_invariant X Y (neg1st c)
  rwa [show neg1st (neg1st c) = c from Prod.ext (by simp [neg1st]) rfl] at this
theorem count_ng1 (X : Multiset (ℤ × ℂ)) (c : ℤ × ℂ) : (negateWeights₃ X).count c = X.count (neg1st c) := by
  have := count_negFst X (neg1st c)
  rwa [show neg1st (neg1st c) = c from Prod.ext (by simp [neg1st]) rfl] at this
section base
variable {k : Fld} [NumberField k] [IsCMField k]
theorem dom_emb (DW : ArchimedeanDominanceWithoutBound) (bk : Base k) {a b : CF k} {Q : Isob k} (ua : a.f.Unitary) (ub : b.f.Unitary)
    (W : IsWeakTensorProduct₂ {a} {b} Q) (bd : ∀ w, (∀ x ∈ a.f.parC w, |x.2.re| ≤ 1 / 4) ∧ ∀ y ∈ b.f.parC w, |y.2.re| ≤ 1 / 4)
    (bQ : ∀ σ ∈ Q, |yy σ| ≤ 1 / 4) (φ : k →+* ℂ) (c : ℤ × ℂ) (hc : c.2.re = -1 / 2) :
    projectionDatum (a.f.parameterAtEmbedding φ) (b.f.parameterAtEmbedding φ) c ≤ (pE Q φ).count c := by
  have ea := embeddingParameter_eq_ite ({a} : Isob k) φ
  have eb := embeddingParameter_eq_ite ({b} : Isob k) φ
  have eQ := embeddingParameter_eq_ite Q φ
  simp only [embeddingParameter_singleton, coI, Multiset.singleton_bind] at ea eb
  rw [ea, eb, eQ]
  split_ifs
  · exact DW k bk a b Q (wOf φ) c ua ub W bd bQ hc
  · rw [pairCount_negFst_negFst, count_ng1]
    exact DW k bk a b Q (wOf φ) (neg1st c) ua ub W bd bQ hc
theorem dom_sum (H : Prerequisites₂) (DW : ArchimedeanDominanceWithoutBound) (TI : ComplexExponentBound) (TA : WeakTensorProductsExist) (bk : Base k) (ak : SolubleTowers.Adm k) {A A' : Isob k}
    (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (bA : ExponentBoundAE A (1 / 4)) (bA' : ExponentBoundAE A' (1 / 4)) :
    ∃ C : Isob k, IsWeakTensorProduct₂ A A' C ∧ ∀ (φ : k →+* ℂ) (c : ℤ × ℂ), c.2.re = -1 / 2 → projectionDatum (pE A φ) (pE A' φ) c ≤ (pE C φ).count c := by
  have ex : ∀ a b : CF k, ∃ Q : Isob k, a.f.Unitary → b.f.Unitary → IsWeakTensorProduct₂ {a} {b} Q := fun a b => by
    by_cases ua : a.f.Unitary
    · by_cases ub : b.f.Unitary
      · obtain ⟨Q, -, hQ⟩ := TA k ak {a} {b} (AutomorphicTensorProduct.unit_one.2 ua) (AutomorphicTensorProduct.unit_one.2 ub)
        exact ⟨Q, fun _ _ => hQ⟩
      · exact ⟨0, fun _ x => (ub x).elim⟩
    · exact ⟨0, fun x => (ua x).elim⟩
  choose Q hQ using ex
  refine ⟨A.bind fun a => A'.bind (Q a), ?_, fun φ c hc => ?_⟩
  · have Hf : ∀ a ∈ A.toFinset, ∀ᶠ v in cofinite, ∀ b ∈ A'.toFinset, satI (Q a b) v = tens (satI {a} v) (satI {b} v) :=
      fun a ma => (Filter.eventually_all_finset _).2 fun b mb =>
        hQ a b (uA a (Multiset.mem_toFinset.1 ma)) (uA' b (Multiset.mem_toFinset.1 mb))
    filter_upwards [(Filter.eventually_all_finset _).2 Hf] with v e1
    have s1 : ∀ a : CF k, satI {a} v = sat (a.f.loc v) := fun a => by simp [satI]
    rw [show tens (satI A v) (satI A' v) = _ from CMBaseChange.tens_bind A A' _ _]
    simp only [isobaricSatake_bind]
    refine Multiset.bind_congr fun a ma => Multiset.bind_congr fun b mb => ?_
    rw [e1 a (Multiset.mem_toFinset.2 ma) b (Multiset.mem_toFinset.2 mb), s1, s1]
  · have l : projectionDatum (pE A φ) (pE A' φ) c = (A.map fun a => (A'.map fun b => projectionDatum (a.f.parameterAtEmbedding φ) (b.f.parameterAtEmbedding φ) c).sum).sum := by
      unfold pE
      rw [pairCount_bind_left]
      exact congrArg _ (Multiset.map_congr rfl fun a _ => pairCount_bind_right _ _ _ _)
    have r : (pE (A.bind fun a => A'.bind (Q a)) φ).count c =
        (A.map fun a => (A'.map fun b => (pE (Q a b) φ).count c).sum).sum := by
      rw [embeddingParameter_bind, Multiset.count_bind]
      exact congrArg _ (Multiset.map_congr rfl fun a _ => by rw [embeddingParameter_bind, Multiset.count_bind])
    rw [l, r]
    refine Multiset.sum_map_le_sum_map _ _ fun a ma => Multiset.sum_map_le_sum_map _ _ fun b mb => ?_
    have ua := uA a ma
    have ub := uA' b mb
    have W := hQ a b ua ub
    have ba := bd_mem ma bA
    have bb := bd_mem mb bA'
    exact dom_emb DW bk ua ub W (fun w => ⟨TI k ak a (1 / 4) ua ba w, TI k ak b (1 / 4) ub bb w⟩)
      (fun σ mσ => H.sh k {a} {b} (Q a b) (1 / 4) (AutomorphicTensorProduct.unit_one.2 ua) (AutomorphicTensorProduct.unit_one.2 ub) W (by norm_num) ba σ mσ) φ c hc
end base
end AdmissibleField.SatakeParameterBounds
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField.SatakeParameterBounds
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction AdmissibleField.In
open BaseChangeAndInduction.Ar (wOf negateWeights₃)
section twc
variable {L : Fld} [NumberField L]
theorem conjIsobaric_twist (σ : L ≃+* L) (χ : Hecke L) (A : Isob L) : BaseChangeAndInduction.cjI σ (twI χ A) = twI (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj χ σ) (BaseChangeAndInduction.cjI σ A) := by
  simp only [BaseChangeAndInduction.cjI, twI, Multiset.map_map, Function.comp_def]
  exact Multiset.map_congr rfl fun π _ => by rw [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.cusp_conj_twist]
theorem tens_map (S T : Multiset ℂ) (a b : ℂ) :
    tens (S.map (· * a)) (T.map (· * b)) = (tens S T).map (· * (a * b)) := by
  simp only [tens, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  exact Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun y _ => by ring
theorem weakTensor_twist_twist (I : AutomorphicTensorProduct.In) (χ χ' : Hecke L) {P R B : Isob L} (W : IsWeakTensorProduct₂ P R B) :
    IsWeakTensorProduct₂ (twI χ P) (twI χ' R) (twI χ (twI χ' B)) := by
  filter_upwards [W, AutomorphicTensorProduct.Sl.isobaric_satake_twist_eventually_eq I χ P, AutomorphicTensorProduct.Sl.isobaric_satake_twist_eventually_eq I χ' R, AutomorphicTensorProduct.Sl.isobaric_satake_twist_eventually_eq I χ (twI χ' B), AutomorphicTensorProduct.Sl.isobaric_satake_twist_eventually_eq I χ' B]
    with v a b c d e
  rw [d, e, a, b, c, tens_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun y _ => by simp; ring
theorem tens_add_l (S S' T : Multiset ℂ) : tens (S + S') T = tens S T + tens S' T := by simp [tens]
theorem tens_add_r (S T T' : Multiset ℂ) : tens S (T + T') = tens S T + tens S T' := by
  simp [tens, Multiset.map_add, Multiset.bind_add]
theorem satakeIsobaric_sum {ι : Type} (s : Finset ι) (Y : ι → Isob L) (v : AutomorphicTensorProduct.Pl L) : satI (∑ i ∈ s, Y i) v = ∑ i ∈ s, satI (Y i) v := by
  induction s using Finset.induction_on with
  | empty => simp [satI]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; simp [satI]
theorem tens_sum_r {κ : Type} (S : Multiset ℂ) (t : Finset κ) (T : κ → Multiset ℂ) :
    tens S (∑ j ∈ t, T j) = ∑ j ∈ t, tens S (T j) := by
  induction t using Finset.induction_on with
  | empty => simp [tens]
  | insert j t hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, tens_add_r, ih]
theorem tens_sum {ι κ : Type} (s : Finset ι) (t : Finset κ) (S : ι → Multiset ℂ) (T : κ → Multiset ℂ) :
    tens (∑ i ∈ s, S i) (∑ j ∈ t, T j) = ∑ i ∈ s, ∑ j ∈ t, tens (S i) (T j) := by
  induction s using Finset.induction_on with
  | empty => simp [tens]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tens_add_l, ih, tens_sum_r]
end twc
section hc
variable {L : Fld} [NumberField L] [IsTotallyComplex L]
theorem conjIsobaric_conjIsobaric_symm (σ : L ≃+* L) (G : Isob L) : BaseChangeAndInduction.cjI σ (BaseChangeAndInduction.cjI σ.symm G) = G := by
  rw [AutomorphicTensorProduct.galoisConj_galoisConj₂, show σ.symm * σ = 1 from inv_mul_cancel σ, AutomorphicTensorProduct.galoisConj_one]
theorem comp_symm (σ : L ≃+* L) (τ : L →+* ℂ) : (τ.comp σ.symm.toRingHom).comp σ.toRingHom = τ := by
  ext a; simp
theorem embeddingParameter_twist_conj_character {ψ : Hecke L} {t : CP L → ℝ} (hψ : ∀ w (y : ℂˣ), (ψ.co w y : ℂ) = chC 0 (t w * Complex.I) y)
    (σ : L ≃+* L) (G : Isob L) (τ : L →+* ℂ) :
    pE (twI (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj ψ σ) G) τ = (pE G τ).map (shift2 (t (wOf (τ.comp σ.symm.toRingHom)) * Complex.I)) := by
  have e1 : pE G τ = pE (BaseChangeAndInduction.cjI σ.symm G) (τ.comp σ.symm.toRingHom) := by
    rw [← embeddingParameter_conj σ (BaseChangeAndInduction.cjI σ.symm G) (τ.comp σ.symm.toRingHom), comp_symm, conjIsobaric_conjIsobaric_symm]
  conv_lhs => rw [← conjIsobaric_conjIsobaric_symm σ G, ← conjIsobaric_twist, ← comp_symm σ τ, embeddingParameter_conj]
  rw [embeddingParameter_twist ψ _ _ _ (hψ _), e1]
end hc
section free
variable {k L : Fld} [NumberField k] [NumberField L] [IsTotallyComplex k] [IsTotallyComplex L]
theorem wOf_ne (h : k ≤ L) (σ : L ≃+* L) (fix : ∀ a : L, (a : Qb) ∈ k → ((σ a : L) : Qb) = a) (ne : σ ≠ 1)
    (τ : L →+* ℂ) : wOf (τ.comp σ.symm.toRingHom) ≠ wOf τ := by
  intro e
  have e' : InfinitePlace.mk (τ.comp σ.symm.toRingHom) = InfinitePlace.mk τ := congrArg Subtype.val e
  have fs : ∀ a : k, σ.symm (incl h a) = incl h a := fun a => by
    have := fix (incl h a) a.2
    apply σ.injective
    rw [RingEquiv.apply_symm_apply]
    exact Subtype.ext this.symm
  rcases InfinitePlace.mk_eq_iff.1 e' with e1 | e1
  · apply ne
    refine RingEquiv.ext fun a => ?_
    have := RingHom.congr_fun e1 (σ a)
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply] at this
    exact (τ.injective this).symm
  · apply BaseChangeAndInduction.Ar.conj_ne (τ.comp (incl h))
    ext a
    have := RingHom.congr_fun e1 (incl h a)
    simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply] at this ⊢
    rwa [show σ.symm.toRingHom (incl h a) = incl h a from fs a] at this
end free
end AdmissibleField.SatakeParameterBounds
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField.SatakeParameterBounds
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction AdmissibleField.In
open BaseChangeAndInduction.Ar (wOf negateWeights₃)
section piece
variable {L : Fld} [NumberField L] [IsTotallyComplex L]
theorem comp_one (τ : L →+* ℂ) : τ.comp (1 : L ≃+* L).symm.toRingHom = τ := by ext a; rfl
theorem map_shift_zero_mul_I (X : Multiset (ℤ × ℂ)) : X.map (shift2 ((0 : ℝ) * Complex.I)) = X := by
  refine (Multiset.map_congr rfl fun a _ => ?_).trans (Multiset.map_id' X)
  simp [shift2]
theorem count_piece {ψ : Hecke L} {t : CP L → ℝ} (hψ : ∀ w (y : ℂˣ), (ψ.co w y : ℂ) = chC 0 (t w * Complex.I) y)
    {τ₀ : L →+* ℂ} (tx : t (wOf τ₀) = 0) {Fs : Finset ℝ} (F1 : ∀ w', w' ≠ wOf τ₀ → t w' ∉ Fs)
    (F2 : ∀ w' w'', w' ≠ wOf τ₀ → w'' ≠ wOf τ₀ → t w' + t w'' ∉ Fs) {σ₁ σ₂ : L ≃+* L} {G : Isob L} {c : ℤ × ℂ}
    (hF : ∀ b ∈ pE G τ₀, (c.2 - b.2).im ∈ Fs) (n1 : σ₁ = 1 ∨ wOf (τ₀.comp σ₁.symm.toRingHom) ≠ wOf τ₀)
    (n2 : σ₂ = 1 ∨ wOf (τ₀.comp σ₂.symm.toRingHom) ≠ wOf τ₀) (n12 : σ₁ ≠ 1 ∨ σ₂ ≠ 1) :
    (pE (twI (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj ψ σ₁) (twI (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj ψ σ₂) G)) τ₀).count c = 0 := by
  rw [embeddingParameter_twist_conj_character hψ, embeddingParameter_twist_conj_character hψ, Multiset.map_map, Multiset.count_eq_zero]
  intro m
  obtain ⟨b, mb, e⟩ := Multiset.mem_map.1 m
  have e2 := congrArg (fun z : ℤ × ℂ => z.2.im) e
  simp only [Function.comp_apply, shift2, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero] at e2
  have hb := hF b mb
  rw [Complex.sub_im, ← e2] at hb
  set y₁ := wOf (τ₀.comp σ₁.symm.toRingHom)
  set y₂ := wOf (τ₀.comp σ₂.symm.toRingHom)
  have r : b.2.im + t y₂ + t y₁ - b.2.im = t y₂ + t y₁ := by ring
  rw [r] at hb
  rcases n1 with e1 | n1
  · have : t y₁ = 0 := by simp only [y₁, e1, comp_one, tx]
    rw [this, add_zero] at hb
    rcases n2 with e2' | n2
    · exact (n12.elim (· e1) (· e2'))
    · exact F1 _ n2 hb
  · rcases n2 with e2' | n2
    · have : t y₂ = 0 := by simp only [y₂, e2', comp_one, tx]
      rw [this, zero_add] at hb
      exact F1 _ n1 hb
    · exact F2 _ _ n2 n1 hb
end piece
section dec
variable {k L : Fld} [NumberField k] [NumberField L]
theorem decomp (I : AutomorphicTensorProduct.In) (h : k ≤ L) {ι : Type} [Fintype ι] (σ : ι → L ≃+* L) (ψ : Hecke L) {X Z : Isob L}
    {A A' C : Isob k} {Â Â' D : Isob L} (B0 : ι → ι → Isob L) (WC : IsWeakTensorProduct₂ A A' C) (wA : WBC h A Â) (wA' : WBC h A' Â')
    (wD : WBC h C D) (eA : Â = ∑ i, BaseChangeAndInduction.cjI (σ i) (twI ψ X)) (eA' : Â' = ∑ i, BaseChangeAndInduction.cjI (σ i) (twI ψ Z))
    (hB0 : ∀ s t, IsWeakTensorProduct₂ (BaseChangeAndInduction.cjI (σ s) X) (BaseChangeAndInduction.cjI (σ t) Z) (B0 s t)) :
    D = ∑ s, ∑ t, twI (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj ψ (σ s)) (twI (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj ψ (σ t)) (B0 s t)) := by
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I L _ _ ?_
  have hw : ∀ᶠ v in cofinite, ∀ s t, satI (twI (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj ψ (σ s)) (twI (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj ψ (σ t)) (B0 s t))) v =
      tens (satI (BaseChangeAndInduction.cjI (σ s) (twI ψ X)) v) (satI (BaseChangeAndInduction.cjI (σ t) (twI ψ Z)) v) :=
    Filter.eventually_all.2 fun s => Filter.eventually_all.2 fun t => by
      rw [conjIsobaric_twist, conjIsobaric_twist]; exact weakTensor_twist_twist I _ _ (hB0 s t)
  filter_upwards [AutomorphicTensorProduct.wten_of_weak_base_change h WC wA wA' wD, hw] with v a b
  rw [a, eA, eA', satakeIsobaric_sum, satakeIsobaric_sum, tens_sum, satakeIsobaric_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [satakeIsobaric_sum]
  exact Finset.sum_congr rfl fun t _ => (b s t).symm
end dec
end AdmissibleField.SatakeParameterBounds
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.SatakeParameterBounds
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction AdmissibleField.In
open SolubleTowers.N (wS IndS CharacterSystemRestriction cS)
section mk
variable {k L : Fld} [NumberField k] [NumberField L] {P : Ideal Zb}
theorem isobaric_eq_of_wS_eq (H : Prerequisites₂) {A B : AutomorphicTensorProduct.Isob L} (e : ∀ P, P.IsMaximal → ∀ g ∈ WW L P, wS A P g = wS B P g) : A = B := by
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds H.I L A B ?_
  filter_upwards [sph_ev H.I A, sph_ev H.I B] with v a b
  obtain ⟨P, hP, rfl⟩ := SolubleTowers.S1.ex_pt v
  have s := ((H.ws L A B).2.2.2.2.2.1 P hP).1 (funext fun g => by
    by_cases hg : g ∈ WW L P
    · exact e P hP g hg
    · rw [SolubleTowers.DeepCharacterCliffordTheory.characterSystem_eq_zero_of_notMem (H.ws L A A).1 hP hg, SolubleTowers.DeepCharacterCliffordTheory.characterSystem_eq_zero_of_notMem (H.ws L B B).1 hP hg])
  rw [AutomorphicTensorProduct.TensorLocalData.isobaric_satake_eq_map_support H.I A _ a, AutomorphicTensorProduct.TensorLocalData.isobaric_satake_eq_map_support H.I B _ b, s]
theorem w_sum (H : Prerequisites₂) {ι : Type} (S : Finset ι) (Y : ι → AutomorphicTensorProduct.Isob L) (g) :
    wS (∑ i ∈ S, Y i) P g = ∑ i ∈ S, wS (Y i) P g := by
  induction S using Finset.induction_on with
  | empty =>
    have := (H.ws L (0 : AutomorphicTensorProduct.Isob L) 0).2.1
    rw [add_zero] at this
    rw [Finset.sum_empty, Finset.sum_empty, left_eq_add.1 this]; rfl
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, (H.ws L _ _).2.1, Pi.add_apply, Pi.add_apply, ih]
theorem res_mem {Θ : SolubleTowers.N.PrimeIndexedFunctionSystem} {g} (hg : g ∈ WW L P) : CharacterSystemRestriction L Θ P g = Θ P g := by
  rw [CharacterSystemRestriction, restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one]
theorem reps (H : Prerequisites₂) (gal : GalOver k L) : ∃ (ι : Type) (_ : Fintype ι) (o : ι) (σ : ι → L ≃+* L),
    (∀ i (a : L), (a : Qb) ∈ k → ((σ i a : L) : Qb) = a) ∧ σ o = 1 ∧ (∀ i, σ i = 1 → i = o) ∧
    ∀ X A : Isob L, wS A = CharacterSystemRestriction L (IndS k L (wS X)) → A = ∑ i, BaseChangeAndInduction.cjI (σ i) X := by
  let _ := SolubleTowers.DeepCharacterCliffordTheory.ft k L
  have ex : ∀ i : Gal k ⧸ (Gal L).subgroupOf (Gal k), ∃ σ : L ≃+* L, ∀ a, (σ a : Qb) = ((i.out : G)⁻¹ : G) a := fun i =>
    LocalLanglandsCorrespondence.fx.ex_sig (gal.2 _ (inv_mem i.out.2)) fun t ht => by simpa using gal.2 _ i.out.2 t ht
  choose σ hσ using ex
  let o : Gal k ⧸ (Gal L).subgroupOf (Gal k) := QuotientGroup.mk 1
  have ho : ∀ i : Gal k ⧸ (Gal L).subgroupOf (Gal k), i = o ↔ (i.out : G)⁻¹ ∈ Gal L := fun i => by
    conv_lhs => rw [← i.out_eq]
    refine QuotientGroup.eq.trans (Subgroup.mem_subgroupOf.trans ?_)
    simp
  refine ⟨_, inferInstance, o, σ, fun i a ha => ?_, ?_, fun i e => ?_, fun X A e => isobaric_eq_of_wS_eq H fun P hP g hg => ?_⟩
  · rw [hσ i]; exact mem_Gal.1 (inv_mem i.out.2) _ ha
  · refine RingEquiv.ext fun a => Subtype.ext ?_
    rw [hσ o]; exact mem_Gal.1 ((ho o).1 rfl) _ a.2
  · refine (ho i).2 (mem_Gal.2 fun a ha => ?_)
    have := hσ i ⟨a, ha⟩
    rw [e] at this
    exact this.symm
  · rw [e, res_mem hg, SolubleTowers.DeepCharacterCliffordTheory.ind_sum, w_sum H]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(H.ws L X X).2.2.2.2.2.2 _ _ (hσ i), inv_inv]
    rfl
end mk
end AdmissibleField.SatakeParameterBounds
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField.SatakeParameterBounds
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction AdmissibleField.In
open TotallyRealFunctoriality (coI)
open BaseChangeAndInduction.Ar (wOf negateWeights₃)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
section lift
variable {K L : Fld} [NumberField K] [NumberField L] [IsTotallyComplex K] [IsTotallyComplex L]
theorem absTwist_singleton (y : ℝ) (a : CF K) : twA y ({a} : Isob K) = {twF y a} := by simp [twA]
theorem lift_mem (I : AutomorphicTensorProduct.In) (LF : Lifts) (EX : Exact) (h : K ≤ L) (aK : SolubleTowers.Adm K) (aL : SolubleTowers.Adm L) (B : Isob K) :
    ∃ B' : Isob L, WBC h B B' ∧ ∀ τ : L →+* ℂ, pE B' τ = pE B (τ.comp (incl h)) := by
  have ex : ∀ σ : CF K, ∃ Y : Isob L, WBC h {U σ} Y ∧ ResInf h (isobaricFamily {U σ}) (isobaricFamily Y) := fun σ => by
    have u : AutomorphicTensorProduct.Unit ({U σ} : Isob K) := AutomorphicTensorProduct.unit_one.2 (unitaryNormalisation_unitary σ)
    obtain ⟨Y, w, -, uY, -⟩ := (LF K L h aK aL).1 {U σ}
    exact ⟨Y, w, ((EX.1 K L h aK aL {U σ} Y u (uY u)).2 w).2⟩
  choose Y wY rY using ex
  refine ⟨B.bind fun σ => twA (yy σ) (Y σ), ?_, fun τ => ?_⟩
  · have H : ∀ σ ∈ B.toFinset, ∀ᶠ v in cofinite, satI (twA (yy σ) (Y σ)) v = (satI {σ} (und h v)).map (· ^ fd h v) :=
      fun σ _ => by
        have := isobaricSatake_absTwist_of_isWeakBaseChange I h (U σ) (yy σ) (wY σ)
        rwa [absTwist_unitaryPart] at this
    filter_upwards [(Filter.eventually_all_finset _).2 H] with v hv
    rw [isobaricSatake_bind, satI, Multiset.map_bind]
    refine Multiset.bind_congr fun σ m => ?_
    have := hv σ (Multiset.mem_toFinset.2 m)
    simpa [satI] using this
  · rw [embeddingParameter_bind]
    have eB : B.bind (fun σ => ({σ} : Isob K)) = B := by rw [Multiset.bind_singleton, Multiset.map_id']
    conv_rhs => rw [← eB, embeddingParameter_bind]
    refine Multiset.bind_congr fun σ _ => ?_
    rw [embeddingParameter_twist_real, embeddingParameter_restrict h (rY σ) τ]
    conv_rhs => rw [show ({σ} : Isob K) = {twF (yy σ) (U σ)} by rw [absTwist_unitaryPart], ← absTwist_singleton, embeddingParameter_twist_real]
end lift
end AdmissibleField.SatakeParameterBounds
end
end
section
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField.SatakeParameterBounds
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl CyclicBaseChange.ExponentSumReal ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.TemperednessPoleOrders AdmissibleField.In
open BaseChangeAndInduction.Ar (wOf negateWeights₃)
theorem fields (H : Prerequisites₂) {K : Fld} [NumberField K] (aK : SolubleTowers.Adm K) : ∃ (k L : Fld) (_ : NumberField k) (_ : IsCMField k)
    (_ : NumberField L), Base k ∧ SolStep k L ∧ K ≤ L ∧ SolubleTowers.Adm L ∧ SolubleTowers.Adm k ∧ IsTotallyComplex L := by
  obtain ⟨F, L₀, nF, tF, hFK, hKL, sF⟩ := aK
  have : FiniteDimensional ℚ L₀ := sF.2.1
  have := CharactersWithLocalConditions.nf L₀
  obtain ⟨Q, -, -⟩ := TotallyRealFunctoriality.v4 F ∅ (.inl tF)
  obtain ⟨nL, -, -⟩ := H.twF.2.2.2.2.2.2 L₀ Q.k
  have st : SolStep Q.k (L₀ ⊔ Q.k) := (H.twF.2.2.2.1 F L₀ Q.k inferInstance Q.le sF).1
  obtain ⟨n, hn⟩ := H.twF.2.1 Q.k _ inferInstance st
  have aL : SolubleTowers.Adm (L₀ ⊔ Q.k) := (H.twF.1 n Q.k _ hn).2.2.2.2.2 inferInstance ((H.twF.2.2.2.2.2.1 Q.k).1 (.inr inferInstance))
  refine ⟨Q.k, L₀ ⊔ Q.k, inferInstance, inferInstance, nL, Q.base, st, hKL.trans le_sup_left, aL,
    (H.twF.2.2.2.2.2.1 Q.k).1 (.inr inferInstance), (H.twF.2.2.2.2.2.1 _).2.2 ⟨Q.k, inferInstance, n, inferInstance, hn⟩⟩
theorem ex_psi (hd : HeckeInfinityTypesDense) {L : Fld} [NumberField L] [IsTotallyComplex L] (x : CP L) (F : Finset ℝ) :
    ∃ (ψ : Hecke L) (t : CP L → ℝ), UH ψ ∧ t x = 0 ∧ (∀ w' (y : ℂˣ), (ψ.co w' y : ℂ) = chC 0 (t w' * Complex.I) y) ∧
      (∀ w', w' ≠ x → t w' ∉ F) ∧ ∀ w' w'', w' ≠ x → w'' ≠ x → t w' + t w'' ∉ F := by
  have := empty_case (k := L)
  let lf : CP L → ℤ := fun _ => 0
  let g : (RP L → ℝ) × (CP L → ℝ) → ℝ := fun t =>
    (∏ w' ∈ Finset.univ.erase x, ∏ a ∈ F, (t.2 w' - t.2 x - a)) *
      ∏ w' ∈ Finset.univ.erase x, ∏ w'' ∈ Finset.univ.erase x, ∏ a ∈ F, (t.2 w' + t.2 w'' - 2 * t.2 x - a)
  have gc : Continuous g := by
    refine Continuous.mul (continuous_finsetProd _ fun w' _ => continuous_finsetProd _ fun a _ => ?_)
      (continuous_finsetProd _ fun w' _ => continuous_finsetProd _ fun w'' _ => continuous_finsetProd _ fun a _ => ?_)
    · fun_prop
    · fun_prop
  have op : IsOpen {t | g t ≠ 0} := isOpen_ne_fun gc continuous_const
  obtain ⟨x₀, hx⟩ := Infinite.exists_notMem_finset (F ∪ F.image fun a => a / 2)
  have h1 : x₀ ∉ F := fun m => hx (Finset.mem_union_left _ m)
  have h2 : x₀ + x₀ ∉ F := fun m => hx (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, m, by ring⟩))
  have ne : {t | g t ≠ 0}.Nonempty := by
    refine ⟨(0, fun w' => if w' = x then 0 else x₀), mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w' m =>
      Finset.prod_ne_zero_iff.2 fun a ma => ?_) (Finset.prod_ne_zero_iff.2 fun w' m => Finset.prod_ne_zero_iff.2
      fun w'' m' => Finset.prod_ne_zero_iff.2 fun a ma => ?_)⟩
    · have nw := (Finset.mem_erase.1 m).1
      simp only [if_neg nw, if_true]
      intro e
      exact h1 (by convert ma using 1; linarith)
    · have nw := (Finset.mem_erase.1 m).1
      have nw' := (Finset.mem_erase.1 m').1
      simp only [if_neg nw, if_neg nw', if_true]
      intro e
      exact h2 (by convert ma using 1; linarith)
  obtain ⟨r, gr, χ, u, h⟩ := (hd L 0 lf).inter_open_nonempty _ op ne
  have key : ∀ (w' : CP L) (y : ℂˣ), ((χ.mul (Hecke.abs L ((-r.2 x : ℝ) * Complex.I))).co w' y : ℂ) =
      chC 0 ((r.2 w' + (-r.2 x) : ℝ) * Complex.I) y := fun w' y => by
    have e1 : (χ.co w' y : ℂ) = chC (lf w') (r.2 w' * Complex.I) y := by
      refine (h _).trans ?_
      rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.prod_eq_single w' (fun w'' _ ne => ?_) (by simp)]
      · simp
      · simp [Pi.mulSingle_eq_of_ne ne, chC]
    have e2 : ((Hecke.abs L ((-r.2 x : ℝ) * Complex.I)).co w' y : ℂ) = chC 0 ((-r.2 x : ℝ) * Complex.I) y := by
      rw [← hecke_det_complexInclusion]
      refine (abs_det_complexPlace_cpow w' _ (GeneralLinearGroup.scalar (Fin 1) y)).trans ?_
      simp
    refine Eq.trans (b := (χ.co w' y : ℂ) * ((Hecke.abs L ((-r.2 x : ℝ) * Complex.I)).co w' y : ℂ)) rfl ?_
    rw [e1, e2, Loc.chC_mul _ _ _ _ y.ne_zero]
    congr 1; push_cast; ring
  refine ⟨χ.mul (Hecke.abs L ((-r.2 x : ℝ) * Complex.I)), fun w' => r.2 w' + (-r.2 x), fun a => ?_, by ring,
    fun w' y => key w' y, fun w' nw tF => gr ?_, fun w' w'' nw nw' tF => gr ?_⟩
  · show ‖(χ.χ a : ℂ) * (abI a : ℂ) ^ (((-r.2 x : ℝ) : ℂ) * Complex.I)‖ = 1
    rw [norm_mul, u a, Complex.norm_cpow_eq_rpow_re_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ a)]
    simp
  · refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨nw, Finset.mem_univ _⟩)
      (Finset.prod_eq_zero tF ?_)) _
    ring
  · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨nw, Finset.mem_univ _⟩)
      (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨nw', Finset.mem_univ _⟩) (Finset.prod_eq_zero tF ?_)))
    ring
end AdmissibleField.SatakeParameterBounds
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField.SatakeParameterBounds
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction AdmissibleField.In
open CyclicBaseChange (ExponentBoundAE)
open SolubleTowers.N (wS IndS CharacterSystemRestriction)
theorem emb_ext {K L : Fld} [NumberField K] [NumberField L] (h : K ≤ L) (φ : K →+* ℂ) : ∃ φ' : L →+* ℂ, φ'.comp (incl h) = φ := by
  let _ := (incl h).toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  exact ⟨ComplexEmbedding.lift L φ, ComplexEmbedding.lift_comp_algebraMap L φ⟩
section ind
variable {k L : Fld} [NumberField k] [NumberField L] [IsTotallyComplex k] [IsTotallyComplex L]
theorem ind_step (H : Prerequisites₂) (LF : Lifts) (ER : ExRes) (EX : Exact) (ak : SolubleTowers.Adm k) (aL : SolubleTowers.Adm L) (sol : SolStep k L)
    {ι : Type} [Fintype ι] (σ : ι → L ≃+* L) (mk : ∀ X A : Isob L, wS A = CharacterSystemRestriction L (IndS k L (wS X)) → A = ∑ i, BaseChangeAndInduction.cjI (σ i) X)
    {Y : Isob L} (uY : AutomorphicTensorProduct.Unit Y) {δ : ℝ} (bY : ExponentBoundAE Y δ) : ∃ (A : Isob k) (A₁ : Isob L), AutomorphicTensorProduct.Unit A ∧ ExponentBoundAE A δ ∧
      WBC sol.1 A A₁ ∧ A₁ = ∑ i, BaseChangeAndInduction.cjI (σ i) Y ∧ ∀ τ : L →+* ℂ, pE A₁ τ = pE A (τ.comp (incl sol.1)) := by
  obtain ⟨A, uA, eA⟩ := (H.ex k L ak ⟨sol.1, L, le_rfl, sol⟩).1 _ uY
  have WA : IsWeakAutomorphicInduction sol.1 Y A := (H.xw k L sol.1 A Y).1 uY ⟨uA, eA⟩
  obtain ⟨A₁, w₁, -, u₁, -⟩ := (LF k L sol.1 ak aL).1 A
  have e1 := (ER k L sol.1 ak aL A A₁ w₁).1
  have r := ((EX.1 k L sol.1 ak aL A A₁ uA (u₁ uA)).2 w₁).2
  exact ⟨A, A₁, uA, satakeBound_induction sol.1 WA bY, w₁, mk Y A₁ (by rw [e1, eA]), embeddingParameter_restrict sol.1 r⟩
end ind
end AdmissibleField.SatakeParameterBounds
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction AdmissibleField.In
open TotallyRealFunctoriality (coI)
open CyclicBaseChange (projectionDatum ExponentBoundAE)
open BaseChangeAndInduction.Ar (wOf)
open AdmissibleField.SatakeParameterBounds
theorem infiniteDominanceAdmissible_of_base (H : Prerequisites₂) (DW : ArchimedeanDominanceWithoutBound) (TI : ComplexExponentBound) (LF : Lifts) (ER : ExRes) (EX : Exact) (TA : WeakTensorProductsExist) : In.ArchimedeanDominanceAdmissible := by
  intro K _ aK tcK π ρ B w c uπ uρ W bπ bρ hc
  have := tcK
  obtain ⟨k, L, nk, ck, nL, bk, sol, hKL, aL, ak, tcL⟩ := fields H aK
  have := tcL
  have gal := WeilDeligneTheory.SolStep.galOver sol
  obtain ⟨τ₀, hτ₀⟩ := emb_ext hKL w.1.embedding
  have u1 : AutomorphicTensorProduct.Unit ({π} : Isob K) := AutomorphicTensorProduct.unit_one.2 uπ
  have u2 : AutomorphicTensorProduct.Unit ({ρ} : Isob K) := AutomorphicTensorProduct.unit_one.2 uρ
  obtain ⟨X, wX, -, uX, -⟩ := (LF K L hKL aK aL).1 {π}
  obtain ⟨Z, wZ, -, uZ, -⟩ := (LF K L hKL aK aL).1 {ρ}
  have uX' := uX u1
  have uZ' := uZ u2
  have rX := ((EX.1 K L hKL aK aL {π} X u1 uX').2 wX).2
  have rZ := ((EX.1 K L hKL aK aL {ρ} Z u2 uZ').2 wZ).2
  obtain ⟨B', wB, pB⟩ := lift_mem H.I LF EX hKL aK aL B
  have WB : IsWeakTensorProduct₂ X Z B' := AutomorphicTensorProduct.wten_of_weak_base_change hKL W wX wZ wB
  obtain ⟨ι, _, o, σ, fix, σo, σi, mk⟩ := reps H gal
  have ex : ∀ s t : ι, ∃ B0 : Isob L, IsWeakTensorProduct₂ (BaseChangeAndInduction.cjI (σ s) X) (BaseChangeAndInduction.cjI (σ t) Z) B0 := fun s t => by
    obtain ⟨B0, -, hB⟩ := TA L aL _ _ (AutomorphicTensorProduct.unitary_galoisConj uX' _) (AutomorphicTensorProduct.unitary_galoisConj uZ' _)
    exact ⟨B0, hB⟩
  choose B0 hB0 using ex
  let Fs : Finset ℝ := Finset.univ.biUnion fun s => Finset.univ.biUnion fun t =>
    ((pE (B0 s t) τ₀).map fun b => (c.2 - b.2).im).toFinset
  have hF : ∀ s t, ∀ b ∈ pE (B0 s t) τ₀, (c.2 - b.2).im ∈ Fs := fun s t b mb =>
    Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _,
      Multiset.mem_toFinset.2 (Multiset.mem_map_of_mem _ mb)⟩⟩
  obtain ⟨ψ, tt, uψ, tx, hψ, F1, F2⟩ := ex_psi ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds (wOf τ₀) Fs
  have bY : ExponentBoundAE (twI ψ X) (1 / 4) := bd_tw H.I ψ uψ (satakeBound_baseChange hKL wX bπ)
  have bY' : ExponentBoundAE (twI ψ Z) (1 / 4) := bd_tw H.I ψ uψ (satakeBound_baseChange hKL wZ bρ)
  obtain ⟨A, A₁, uA, bA, wA, eA, pA⟩ := ind_step H LF ER EX ak aL sol σ mk (AutomorphicTensorProduct.Ar.unit_tw uψ uX') bY
  obtain ⟨A', A₁', uA', bA', wA', eA', pA'⟩ := ind_step H LF ER EX ak aL sol σ mk (AutomorphicTensorProduct.Ar.unit_tw uψ uZ') bY'
  obtain ⟨C, WC, dC⟩ := dom_sum H DW TI TA bk ak uA uA' bA bA'
  obtain ⟨D, wD, pD⟩ := lift_mem H.I LF EX sol.1 ak aL C
  have eD := decomp H.I sol.1 σ ψ B0 WC wA wA' wD eA eA' hB0
  have e00 : B0 o o = B' := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds H.I L _ _ (by
    filter_upwards [hB0 o o, WB] with v a b
    rw [a, b, σo, AutomorphicTensorProduct.galoisConj_one, AutomorphicTensorProduct.galoisConj_one])
  have t0 : ∀ G : Isob L, pE (twI ψ G) τ₀ = pE G τ₀ := fun G => by
    rw [embeddingParameter_twist ψ G τ₀ (tt (wOf τ₀)) (hψ _), tx, map_shift_zero_mul_I]
  have lX : pE X τ₀ = π.f.parC w := by rw [embeddingParameter_restrict hKL rX τ₀, hτ₀, embeddingParameter_singleton, BaseChangeAndInduction.Ar.embeddingParam_embedding₂]
  have lZ : pE Z τ₀ = ρ.f.parC w := by rw [embeddingParameter_restrict hKL rZ τ₀, hτ₀, embeddingParameter_singleton, BaseChangeAndInduction.Ar.embeddingParam_embedding₂]
  have sub : ∀ (G : Isob L) (A₀ : Isob k) (A₂ : Isob L), A₂ = ∑ i, BaseChangeAndInduction.cjI (σ i) G →
      (∀ τ, pE A₂ τ = pE A₀ (τ.comp (incl sol.1))) → pE G τ₀ ≤ pE A₀ (τ₀.comp (incl sol.1)) := fun G A₀ A₂ e p => by
    rw [← p τ₀, e, embeddingParameter_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ o), σo, AutomorphicTensorProduct.galoisConj_one]
    exact Multiset.le_add_right _ _
  have step1 : projectionDatum (π.f.parC w) (ρ.f.parC w) c ≤
      projectionDatum (pE A (τ₀.comp (incl sol.1))) (pE A' (τ₀.comp (incl sol.1))) c := by
    rw [← lX, ← lZ, ← t0 X, ← t0 Z]
    exact (pairCount_mono_left _ _ (sub _ _ _ eA pA)).trans (pairCount_mono_right _ _ (sub _ _ _ eA' pA'))
  have nn : ∀ i, σ i = 1 ∨ wOf (τ₀.comp (σ i).symm.toRingHom) ≠ wOf τ₀ := fun i => by
    by_cases e : σ i = 1
    · exact .inl e
    · exact .inr (wOf_ne sol.1 (σ i) (fix i) e τ₀)
  have ne : ∀ i, i ≠ o → σ i ≠ 1 := fun i hi e => hi (σi i e)
  have r2 : (pE D τ₀).count c = (pE B' τ₀).count c := by
    rw [eD, embeddingParameter_sum, Multiset.count_sum', Finset.sum_eq_single o (fun s _ hs => ?_) (by simp)]
    · rw [embeddingParameter_sum, Multiset.count_sum', Finset.sum_eq_single o (fun t _ ht => ?_) (by simp)]
      · rw [σo, embeddingParameter_twist_conj_character hψ, embeddingParameter_twist_conj_character hψ, comp_one, tx, map_shift_zero_mul_I, map_shift_zero_mul_I, e00]
      · exact count_piece hψ tx F1 F2 (hF o t) (nn o) (nn t) (.inr (ne t ht))
    · rw [embeddingParameter_sum, Multiset.count_sum']
      exact Finset.sum_eq_zero fun t _ => count_piece hψ tx F1 F2 (hF s t) (nn s) (nn t) (.inl (ne s hs))
  calc projectionDatum (π.f.parC w) (ρ.f.parC w) c ≤ _ := step1
    _ ≤ (pE C (τ₀.comp (incl sol.1))).count c := dC _ c hc
    _ = (pE D τ₀).count c := by rw [pD τ₀]
    _ = (pE B' τ₀).count c := r2
    _ = (coI B w).count c := by rw [pB τ₀, hτ₀, embeddingParameter_place_embedding]
end AdmissibleField
end
end
section
namespace AdmissibleField.AdmissibleFieldTransfers
open AdmissibleField.In
variable (H : Prerequisites₂) (O : BaseFieldArchimedeanResults)
include H O
theorem domInf : ArchimedeanDominanceAdmissible := infiniteDominanceAdmissible_of_base H (infiniteDominanceUnbounded_of_archimedeanResults H O) (topInf H O) (lift H) (exactRestriction_holds H) (exactA H ArchimedeanWeilGroup.infAll) (weakTensorProductsExist_holds H)
theorem oneInfinite : TemperedOfHalfIntegralExponents := onePlace_archimedean_exponent_statement H (largestExponentGoodPlaces_holds H.I) (classPowersGoodPlaces_holds H.I) (hasGoodPlaces_of_prerequisites H) (infiniteExponentInvariant_holds H)
  (notAllExponentsQuarter_of_dominance H (weakTensorProductsExist_holds H) (congruenceClassTemperedness_holds H.I H.sym H.sh) (hasGoodPlaces_of_prerequisites H) (infiniteExponentInvariant_holds H) (topInf H O) (domInf H O))
theorem theoremOne : OneTemperedPlaceSuffices := endOne H (oneFinite H) (oneInfinite H O)
end AdmissibleField.AdmissibleFieldTransfers
end
