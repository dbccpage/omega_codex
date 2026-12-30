import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TsenAndLineGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LineGroup.RationalFunctionGaloisGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.AssociativityTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.FormsOfHomomorphisms.ExtensionOfPlaces

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.EigensectionCount
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dec_cen (X : R.Ctx p) {n : ℕ} {α β : Fin 0 → X.F} {x : Fin n → X.F} (hn : 3 ≤ n) (hM : MarkSys p α β x)
    (v : X.F) (hv : ∀ y, y * v = v * y) : v = 1 := by
  by_contra h1
  obtain ⟨-, c, hc, -⟩ := DeterminantFactorization.surfaceSubgroupFirstProperty_holds p X.F ⟨X.proP, Or.inr ⟨0, n, α, β, x, hM⟩⟩ v h1
  have h2 : Cyc c = ⊤ := hc ▸ eq_top_iff.mpr fun y _ => Subgroup.mem_centralizer_singleton_iff.mpr (hv y)
  have h3 : ∀ i, Cyc (x i) = ⊤ := fun i =>
    eq_top_iff.mpr (h2 ▸ (CuspGroups₂.grp_cusp_max p X.p2 X.proP hM i).2 c (h2 ▸ le_top))
  exact CuspGroups₂.not_conjCyc_cusp_of_ne p X.p2 hM ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) ⟨1, by simp [h3]⟩

theorem exists_ov_of_ne_top (O : ValuationSubring (RatFuncAlgClosure p)) (hk : ∀ c, cst p c ∈ O) (h0 : O ≠ ⊤) : ∃ d, IsPlaceOverPoint₃ p O d := by
  by_contra hn
  push Not at hn
  have ht : tt p ∈ O := by
    by_contra ht
    exact hn none ⟨hk, (FunctionFieldAdelesRiemannRoch.valuation_lt_one_iff_eq_zero_or_inv_not_mem₂ _).mpr (Or.inr (by simpa [un] using ht))⟩
  have h1 : ∀ a, O.valuation (tt p - cst p a) = 1 := fun a =>
    le_antisymm ((O.valuation_le_one_iff _).mpr (O.toSubring.sub_mem ht (hk a))) (not_lt.mp fun h => hn (some a) ⟨hk, h⟩)
  let φ : Polynomial (Qb p) →+* RatFuncAlgClosure p := (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p)).comp (algebraMap _ _)
  have h2 : ∀ f : Polynomial (Qb p), f.Monic → O.valuation (φ f) = 1 := fun f hf => by
    rw [(IsAlgClosed.splits f).eq_prod_roots_of_monic hf, map_multiset_prod, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    exact Multiset.prod_eq_one fun _ hx => by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
      simpa [φ, tt, cst] using h1 a
  have h3 : ∀ f : Polynomial (Qb p), φ f ∈ O := fun f => by
    induction f using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact mul_mem (by simpa [φ, cst] using hk a) (pow_mem (by simpa [φ, tt] using ht) k)
  have h4 : ∀ r : RatFunc (Qb p), algebraMap _ (RatFuncAlgClosure p) r ∈ O := fun r => by
    rw [← O.valuation_le_one_iff, ← RatFunc.num_div_denom r, map_div₀, map_div₀]
    change O.valuation (φ _) / O.valuation (φ _) ≤ 1
    rw [h2 _ (RatFunc.monic_denom r), div_one, O.valuation_le_one_iff]
    exact h3 _
  refine h0 (eq_top_iff.mpr fun z _ => ?_)
  obtain ⟨q, q1, q2⟩ : IsIntegral (RatFunc (Qb p)) z := Algebra.IsIntegral.isIntegral z
  let ψ : RatFunc (Qb p) →+* O := (algebraMap _ (RatFuncAlgClosure p)).codRestrict O.toSubring h4
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral O z from
    ⟨q.map ψ, q1.map ψ, by rw [Polynomial.eval₂_map]; exact q2⟩)
  exact y.2

variable {X : R.Ctx p} {A : R.Arith X} (π : RatFuncAbsGaloisGroup p →* X.F)

def isClosureLift (e : R.ArithmeticSemidirectProduct A) (T : padicRationalFunctionGaloisGroup p) : Prop := restrictToConstants₂ T = e.right ∧
  ∀ γ γ' : RatFuncAbsGaloisGroup p, geometricGaloisInclusion γ' = T * geometricGaloisInclusion γ * T⁻¹ → π γ' = e.left * A.ρ1 e.right (π γ) * e.left⁻¹

variable {π}
theorem exists_geometricGaloisInclusion_eq_conj (T : padicRationalFunctionGaloisGroup p) (γ : RatFuncAbsGaloisGroup p) : ∃ γ', geometricGaloisInclusion γ' = T * geometricGaloisInclusion γ * T⁻¹ :=
  (restrictToConstants_eq_one_iff _).mp (by rw [map_mul, map_mul, (restrictToConstants_eq_one_iff (geometricGaloisInclusion γ)).mpr ⟨γ, rfl⟩, mul_one, map_inv, mul_inv_cancel])

theorem isClosureLift_mul {e e' : R.ArithmeticSemidirectProduct A} {T T' : padicRationalFunctionGaloisGroup p} (h : isClosureLift π e T) (h' : isClosureLift π e' T') :
    isClosureLift π (e * e') (T * T') := by
  refine ⟨by rw [map_mul, h.1, h'.1]; rfl, fun γ γ' hγ => ?_⟩
  obtain ⟨δ, hδ⟩ := exists_geometricGaloisInclusion_eq_conj T' γ
  rw [h.2 δ γ' (by rw [hγ, hδ]; group), h'.2 γ δ hδ]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, map_inv, MulAut.mul_apply]
  group

theorem isClosureLift_inl_geometricGaloisInclusion (γ : RatFuncAbsGaloisGroup p) : isClosureLift π (SemidirectProduct.inl (π γ) : R.ArithmeticSemidirectProduct A) (geometricGaloisInclusion γ) :=
  ⟨(restrictToConstants_eq_one_iff _).mpr ⟨γ, rfl⟩, fun δ δ' h => by
    rw [geometricGaloisInclusion_injective (h.trans (by rw [← map_mul, ← map_inv, ← map_mul]))]
    simp⟩

theorem isClosureLift_inv {e : R.ArithmeticSemidirectProduct A} {T : padicRationalFunctionGaloisGroup p} (h : isClosureLift π e T) : isClosureLift π e⁻¹ T⁻¹ := by
  refine ⟨by rw [map_inv, h.1]; rfl, fun γ γ' hγ => ?_⟩
  rw [h.2 γ' γ (by rw [hγ]; group)]
  simp only [SemidirectProduct.inv_left, SemidirectProduct.inv_right, map_mul, map_inv, MulAut.inv_apply,
    MulEquiv.symm_apply_apply]
  group

theorem exists_isClosureLift (hs : Function.Surjective π)
    (hT : ∀ σ : A.G1, ∃ T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p, T (tt p) = tt p ∧ (∀ c : Qb p, T (cst p c) = cst p ((σ : padicAbsGaloisGroup p) c)) ∧
      ∀ γ γ' : RatFuncAbsGaloisGroup p, (∀ z : RatFuncAlgClosure p, γ' (T z) = T (γ z)) → π γ' = A.ρ1 σ (π γ)) (e : R.ArithmeticSemidirectProduct A) : ∃ T, isClosureLift π e T := by
  obtain ⟨T0, t1, t2, t3⟩ := hT e.right
  obtain ⟨T1, h1⟩ := restrictToConstants_surjective (e.right : padicAbsGaloisGroup p)
  have h2 : isConstantsLift (T1.toRingEquiv.symm.trans T0) 1 := by
    simpa [h1] using Lift_trans (isConstantsLift_symm (res_Lift T1)) (⟨t1, t2⟩ : isConstantsLift T0 e.right)
  have h3 : ∀ z, (geometricGaloisInclusion (geometricElementOfIdentityLift h2) * T1) z = T0 z := fun z => congrArg T0 (T1.symm_apply_apply z)
  have h4 : isClosureLift π (SemidirectProduct.inr e.right : R.ArithmeticSemidirectProduct A) (geometricGaloisInclusion (geometricElementOfIdentityLift h2) * T1) :=
    ⟨by rw [map_mul, (restrictToConstants_eq_one_iff _).mpr ⟨_, rfl⟩, one_mul, h1]; rfl, fun γ γ' h => by
      rw [t3 γ γ' fun z => by
        rw [← h3, ← h3]
        exact DFunLike.congr_fun (eq_mul_inv_iff_mul_eq.mp h) z]
      simp⟩
  obtain ⟨γ, hγ⟩ := hs e.left
  exact ⟨_, by simpa [hγ] using isClosureLift_mul (isClosureLift_inl_geometricGaloisInclusion (A := A) γ) h4⟩

theorem exists_geometric_of_isClosureLift_of_right_eq_one (hs : Function.Surjective π) (hZ : ∀ v : X.F, (∀ y, y * v = v * y) → v = 1) {e : R.ArithmeticSemidirectProduct A}
    {T : padicRationalFunctionGaloisGroup p} (h : isClosureLift π e T) (he : e.right = 1) : ∃ γ, geometricGaloisInclusion γ = T ∧ π γ = e.left := by
  obtain ⟨γ, rfl⟩ := (restrictToConstants_eq_one_iff T).mp (by rw [h.1, he]; rfl)
  refine ⟨γ, rfl, (inv_mul_eq_one.mp (hZ _ fun y => ?_)).symm⟩
  obtain ⟨δ, rfl⟩ := hs y
  have := h.2 δ (γ * δ * γ⁻¹) (by simp)
  rw [he, map_one, MulAut.one_apply, map_mul, map_mul, map_inv] at this
  calc π δ * (e.left⁻¹ * π γ) = e.left⁻¹ * (e.left * π δ * e.left⁻¹) * π γ := by group
    _ = _ := by rw [← this]; group

theorem apply_mem_fixedField_ker_of_isClosureLift {e : R.ArithmeticSemidirectProduct A} {T : padicRationalFunctionGaloisGroup p} (h : isClosureLift π e T) {z : RatFuncAlgClosure p}
    (hz : z ∈ IntermediateField.fixedField π.ker) : T z ∈ IntermediateField.fixedField π.ker := by
  rw [IntermediateField.mem_fixedField_iff] at hz ⊢
  intro δ hδ
  obtain ⟨γ, hγ⟩ := exists_geometricGaloisInclusion_eq_conj T⁻¹ δ
  have h1 := (isClosureLift_inv h).2 δ γ hγ
  rw [show π δ = 1 from hδ, map_one, mul_one, mul_inv_cancel] at h1
  have h2 := DFunLike.congr_fun hγ z
  rw [show geometricGaloisInclusion γ z = z from hz γ h1] at h2
  exact ((congrArg T h2).trans (T.apply_symm_apply _)).symm

theorem dec_top {E G N F : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group N] [TopologicalSpace N] [CompactSpace N] [Group F] [TopologicalSpace F] [T2Space F]
    (r : E →* G) (j : N →* E) (π : N →* F) (G1 : Subgroup G) (ρ : G1 →* MulAut F) (hr : Continuous r)
    (hj : Continuous j) (hi : Function.Injective j) (hπ : Continuous π) (hG : IsOpen (G1 : Set G))
    (hρ : Continuous fun q : G1 × F => ρ q.1 q.2) (hc : ∀ T γ, ∃ γ', j γ' = T * j γ * T⁻¹) (S : Set E)
    (hS : IsOpen S) (h1 : ∀ T, r T = 1 → (∀ γ γ', j γ' = T * j γ * T⁻¹ → π γ' = π γ) → T ∈ S) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ (σ : G1) (T : E), (σ : G) ∈ U → r T = σ →
      (∀ γ γ', j γ' = T * j γ * T⁻¹ → π γ' = ρ σ (π γ)) → T ∈ S := by
  let B := G1.comap r
  have hB : IsClosed (B : Set E) := (G1.isClosed_of_isOpen hG).preimage hr
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  let s : B → G1 := fun T => ⟨r T.1, T.2⟩
  have hr0 : Continuous fun T : B => r T.1 := hr.comp continuous_subtype_val
  have hs : Continuous s := hr0.subtype_mk _
  choose cj hcj using hc
  have hcc : ∀ γ, Continuous fun T : B => cj T.1 γ := fun γ => (hj.isClosedEmbedding hi).isInducing.continuous_iff.mpr
    (((continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.inv).congr fun T => (hcj T.1 γ).symm)
  let Z : Set B := (⋂ γ, {T | π (cj T.1 γ) = ρ (s T) (π γ)}) ∩ {T | T.1 ∈ S}ᶜ
  have hZ : IsClosed Z := (isClosed_iInter fun γ => isClosed_eq (hπ.comp (hcc γ))
    (hρ.comp (hs.prodMk continuous_const))).inter (hS.preimage continuous_subtype_val).isClosed_compl
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hZ.isCompact.image hr0).isClosed.isOpen_compl (by
    rintro ⟨T, ⟨h2, h3⟩, h4⟩
    refine h3 (h1 T h4 fun γ γ' h => ?_)
    rw [hi (h.trans (hcj _ _).symm), Set.mem_iInter.mp h2 γ, show s T = 1 from Subtype.ext h4]
    simp)
  refine ⟨U, U.isOpen, fun σ T hσ h5 h6 => not_not.mp fun hn => hU hσ ⟨⟨T, show r T ∈ G1 from h5 ▸ σ.2⟩,
    ⟨Set.mem_iInter.mpr fun γ => ?_, hn⟩, h5⟩⟩
  exact (h6 γ _ (hcj T γ)).trans (congrArg (fun t => ρ t (π γ)) (Subtype.ext h5.symm))

theorem dec_small (hπ : Continuous π) (hs : Function.Surjective π) (hZ : ∀ v : X.F, (∀ y, y * v = v * y) → v = 1)
    {z : RatFuncAlgClosure p} (hz : z ∈ IntermediateField.fixedField π.ker) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ (σ : A.G1) (T : padicRationalFunctionGaloisGroup p), (σ : padicAbsGaloisGroup p) ∈ U →
      isClosureLift π (SemidirectProduct.inr σ : R.ArithmeticSemidirectProduct A) T → T z = z := by
  obtain ⟨U, U1, U2⟩ := dec_top restrictToConstants₂ geometricGaloisInclusion π A.G1 A.ρ1 continuous_restrictToConstants continuous_geometricGaloisInclusion geometricGaloisInclusion_injective hπ A.G1_open A.cont exists_geometricGaloisInclusion_eq_conj
    {T : padicRationalFunctionGaloisGroup p | T z = z} (stabilizer_isOpen_of_isIntegral (K := padicRationalFunctionField p) z) fun T h1 h2 => by
      have h4 : isClosureLift π (1 : R.ArithmeticSemidirectProduct A) T := ⟨h1, fun γ γ' h => by simpa using h2 γ γ' h⟩
      obtain ⟨γ, rfl, e2⟩ := exists_geometric_of_isClosureLift_of_right_eq_one hs hZ h4 rfl
      exact (IntermediateField.mem_fixedField_iff _ _).mp hz γ e2
  exact ⟨U, U1, fun σ T hσ hT => U2 σ T hσ hT.1 fun γ γ' h => by simpa using hT.2 γ γ' h⟩

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.EigensectionCount
