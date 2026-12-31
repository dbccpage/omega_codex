import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.PartialDerivatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem MvPolynomial

section Alg

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ}

theorem fractionRing_partialDerivation_mul (j : Fin n) (x y : FractionRing (MvPolynomial (Fin n) K)) :
    fractionPderivAddHom j (x * y) = x * fractionPderivAddHom j y + y * fractionPderivAddHom j x := by
  obtain ⟨a, b, hb, hx⟩ := exists_mul_algebraMap_eq_of_fractionRing x
  obtain ⟨c, e, he, hy⟩ := exists_mul_algebraMap_eq_of_fractionRing y
  have hxy : (x * y) * algebraMap _ _ (b * e) = algebraMap _ _ (a * c) := by
    simp only [map_mul, ← hx, ← hy]; ring
  show fractionPderivFun j (x * y) = x * fractionPderivFun j y + y * fractionPderivFun j x
  rw [fractionPderivFun_eq j _ _ _ (mul_ne_zero hb he) hxy, fractionPderivFun_eq j _ _ _ hb hx,
    fractionPderivFun_eq j _ _ _ he hy]
  have hB := algebraMap_fractionRing_mvPolynomial_ne_zero (K := K) hb
  have hE := algebraMap_fractionRing_mvPolynomial_ne_zero (K := K) he
  rw [eq_div_of_mul_eq hB hx, eq_div_of_mul_eq hE hy]
  unfold pderivQuotientRule
  simp only [map_add, map_mul, map_sub, map_pow, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem fractionPartialDeriv_C (j : Fin n) (c : K) :
    fractionPderivAddHom j (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (C c : MvPolynomial (Fin n) K)) = 0 := by
  show fractionPderivFun j _ = 0
  rw [fractionPderivFun_eq j _ (C c) 1 one_ne_zero (by rw [map_one, mul_one])]
  unfold pderivQuotientRule
  simp

theorem fractionPartialDeriv_X (j k : Fin n) :
    fractionPderivAddHom j (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (X k : MvPolynomial (Fin n) K)) =
      if j = k then 1 else 0 := by
  show fractionPderivFun j _ = _
  rw [fractionPderivFun_eq j _ (X k) 1 one_ne_zero (by rw [map_one, mul_one])]
  unfold pderivQuotientRule
  rw [pderiv_X]
  split_ifs with h
  · subst h; simp
  · simp [Ne.symm h]

end Alg

variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]
  [IsUltrametricDist CC]

def evalAtCoordinates (S : gaussFieldSetting p CC) : MvPolynomial (Fin S.g) S.C' →+* CC :=
  MvPolynomial.eval₂Hom S.C'.subtype S.y

theorem norm_evalAtCoordinates (S : gaussFieldSetting p CC) (P : MvPolynomial (Fin S.g) S.C') :
    ‖evalAtCoordinates S P‖ = mvGaussNorm P := S.gauss P

theorem evalAtCoordinates_inj (S : gaussFieldSetting p CC) : Function.Injective (evalAtCoordinates S) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  have h := norm_evalAtCoordinates S P
  rw [hP, norm_zero] at h
  by_contra hne
  exact mvGaussNorm_ne_zero hne h.symm

def ratFuncEmbedding (S : gaussFieldSetting p CC) : FractionRing (MvPolynomial (Fin S.g) S.C') →+* CC :=
  IsFractionRing.lift (evalAtCoordinates_inj S)

theorem ratFuncEmbedding_alg (S : gaussFieldSetting p CC) (P : MvPolynomial (Fin S.g) S.C') :
    ratFuncEmbedding S (algebraMap _ _ P) = evalAtCoordinates S P :=
  IsFractionRing.lift_algebraMap _ _

theorem ratFuncEmbedding_inj (S : gaussFieldSetting p CC) : Function.Injective (ratFuncEmbedding S) :=
  (ratFuncEmbedding S).injective

def ratFuncPullbackAbsValue (S : gaussFieldSetting p CC) :
    AbsoluteValue (FractionRing (MvPolynomial (Fin S.g) S.C')) ℝ where
  toFun z := ‖ratFuncEmbedding S z‖
  map_mul' x y := by simp only [map_mul, norm_mul]
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp only [norm_eq_zero, map_eq_zero]
  add_le' x y := by simp only [map_add]; exact norm_add_le _ _

theorem ratFuncPullbackAbsValue_gauss (S : gaussFieldSetting p CC) (a b : MvPolynomial (Fin S.g) S.C') (_hb : b ≠ 0) :
    ratFuncPullbackAbsValue S (algebraMap _ _ a / algebraMap _ _ b) = mvGaussNorm a / mvGaussNorm b := by
  show ‖ratFuncEmbedding S _‖ = _
  rw [map_div₀, ratFuncEmbedding_alg, ratFuncEmbedding_alg, norm_div, norm_evalAtCoordinates, norm_evalAtCoordinates]

def ratFuncEulerDeriv (S : gaussFieldSetting p CC) (i : Fin S.g) (z : FractionRing (MvPolynomial (Fin S.g) S.C')) :
    FractionRing (MvPolynomial (Fin S.g) S.C') :=
  algebraMap _ _ (X i : MvPolynomial (Fin S.g) S.C') * fractionPderivAddHom i z

theorem ratFuncEulerDeriv_add (S : gaussFieldSetting p CC) (i : Fin S.g)
    (x y : FractionRing (MvPolynomial (Fin S.g) S.C')) :
    ratFuncEulerDeriv S i (x + y) = ratFuncEulerDeriv S i x + ratFuncEulerDeriv S i y := by
  unfold ratFuncEulerDeriv; rw [map_add, mul_add]

theorem ratFuncEulerDeriv_mul (S : gaussFieldSetting p CC) (i : Fin S.g)
    (x y : FractionRing (MvPolynomial (Fin S.g) S.C')) :
    ratFuncEulerDeriv S i (x * y) = x * ratFuncEulerDeriv S i y + y * ratFuncEulerDeriv S i x := by
  unfold ratFuncEulerDeriv; rw [fractionRing_partialDerivation_mul]; ring

theorem gaussFieldSetting_norm_y (S : gaussFieldSetting p CC) (i : Fin S.g) : ‖S.y i‖ = 1 := by
  classical
  have h := S.gauss (MvPolynomial.X i)
  rw [MvPolynomial.eval₂_X] at h
  rw [h]
  unfold mvPolynomialGaussNorm
  rw [MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X]
  simp

theorem norm_eval_eulerDerivation_le (S : gaussFieldSetting p CC) (i : Fin S.g)
    (z : FractionRing (MvPolynomial (Fin S.g) S.C')) :
    ‖ratFuncEmbedding S (ratFuncEulerDeriv S i z)‖ ≤ ‖ratFuncEmbedding S z‖ := by
  unfold ratFuncEulerDeriv
  rw [map_mul, norm_mul, ratFuncEmbedding_alg]
  have h1 : ‖evalAtCoordinates S (X i)‖ = 1 := by
    show ‖MvPolynomial.eval₂ S.C'.subtype S.y (X i)‖ = 1
    rw [MvPolynomial.eval₂_X]; exact gaussFieldSetting_norm_y S i
  rw [h1, one_mul]
  exact fractionPderivAddHom_le i (ratFuncPullbackAbsValue S) (ratFuncPullbackAbsValue_gauss S) z


theorem evalAtCoordinates_mem (S : gaussFieldSetting p CC) (P : MvPolynomial (Fin S.g) S.C') :
    evalAtCoordinates S P ∈ gaussRationalFunctionField S := by
  refine MvPolynomial.induction_on (motive := fun P => evalAtCoordinates S P ∈ gaussRationalFunctionField S) P
    (fun a => ?_) (fun P Q hP hQ => ?_) (fun P i hP => ?_)
  · show MvPolynomial.eval₂ _ _ (C a) ∈ _
    rw [eval₂_C]; exact Subfield.subset_closure (Or.inl a.2)
  · rw [map_add]; exact add_mem hP hQ
  · rw [map_mul]
    refine mul_mem hP ?_
    show MvPolynomial.eval₂ _ _ (X i) ∈ _
    rw [eval₂_X]; exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)

theorem ratFuncEmbedding_mem (S : gaussFieldSetting p CC) (z : FractionRing (MvPolynomial (Fin S.g) S.C')) :
    ratFuncEmbedding S z ∈ gaussRationalFunctionField S := by
  obtain ⟨a, b, hb, h⟩ := exists_mul_algebraMap_eq_of_fractionRing z
  have hz : z = algebraMap _ _ a / algebraMap _ _ b := eq_div_of_mul_eq (algebraMap_fractionRing_mvPolynomial_ne_zero hb) h
  rw [hz, map_div₀, ratFuncEmbedding_alg, ratFuncEmbedding_alg]
  exact div_mem (evalAtCoordinates_mem S a) (evalAtCoordinates_mem S b)

theorem gaussRationalFunctionField_subset_range_eval (S : gaussFieldSetting p CC) :
    ∀ w ∈ gaussRationalFunctionField S, ∃ z, ratFuncEmbedding S z = w := by
  intro w hw
  have hle : gaussRationalFunctionField S ≤ (ratFuncEmbedding S).fieldRange := by
    apply Subfield.closure_le.2
    refine Set.union_subset (fun c hc => ?_) ?_
    · refine ⟨algebraMap _ _ (C ⟨c, hc⟩ : MvPolynomial (Fin S.g) S.C'), ?_⟩
      rw [ratFuncEmbedding_alg]; show MvPolynomial.eval₂ _ _ (C _) = c; rw [eval₂_C]; rfl
    · rintro _ ⟨i, rfl⟩
      refine ⟨algebraMap _ _ (X i : MvPolynomial (Fin S.g) S.C'), ?_⟩
      rw [ratFuncEmbedding_alg]; show MvPolynomial.eval₂ _ _ (X i) = _; rw [eval₂_X]
  exact RingHom.mem_fieldRange.1 (hle hw)

def eulerDerivOnAdjoin (S : gaussFieldSetting p CC) (i : Fin S.g) (w : gaussRationalFunctionField S) : CC :=
  ratFuncEmbedding S (ratFuncEulerDeriv S i (Classical.choose (gaussRationalFunctionField_subset_range_eval S w w.2)))

theorem eulerDerivOnAdjoin_spec (S : gaussFieldSetting p CC) (i : Fin S.g) (w : gaussRationalFunctionField S)
    (z : FractionRing (MvPolynomial (Fin S.g) S.C')) (hz : ratFuncEmbedding S z = w) :
    eulerDerivOnAdjoin S i w = ratFuncEmbedding S (ratFuncEulerDeriv S i z) := by
  unfold eulerDerivOnAdjoin
  have h := Classical.choose_spec (gaussRationalFunctionField_subset_range_eval S w w.2)
  rw [ratFuncEmbedding_inj S (h.trans hz.symm)]

theorem ratFuncEulerDeriv_sub (S : gaussFieldSetting p CC) (i : Fin S.g)
    (x y : FractionRing (MvPolynomial (Fin S.g) S.C')) :
    ratFuncEulerDeriv S i x - ratFuncEulerDeriv S i y = ratFuncEulerDeriv S i (x - y) := by
  unfold ratFuncEulerDeriv; rw [map_sub, mul_sub]

theorem eulerDerivOnAdjoin_lip (S : gaussFieldSetting p CC) (i : Fin S.g) (w w' : gaussRationalFunctionField S) :
    ‖eulerDerivOnAdjoin S i w - eulerDerivOnAdjoin S i w'‖ ≤ ‖(w : CC) - w'‖ := by
  obtain ⟨z, hz⟩ := gaussRationalFunctionField_subset_range_eval S w w.2
  obtain ⟨z', hz'⟩ := gaussRationalFunctionField_subset_range_eval S w' w'.2
  rw [eulerDerivOnAdjoin_spec S i w z hz, eulerDerivOnAdjoin_spec S i w' z' hz', ← map_sub, ratFuncEulerDeriv_sub, ← hz, ← hz',
    ← map_sub]
  exact norm_eval_eulerDerivation_le S i _

theorem eulerDerivOnAdjoin_norm (S : gaussFieldSetting p CC) (i : Fin S.g) (w : gaussRationalFunctionField S) :
    ‖eulerDerivOnAdjoin S i w‖ ≤ ‖(w : CC)‖ := by
  obtain ⟨z, hz⟩ := gaussRationalFunctionField_subset_range_eval S w w.2
  rw [eulerDerivOnAdjoin_spec S i w z hz, ← hz]
  exact norm_eval_eulerDerivation_le S i _

theorem eulerDerivOnAdjoin_mem (S : gaussFieldSetting p CC) (i : Fin S.g) (w : gaussRationalFunctionField S) :
    eulerDerivOnAdjoin S i w ∈ gaussRationalFunctionField S := ratFuncEmbedding_mem S _

theorem eulerDerivOnAdjoin_add (S : gaussFieldSetting p CC) (i : Fin S.g) (w w' : gaussRationalFunctionField S) :
    eulerDerivOnAdjoin S i (w + w') = eulerDerivOnAdjoin S i w + eulerDerivOnAdjoin S i w' := by
  obtain ⟨z, hz⟩ := gaussRationalFunctionField_subset_range_eval S w w.2
  obtain ⟨z', hz'⟩ := gaussRationalFunctionField_subset_range_eval S w' w'.2
  rw [eulerDerivOnAdjoin_spec S i w z hz, eulerDerivOnAdjoin_spec S i w' z' hz',
    eulerDerivOnAdjoin_spec S i (w + w') (z + z') (by rw [map_add, hz, hz']; rfl), ratFuncEulerDeriv_add, map_add]

theorem eulerDerivOnAdjoin_mul (S : gaussFieldSetting p CC) (i : Fin S.g) (w w' : gaussRationalFunctionField S) :
    eulerDerivOnAdjoin S i (w * w') = (w : CC) * eulerDerivOnAdjoin S i w' + (w' : CC) * eulerDerivOnAdjoin S i w := by
  obtain ⟨z, hz⟩ := gaussRationalFunctionField_subset_range_eval S w w.2
  obtain ⟨z', hz'⟩ := gaussRationalFunctionField_subset_range_eval S w' w'.2
  rw [eulerDerivOnAdjoin_spec S i w z hz, eulerDerivOnAdjoin_spec S i w' z' hz',
    eulerDerivOnAdjoin_spec S i (w * w') (z * z') (by rw [map_mul, hz, hz']; rfl), ratFuncEulerDeriv_mul, map_add,
    map_mul, map_mul, hz, hz']

def adjoinInclusionClosure (S : gaussFieldSetting p CC) (w : gaussRationalFunctionField S) : S.FF0 :=
  ⟨w, gaussRationalFunctionField_subset_FF0 S w.2⟩

theorem adjoinInclusionClosure_iso (S : gaussFieldSetting p CC) : Isometry (adjoinInclusionClosure S) := fun _ _ => rfl

theorem adjoinInclusionClosure_dense (S : gaussFieldSetting p CC) : DenseRange (adjoinInclusionClosure S) := by
  rw [Metric.denseRange_iff]
  intro z r hr
  have hz : (z : CC) ∈ closure (gaussRationalFunctionField S : Set CC) := by
    have := z.2
    rw [← SetLike.mem_coe, S.FF0_eq] at this
    exact this
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 hz r hr
  exact ⟨⟨w, hw⟩, hd⟩

theorem uniformContinuous_eulerDerivOnAdjoin (S : gaussFieldSetting p CC) (i : Fin S.g) : UniformContinuous (eulerDerivOnAdjoin S i) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun w w' => ?_).uniformContinuous
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  exact eulerDerivOnAdjoin_lip S i w w'

def eulerDerivExtension [CompleteSpace CC] (S : gaussFieldSetting p CC) (i : Fin S.g) : S.FF0 → CC :=
  ((adjoinInclusionClosure_iso S).isUniformInducing.isDenseInducing (adjoinInclusionClosure_dense S)).extend (eulerDerivOnAdjoin S i)

theorem eulerDerivExtension_ι [CompleteSpace CC] (S : gaussFieldSetting p CC) (i : Fin S.g) (w : gaussRationalFunctionField S) :
    eulerDerivExtension S i (adjoinInclusionClosure S w) = eulerDerivOnAdjoin S i w :=
  uniformly_extend_of_ind (adjoinInclusionClosure_iso S).isUniformInducing (adjoinInclusionClosure_dense S) (uniformContinuous_eulerDerivOnAdjoin S i) w

theorem eulerDerivExtension_cont [CompleteSpace CC] (S : gaussFieldSetting p CC) (i : Fin S.g) :
    Continuous (eulerDerivExtension S i) :=
  (uniformContinuous_uniformly_extend (adjoinInclusionClosure_iso S).isUniformInducing (adjoinInclusionClosure_dense S)
    (uniformContinuous_eulerDerivOnAdjoin S i)).continuous

open Classical in
def closureEulerDeriv [CompleteSpace CC] (S : gaussFieldSetting p CC) (i : Fin S.g) (z : CC) : CC :=
  if h : z ∈ S.FF0 then eulerDerivExtension S i ⟨z, h⟩ else 0

theorem logDerivationsExistOfMemBase_thm : logDerivationsExistOfMemBase := by
  intro p _ CC _ _ _ _ _ S hx
  have hFF : ∀ a, a ∈ S.FF ↔ a ∈ S.FF0 := by
    intro a
    have h1 : S.FF ≤ S.FF0 := by
      rw [S.FF_eq]
      exact Subfield.closure_le.2 (Set.union_subset (fun z hz => hz)
        (by rintro _ rfl; exact hx))
    exact ⟨fun h => h1 h, fun h => coe_FF0_subset_FF S h⟩
  have hD : ∀ i (a : S.FF0), closureEulerDeriv S i a = eulerDerivExtension S i a := by
    intro i a; unfold closureEulerDeriv; rw [dif_pos a.2]
  refine ⟨closureEulerDeriv S, fun i => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a ha
    rw [hFF] at ha ⊢
    rw [hD i ⟨a, ha⟩]
    refine (adjoinInclusionClosure_dense S).induction_on (p := fun z => eulerDerivExtension S i z ∈ S.FF0) ⟨a, ha⟩
      ((gaussFieldSetting_isClosed_baseField S).preimage (eulerDerivExtension_cont S i)) (fun w => ?_)
    rw [eulerDerivExtension_ι]; exact gaussRationalFunctionField_subset_FF0 S (eulerDerivOnAdjoin_mem S i w)
  · intro a ha b hb
    rw [hFF] at ha hb
    rw [hD i ⟨a, ha⟩, hD i ⟨b, hb⟩, hD i ⟨a + b, add_mem ha hb⟩]
    have key := (adjoinInclusionClosure_dense S).induction_on₂
      (p := fun u v => eulerDerivExtension S i (u + v) = eulerDerivExtension S i u + eulerDerivExtension S i v)
      (isClosed_eq ((eulerDerivExtension_cont S i).comp continuous_add)
        (((eulerDerivExtension_cont S i).comp continuous_fst).add ((eulerDerivExtension_cont S i).comp continuous_snd)))
      (fun w w' => by
        rw [show adjoinInclusionClosure S w + adjoinInclusionClosure S w' = adjoinInclusionClosure S (w + w') from rfl, eulerDerivExtension_ι, eulerDerivExtension_ι,
          eulerDerivExtension_ι, eulerDerivOnAdjoin_add])
      ⟨a, ha⟩ ⟨b, hb⟩
    exact key
  · intro a ha b hb
    rw [hFF] at ha hb
    rw [hD i ⟨a, ha⟩, hD i ⟨b, hb⟩, hD i ⟨a * b, mul_mem ha hb⟩]
    have key := (adjoinInclusionClosure_dense S).induction_on₂
      (p := fun u v => eulerDerivExtension S i (u * v) = (u : CC) * eulerDerivExtension S i v + (v : CC) * eulerDerivExtension S i u)
      (isClosed_eq ((eulerDerivExtension_cont S i).comp continuous_mul)
        (((continuous_subtype_val.comp continuous_fst).mul
          ((eulerDerivExtension_cont S i).comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_snd).mul
            ((eulerDerivExtension_cont S i).comp continuous_fst))))
      (fun w w' => by
        rw [show adjoinInclusionClosure S w * adjoinInclusionClosure S w' = adjoinInclusionClosure S (w * w') from rfl, eulerDerivExtension_ι, eulerDerivExtension_ι,
          eulerDerivExtension_ι, eulerDerivOnAdjoin_mul]
        rfl)
      ⟨a, ha⟩ ⟨b, hb⟩
    exact key
  · intro c hc
    have hcCy : c ∈ gaussRationalFunctionField S := Subfield.subset_closure (Or.inl hc)
    rw [hD i ⟨c, gaussRationalFunctionField_subset_FF0 S hcCy⟩, show (⟨c, gaussRationalFunctionField_subset_FF0 S hcCy⟩ : S.FF0) =
      adjoinInclusionClosure S ⟨c, hcCy⟩ from rfl, eulerDerivExtension_ι,
      eulerDerivOnAdjoin_spec S i ⟨c, hcCy⟩ (algebraMap _ _ (C ⟨c, hc⟩ : MvPolynomial (Fin S.g) S.C'))
        (by rw [ratFuncEmbedding_alg]; show MvPolynomial.eval₂ _ _ (C _) = c; rw [eval₂_C]; rfl)]
    unfold ratFuncEulerDeriv
    rw [fractionPartialDeriv_C, mul_zero, map_zero]
  · intro j
    have hyCy : S.y j ∈ gaussRationalFunctionField S := Subfield.subset_closure (Or.inr ⟨j, rfl⟩)
    rw [hD i ⟨S.y j, gaussRationalFunctionField_subset_FF0 S hyCy⟩, show (⟨S.y j, gaussRationalFunctionField_subset_FF0 S hyCy⟩ : S.FF0) =
      adjoinInclusionClosure S ⟨S.y j, hyCy⟩ from rfl, eulerDerivExtension_ι,
      eulerDerivOnAdjoin_spec S i ⟨S.y j, hyCy⟩ (algebraMap _ _ (X j : MvPolynomial (Fin S.g) S.C'))
        (by rw [ratFuncEmbedding_alg]; show MvPolynomial.eval₂ _ _ (X j) = _; rw [eval₂_X])]
    unfold ratFuncEulerDeriv
    rw [fractionPartialDeriv_X]
    split_ifs with h
    · subst h; rw [mul_one, ratFuncEmbedding_alg]; show MvPolynomial.eval₂ _ _ (X i) = _; rw [eval₂_X]
    · rw [mul_zero, map_zero]
  · refine ⟨1, fun a ha ha1 => ?_⟩
    rw [hD i ⟨a, ha⟩]
    have key := (adjoinInclusionClosure_dense S).induction_on (p := fun z => ‖eulerDerivExtension S i z‖ ≤ ‖(z : CC)‖) ⟨a, ha⟩
      (isClosed_le (eulerDerivExtension_cont S i).norm continuous_subtype_val.norm)
      (fun w => by rw [eulerDerivExtension_ι]; exact eulerDerivOnAdjoin_norm S i w)
    exact key.trans ha1

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end
