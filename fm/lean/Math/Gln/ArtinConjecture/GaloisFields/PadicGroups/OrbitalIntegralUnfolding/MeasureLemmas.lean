import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.ShearInvariance
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.UnitriangularEntries
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIdentity.RowMeasurePreserving
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.FourierInversion
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.InertUnfolding₂
open LocalCorrespondence LocalCorrespondence.LF

section gen
variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x)

instance borelSpace_field : BorelSpace x.K := ⟨rfl⟩

abbrev mu (ι : Type) [Fintype ι] : Measure (ι → x.K) := Measure.pi fun _ => D.dx

theorem haar' : D.dx.IsAddHaarMeasure := D.haar

attribute [local instance] LocalCorrespondence.Ms.haar

theorem measurePreserving_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    MeasurePreserving (fun (f : κ → x.K) i => f (e i)) (mu D κ) (mu D ι) := by
  have h := (measurePreserving_piCongrLeft (fun _ : κ => D.dx) e).symm
  convert h using 1
  funext f i
  rfl

theorem split {ι κ : Type} [Fintype ι] [Fintype κ] :
    MeasurePreserving (fun f : ι ⊕ κ → x.K => ((fun i => f (Sum.inl i)), fun j => f (Sum.inr j))) (mu D (ι ⊕ κ))
      ((mu D ι).prod (mu D κ)) :=
  measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ κ => D.dx)

theorem lcomm {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] (a : Measure α)
    (b : Measure β) (c : Measure γ) [SFinite a] [SFinite b] [SFinite c] :
    MeasurePreserving (fun p : α × (β × γ) => (p.2.1, (p.1, p.2.2))) (a.prod (b.prod c)) (b.prod (a.prod c)) :=
  (measurePreserving_prodAssoc b a c).comp ((Measure.measurePreserving_swap.prod (MeasurePreserving.id c)).comp
    ((measurePreserving_prodAssoc a b c).symm MeasurableEquiv.prodAssoc))

theorem pi_smul {ι V : Type} [Fintype ι] [MeasurableSpace V] (μ : Measure V) [SigmaFinite μ] (c : NNReal) :
    Measure.pi (fun _ : ι => c • μ) = c ^ Fintype.card ι • Measure.pi fun _ : ι => μ := by
  refine Measure.pi_eq fun s _ => ?_
  rw [Measure.smul_apply, Measure.pi_pi]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]
  norm_cast

theorem rows_mp {r : ℕ} (κ : Type) [Fintype κ] (M : x.G r) (t : Fin r × κ → x.K) :
    MeasurePreserving (fun (Z : Fin r × κ → x.K) p => (M.val *ᵥ fun i => Z (i, p.2)) p.1 + t p) (mu D (Fin r × κ))
      (‖M.val.det‖₊⁻¹ ^ Fintype.card κ • mu D (Fin r × κ)) ∧
    MeasurableEmbedding (fun (Z : Fin r × κ → x.K) p => (M.val *ᵥ fun i => Z (i, p.2)) p.1 + t p) := by
  have hM : IsUnit M.val.transpose.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
  let Mt : x.G r := Matrix.GeneralLinearGroup.mk'' M.val.transpose hM
  let c : NNReal := ‖M.val.det‖₊⁻¹
  have hone : MeasurePreserving (fun v : Fin r → x.K => M.val *ᵥ v) (mu D (Fin r)) (c • mu D (Fin r)) := by
    refine ⟨(continuous_const.matrix_mulVec continuous_id).measurable, ?_⟩
    have h := SymplecticTransfer.vec_map_vecMul (mu D (Fin r)) Mt
    have e : Mt.val = M.val.transpose := rfl
    rw [e, Matrix.det_transpose] at h
    simp only [Matrix.vecMul_transpose] at h
    rw [h, ENNReal.smul_def]
    congr 1
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
    rfl
  have hpi : MeasurePreserving (fun (w : κ → Fin r → x.K) j => M.val *ᵥ w j)
      (Measure.pi fun _ : κ => mu D (Fin r)) (c ^ Fintype.card κ • Measure.pi fun _ : κ => mu D (Fin r)) := by
    rw [← pi_smul]
    exact measurePreserving_pi _ _ fun _ => hone
  have hc := ArtinGaloisProofs.a5_x2.curry_mp D κ (Fin r)
  have hsw := measurePreserving_reindex D (Equiv.prodComm κ (Fin r))
  have hsw' := measurePreserving_reindex D (Equiv.prodComm (Fin r) κ)
  have hall : MeasurePreserving (fun (Z : Fin r × κ → x.K) p => (M.val *ᵥ fun i => Z (i, p.2)) p.1)
      (mu D (Fin r × κ)) (c ^ Fintype.card κ • mu D (Fin r × κ)) :=
    (hsw'.smul_measure _).comp (((hc.symm _).smul_measure _).comp (hpi.comp (hc.comp hsw)))
  have ht : MeasurePreserving (fun Z : Fin r × κ → x.K => Z + t) (mu D (Fin r × κ)) (mu D (Fin r × κ)) :=
    measurePreserving_add_right _ t
  let g : (Fin r × κ → x.K) → (Fin r × κ → x.K) := fun Z p => (M.val *ᵥ fun i => Z (i, p.2)) p.1 + t p
  have hg : MeasurePreserving g (mu D (Fin r × κ)) (c ^ Fintype.card κ • mu D (Fin r × κ)) :=
    (ht.smul_measure _).comp hall
  let N : Matrix (Fin r) (Fin r) x.K := (M⁻¹).val
  let E : (Fin r × κ → x.K) ≃ₜ (Fin r × κ → x.K) :=
    { toFun := g
      invFun := fun Z p => (N *ᵥ fun i => Z (i, p.2) - t (i, p.2)) p.1
      left_inv := fun Z => by
        funext p
        simp only [g, add_sub_cancel_right, Matrix.mulVec_mulVec, N, Units.inv_mul, Matrix.one_mulVec]
      right_inv := fun Z => by
        funext p
        simp only [g, Matrix.mulVec_mulVec, N, Units.mul_inv, Matrix.one_mulVec, sub_add_cancel]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨hg, E.toMeasurableEquiv.measurableEmbedding⟩

end gen

section tri
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : ArtinGalois.EllipticWhittakerLocal.QL G) {r : ℕ}
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL ArtinGaloisProofs.InertUnramifiedVector

theorem uK_apply_eq_ite (b : Tri r → Q.x.K) (i j : Fin r) :
    Q.uK b i j = if i = j then 1 else if h : i < j then b ⟨(i, j), h⟩ else 0 := rfl

theorem det_uK_eq_one (b : Tri r → Q.x.K) : (Q.uK b).det = 1 := by
  have ht : (Q.uK b).BlockTriangular id := fun i j (h : j < i) => by
    rw [uK_apply_eq_ite, if_neg h.ne', dif_neg h.not_gt]
  rw [det_of_upperTriangular ht]
  exact Finset.prod_eq_one fun i _ => by rw [uK_apply_eq_ite, if_pos rfl]

theorem continuous_uK : Continuous fun b : Tri r → Q.x.K => Q.uK b := by
  refine continuous_matrix fun i j => ?_
  simp only [uK_apply_eq_ite]
  split_ifs with h1 h2
  · exact continuous_const
  · exact continuous_apply _
  · exact continuous_const

theorem σ_mp : MeasurePreserving Q.σ Q.Dx.dx Q.Dx.dx := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  let e : Q.x.K ≃+ Q.x.K := Q.σ.toAddEquiv
  refine ⟨Q.cont.measurable, ?_⟩
  refine (SymplecticTransfer.map_eq_of_set Q.Dx.dx e Q.cont ?_ (B := Metric.closedBall (0 : Q.x.K) 1) ?_ ?_ ?_ (c := 1) ?_).trans
    (one_smul _ _)
  · have : (e.symm : Q.x.K → Q.x.K) = Q.σ := funext fun a => e.injective (by simp [e, σσ])
    rw [this]; exact Q.cont
  · exact measurableSet_closedBall
  · exact (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).measure_ne_zero _ ⟨0, by simp⟩
  · exact (isCompact_closedBall _ _).measure_lt_top.ne
  · rw [one_mul]; congr 1; ext a; simp [e, norm_σ]

def ui (b : Tri r → Q.x.K) (p : Tri r) : Q.x.K := ((Q.entrywiseConjugate (Q.uK b))⁻¹) p.1.1 p.1.2

theorem conjMatrix_unitriangular (b : Tri r → Q.x.K) : Q.entrywiseConjugate (Q.uK b) = Q.uK fun p => Q.σ (b p) := by
  ext i j
  rw [conjMatrix_apply, uK_apply_eq_ite, uK_apply_eq_ite]
  split_ifs <;> simp

theorem inv_tri (b : Tri r → Q.x.K) (i j : Fin r) :
    ((Q.uK b)⁻¹) i j = if i = j then 1 else if i < j then ((Q.uK b)⁻¹) i j else 0 := by
  have ht : (Q.uK b).BlockTriangular id := fun i j (h : j < i) => by
    rw [uK_apply_eq_ite, if_neg h.ne', dif_neg h.not_gt]
  have hu : IsUnit (Q.uK b).det := by rw [det_uK_eq_one]; exact isUnit_one
  have : Invertible (Q.uK b) := Matrix.invertibleOfIsUnitDet _ hu
  have ht' := Matrix.blockTriangular_inv_of_blockTriangular ht
  split_ifs with h1 h2
  · subst h1
    have e := congrFun (congrFun (Matrix.nonsing_inv_mul _ hu) i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at e
    · rw [uK_apply_eq_ite, if_pos rfl, mul_one, Matrix.one_apply_eq] at e; exact e
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [ht' h, zero_mul]
      · rw [ht h, mul_zero]
    · simp
  · rfl
  · exact ht' (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1))

theorem inv_loc : ∀ (L : ℕ) (a b : Tri r → Q.x.K) (i j : Fin r), j.val - i.val = L →
    (∀ q : Tri r, len q ≤ L → a q = b q) → ((Q.uK a)⁻¹) i j = ((Q.uK b)⁻¹) i j := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro a b i j hL h
    by_cases hij : i < j
    · have key : ∀ c : Tri r → Q.x.K, ((Q.uK c)⁻¹) i j = -∑ t ∈ Finset.univ.erase j, ((Q.uK c)⁻¹) i t * Q.uK c t j := by
        intro c
        have e := congrFun (congrFun (Matrix.nonsing_inv_mul (Q.uK c) (by rw [det_uK_eq_one]; exact isUnit_one)) i) j
        rw [Matrix.mul_apply, Matrix.one_apply_ne hij.ne, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          uK_apply_eq_ite, if_pos rfl, mul_one] at e
        linear_combination e
      rw [key, key]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have htj : t ≠ j := (Finset.mem_erase.1 ht).1
      rw [uK_apply_eq_ite, uK_apply_eq_ite, if_neg htj, if_neg htj]
      by_cases h1 : t < j
      · rw [dif_pos h1, dif_pos h1]
        rcases lt_trichotomy i t with h2 | h2 | h2
        · have := Fin.lt_def.1 h1; have := Fin.lt_def.1 h2
          rw [ih (t.val - i.val) (by omega) a b i t rfl (fun q hq => h q (by omega)),
            h ⟨(t, j), h1⟩ (by simp only [len]; omega)]
        · subst h2
          rw [inv_tri, inv_tri Q b, if_pos rfl, if_pos rfl, h ⟨(i, j), h1⟩ (by simp only [len]; omega)]
        · rw [inv_tri, inv_tri Q b, if_neg h2.ne', if_neg h2.not_gt, if_neg h2.ne', if_neg h2.not_gt]
          simp
      · simp [dif_neg h1]
    · rw [inv_tri, inv_tri Q b]
      simp [hij]

theorem measurePreserving_ui : MeasurePreserving (ui Q (r := r)) (mu Q.Dx (Tri r)) (mu Q.Dx (Tri r)) := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  let c : (Tri r → Q.x.K) → Tri r → Q.x.K := fun a p => a p - ((Q.uK fun q => -a q)⁻¹) p.1.1 p.1.2
  have hc : Continuous c := continuous_pi fun p => (continuous_apply p).sub (by
    have e : ∀ a : Tri r → Q.x.K, (Q.uK fun q => -a q)⁻¹ = (Q.uK fun q => -a q).adjugate := fun a => by
      rw [Matrix.inv_def, det_uK_eq_one, Ring.inverse_one, one_smul]
    simp only [e]
    exact (((continuous_uK Q).comp continuous_neg).matrix_adjugate).matrix_elem _ _)
  have hs : MeasurePreserving (fun (a : Tri r → Q.x.K) p => a p - c a p) (mu Q.Dx (Tri r)) (mu Q.Dx (Tri r)) := by
    refine shear Q.Dx.dx (len (n := r)) c hc fun a b p h => ?_
    obtain ⟨⟨i, j⟩, hij⟩ := p
    replace hij : i < j := hij
    have e : ∀ a' : Tri r → Q.x.K, c a' ⟨(i, j), hij⟩ =
        ∑ t ∈ Finset.univ.erase j, if ht : i < t ∧ t < j then
          ((Q.uK fun q => -a' q)⁻¹) i t * -a' ⟨(t, j), ht.2⟩ else 0 := by
      intro a'
      have e := congrFun (congrFun (Matrix.nonsing_inv_mul (Q.uK fun q => -a' q)
        (by rw [det_uK_eq_one]; exact isUnit_one)) i) j
      rw [Matrix.mul_apply, Matrix.one_apply_ne hij.ne, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        uK_apply_eq_ite, if_pos rfl, mul_one, ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.ne, Finset.mem_univ i⟩),
        uK_apply_eq_ite, if_neg hij.ne, dif_pos hij,
        show ((Q.uK fun q => -a' q)⁻¹) i i = 1 by rw [inv_tri, if_pos rfl], one_mul] at e
      show a' ⟨(i, j), hij⟩ - _ = _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.ne, Finset.mem_univ i⟩), dif_neg (by simp), zero_add]
      rw [← eq_neg_iff_add_eq_zero] at e
      rw [e, sub_neg_eq_add, ← add_assoc, add_neg_cancel, zero_add]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hti : t ≠ i := (Finset.mem_erase.1 ht).1
      have htj : t ≠ j := (Finset.mem_erase.1 (Finset.mem_erase.1 ht).2).1
      rw [uK_apply_eq_ite, if_neg htj]
      by_cases h1 : i < t ∧ t < j
      · rw [dif_pos h1, dif_pos h1.2]
      · rw [dif_neg h1]
        by_cases h2 : t < j
        · rw [dif_pos h2, inv_tri, if_neg (Ne.symm hti), if_neg (fun h3 => h1 ⟨h3, h2⟩), zero_mul]
        · rw [dif_neg h2, mul_zero]
    rw [e, e]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · have := Fin.lt_def.1 ht.1; have := Fin.lt_def.1 ht.2
      rw [inv_loc Q _ (fun q => -a q) (fun q => -b q) i t rfl fun q hq => by
        show -a q = -b q
        rw [h q (by simp only [len] at *; omega)], h ⟨(t, j), ht.2⟩ (by simp only [len]; omega)]
    · rfl
  have hn : MeasurePreserving (fun (b : Tri r → Q.x.K) p => -Q.σ (b p)) (mu Q.Dx (Tri r)) (mu Q.Dx (Tri r)) :=
    measurePreserving_pi _ _ fun _ => (Measure.measurePreserving_neg Q.Dx.dx).comp (σ_mp Q)
  convert hs.comp hn using 1
  funext b p
  simp only [Function.comp, c, ui, sub_sub_cancel, neg_neg, conjMatrix_unitriangular]

end tri

end ArtinGaloisProofs.InertUnfolding₂
