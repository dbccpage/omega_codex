import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnipotentFourier.BlockForm
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5x_xs2
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

theorem unitriangular_continuous {n : ℕ} : Continuous fun b : QL.Tri n → Q.x.K => Q.uT b := by
  refine continuous_matrix fun i j => ?_
  simp only [QS.uT, of_apply]
  by_cases e : i = j
  · simp only [if_pos e]; exact continuous_const
  · simp only [if_neg e]
    by_cases l : i < j
    · simp only [dif_pos l]; exact continuous_apply _
    · simp only [dif_neg l]; exact continuous_const

theorem continuous_conj_unitriangularCharacter {n : ℕ} : Continuous fun b : QL.Tri n → Q.x.K => conj (Q.splitUnipotentCharacter b) := by
  refine Complex.continuous_conj.comp (continuous_subtype_val.comp (Q.D.cont.comp ?_))
  refine continuous_finsetSum _ fun p _ => ?_
  split_ifs
  · exact continuous_apply p
  · exact continuous_const

theorem test_int {n : ℕ} (hn : 0 < n) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hT : Q.Test ω Φ) (L M : Matrix (Fin n) (Fin n) Q.x.K) (hL : L.det ≠ 0) (hM : M.det ≠ 0) :
    Integrable (fun b : QL.Tri n → Q.x.K => Φ (L⁻¹ * (Q.uT b)⁻¹ * M) * conj (Q.splitUnipotentCharacter b))
      (Measure.pi fun _ => Q.splitQuotientMeasure) := by
  obtain ⟨⟨V, hV, hV'⟩, ⟨C, hC, hCu, hC'⟩, -⟩ := hT
  set s := fun b : QL.Tri n → Q.x.K => L⁻¹ * (Q.uT b)⁻¹ * M
  have sd : ∀ b, IsUnit (s b).det := fun b => by
    simp [s, det_mul, det_nonsing_inv, det_unitriangular_eq_one₂ Q b, Ring.inverse_eq_inv', hL, hM]
  have sc : Continuous s := by
    have e : ∀ b : QL.Tri n → Q.x.K, (Q.uT b)⁻¹ = (Q.uT b).adjugate := fun b => by
      rw [Matrix.inv_def, det_unitriangular_eq_one₂ Q b, Ring.inverse_one, one_smul]
    simp only [s, e]
    exact (continuous_const.mul (unitriangular_continuous Q).matrix_adjugate).mul continuous_const
  have fc : Continuous (fun b => Φ (s b)) := by
    refine continuous_iff_continuousAt.2 fun b₀ => ?_
    have h : Tendsto (fun b => (s b₀)⁻¹ * s b) (𝓝 b₀) (𝓝 1) := by
      simpa [Matrix.nonsing_inv_mul _ (sd b₀)] using ((continuous_const.matrix_mul sc).tendsto b₀ :
        Tendsto (fun b => (s b₀)⁻¹ * s b) _ _)
    refine ContinuousAt.congr (f := fun _ => Φ (s b₀)) continuousAt_const ?_
    filter_upwards [h hV] with b hb
    have e := hV' (s b₀) 1 ((s b₀)⁻¹ * s b) (mem_of_mem_nhds hV) hb (by simp)
      (by rw [det_mul]; exact (Matrix.isUnit_nonsing_inv_det _ (sd b₀)).mul (sd b))
    rw [inv_one, one_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (sd b₀), one_mul] at e
    exact e.symm
  let R := fun t : Matrix (Fin n) (Fin n) Q.x.K => M * t⁻¹ * L⁻¹
  have hR : ContinuousOn R C := by
    have : ContinuousOn (fun t : Matrix (Fin n) (Fin n) Q.x.K => t⁻¹) C := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact ((continuous_id.matrix_det.continuousOn).inv₀ fun t ht => (hCu t ht).ne_zero).smul
        continuous_id.matrix_adjugate.continuousOn
    exact (continuousOn_const.mul this).mul continuousOn_const
  let z : Fin n := ⟨0, hn⟩
  set C' := C ∩ R ⁻¹' {N | ∀ i j, (j < i → N i j = 0) ∧ N i i = N z z}
  have hC'c : IsCompact C' := by
    refine hC.of_isClosed_subset (hR.preimage_isClosed_of_isClosed hC.isClosed ?_) Set.inter_subset_left
    simp only [Set.ofPred_forall, Set.ofPred_and]
    refine isClosed_iInter fun i => isClosed_iInter fun j => IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun _ => isClosed_eq (continuous_id.matrix_elem i j) continuous_const
    · exact isClosed_eq (continuous_id.matrix_elem i i) (continuous_id.matrix_elem z z)
  have hz : ∀ t ∈ C', R t z z ≠ 0 := by
    rintro t ⟨ht, h⟩ e
    have d : (R t).det = 0 := by
      rw [det_of_isUpperTriangular fun i j hij => (h i j).1 hij]
      exact Finset.prod_eq_zero (Finset.mem_univ z) e
    simp [R, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', hL, hM, (hCu t ht).ne_zero] at d
  let co := fun t : Matrix (Fin n) (Fin n) Q.x.K => fun p : QL.Tri n => (R t z z)⁻¹ * R t p.1.1 p.1.2
  have hco : ContinuousOn co C' := continuousOn_pi.2 fun p => by
    have h' := hR.mono (Set.inter_subset_left : C' ⊆ C)
    exact (((continuous_id.matrix_elem z z).comp_continuousOn h').inv₀ hz).mul
      ((continuous_id.matrix_elem p.1.1 p.1.2).comp_continuousOn h')
  refine (fc.mul (continuous_conj_unitriangularCharacter Q)).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_right (HasCompactSupport.of_support_subset_isCompact (hC'c.image_of_continuousOn hco) ?_))
  intro b hb
  obtain ⟨-, u, hu⟩ := hC' (s b) hb
  have hR' : R (u • s b) = (u : Q.x.K)⁻¹ • Q.uT b := by
    have e : (s b)⁻¹ = M⁻¹ * Q.uT b * L := by
      simp only [s]
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hL),
        Matrix.nonsing_inv_nonsing_inv _ (by rw [det_unitriangular_eq_one₂]; exact isUnit_one), Matrix.mul_assoc]
    have e' : (u • s b)⁻¹ = (u : Q.x.K)⁻¹ • (s b)⁻¹ := by
      rw [Matrix.inv_smul' _ u (sd b)]; simp [Units.smul_def]
    simp only [R, e', e, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM), one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hL), mul_one]
  refine ⟨u • s b, ⟨hu, fun i j => ⟨fun l => ?_, ?_⟩⟩, ?_⟩
  · simp [hR', QS.uT, l.ne', l.not_gt]
  · simp [hR', QS.uT]
  · funext p
    simp [co, hR', QS.uT, p.2.ne, p.2]

variable {n r : ℕ} (h : r ≤ n)

theorem asm_mp : MeasurePreserving
    (fun q : (QL.Tri r → Q.x.K) × ((Fin (n - r) × Fin r → Q.x.K) × (QL.Tri (n - r) → Q.x.K)) => asm h q.1 q.2.1 q.2.2)
    ((Measure.pi fun _ => Q.splitQuotientMeasure).prod ((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Measure.pi fun _ => Q.splitQuotientMeasure)))
    (Measure.pi fun _ => Q.splitQuotientMeasure) := by
  have h2 := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : (Fin (n - r) × Fin r) ⊕ QL.Tri (n - r) => Q.x.K)
    (fun _ => Q.splitQuotientMeasure)
  have h3 := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : T3 n r => Q.x.K) (fun _ => Q.splitQuotientMeasure)
  have h4 := measurePreserving_piCongrLeft (α := fun _ : QL.Tri n => Q.x.K) (fun _ => Q.splitQuotientMeasure) (sg h)
  convert h4.comp (h3.comp ((MeasurePreserving.id (Measure.pi fun _ : QL.Tri r => Q.splitQuotientMeasure)).prod h2)) using 1
  funext q t
  obtain ⟨t, rfl⟩ := (sg h).surjective t
  refine (assemble_threeBlockIndex h q.1 q.2.1 q.2.2 t).trans ?_
  simp only [Function.comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rcases t with t | t | t <;> rfl

def adj {m : ℕ} (b : QL.Tri m → Q.x.K) : Q.x.K := ∑ p : QL.Tri m, if p.1.1.val + 1 = p.1.2.val then b p else 0

theorem adj_asm (hr : 0 < r) (hR : 0 < n - r) (a : QL.Tri r → Q.x.K) (Y : Fin (n - r) × Fin r → Q.x.K)
    (p : QL.Tri (n - r) → Q.x.K) :
    adj Q (asm h a Y p) = adj Q a + (Y (⟨n - r - 1, by omega⟩, ⟨0, hr⟩) + adj Q p) := by
  unfold adj
  rw [← (sg h).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have e : ∀ t, sg h t = sgF h t := fun _ => rfl
  simp only [e, assemble_threeBlockIndex, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · refine Finset.sum_congr rfl fun q _ => if_congr ?_ rfl rfl
    simp only [sgF, E2l]
    omega
  congr 1
  · rw [Finset.sum_eq_single (⟨n - r - 1, by omega⟩, ⟨0, hr⟩)]
    · rw [if_pos]
      simp only [sgF, E2l, E2r]
      omega
    · intro q _ hq
      rw [if_neg]
      intro c
      simp only [sgF, E2l, E2r] at c
      have := q.1.isLt
      exact hq (Prod.ext (Fin.ext (by simp only []; omega)) (Fin.ext (by simp only []; omega)))
    · exact fun c => absurd (Finset.mem_univ _) c

theorem low_col {R : ℕ} (hr : 0 < r) (a : QL.Tri r → Q.x.K) (X : Fin R × Fin r → Q.y.K) (i : Fin R) :
    low Q a X (i, ⟨0, hr⟩) = -phi Q (X (i, ⟨0, hr⟩)) := by
  have e : ∀ c : Fin r, c ≠ ⟨0, hr⟩ → Q.uT a c ⟨0, hr⟩ = 0 := fun c hc => by
    simp only [QS.uT, of_apply, if_neg hc]
    rw [dif_neg fun l : c < ⟨0, hr⟩ => Nat.not_lt_zero _ l]
  simp only [low, Matrix.mul_apply, of_apply]
  rw [Finset.sum_eq_single ⟨0, hr⟩ (fun c _ hc => by rw [e c hc, mul_zero]) (by simp)]
  simp [QS.uT]

end ArtinGaloisProofs.a5x_xs2
