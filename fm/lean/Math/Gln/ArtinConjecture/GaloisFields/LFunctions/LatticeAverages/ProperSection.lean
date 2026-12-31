import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertMean
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.TestFunctionAverage
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.UnitriangularEntries
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.WhittakerOfAverage
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.InertUnramifiedVector (X P cAt cAt_spec cont_cAt X_rec X_inv deltaUnitriangular_apply det_deltaUnitriangular len σe σδ two_δ_ne)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n : ℕ}

theorem cAt_two (b : Q.y.K) : cAt Q (2 * Q.δv * Q.e.f b) = b := by
  apply Q.e.f.injective
  rw [cAt_spec, map_mul, map_mul, map_ofNat, σδ, σe]
  rw [show 2 * Q.δv * Q.e.f b + 2 * -Q.δv * Q.e.f b = 0 by ring, mul_zero, sub_zero,
    mul_div_cancel_left₀ _ (two_δ_ne Q)]

def T (M : Matrix (Fin n) (Fin n) Q.x.K) (b : Tri n → Q.y.K) (p : Tri n) : Q.y.K :=
  cAt Q (-(M p.1.1 p.1.2) - ∑ t ∈ Finset.Ioo p.1.1 p.1.2, Q.unipotentQuotientRepresentative b p.1.1 t * M t p.1.2)

theorem continuous_unipotentSection₃ : Continuous fun b : Tri n → Q.y.K => Q.unipotentQuotientRepresentative b := by
  refine continuous_matrix fun i j => ?_
  simp only [deltaUnitriangular_apply]
  split_ifs with h1 h2
  · exact continuous_const
  · exact continuous_const.mul (Q.e.cont.comp (continuous_apply _))
  · exact continuous_const

theorem T_self (b : Tri n → Q.y.K) : T Q (X Q b) b = b := by
  funext p
  have h := X_rec Q b p
  unfold T
  rw [show -(X Q b p.1.1 p.1.2) - ∑ t ∈ Finset.Ioo p.1.1 p.1.2, Q.unipotentQuotientRepresentative b p.1.1 t * X Q b t p.1.2 =
    2 * Q.δv * Q.e.f (b p) by unfold P at h; linear_combination -h, cAt_two]

theorem T_iter (b : Tri n → Q.y.K) : ∀ L : ℕ, ∀ p : Tri n, len p ≤ L → (T Q (X Q b))^[L] 0 p = b p := by
  intro L
  induction L with
  | zero =>
    intro p hp
    have := p.2
    simp only [len, Fin.lt_def] at *
    omega
  | succ L ih =>
    intro p hp
    rw [Function.iterate_succ_apply']
    conv_rhs => rw [← T_self Q b]
    generalize (T Q (X Q b))^[L] 0 = v at ih ⊢
    unfold T
    congr 2
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ioo.1 ht
    rw [deltaUnitriangular_apply, deltaUnitriangular_apply, if_neg h1.ne, if_neg h1.ne, dif_pos h1, dif_pos h1, ih _ (by
      simp only [len, Fin.lt_def] at *; omega)]

def rec' (M : Matrix (Fin n) (Fin n) Q.x.K) : Tri n → Q.y.K := (T Q M)^[n] 0

theorem rec_X (b : Tri n → Q.y.K) : rec' Q (X Q b) = b :=
  funext fun p => T_iter Q b n p (by unfold len; omega)

theorem cont_rec : Continuous (rec' Q (n := n)) := by
  have : ∀ L : ℕ, Continuous fun M : Matrix (Fin n) (Fin n) Q.x.K => (T Q M)^[L] 0 := by
    intro L
    induction L with
    | zero => exact continuous_const
    | succ L ih =>
      simp only [Function.iterate_succ_apply']
      refine continuous_pi fun p => cont_cAt Q _ ?_
      exact ((continuous_id.matrix_elem _ _).neg).sub (continuous_finsetSum _ fun t _ =>
        (((continuous_unipotentSection₃ Q).comp ih).matrix_elem _ _).mul (continuous_id.matrix_elem _ _))
  exact this n

theorem cont_act {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ)
    {A : Type} [TopologicalSpace A] (f : A → Matrix (Fin n) (Fin n) Q.x.K) (hf : Continuous f)
    (hd : ∀ a, IsUnit (f a).det) : Continuous fun a => Φ (Q.act 1 (f a)) := by
  obtain ⟨-, ⟨V, hV, hinv⟩, -, -⟩ := hΦ
  refine continuous_iff_continuousAt.2 fun a => ?_
  have h : ∀ᶠ a' in 𝓝 a, (f a)⁻¹ * f a' ∈ V :=
    (continuous_const.matrix_mul hf).continuousAt.preimage_mem_nhds (by
      show V ∈ 𝓝 ((f a)⁻¹ * f a)
      rwa [Matrix.nonsing_inv_mul _ (hd a)])
  refine (continuousAt_congr ?_).2 (continuousAt_const (y := Φ (Q.act 1 (f a))))
  filter_upwards [h] with a' ha'
  rw [← hinv (Q.act 1 (f a)) _ ha', ArtinGaloisProofs.TestFunctionAverage.act_mul, Matrix.mul_nonsing_inv_cancel_left _ _ (hd a)]

theorem continuous_conj_unipotentChar : Continuous fun b : Tri n → Q.y.K => conj (Q.inertBaseUnipotentCharacter b) := by
  refine Complex.continuous_conj.comp (continuous_subtype_val.comp (Q.Dy.cont.comp ?_))
  refine continuous_finsetSum _ fun p _ => ?_
  split_ifs
  · exact continuous_apply p
  · exact continuous_const

set_option synthInstance.maxSize 512 in
theorem whittaker_average_eq_integral_translate {r c : ℕ} (hc : r ≤ c) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) {K : Set (Fin r → Q.x.K)} (hK : IsCompact K) (hKm : MeasurableSet K)
    (φ : (Fin r → Q.x.K) → ℂ) (hφ : Continuous φ) (g : Q.x.G n) :
    Q.InertWhittakerOfTestFunction (fun s => ∫ z in K, φ z * Φ (Q.act s (Q.nUp n r c z)) ∂Measure.pi fun _ => Q.Dx.dx) g =
      ∫ z in K, φ z * LocalCorrespondence.ev (Q.InertWhittakerOfTestFunction Φ) (g.val * upperUnipotentColumn n r c z) ∂Measure.pi fun _ => Q.Dx.dx := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  have : BorelSpace Q.y.K := ⟨rfl⟩
  have : BorelSpace Q.x.K := ⟨rfl⟩
  have hN : ∀ z i j, Q.nUp n r c z i j =
      if i = j then 1 else if h : j.val = c ∧ i.val < r then z ⟨i.val, h.2⟩ else 0 := fun _ _ _ => rfl
  have hi := ArtinGaloisProofs.TestFunctionAverage.columnUnipotent_inv₂ hc _ hN
  have hct : Continuous (Q.nUp n r c) := ArtinGaloisProofs.TestFunctionAverage.continuous_columnUnipotent₆ _ hN
  have hg : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
  have hdz : ∀ z, IsUnit (g.val * Q.nUp n r c z).det := fun z => by
    rw [Matrix.det_mul]; exact hg.mul (Matrix.isUnit_det_of_right_inverse (hi z).2.1)
  have hev : ∀ z, LocalCorrespondence.ev (Q.InertWhittakerOfTestFunction Φ) (g.val * upperUnipotentColumn n r c z) =
      ∫ b : Tri n → Q.y.K, Φ (Q.act 1 (Q.unipotentQuotientRepresentative b * (g.val * Q.nUp n r c z))) * conj (Q.inertBaseUnipotentCharacter b)
        ∂Measure.pi fun _ => Q.Dy.dx := fun z => by
    have h0 : (g.val * Q.nUp n r c z).det ≠ 0 := (hdz z).ne_zero
    show LocalCorrespondence.ev (Q.InertWhittakerOfTestFunction Φ) (g.val * Q.nUp n r c z) = _
    rw [LocalCorrespondence.ev, dif_pos h0]
    rfl
  simp only [hev, QL.InertWhittakerOfTestFunction, ArtinGaloisProofs.TestFunctionAverage.act_mul, ← integral_const_mul, ← integral_mul_const]
  let f : (Tri n → Q.y.K) → (Fin r → Q.x.K) → ℂ := fun b z =>
    φ z * (Φ (Q.act 1 (Q.unipotentQuotientRepresentative b * (g.val * Q.nUp n r c z))) * conj (Q.inertBaseUnipotentCharacter b))
  have hf : Continuous (Function.uncurry f) := by
    refine (hφ.comp continuous_snd).mul (((cont_act Q hΦ _ ?_ fun a => ?_)).mul ((continuous_conj_unipotentChar Q).comp continuous_fst))
    · exact ((continuous_unipotentSection₃ Q).comp continuous_fst).matrix_mul (continuous_const.matrix_mul (hct.comp continuous_snd))
    · rw [Matrix.det_mul, det_deltaUnitriangular, one_mul]; exact hdz a.2
  obtain ⟨-, -, hcs, -⟩ := id hΦ
  let A : Set (Tri n → Q.y.K) := rec' Q '' ((fun q : Matrix (Fin n) (Fin n) Q.x.K × (Fin r → Q.x.K) =>
    g.val * Q.nUp n r c q.2 * q.1 * Q.entrywiseConjugate (Q.nUp n r c (-q.2) * (g⁻¹).val)) '' (tsupport Φ ×ˢ K))
  have hA : IsCompact A := by
    refine ((hcs.isCompact.prod hK).image ?_).image (cont_rec Q)
    exact ((continuous_const.matrix_mul (hct.comp continuous_snd)).matrix_mul continuous_fst).matrix_mul
      (((hct.comp continuous_snd.neg).matrix_mul continuous_const).matrix_map Q.cont)
  have hout : ∀ b, b ∉ A → ∀ z ∈ K, f b z = 0 := by
    intro b hb z hz
    by_contra hne
    have hs : Q.act 1 (Q.unipotentQuotientRepresentative b * (g.val * Q.nUp n r c z)) ∈ tsupport Φ :=
      subset_tsupport _ fun e => hne (by simp only [f, e, zero_mul, mul_zero])
    refine hb ⟨X Q b, ⟨(_, z), ⟨hs, hz⟩, ?_⟩, rec_X Q b⟩
    have e : Q.act (Q.act 1 (Q.unipotentQuotientRepresentative b * (g.val * Q.nUp n r c z))) (Q.nUp n r c (-z) * (g⁻¹).val) = X Q b := by
      rw [ArtinGaloisProofs.TestFunctionAverage.act_mul, Matrix.mul_assoc, Matrix.mul_assoc g.val, ← Matrix.mul_assoc (Q.nUp n r c z),
        (hi z).2.1, Matrix.one_mul, Units.mul_inv, Matrix.mul_one, QL.act, Matrix.mul_one, X_inv]
    rw [← e]
    simp only [QL.act]
    congr 2
    rw [Matrix.mul_inv_rev, (hi (-z)).1, neg_neg, ← Matrix.coe_units_inv, inv_inv]
  have hint : Integrable (Function.uncurry f) (((Measure.pi fun _ => Q.Dy.dx).restrict A).prod
      ((Measure.pi fun _ => Q.Dx.dx).restrict K)) := by
    have : SFinite (Measure.pi fun _ : Fin r => Q.Dx.dx) := inferInstance
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (hA.prod hK)
  calc _ = ∫ b in A, ∫ z in K, f b z ∂(Measure.pi fun _ => Q.Dx.dx) ∂(Measure.pi fun _ => Q.Dy.dx) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun b hb =>
          setIntegral_eq_zero_of_forall_eq_zero (hout b hb)]
        refine integral_congr_ae (Eventually.of_forall fun b => ?_)
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [f, mul_assoc]
    _ = ∫ z in K, ∫ b in A, f b z ∂(Measure.pi fun _ => Q.Dy.dx) ∂(Measure.pi fun _ => Q.Dx.dx) :=
        integral_integral_swap hint
    _ = _ := by
        refine setIntegral_congr_fun hKm fun z hz => ?_
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun b hb => hout b hb z hz]

end ArtinGaloisProofs.WhittakerOfAverage
