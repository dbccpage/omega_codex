import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.Reordering
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.CharacterContinuity

open NumberField Matrix
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open ArtinGalois.PrincipalSeriesJacquet
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesConstituent
variable {x : LocalCorrespondence.LF} {n : ℕ}

def lin (n : ℕ) : (⨂[ℂ] _i : Fin n, ℂ) ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofLinear (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ))
    (LinearMap.toSpanSingleton ℂ _ (PiTensorProduct.tprod ℂ fun _ : Fin n => (1 : ℂ)))
    (LinearMap.ext_ring (by simp))
    (PiTensorProduct.ext (MultilinearMap.ext fun a => by
      have := (PiTensorProduct.tprod ℂ (s := fun _ : Fin n => ℂ)).map_smul_univ a (fun _ => (1 : ℂ))
      simpa using this.symm))

theorem lin_map (a : Fin n → ℂ) (y : ⨂[ℂ] _i : Fin n, ℂ) :
    lin n (PiTensorProduct.map (fun i => a i • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) y) = (∏ i, a i) * lin n y := by
  have : (lin n).toLinearMap ∘ₗ PiTensorProduct.map (fun i => a i • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) =
      (∏ i, a i) • (lin n).toLinearMap := PiTensorProduct.ext (MultilinearMap.ext fun b => by
    simp [lin, Finset.prod_mul_distrib])
  exact LinearMap.congr_fun this y

theorem lin_chi (C : Fin n → (x.Kˣ →* ℂˣ)) (hC : ∀ i, IsOpen {z | C i z = 1}) (l : Fin n → x.G 1)
    (y : ⨂[ℂ] _i : Fin n, ℂ) :
    lin n (PiTensorProduct.map (fun i => (chi (C i) (hC i)).π (l i)) y) =
      (∏ i, (C i (GeneralLinearGroup.det (l i)) : ℂ)) * lin n y :=
  lin_map (fun i => (C i (GeneralLinearGroup.det (l i)) : ℂ)) y

def eb (n : ℕ) : (Σ _i : Fin n, Fin 1) ≃ Fin n where
  toFun p := p.1
  invFun a := ⟨a, 0⟩
  left_inv p := Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
  right_inv _ := rfl

theorem half_sum_sub_sum_eq (k : Fin n) : (∑ j ∈ Finset.univ.filter (fun j => k < j), ((1 : ℕ) : ℂ) -
    ∑ j ∈ Finset.univ.filter (fun j => j < k), ((1 : ℕ) : ℂ)) / 2 = ((n : ℂ) - 1 - 2 * (k.val : ℂ)) / 2 := by
  rw [Finset.sum_const, Finset.sum_const, Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio,
    Nat.sub_sub, Nat.cast_one, nsmul_one, nsmul_one, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  ring

theorem ind_ps (C : Fin n → (x.Kˣ →* ℂˣ)) (hC : ∀ i, IsOpen {z | C i z = 1}) (φ : x.G n → ⨂[ℂ] _i : Fin n, ℂ) :
    φ ∈ LocalCorrespondence.Ind (eb n) (fun i => chi (C i) (hC i)) 0 ↔
      IsOpen {k : x.G n | ∀ g, lin n (φ (g * k)) = lin n (φ g)} ∧
      ∀ b g : x.G n, b.val.BlockTriangular id → lin n (φ (b * g)) = wt C b * lin n (φ g) := by
  simp only [(lin n).injective.eq_iff]
  refine and_congr Iff.rfl ⟨fun h b g hb => ?_, fun h p l g hp hl => ?_⟩
  · have hd : ∀ i, b.val i i ≠ 0 := by
      have := b.det_ne_zero
      rw [Matrix.det_of_isUpperTriangular hb] at this
      exact fun i => (Finset.prod_ne_zero_iff.1 this) i (Finset.mem_univ _)
    rw [h b (fun i => GeneralLinearGroup.mkOfDetNeZero (Matrix.of fun _ _ => b.val i i) (by simpa using hd i)) g hb
      (fun i a c => by rfl)]
    erw [map_smul, lin_chi C hC, smul_eq_mul, ← mul_assoc, ← Finset.prod_mul_distrib]
    unfold wt
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.zero_apply, zero_add, half_sum_sub_sum_eq, mul_comm, cK, dif_pos (hd i)]
    congr 1
    · congr 2
      ext; simp
    · simp
  · apply (lin n).injective
    erw [h p g hp, map_smul, lin_chi C hC, smul_eq_mul, ← mul_assoc, ← Finset.prod_mul_distrib]
    unfold wt
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : p.val i i = (l i).val.det := (hl i 0 0).trans (Matrix.det_unique _).symm
    rw [Pi.zero_apply, zero_add, half_sum_sub_sum_eq, mul_comm, cK, e, dif_pos (l i).det_ne_zero]
    congr 3
    ext; rfl

theorem nil_one {V : LocalCorrespondence.WD x 1} : V.N = 0 := by
  obtain ⟨k, hk⟩ := V.nil
  have h := congrArg Matrix.det hk
  rw [Matrix.det_pow, Matrix.det_zero, Matrix.det_unique] at h
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default]
  exact eq_zero_of_pow_eq_zero h

theorem ess {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (c : x.Kˣ →* ℂˣ)
    (hc : IsOpen {z | c z = 1}) {t : ℝ} (ht : ∀ z : x.Kˣ, ‖(c z : ℂ)‖ = ‖(z : x.K)‖ ^ t) :
    (r x 1 (chi c hc)).IsEssentiallyDiscreteParameter t := by
  refine ⟨⟨1, 0, r x 1 (chi c hc), ⟨one_pos, fun S _ => ?_⟩, by norm_num, 1, ?_, fun w => ?_⟩, fun w => ?_⟩
  · rcases eq_or_ne S ⊥ with h | h
    · exact Or.inl h
    · obtain ⟨u, hu, h0⟩ := S.ne_bot_iff.1 h
      refine Or.inr (eq_top_iff.2 fun b _ => ?_)
      have h00 : u 0 ≠ 0 := fun q => h0 (funext fun i => by rw [Subsingleton.elim i 0, q]; rfl)
      have : b = (b 0 / u 0) • u := funext fun i => by rw [Subsingleton.elim i 0]; simp [h00]
      rw [this]; exact S.smul_mem _ hu
  · refine eq_top_iff.2 (le_trans ?_ (le_iSup _ 0))
    intro b _; exact ⟨b, by simp⟩
  · simp [LocalCorrespondence.LF.nrm]
  · rw [hL.2.2.cc x 1 (chi c hc) c (chi_cc c hc) w, ht, (hL.1 x).2.1 w]
    have hq : (0 : ℝ) < (x.q : ℝ) := Nat.cast_pos.2
      (Nat.pos_of_ne_zero fun e => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e))
    simp only [LocalCorrespondence.LF.nrm, Nat.cast_one, one_mul]
    rw [← Complex.ofReal_natCast x.q, Complex.norm_cpow_eq_rpow_re_of_pos hq, ← Real.rpow_intCast,
      ← Real.rpow_mul hq.le]
    simp

end ArtinGaloisProofs.PrincipalSeriesConstituent

open ArtinGaloisProofs.PrincipalSeriesConstituent in
theorem ArtinGalois.PrincipalSeriesJacquet.irreducibleMonodromyZero_holds : ArtinGalois.PrincipalSeriesJacquet.PrincipalSeriesMonodromyZero := by
  unfold ArtinGalois.PrincipalSeriesJacquet.PrincipalSeriesMonodromyZero
  intro a ε r hL x n σ C hcomp
  obtain ⟨W, h0, hl, hfac⟩ := hcomp
  obtain ⟨-, -, -, T, hT1, hT2, hT3⟩ := hfac 0
  simp only [Fin.castSucc_zero, h0] at hT2
  have hW : W (Fin.succ (0 : Fin 1)) = PS C := hl
  rw [hW] at hT1 hT2 hT3
  have hne : PS C ≠ ⊥ := fun e => by
    have nt : Nontrivial σ.V := (RegularReciprocity.WeilDeligneComparison₂.irred_of σ).1
    obtain ⟨y, hy⟩ := exists_ne (0 : σ.V)
    obtain ⟨f, hf, rfl⟩ := hT1.ge (Set.mem_univ y)
    exact hy ((hT2 f hf).2 (e ▸ hf))
  have hC : ∀ i, IsOpen {z | C i z = 1} := fun i => ker_open hne i
  choose t ht using fun i => expo (C i) (hC i)
  obtain ⟨s, hs⟩ : ∃ s : Equiv.Perm (Fin n), Antitone (t ∘ s) :=
    ⟨Tuple.sort fun i => -t i, fun i j h => neg_le_neg_iff.1 (Tuple.monotone_sort (fun i => -t i) h)⟩
  let σs : Fin n → LocalCorrespondence.Irr x 1 := fun i => chi (C i) (hC i)
  let L : (x.G n → ⨂[ℂ] _i : Fin n, ℂ) →ₗ[ℂ] (x.G n → ℂ) := (lin n).toLinearMap.compLeft (x.G n)
  have he : ∀ (i : Fin n) (u : Fin 1), eb n ⟨i, u⟩ = ((f1 n i).symm u).1 := fun _ _ => rfl
  have into : ∀ φ, φ ∈ LocalCorrespondence.Ind (eb n) σs 0 → L φ ∈ PS C := fun φ h => Submodule.subset_span ((ind_ps C hC φ).1 h)
  have key : ∀ φ, φ ∈ ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun i => AutomorphicRepresentationsGL.reidx (f1 n i) (σs i).rp) 0 → φ ∈ LocalCorrespondence.Ind (eb n) σs 0 :=
    fun φ h => (LocalCorrespondence.BlockQuotientDictionary.ind_eq (AutomorphicRepresentationsGL.borel n) σs (f1 n) (eb n) he 0 φ).2 h
  have gen : PS C ≤ Submodule.map L (ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun i => AutomorphicRepresentationsGL.reidx (f1 n i) (σs i).rp) 0) := by
    refine Submodule.span_le.2 fun f hf => ?_
    refine ⟨fun g => (lin n).symm (f g), (LocalCorrespondence.BlockQuotientDictionary.ind_eq (AutomorphicRepresentationsGL.borel n) σs (f1 n) (eb n) he 0 _).1
      ((ind_ps C hC _).2 ?_), funext fun g => ?_⟩
    · simp only [LinearEquiv.apply_symm_apply]
      exact hf
    exact (lin n).apply_symm_apply _
  have q := reorder (fun i => (σs i).rp) (fun i => chi_good _ _) σ ⟨σ.smooth, RegularReciprocity.WeilDeligneComparison₂.irred_of σ⟩ s (T ∘ₗ L)
    (eq_top_iff.2 fun y _ => by
      obtain ⟨f, hf, rfl⟩ := hT1.ge (Set.mem_univ y)
      obtain ⟨φ, hφ, rfl⟩ := gen hf
      exact ⟨φ, hφ, rfl⟩)
    (fun φ hφ h => funext fun g => (lin n).injective <| by
      have := (Submodule.mem_bot ℂ).1 ((hT2 _ (into φ (key φ hφ))).1 h)
      exact (congrFun this g).trans (map_zero _).symm)
    (fun g φ hφ => hT3 g _ (into φ (key φ hφ)))
  obtain ⟨-, j, hj, hN⟩ := hL.2.2.lang x n n (fun _ => 1) (fun i => σs (s i)) (t ∘ s) σ hs
    (fun i => ess hL _ _ (ht (s i)))
    (LocalCorrespondence.BlockQuotientDictionary.quo_to (AutomorphicRepresentationsGL.borel n) (fun i => σs (s i)) (f1 n) (eb n) he 0 σ q)
  have top : LinearMap.ker (r x n σ).N.mulVecLin = ⊤ := by
    refine eq_top_iff.2 (hj.ge.trans (iSup_le fun i => ?_))
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, (hN i).1, nil_one]
    simp
  refine Matrix.ext_iff_mulVec.2 fun y => ?_
  rw [Matrix.zero_mulVec]
  exact LinearMap.mem_ker.1 (top ▸ Submodule.mem_top : y ∈ LinearMap.ker (r x n σ).N.mulVecLin)
