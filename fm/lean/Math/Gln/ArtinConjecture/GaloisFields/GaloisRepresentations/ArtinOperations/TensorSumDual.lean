import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinOperations.KroneckerProducts
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Polynomial NumberField
noncomputable section
namespace ArtinGaloisProofs.ArtinFamilyOperations
open DworkFamily.St (Qb AbsGaloisRat Fld Gal)
open LocalCorrespondence (lf WD)

theorem rep_of_all {N : ℕ} (P : Multiset (ℤ × ℂ)) (hc : P.card = N)
    (h : ∀ a ∈ P, a = ((0 : ℤ), (0 : ℂ))) : P = Multiset.replicate N ((0 : ℤ), (0 : ℂ)) :=
  Multiset.eq_replicate.2 ⟨hc, h⟩

theorem exists_artinRep_of_tensor (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (F : Fld) [NumberField F] (n m : ℕ) (ρ : AbsGaloisRat → GL (Fin n) ℂ)
    (ρ' : AbsGaloisRat → GL (Fin m) ℂ) (A A' η : ArtinGalois.Par.Fam F) (hρ : ArtinGalois.Aut.ArtinRep F ρ) (hρ' : ArtinGalois.Aut.ArtinRep F ρ')
    (hA : ArtinGalois.Par.OfArtin F ρ A) (hA' : ArtinGalois.Par.OfArtin F ρ' A') (hT : ArtinGalois.Par.IsTensorFamily₃ A A' η) :
    ∃ ρ₀ : AbsGaloisRat → GL (Fin η.n) ℂ, ArtinGalois.Aut.ArtinRep F ρ₀ ∧ ArtinGalois.Par.OfArtin F ρ₀ η := by
  have hN : η.n = n * m := by rw [((hR.2.1 F A A' η).1 hT), hA.1, hA'.1]
  let e : Fin n × Fin m ≃ Fin η.n := finProdFinEquiv.trans (finCongr hN.symm)
  let ρ₀ : AbsGaloisRat → GL (Fin η.n) ℂ := fun g => reU e (kroneckerGL (ρ g) (ρ' g))
  have hval : ∀ g, (ρ₀ g).val = Matrix.reindex e e (Matrix.kroneckerMap (· * ·) (ρ g).val (ρ' g).val) :=
    fun g => val_reindex_generalLinear e _
  have hρ₀ : ArtinGalois.Aut.ArtinRep F ρ₀ := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · simp only [ρ₀, hρ.1 a ha b hb, hρ'.1 a ha b hb, kroneckerGL_mul, map_mul]
    · simp only [hval]
      exact cont_re e (cont_kron hρ.2 hρ'.2)
  have htr : ∀ g, (ρ₀ g).val.trace = (ρ g).val.trace * (ρ' g).val.trace := fun g => by
    rw [hval, trace_reindex, Matrix.trace_kronecker]
  refine ⟨ρ₀, hρ₀, rfl, ?_, ?_, ?_⟩
  · intro v i hi
    obtain ⟨hN1, ht1⟩ := hA.2.1 v i hi
    obtain ⟨hN2, ht2⟩ := hA'.2.1 v i hi
    refine ⟨tensor_monodromy_eq_zero₂ (hT.1 v) hN1 hN2, fun w g hg => ?_⟩
    have := congrFun (hR.2.2.2.1 _ _ _ _ _ _ _ (hT.1 v)) w
    rw [this, Pi.mul_apply, ht1 w g hg, ht2 w g hg, htr]
  · intro w hw c j hc hcj hwj
    rw [hT.2.1 w hw, hA.2.2.1 w hw c j hc hcj hwj, hA'.2.2.1 w hw c j hc hcj hwj]
    have hS := charpoly_root_eq_one_or_neg_one _ (rho_inv hρ hc hcj)
    have hT' := charpoly_root_eq_one_or_neg_one _ (rho_inv hρ' hc hcj)
    have h0 := charpoly_root_eq_one_or_neg_one _ (rho_inv hρ₀ hc hcj)
    change ArtinGalois.Par.tensorReal (Multiset.map f0 _) (Multiset.map f0 _) = Multiset.map f0 _
    rw [tensor_real_sign_parameter _ _ hS hT']
    congr 1
    refine multiset_sign_eq_of_card_of_sum _ _ (bind_mul_eq_one_or_neg_one _ _ hS hT') h0 ?_ ?_
    · rw [prod_card, roots_card, roots_card, roots_card, hN]
    · rw [prod_sum, roots_sum, roots_sum, roots_sum, htr]
  · intro w hw
    refine rep_of_all _ (η.dimC w hw) fun a ha => ?_
    rw [hT.2.2 w hw, hA.2.2.2 w hw, hA'.2.2.2 w hw] at ha
    simp only [ArtinGalois.Par.tensorComplex, Multiset.mem_bind, Multiset.mem_map, Multiset.mem_replicate] at ha
    obtain ⟨b, ⟨-, rfl⟩, c, ⟨-, rfl⟩, rfl⟩ := ha
    simp

theorem isSum_fin2 {x : LocalCorrespondence.LF} {n : ℕ} {d : Bool → ℕ} {V : ∀ b, WD x (d b)} {s : Bool → ℂ} {U : WD x n}
    (h : WD.IsSum V s U) : WD.IsSum (fun i : Fin 2 => V (finTwoEquiv i)) (fun i => s (finTwoEquiv i)) U := by
  obtain ⟨hn, j, hsup, hj⟩ := h
  refine ⟨?_, fun i => j (finTwoEquiv i), ?_, fun i => hj (finTwoEquiv i)⟩
  · rw [hn]; exact (Fintype.sum_equiv finTwoEquiv _ _ (fun _ => rfl)).symm
  · rw [← hsup]; exact finTwoEquiv.iSup_comp (g := fun b => LinearMap.range (j b).mulVecLin)

theorem nrm_zero {x : LocalCorrespondence.LF} (w : x.W) : LocalCorrespondence.LF.nrm 0 w = 1 := by simp [LocalCorrespondence.LF.nrm]

theorem add_case (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (F : Fld) [NumberField F] (n m : ℕ) (ρ : AbsGaloisRat → GL (Fin n) ℂ)
    (ρ' : AbsGaloisRat → GL (Fin m) ℂ) (A A' η : ArtinGalois.Par.Fam F) (hρ : ArtinGalois.Aut.ArtinRep F ρ) (hρ' : ArtinGalois.Aut.ArtinRep F ρ')
    (hA : ArtinGalois.Par.OfArtin F ρ A) (hA' : ArtinGalois.Par.OfArtin F ρ' A') (hT : ArtinGalois.Par.Add A A' η) :
    ∃ ρ₀ : AbsGaloisRat → GL (Fin η.n) ℂ, ArtinGalois.Aut.ArtinRep F ρ₀ ∧ ArtinGalois.Par.OfArtin F ρ₀ η := by
  have hN : η.n = n + m := by rw [((hR.2.1 F A A' η).2 hT), hA.1, hA'.1]
  let e : Fin n ⊕ Fin m ≃ Fin η.n := finSumFinEquiv.trans (finCongr hN.symm)
  let ρ₀ : AbsGaloisRat → GL (Fin η.n) ℂ := fun g => reU e (blockU (ρ g) (ρ' g))
  have hval : ∀ g, (ρ₀ g).val = Matrix.reindex e e (Matrix.fromBlocks (ρ g).val 0 0 (ρ' g).val) :=
    fun g => val_reindex_generalLinear e _
  have hρ₀ : ArtinGalois.Aut.ArtinRep F ρ₀ := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · simp only [ρ₀, hρ.1 a ha b hb, hρ'.1 a ha b hb, blockU_mul, map_mul]
    · simp only [hval]
      have hc : Continuous fun p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin m) (Fin m) ℂ =>
          Matrix.fromBlocks p.1 0 0 p.2 :=
        continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd
      exact cont_re e (hc.comp_continuousOn (hρ.2.prodMk hρ'.2))
  have hroots : ∀ g, (ρ₀ g).val.charpoly.roots = (ρ g).val.charpoly.roots + (ρ' g).val.charpoly.roots :=
    fun g => by rw [hval, Matrix.charpoly_reindex, roots_block]
  have htr : ∀ g, (ρ₀ g).val.trace = (ρ g).val.trace + (ρ' g).val.trace := fun g => by
    rw [← roots_sum, hroots, Multiset.sum_add, roots_sum, roots_sum]
  refine ⟨ρ₀, hρ₀, rfl, ?_, ?_, ?_⟩
  · intro v i hi
    obtain ⟨hN1, ht1⟩ := hA.2.1 v i hi
    obtain ⟨hN2, ht2⟩ := hA'.2.1 v i hi
    refine ⟨sum_N (hT.1 v) (fun b => by cases b <;> simpa), fun w g hg => ?_⟩
    have := congrFun (hR.2.2.1 _ _ _ _ _ _ _ (isSum_fin2 (hT.1 v))).2 w
    rw [this, htr]
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.mul_apply]
    show (A'.fin v).tr w * LocalCorrespondence.LF.nrm 0 w + (A.fin v).tr w * LocalCorrespondence.LF.nrm 0 w = _
    rw [nrm_zero, mul_one, mul_one, ht1 w g hg, ht2 w g hg, add_comm]
  · intro w hw c j hc hcj hwj
    rw [hT.2.1 w hw, hA.2.2.1 w hw c j hc hcj hwj, hA'.2.2.1 w hw c j hc hcj hwj, ← Multiset.map_add, hroots]
  · intro w hw
    refine rep_of_all _ (η.dimC w hw) fun a ha => ?_
    rw [hT.2.2 w hw, hA.2.2.2 w hw, hA'.2.2.2 w hw] at ha
    simp only [Multiset.mem_add, Multiset.mem_replicate] at ha
    rcases ha with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h

section dual
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def transposeGL₂ (a : GL ι ℂ) : GL ι ℂ where
  val := Matrix.transpose a.val
  inv := Matrix.transpose (a⁻¹).val
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

theorem transposeGL_mul (a b : GL ι ℂ) : transposeGL₂ (a * b) = transposeGL₂ b * transposeGL₂ a :=
  Units.ext (by simp [transposeGL₂, Matrix.transpose_mul])
end dual

theorem dual_real_sign_parameter (S : Multiset ℂ) : ArtinGalois.Par.dualReal (S.map f0) = S.map f0 := by
  show (S.map f0).map (fun (a : SymmetricPowerDeduction.RI × ℝ) => (SymmetricPowerDeduction.RI.dual a.1, -a.2)) = _
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun z _ => by simp [f0, SymmetricPowerDeduction.RI.dual]

theorem dual_case (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (F : Fld) [NumberField F] (n : ℕ) (ρ : AbsGaloisRat → GL (Fin n) ℂ)
    (A η : ArtinGalois.Par.Fam F) (hρ : ArtinGalois.Aut.ArtinRep F ρ) (hA : ArtinGalois.Par.OfArtin F ρ A) (hD : ArtinGalois.Par.Dual A η) :
    ∃ ρ₀ : AbsGaloisRat → GL (Fin η.n) ℂ, ArtinGalois.Aut.ArtinRep F ρ₀ ∧ ArtinGalois.Par.OfArtin F ρ₀ η := by
  obtain ⟨h, hfin, hre, hco⟩ := hD
  have hN : n = η.n := hA.1.symm.trans h
  let e : Fin n ≃ Fin η.n := finCongr hN
  let ρ₀ : AbsGaloisRat → GL (Fin η.n) ℂ := fun g => reU e (transposeGL₂ (ρ g⁻¹))
  have hval : ∀ g, (ρ₀ g).val = Matrix.reindex e e (Matrix.transpose (ρ g⁻¹).val) := fun g => val_reindex_generalLinear e _
  have hρ₀ : ArtinGalois.Aut.ArtinRep F ρ₀ := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · simp only [ρ₀, mul_inv_rev, hρ.1 b⁻¹ (inv_mem hb) a⁻¹ (inv_mem ha), transposeGL_mul, map_mul]
    · simp only [hval]
      exact cont_re e ((continuous_id.matrix_transpose).comp_continuousOn
        (hρ.2.comp continuous_inv.continuousOn fun g hg => inv_mem hg))
  have hroots : ∀ g, (ρ₀ g).val.charpoly.roots = (ρ g⁻¹).val.charpoly.roots := fun g => by
    rw [hval, Matrix.charpoly_reindex, Matrix.charpoly_transpose]
  have htr : ∀ g, (ρ₀ g).val.trace = (ρ g⁻¹).val.trace := fun g => by
    rw [← roots_sum, hroots, roots_sum]
  refine ⟨ρ₀, hρ₀, rfl, ?_, ?_, ?_⟩
  · intro v i hi
    obtain ⟨hN1, ht1⟩ := hA.2.1 v i hi
    refine ⟨dual_N (hfin v) ((cast_N h _).2 hN1), fun w g hg => ?_⟩
    rw [hR.2.2.2.2.1 _ _ _ _ (hfin v) w, cast_tr, ht1 w⁻¹ g⁻¹ (img_inv hg), htr]
  · intro w hw c j hc hcj hwj
    have hc' : c⁻¹ = c := inv_eq_of_mul_eq_one_right (cc_sq hcj)
    rw [hre w hw, hA.2.2.1 w hw c j hc hcj hwj, hroots, hc']
    exact dual_real_sign_parameter _
  · intro w hw
    refine rep_of_all _ (η.dimC w hw) fun a ha => ?_
    rw [hco w hw, hA.2.2.2 w hw] at ha
    simp only [ArtinGalois.Par.dualComplex, Multiset.map_replicate, Multiset.mem_replicate] at ha
    rw [ha.2]; simp

theorem clause3 (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (F : Fld) [NumberField F] (n : ℕ) (ρ : AbsGaloisRat → GL (Fin n) ℂ) (m : ℕ)
    (ρ' : AbsGaloisRat → GL (Fin m) ℂ) (A A' η : ArtinGalois.Par.Fam F) (hρ : ArtinGalois.Aut.ArtinRep F ρ) (hρ' : ArtinGalois.Aut.ArtinRep F ρ')
    (hA : ArtinGalois.Par.OfArtin F ρ A) (hA' : ArtinGalois.Par.OfArtin F ρ' A')
    (h : ArtinGalois.Par.IsTensorFamily₃ A A' η ∨ ArtinGalois.Par.Add A A' η ∨ ArtinGalois.Par.Dual A η) :
    ∃ ρ₀ : AbsGaloisRat → GL (Fin η.n) ℂ, ArtinGalois.Aut.ArtinRep F ρ₀ ∧ ArtinGalois.Par.OfArtin F ρ₀ η := by
  rcases h with h | h | h
  · exact exists_artinRep_of_tensor hR F n m ρ ρ' A A' η hρ hρ' hA hA' h
  · exact add_case hR F n m ρ ρ' A A' η hρ hρ' hA hA' h
  · exact dual_case hR F n ρ A η hρ hA h

end ArtinGaloisProofs.ArtinFamilyOperations
