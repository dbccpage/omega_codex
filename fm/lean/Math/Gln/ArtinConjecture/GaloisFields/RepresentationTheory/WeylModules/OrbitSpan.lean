import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModules.TensorWithLowestVector
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowestWeightTensorModel
open ArtinGalois.Fam ArtinGaloisProofs.NormalizedDiagonalPreservesLattice ArtinGaloisProofs.CoefficientTransportOperators
variable {L : Type} [Field L] [CharZero L] {n m0 m : ℕ}

def ScaledStandardTensorFactors (v : TensorPowerDetModel L n m0) (d : Fin m0 → Fin n) : ∀ j, TensorModelFactor L n m0 j
  | .inl q => (Pi.single (d q) 1 : Fin n → L)
  | .inr _ => (co d v : L)

lemma tprod_scaledStandardTensorFactors (v : TensorPowerDetModel L n m0) (d : Fin m0 → Fin n) : PiTensorProduct.tprod L (ScaledStandardTensorFactors v d) = co d v • StandardTensor d := by
  refine ext_co fun K => ?_
  rw [co_tprod, map_smul, smul_eq_mul, StandardTensor, co_tprod]
  simp only [ScaledStandardTensorFactors, ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.StandardTensorFactors, mul_one]
  ring

lemma tprod_extend_scaledStandardTensorFactors (v : TensorPowerDetModel L n m0) (l : Fin n) (d : Fin m0 → Fin n) :
    PiTensorProduct.tprod L (extendPureTensor m l (ScaledStandardTensorFactors v d)) = co d v • StandardTensor (app m d l) := by
  refine ext_co fun K => ?_
  rw [co_tprod, map_smul, smul_eq_mul, StandardTensor, co_tprod]
  simp only [extendPureTensor, ScaledStandardTensorFactors, ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.StandardTensorFactors, mul_one]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases h : q.val < m0
  · simp [h, app]
  · simp [h, app]

lemma eq_sum_tprod_scaledStandardTensorFactors (v : TensorPowerDetModel L n m0) :
    v = ∑ i, PiTensorProduct.tprod L (ScaledStandardTensorFactors v ((Fintype.equivFin (Fin m0 → Fin n)).symm i)) := by
  rw [Equiv.sum_comp (Fintype.equivFin (Fin m0 → Fin n)).symm (fun d => PiTensorProduct.tprod L (ScaledStandardTensorFactors v d))]
  simp only [tprod_scaledStandardTensorFactors]
  exact expand v

lemma sum_tprod_extend_scaledStandardTensorFactors (v : TensorPowerDetModel L n m0) (l : Fin n) :
    ∑ i, PiTensorProduct.tprod L (extendPureTensor m l (ScaledStandardTensorFactors v ((Fintype.equivFin (Fin m0 → Fin n)).symm i))) = X L m l v := by
  rw [Equiv.sum_comp (Fintype.equivFin (Fin m0 → Fin n)).symm (fun d => PiTensorProduct.tprod L (extendPureTensor m l (ScaledStandardTensorFactors v d)))]
  simp only [tprod_extend_scaledStandardTensorFactors]
  simp [X, LinearMap.sum_apply]

def RGq (L : Type) [Field L] [CharZero L] (n : ℕ) : Set (GL (Fin n) L) :=
  {h | ∃ g' : Matrix (Fin n) (Fin n) ℚ, h.val = (Rat.castHom L).mapMatrix g'}

lemma Rt_tensorPowerDetRep {mm : ℕ} (k : ℕ) (h : GL (Fin n) L) (hh : h ∈ RGq L n) {x : TensorPowerDetModel L n mm} (hx : HasRationalCoords x) :
    HasRationalCoords (tensorPowerDetRep L n mm k h x) := by
  obtain ⟨g', hg⟩ := hh
  intro d
  rw [co_rep]
  have hdet : h.val.det = ((g'.det : ℚ) : L) := by rw [hg, ← RingHom.map_det]; rfl
  refine mul_mem ⟨g'.det ^ (-(k : ℤ)), by rw [hdet, map_zpow₀, eq_ratCast]⟩ (sum_mem fun d' _ => mul_mem (prod_mem fun q _ => ?_) (hx d'))
  exact ⟨g' (d q) (d' q), by rw [hg]; rfl⟩

def OrbitCoordinatePolynomial {mm : ℕ} (x : TensorPowerDetModel L n mm) (φ : Module.Dual L (TensorPowerDetModel L n mm)) : MvPolynomial (Fin n × Fin n) L :=
  ∑ d, MvPolynomial.C (φ (StandardTensor d)) * ∑ d', MvPolynomial.C (co d' x) * ∏ q, MvPolynomial.X (d q, d' q)

lemma apply_tensorPowerDetRep_eq_det_zpow_mul_eval {mm : ℕ} (k : ℕ) (x : TensorPowerDetModel L n mm) (φ : Module.Dual L (TensorPowerDetModel L n mm)) (h : GL (Fin n) L) :
    φ (tensorPowerDetRep L n mm k h x) = h.val.det ^ (-(k : ℤ)) * MvPolynomial.eval (fun ij => h.val ij.1 ij.2) (OrbitCoordinatePolynomial x φ) := by
  conv_lhs => rw [expand (tensorPowerDetRep L n mm k h x)]
  simp only [map_sum, map_smul, smul_eq_mul, co_rep, OrbitCoordinatePolynomial, map_mul, MvPolynomial.eval_C, map_prod,
    MvPolynomial.eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d' _ => ?_
  ring

def genericDetPolynomial₂ (L : Type) [Field L] (n : ℕ) : MvPolynomial (Fin n × Fin n) L :=
  Matrix.det (Matrix.of fun i j => (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) L))

lemma eval_genericDetPolynomial₂ (A : Matrix (Fin n) (Fin n) L) : MvPolynomial.eval (fun ij => A ij.1 ij.2) (genericDetPolynomial₂ L n) = A.det := by
  rw [genericDetPolynomial₂, RingHom.map_det]
  congr 1
  ext i j
  simp

lemma dense_gen {mm : ℕ} (k : ℕ) (x : TensorPowerDetModel L n mm) (g : GL (Fin n) L) :
    tensorPowerDetRep L n mm k g x ∈ Submodule.span L ((fun h => tensorPowerDetRep L n mm k h x) '' RGq L n) := by
  by_contra hn
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  set Q := OrbitCoordinatePolynomial x φ
  have hinf : (Set.range fun q : ℚ => (q : L)).Infinite :=
    Set.infinite_range_of_injective (fun a b e => by exact_mod_cast e)
  have hP : Q * genericDetPolynomial₂ L n = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range fun q : ℚ => (q : L)) (fun _ => hinf) fun y hy => ?_
    rw [map_zero]
    have hy' : ∀ ij, ∃ q : ℚ, (q : L) = y ij := fun ij => hy ij (Set.mem_univ _)
    choose r hr using hy'
    set A : Matrix (Fin n) (Fin n) L := (Rat.castHom L).mapMatrix (Matrix.of fun i j => r (i, j))
    have hyA : y = fun ij => A ij.1 ij.2 := by
      funext ij
      simp [A, hr]
    rw [hyA, map_mul, eval_genericDetPolynomial₂]
    by_cases hd : A.det = 0
    · rw [hd, mul_zero]
    · set h : GL (Fin n) L := Matrix.GeneralLinearGroup.mkOfDetNeZero A hd
      have hmem : φ (tensorPowerDetRep L n mm k h x) = 0 := by
        have : φ (tensorPowerDetRep L n mm k h x) ∈ (Submodule.span L ((fun h => tensorPowerDetRep L n mm k h x) '' RGq L n)).map φ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨h, ⟨_, rfl⟩, rfl⟩)
        rw [hφ0] at this
        exact this
      rw [apply_tensorPowerDetRep_eq_det_zpow_mul_eval] at hmem
      have hdh : h.val.det ≠ 0 := hd
      have : MvPolynomial.eval (fun ij => h.val ij.1 ij.2) Q = 0 := by
        rcases mul_eq_zero.1 hmem with h1 | h1
        · exact absurd h1 (zpow_ne_zero _ hdh)
        · exact h1
      rw [show (fun ij : Fin n × Fin n => A ij.1 ij.2) = fun ij => h.val ij.1 ij.2 from rfl, this, zero_mul]
  apply hφ
  rw [apply_tensorPowerDetRep_eq_det_zpow_mul_eval]
  have := congrArg (MvPolynomial.eval (fun ij : Fin n × Fin n => g.val ij.1 ij.2)) hP
  rw [map_mul, eval_genericDetPolynomial₂, map_zero] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · rw [h1, mul_zero]
  · exact absurd h1 (g.isUnit.map Matrix.detMonoidHom).ne_zero

def GLOrbitSpan {mm : ℕ} (k : ℕ) (x : TensorPowerDetModel L n mm) : Submodule L (TensorPowerDetModel L n mm) :=
  Submodule.span L (Set.range fun g : GL (Fin n) L => tensorPowerDetRep L n mm k g x)

lemma OS_eq_span_inter_rational {mm : ℕ} (k : ℕ) (x xq : TensorPowerDetModel L n mm) (μ : L) (hμ : μ ≠ 0) (hxq : HasRationalCoords xq) (hx : x = μ • xq) :
    GLOrbitSpan k x = Submodule.span L ((GLOrbitSpan k x : Set (TensorPowerDetModel L n mm)) ∩
      Submodule.span ℚ (TensorPowerLattice L n mm (algebraMap ℚ L).range : Set (TensorPowerDetModel L n mm))) := by
  subst hx
  refine le_antisymm ?_ (Submodule.span_le.2 fun y hy => hy.1)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, rfl⟩
  show tensorPowerDetRep L n mm k g (μ • xq) ∈ _
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ (dense_gen k xq g))
  rintro _ ⟨h, hh, rfl⟩
  refine ⟨?_, HasRationalCoords.mem (Rt_tensorPowerDetRep k h hh hxq)⟩
  have : tensorPowerDetRep L n mm k h xq = μ⁻¹ • tensorPowerDetRep L n mm k h (μ • xq) := by
    rw [map_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  show tensorPowerDetRep L n mm k h xq ∈ GLOrbitSpan k (μ • xq)
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)

lemma tensorPowerDetRep_mem_OS {mm : ℕ} (k : ℕ) (x : TensorPowerDetModel L n mm) (g : GL (Fin n) L) (y : TensorPowerDetModel L n mm) (hy : y ∈ GLOrbitSpan k x) :
    tensorPowerDetRep L n mm k g y ∈ GLOrbitSpan k x := by
  refine Submodule.span_induction (p := fun y _ => tensorPowerDetRep L n mm k g y ∈ GLOrbitSpan k x) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨h, rfl⟩
    rw [← Module.End.mul_apply, ← map_mul]
    exact Submodule.subset_span ⟨g * h, rfl⟩
  · simp
  · intro y z _ _ hy hz; rw [map_add]; exact add_mem hy hz
  · intro a y _ hy; rw [map_smul]; exact Submodule.smul_mem _ a hy

lemma self_mem_glOrbitSpan {mm : ℕ} (k : ℕ) (x : TensorPowerDetModel L n mm) : x ∈ GLOrbitSpan k x := by
  have : tensorPowerDetRep L n mm k 1 x ∈ GLOrbitSpan k x := Submodule.subset_span ⟨1, rfl⟩
  simpa using this

end ArtinGaloisProofs.LowestWeightTensorModel
