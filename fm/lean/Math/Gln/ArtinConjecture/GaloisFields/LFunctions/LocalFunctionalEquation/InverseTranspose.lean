import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.ZetaIntegral
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalRankinSelbergIntegrals
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF}

instance koC (m : ℕ) : CompactSpace (RamanujanSelberg.KO x.v m) := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.compactSpace_localIntegralGL
instance koB (m : ℕ) : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩
instance koW (m : ℕ) : WeaklyLocallyCompactSpace (RamanujanSelberg.KO x.v m) :=
  ⟨fun _ => ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
instance koT (m : ℕ) : T2Space (RamanujanSelberg.KO x.v m) := inferInstance
instance koR (m : ℕ) : R1Space (RamanujanSelberg.KO x.v m) := T2Space.r1Space
instance koL (m : ℕ) : LocallyCompactSpace (RamanujanSelberg.KO x.v m) := WeaklyLocallyCompactSpace.locallyCompactSpace

theorem inverseTranspose_mem_glIntegers {m : ℕ} {g : x.G m} (h : g ∈ RamanujanSelberg.KO x.v m) : SymplecticTransfer.invTranspose g ∈ RamanujanSelberg.KO x.v m := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL, SymplecticTransfer.mem_integralGLSubgroup] at h ⊢
  exact ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩

theorem continuous_inverseTranspose {m : ℕ} : Continuous (SymplecticTransfer.invTranspose : x.G m → x.G m) :=
  Units.continuous_iff.2 ⟨(Units.continuous_val.comp continuous_inv).matrix_transpose,
    Units.continuous_val.matrix_transpose⟩

def thK (m : ℕ) : RamanujanSelberg.KO x.v m ≃ₜ* RamanujanSelberg.KO x.v m where
  toFun k := ⟨SymplecticTransfer.invTranspose k.1, inverseTranspose_mem_glIntegers k.2⟩
  invFun k := ⟨SymplecticTransfer.invTranspose k.1, inverseTranspose_mem_glIntegers k.2⟩
  left_inv k := Subtype.ext (Units.ext (by simp [SymplecticTransfer.invTranspose]))
  right_inv k := Subtype.ext (Units.ext (by simp [SymplecticTransfer.invTranspose]))
  map_mul' a b := Subtype.ext (Units.ext (by simp [SymplecticTransfer.invTranspose, Matrix.transpose_mul]))
  continuous_toFun := continuous_induced_rng.2 (continuous_inverseTranspose.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.2 (continuous_inverseTranspose.comp continuous_subtype_val)

theorem map_thK_dk (D : LocalCorrespondence.Ms x) (m : ℕ) : (D.dk m).map (thK m) = D.dk m := by
  have := D.haarK m
  have hμ := Measure.isMulLeftInvariant_eq_smul_of_regular ((D.dk m).map (thK m)) (D.dk m)
  have u0 : D.dk m Set.univ ≠ 0 := (isOpen_univ.measure_pos (D.dk m) Set.univ_nonempty).ne'
  have u1 : D.dk m Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  have hm : Measurable (⇑(thK (x := x) m)) := (map_continuous (thK m)).measurable
  have tm : (D.dk m).map (thK m) Set.univ = D.dk m Set.univ := by
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
  rw [hμ] at tm ⊢
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at tm
  have c1 : (Measure.haarScalarFactor ((D.dk m).map (thK m)) (D.dk m) : ENNReal) = 1 :=
    (ENNReal.mul_left_inj u0 u1).1 (by rw [one_mul]; exact tm)
  rw [show Measure.haarScalarFactor ((D.dk m).map (thK m)) (D.dk m) = 1 by exact_mod_cast c1, one_smul]

def iota {m : ℕ} (h : x.G m) : x.G m := SymplecticTransfer.Jn m x.K * SymplecticTransfer.invTranspose h

theorem J_mem (m : ℕ) : SymplecticTransfer.Jn m x.K ∈ RamanujanSelberg.KO x.v m := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.Jn_mem_integralGL

def kap (m : ℕ) : RamanujanSelberg.KO x.v m ≃ₜ RamanujanSelberg.KO x.v m :=
  (thK m).toHomeomorph.trans (Homeomorph.mulLeft (⟨SymplecticTransfer.Jn m x.K, J_mem m⟩ : RamanujanSelberg.KO x.v m))

theorem kap_val {m : ℕ} (k : RamanujanSelberg.KO x.v m) : (kap m k).1 = iota k.1 := rfl

theorem measurePreserving_kap_dk (D : LocalCorrespondence.Ms x) (m : ℕ) : MeasurePreserving (kap m) (D.dk m) (D.dk m) := by
  have := D.haarK m
  refine ⟨(kap m).continuous.measurable, ?_⟩
  have h1 : (kap (x := x) m : RamanujanSelberg.KO x.v m → RamanujanSelberg.KO x.v m) =
      (fun k => (⟨SymplecticTransfer.Jn m x.K, J_mem m⟩ : RamanujanSelberg.KO x.v m) * k) ∘ thK m := rfl
  rw [h1, ← Measure.map_map (measurable_const_mul _) (map_continuous (thK m)).measurable, map_thK_dk,
    map_mul_left_eq_self]

theorem iota_diagonal_mul {m : ℕ} (t : Fin m → x.Kˣ) (k : x.G m) :
    iota (SymplecticTransfer.dg t * k) = SymplecticTransfer.dg (fun i => (t i.rev)⁻¹) * iota k := by
  unfold iota
  rw [← SymplecticTransfer.starGL_diagonalGL, SymplecticTransfer.starGL_eq]
  have : SymplecticTransfer.invTranspose (SymplecticTransfer.dg t * k) = SymplecticTransfer.invTranspose (SymplecticTransfer.dg t) * SymplecticTransfer.invTranspose k := Units.ext (by simp [SymplecticTransfer.invTranspose, Matrix.transpose_mul])
  rw [this, show SymplecticTransfer.Jn m x.K * SymplecticTransfer.invTranspose (SymplecticTransfer.dg t) * SymplecticTransfer.Jn m x.K * (SymplecticTransfer.Jn m x.K * SymplecticTransfer.invTranspose k) =
    SymplecticTransfer.Jn m x.K * SymplecticTransfer.invTranspose (SymplecticTransfer.dg t) * (SymplecticTransfer.Jn m x.K * SymplecticTransfer.Jn m x.K) * SymplecticTransfer.invTranspose k by simp only [mul_assoc],
    SymplecticTransfer.Jn_mul_self_eq_one, mul_one, mul_assoc]

def rv (m : ℕ) : (Fin m → ℤ) ≃ (Fin m → ℤ) where
  toFun a i := -a i.rev
  invFun a i := -a i.rev
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

theorem prod_modulusWeight_reverse (m : ℕ) (a : Fin m → ℤ) :
    (∏ i : Fin m, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * rv m a i)) =
      ∏ i : Fin m, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i) := by
  rw [← Fintype.prod_equiv Fin.revPerm (fun i => (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * (Fin.rev i).val) * rv m a (Fin.rev i)))
    (fun i => (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * rv m a i)) (fun i => rfl)]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  simp only [rv, Equiv.coe_fn_mk, Fin.rev_rev, Fin.val_rev]
  have : i.val < m := i.isLt
  push_cast [show i.val + 1 ≤ m by omega]
  ring

theorem unipotentQuotientIntegral_comp_iota (D : LocalCorrespondence.Ms x) {m : ℕ} (f : x.G m → ℂ) : LocalCorrespondence.iwasawaIntegral₂ D (fun h => f (iota h)) = LocalCorrespondence.iwasawaIntegral₂ D f := by
  unfold LocalCorrespondence.iwasawaIntegral₂
  rw [← (rv m).tsum_eq]
  congr 1; funext a
  rw [prod_modulusWeight_reverse]
  congr 1
  have e1 : ∀ (b : Fin m → ℤ) (k : RamanujanSelberg.KO x.v m), diagonal (fun i => (D.ϖ ^ b i).val) * k.1.val =
      (SymplecticTransfer.dg (fun i => D.ϖ ^ b i) * k.1).val := fun b k => by rw [Units.val_mul, SymplecticTransfer.diagonalGL_val]
  simp only [e1, ArtinGaloisProofs.WhittakerUnipotentIntegral₂.ev_val]
  have e2 : ∀ (b : Fin m → ℤ) (k : RamanujanSelberg.KO x.v m), iota (SymplecticTransfer.dg (fun i => D.ϖ ^ b i) * k.1) =
      SymplecticTransfer.dg (fun i => D.ϖ ^ rv m b i) * (kap m k).1 := fun b k => by
    rw [iota_diagonal_mul, kap_val]
    congr 2; funext i; simp [rv, _root_.zpow_neg]
  have rr : rv m (rv m a) = a := (rv m).left_inv a
  simp only [e2, rr]
  exact (measurePreserving_kap_dk D m).integral_comp (kap m).measurableEmbedding (fun k => f (SymplecticTransfer.dg (fun i => D.ϖ ^ a i) * k.1))

end ArtinGaloisProofs.LocalRankinSelbergIntegrals
